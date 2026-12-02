import QCertBench.KPTOMO.Chernoff
import QCertBench.KICKBACK.Basic
import QCertBench.CIRCUIT.Main
import QCertBench.AA.Iterate
import QCertBench.DENSITY.Basic
import QCertBench.GR.Mass

/-!
# KPTOMO: the runs of Algorithm 4.1 (claim `Runs`)

A run of stage 1 leaves `|x⟩`; a run of stage 2 leaves `(1/2)∑_i [(x_i + √p_i)|0, i⟩ +
(x_i − √p_i)|1, i⟩]` (step 2(b)), computed gate by gate on product states `|b⟩ ⊗ |v⟩` with CIRCUIT's
lemmas. Their Born distributions follow, and both sum to `1` when `‖x‖ = 1` and `∑ p = 1`.
-/

set_option linter.unusedSectionVars false

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix Finset

noncomputable section

variable {n : ℕ}

/-! ## States and measurement -/

lemma realState_apply (x : Qubits n → ℝ) (i : Qubits n) : realState x i = (x i : ℂ) := by
  simp [realState, ket_apply]

lemma grState_apply (p : Qubits n → ℝ) (i : Qubits n) :
    GR.grState p i = (Real.sqrt (p i) : ℂ) := by
  simp [GR.grState, ket_apply]

/-- Measuring all wires: outcome `a` has probability `‖φ_a‖²`. -/
lemma prob_measProj_refl {m : ℕ} (φ : State m) (a : Qubits m) :
    prob (measProj (Function.Embedding.refl (Fin m))) φ a = ‖φ a‖ ^ 2 := by
  rw [(register_measurement m m (Function.Embedding.refl _)).2 φ a]
  have h : ∀ x : Qubits m, x ∘ ⇑(Function.Embedding.refl (Fin m)) = x := fun _ => rfl
  simp [h, Finset.filter_eq']

lemma norm_real_sq (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `‖x‖ = 1` for a unit `|x⟩`: `∑ x_i² = 1`. -/
lemma sum_sq_of_unitary {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) {x : Qubits n → ℝ}
    (hx : act U (ket 0) = realState x) : ∑ i, x i ^ 2 = 1 := by
  have h := AA.norm_act_ket_zero hU
  rw [hx, EuclideanSpace.norm_eq] at h
  have h2 : ∑ i, ‖(realState x) i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) h
    simp only [one_pow] at this
    rwa [Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)] at this
  simpa [realState_apply, norm_real_sq] using h2

/-! ## Stage 1 -/

lemma run_stage1 (U : Op n) (φ : State n) : Program.run (fun _ => U) (stage1 n) φ = act U φ := by
  simp [Program.run, Program.eval, stage1, Circuit.eval, Instr.eval, interp, BoxSym.mat,
    embed_refl]

lemma dist₁_eq (d : ℕ) (δ : ℝ) {U : Op n} {x : Qubits n → ℝ} (hx : act U (ket 0) = realState x)
    (i : Qubits n) : dist₁ (kpAlg n d δ) U i = x i ^ 2 := by
  simp only [dist₁, kpAlg]
  rw [run_stage1, hx, prob_measProj_refl, realState_apply, norm_real_sq]

/-! ## Stage 2 -/

/-- The six gates of `stage2`, in time order. -/
lemma run_stage2 (U Q : Op n) (φ : State (1 + n)) :
    Program.run (boxes U Q) (stage2 n) φ =
      act (embed (Fin.castAddEmb n) (op1 hadamardMat)) (act (controlled Q)
        (act (embed (Fin.castAddEmb n) (op1 pauliXMat)) (act (controlled U)
          (act (embed (Fin.castAddEmb n) (op1 pauliXMat))
            (act (embed (Fin.castAddEmb n) (op1 hadamardMat)) φ))))) := by
  simp [Program.run, Program.eval, stage2, Circuit.eval, Instr.eval, interp, BoxSym.mat,
    embed_refl, boxes, Gate.mat, act_mul]

/-- A one-qubit gate on the control: `(A ⊗ I)(|b⟩ ⊗ v) = (A_{0b}|0⟩ + A_{1b}|1⟩) ⊗ v`. -/
lemma act_first (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) (v : State n) :
    act (embed (Fin.castAddEmb n) (op1 A)) (tensor (ket ![b]) v) =
      A 0 b • tensor (ket ![0]) v + A 1 b • tensor (ket ![1]) v := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, act_op1_ket, tensor_add_left,
    tensor_smul_left, tensor_smul_left]
  rfl

lemma ket_zero_split : (ket (0 : Qubits (1 + n))) = tensor (ket ![0]) (ket (0 : Qubits n)) := by
  rw [tensor_ket]
  congr 1
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Fin.append_left]; fin_cases i; rfl
  · rw [Fin.append_right]; rfl

/-- `∑_i c_i |b, i⟩ = |b⟩ ⊗ ∑_i c_i |i⟩`. -/
lemma tensor_sum_ket (b : Fin 2) (c : Qubits n → ℂ) :
    tensor (ket ![b]) (∑ i, c i • ket i) = ∑ i, c i • ket (Fin.append ![b] i) := by
  rw [show tensor (ket ![b]) (∑ i, c i • ket i) = KICKBACK.tensorRight (ket ![b]) (∑ i, c i • ket i)
    from rfl, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  change c i • tensor (ket ![b]) (ket i) = _
  rw [tensor_ket]

lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 :=
  inv_sqrt_two_mul_self

/-- **Step 2(b)**: the state after a run of stage 2. -/
lemma run_stage2_ket_zero {U Q : Op n} {x p : Qubits n → ℝ} (hx : act U (ket 0) = realState x)
    (hp : act Q (ket 0) = GR.grState p) :
    Program.run (boxes U Q) (stage2 n) (ket 0) =
      ∑ i, ((((x i + Real.sqrt (p i)) / 2 : ℝ) : ℂ) • ket (Fin.append ![0] i) +
        (((x i - Real.sqrt (p i)) / 2 : ℝ) : ℂ) • ket (Fin.append ![1] i)) := by
  have hcU : ∀ v : State n, act (controlled U) (tensor (ket ![1]) v) = tensor (ket ![1]) (act U v) :=
    fun v => by rw [act_controlled_tensor]; simp
  have hcU0 : ∀ v : State n, act (controlled U) (tensor (ket ![0]) v) = tensor (ket ![0]) v :=
    fun v => by rw [act_controlled_tensor]; simp [act_one]
  have hcQ : ∀ v : State n, act (controlled Q) (tensor (ket ![1]) v) = tensor (ket ![1]) (act Q v) :=
    fun v => by rw [act_controlled_tensor]; simp
  have hcQ0 : ∀ v : State n, act (controlled Q) (tensor (ket ![0]) v) = tensor (ket ![0]) v :=
    fun v => by rw [act_controlled_tensor]; simp [act_one]
  have hH : ∀ (b : Fin 2) (v : State n),
      act (embed (Fin.castAddEmb n) (op1 hadamardMat)) (tensor (ket ![b]) v) =
        hadamardMat 0 b • tensor (ket ![0]) v + hadamardMat 1 b • tensor (ket ![1]) v :=
    act_first hadamardMat
  have hX : ∀ (b : Fin 2) (v : State n),
      act (embed (Fin.castAddEmb n) (op1 pauliXMat)) (tensor (ket ![b]) v) =
        pauliXMat 0 b • tensor (ket ![0]) v + pauliXMat 1 b • tensor (ket ![1]) v :=
    act_first pauliXMat
  rw [run_stage2, ket_zero_split]
  -- Gate by gate.
  rw [hH]
  simp only [map_add, map_smul, hX, hcU, hcU0, hx, hcQ, hcQ0, hp, hH]
  simp only [hadamardMat, pauliXMat, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, zero_smul, add_zero, zero_add, one_smul]
  -- The target, written on product states.
  have hT : ∑ i, ((((x i + Real.sqrt (p i)) / 2 : ℝ) : ℂ) • ket (Fin.append ![0] i) +
        (((x i - Real.sqrt (p i)) / 2 : ℝ) : ℂ) • ket (Fin.append ![1] i)) =
      (1 / 2 : ℂ) • tensor (ket ![0]) (realState x) + (1 / 2 : ℂ) • tensor (ket ![0]) (GR.grState p) +
        (1 / 2 : ℂ) • tensor (ket ![1]) (realState x) -
          (1 / 2 : ℂ) • tensor (ket ![1]) (GR.grState p) := by
    simp only [realState, GR.grState, tensor_sum_ket, smul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    module
  have hcc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := inv_sqrt_two_sq
  simp only [smul_add, smul_smul, hcc, neg_smul, smul_neg]
  rw [hT]
  module

lemma state_apply_zero (α β : Qubits n → ℝ) (j : Qubits n) :
    (∑ i, (((α i : ℝ) : ℂ) • ket (Fin.append ![0] i) + ((β i : ℝ) : ℂ) • ket (Fin.append ![1] i)))
      (Fin.append ![0] j) = (α j : ℂ) := by
  simp [ket_apply, DENSITY.append_inj]

lemma state_apply_one (α β : Qubits n → ℝ) (j : Qubits n) :
    (∑ i, (((α i : ℝ) : ℂ) • ket (Fin.append ![0] i) + ((β i : ℝ) : ℂ) • ket (Fin.append ![1] i)))
      (Fin.append ![1] j) = (β j : ℂ) := by
  simp [ket_apply, DENSITY.append_inj]

lemma dist₂_zero (d : ℕ) (δ : ℝ) {U Q : Op n} {x p : Qubits n → ℝ}
    (hx : act U (ket 0) = realState x) (hp : act Q (ket 0) = GR.grState p) (i : Qubits n) :
    dist₂ (kpAlg n d δ) U Q (Fin.append ![0] i) = (x i + Real.sqrt (p i)) ^ 2 / 4 := by
  simp only [dist₂, kpAlg]
  rw [run_stage2_ket_zero hx hp, prob_measProj_refl, state_apply_zero, norm_real_sq]
  ring

lemma dist₂_one (d : ℕ) (δ : ℝ) {U Q : Op n} {x p : Qubits n → ℝ}
    (hx : act U (ket 0) = realState x) (hp : act Q (ket 0) = GR.grState p) (i : Qubits n) :
    dist₂ (kpAlg n d δ) U Q (Fin.append ![1] i) = (x i - Real.sqrt (p i)) ^ 2 / 4 := by
  simp only [dist₂, kpAlg]
  rw [run_stage2_ket_zero hx hp, prob_measProj_refl, state_apply_one, norm_real_sq]
  ring

/-- Every label of `1 + n` qubits is `|b, i⟩`. -/
lemma sum_qubits_one_add {M : Type*} [AddCommMonoid M] (f : Qubits (1 + n) → M) :
    ∑ z, f z = ∑ i, (f (Fin.append ![0] i) + f (Fin.append ![1] i)) := by
  rw [DENSITY.sum_qubits_add, GR.sum_qubits_one, sum_add_distrib]

theorem runs : Runs := by
  intro n d δ U Q x p hx hp
  refine ⟨?_, dist₁_eq d δ hx, run_stage2_ket_zero hx hp, dist₂_zero d δ hx hp,
    dist₂_one d δ hx hp⟩
  simp only [kpAlg]
  rw [run_stage1, hx]

/-! ## The two Born distributions are distributions -/

lemma dist₁_nonneg (A : TwoStageAlg n) (U : Op n) (a : Qubits n) : 0 ≤ dist₁ A U a := by
  unfold dist₁ prob; positivity

lemma dist₂_nonneg (A : TwoStageAlg n) (U Q : Op n) (a : Qubits (1 + n)) :
    0 ≤ dist₂ A U Q a := by
  unfold dist₂ prob; positivity

lemma sum_dist₁ (d : ℕ) (δ : ℝ) {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    {x : Qubits n → ℝ} (hx : act U (ket 0) = realState x) :
    ∑ a, dist₁ (kpAlg n d δ) U a = 1 := by
  simp_rw [dist₁_eq d δ hx]
  exact sum_sq_of_unitary hU hx

lemma sum_dist₂ (d : ℕ) (δ : ℝ) {U Q : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    {x p : Qubits n → ℝ} (hx : act U (ket 0) = realState x) (hp : act Q (ket 0) = GR.grState p)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ a, dist₂ (kpAlg n d δ) U Q a = 1 := by
  rw [sum_qubits_one_add]
  simp_rw [dist₂_zero d δ hx hp, dist₂_one d δ hx hp]
  have h : ∀ i, (x i + Real.sqrt (p i)) ^ 2 / 4 + (x i - Real.sqrt (p i)) ^ 2 / 4 =
      (x i ^ 2 + p i) / 2 := by
    intro i
    have := Real.sq_sqrt (hp0 i)
    nlinarith
  simp_rw [h]
  rw [← sum_div, sum_add_distrib, sum_sq_of_unitary hU hx, hp1]
  norm_num

end

end QCertBench.KPTOMO
