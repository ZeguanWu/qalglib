import QCertBench.GFEUSELESS.Statement
import QCertBench.CIRCUIT.Measure
import QCertBench.QFT.Product

/-!
# GFEUSELESS: sanity checks of the statement

* `isProjMeas_measOp`: measuring a qubit in the basis of a `2 × 2` unitary is a projective
  measurement in CIRCUIT's sense (orthogonal projections summing to `I`).
* `qprob_eq_cprob`: on a purely classical tree (`Ctrl 0`), the quantum semantics `qprob` and the
  classical one `cprob` agree, whatever the (zero-qubit) state.
* `geomMeasure_bell`: the Bell state `(|00⟩ + |11⟩)/√2` has `E_g = 1`
  (`sup_{α∈𝒫} |⟨α|Φ⟩|² = 1/2`).
* `theorem1_hyps`, `eq1_hyps`, `keyStep_hyps`: the hypotheses of `Theorem1`, `Eq1` and `KeyStep`
  hold together, in the regime of the theorem (`δ = 3/2 < n = 2`, so `n - δ > 0`): the Bell state,
  a computer that measures qubit `0` in the computational basis and outputs the outcome, a
  verifier that accepts every output, `t = 1`, `C = 0`, `p_f = 1/4`.
-/

namespace QCertBench.GFEUSELESS.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.QFT QCertBench.GFEUSELESS
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## The measurement of a qubit is a projective measurement -/

lemma colProj_mul (u : unitaryGroup (Fin 2) ℂ) (b b' : Fin 2) :
    colProj u b * colProj u b' = if b = b' then colProj u b else 0 := by
  have hu : star (u : Matrix (Fin 2) (Fin 2) ℂ) * u = 1 := Matrix.mem_unitaryGroup_iff'.1 u.2
  have key : ∀ i j, (colProj u b * colProj u b') i j =
      (u : Matrix (Fin 2) (Fin 2) ℂ) i b * star ((u : Matrix (Fin 2) (Fin 2) ℂ) j b') *
        (star (u : Matrix (Fin 2) (Fin 2) ℂ) * u) b b' := by
    intro i j
    simp only [colProj, Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  ext i j
  rw [key, hu, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp [colProj]
  · simp

lemma colProj_conjTranspose (u : unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    (colProj u b)ᴴ = colProj u b := by
  ext i j
  simp [colProj, Matrix.conjTranspose_apply, mul_comm]

lemma colProj_zero_add_one (u : unitaryGroup (Fin 2) ℂ) : colProj u 0 + colProj u 1 = 1 := by
  have hu : (u : Matrix (Fin 2) (Fin 2) ℂ) * star (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 u.2
  ext i j
  have h := congrFun (congrFun hu i) j
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h
  simp only [Matrix.star_apply] at h
  simp only [colProj, Matrix.add_apply, Matrix.of_apply]
  exact h

lemma op1_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : op1 (A + B) = op1 A + op1 B := by
  ext x y
  simp [op1]

/-- Measuring qubit `q` in the basis of `u` is a projective measurement (CIRCUIT's `IsProjMeas`). -/
theorem isProjMeas_measOp {n : ℕ} (q : Fin n) (u : unitaryGroup (Fin 2) ℂ) :
    IsProjMeas (measOp q u) := by
  refine ⟨fun b => ?_, ?_⟩
  · rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, measOp, ← act_mul, ← embed_mul, ← op1_mul, colProj_mul, ite_eq_left rfl]
    · rw [IsSelfAdjoint, measOp, star_act, ← embed_conjTranspose, ← op1_conjTranspose,
        colProj_conjTranspose]
  · rw [Fin.sum_univ_two, measOp, measOp, ← act_add, ← embed_add, ← op1_add,
      colProj_zero_add_one, op1_one, embed_one, act_one]

/-! ## Classical trees -/

/-- On a purely classical tree the quantum semantics is the classical one. -/
theorem qprob_eq_cprob {Y : Type} (A : Ctrl 0 Y) (ψ : State 0) (E : Y → ℕ → Prop) :
    A.qprob ψ E = A.cprob E := by
  induction A generalizing E with
  | done c y => simp [Ctrl.qprob, Ctrl.cprob]
  | flip c k ih => simp only [Ctrl.qprob, Ctrl.cprob, ih]
  | meas c q u k ih => exact q.elim0

/-! ## The Bell state has `E_g = 1` -/

/-- The Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. -/
def bell : State 2 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0, 0] + ket ![1, 1])

lemma inner_ket_ket {n : ℕ} (x y : Qubits n) : ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [ket, EuclideanSpace.inner_single_left, ket_apply]
  split_ifs <;> simp

lemma norm_inv_sqrt_two_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

lemma ne_00_11 : (![0, 0] : Qubits 2) ≠ ![1, 1] := by
  intro h
  have := congrFun h 0
  simp at this

lemma norm_bell : ‖bell‖ = 1 := by
  have horth : ⟪ket (![0, 0] : Qubits 2), ket ![1, 1]⟫_ℂ = 0 := by
    rw [inner_ket_ket, ite_eq_right ne_00_11]
  have hsum : ‖ket (![0, 0] : Qubits 2) + ket ![1, 1]‖ ^ 2 = 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [norm_ket, norm_ket] at h
    rw [sq, h]
    norm_num
  have h2 : ‖bell‖ ^ 2 = 1 := by
    rw [bell, norm_smul, mul_pow, norm_inv_sqrt_two_sq, hsum]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- The overlap of a product state with the Bell state. -/
lemma inner_prodState_bell (v : Fin 2 → Fin 2 → ℂ) :
    ⟪prodState v, bell⟫_ℂ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (conj (v 0 0 * v 1 0) + conj (v 0 1 * v 1 1)) := by
  rw [bell, inner_smul_right, inner_add_right, ket, ket, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right, prodState_apply, prodState_apply, Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp

lemma qubitState_sum {w : Fin 2 → ℂ} (h : IsQubitState w) : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
  rw [IsQubitState, Fin.sum_univ_two] at h
  exact h

/-- `|v₀₀ v₁₀ + v₀₁ v₁₁|² ≤ 1` for one-qubit states `v₀, v₁` (Cauchy–Schwarz). -/
lemma norm_sq_le_one (v : Fin 2 → Fin 2 → ℂ) (hv : ∀ q, IsQubitState (v q)) :
    ‖v 0 0 * v 1 0 + v 0 1 * v 1 1‖ ^ 2 ≤ 1 := by
  have h0 := qubitState_sum (hv 0)
  have h1 := qubitState_sum (hv 1)
  have hle : ‖v 0 0 * v 1 0 + v 0 1 * v 1 1‖ ≤ ‖v 0 0‖ * ‖v 1 0‖ + ‖v 0 1‖ * ‖v 1 1‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  have hcs : (‖v 0 0‖ * ‖v 1 0‖ + ‖v 0 1‖ * ‖v 1 1‖) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (‖v 0 0‖ * ‖v 1 1‖ - ‖v 0 1‖ * ‖v 1 0‖)]
  calc ‖v 0 0 * v 1 0 + v 0 1 * v 1 1‖ ^ 2
      ≤ (‖v 0 0‖ * ‖v 1 0‖ + ‖v 0 1‖ * ‖v 1 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ 1 := hcs

lemma overlap_bell_le {α : State 2} (hα : α ∈ productStates 2) : ‖⟪α, bell⟫_ℂ‖ ^ 2 ≤ 1 / 2 := by
  obtain ⟨v, hv, rfl⟩ := hα
  rw [inner_prodState_bell, ← map_add, norm_mul, mul_pow, norm_inv_sqrt_two_sq, Complex.norm_conj]
  have := norm_sq_le_one v hv
  linarith

lemma isQubitState_basisVec (b : Fin 2) : IsQubitState (basisVec b) := by
  rw [IsQubitState, Fin.sum_univ_two]
  fin_cases b <;> simp [basisVec]

lemma ket00_mem : ket (![0, 0] : Qubits 2) ∈ productStates 2 :=
  ⟨fun ℓ => basisVec ((![0, 0] : Qubits 2) ℓ), fun _ => isQubitState_basisVec _,
    ket_eq_prodState _⟩

lemma overlap_ket00_bell : ‖⟪ket (![0, 0] : Qubits 2), bell⟫_ℂ‖ ^ 2 = 1 / 2 := by
  rw [bell, inner_smul_right, inner_add_right, inner_ket_ket, inner_ket_ket, ite_eq_left rfl,
    ite_eq_right ne_00_11, add_zero, mul_one, norm_inv_sqrt_two_sq]

lemma maxOverlap_bell : maxOverlap bell = 1 / 2 := by
  have hne : ((fun α : State 2 => ‖⟪α, bell⟫_ℂ‖ ^ 2) '' productStates 2).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ ket00_mem⟩
  have hub : ∀ r ∈ (fun α : State 2 => ‖⟪α, bell⟫_ℂ‖ ^ 2) '' productStates 2, r ≤ 1 / 2 := by
    rintro r ⟨α, hα, rfl⟩
    exact overlap_bell_le hα
  refine le_antisymm (csSup_le hne hub) ?_
  rw [← overlap_ket00_bell]
  exact le_csSup ⟨1 / 2, hub⟩ (Set.mem_image_of_mem _ ket00_mem)

/-- **`E_g(|Φ⁺⟩) = 1`.** -/
theorem geomMeasure_bell : geomMeasure bell = 1 := by
  rw [geomMeasure, maxOverlap_bell, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two,
    neg_neg]

/-! ## The hypotheses hold together -/

/-- Measure qubit `0` in the computational basis and output the outcome. -/
def S0 : Ctrl 2 (Fin 2) :=
  .meas 0 0 1 fun b => .done 0 b

/-- A verifier that accepts every output, in no steps. -/
def V0 : Verifier (Fin 2) :=
  ⟨fun _ => true, fun _ => 0⟩

lemma valid_S0 : S0.Valid ∅ :=
  ⟨Finset.notMem_empty _, fun _ => trivial⟩

lemma qprob_S0 : S0.qprob bell (solvedWithin V0 1) = 1 := by
  have h := (born_rule (State 2) (Fin 2) (measOp 0 1) bell (isProjMeas_measOp 0 1) norm_bell).2.1
  simpa [S0, Ctrl.qprob, solvedWithin, V0] using h

/-- **The hypotheses of `Theorem1` hold together**, with `n = 2`, `δ = 3/2` (so `n - δ > 0`),
`t = 1`, `C = 0` and `p_f = 1/4`. -/
theorem theorem1_hyps :
    ‖bell‖ = 1 ∧ ((2 : ℕ) : ℝ) - 3 / 2 < geomMeasure bell ∧ (∀ y, V0.cost y ≤ 0) ∧
      S0.Valid ∅ ∧ 1 / 2 ≤ S0.qprob bell (solvedWithin V0 1) ∧ (0 : ℝ) < 1 / 4 := by
  refine ⟨norm_bell, ?_, fun _ => le_rfl, valid_S0, ?_, by norm_num⟩
  · rw [geomMeasure_bell]
    norm_num
  · rw [qprob_S0]
    norm_num

/-- **The hypotheses of `Eq1` hold together.** -/
theorem eq1_hyps :
    ‖bell‖ = 1 ∧ ((2 : ℕ) : ℝ) - 3 / 2 < geomMeasure bell ∧ S0.Valid ∅ ∧
      1 / 2 ≤ S0.qprob bell (solvedWithin V0 1) :=
  ⟨theorem1_hyps.1, theorem1_hyps.2.1, valid_S0, theorem1_hyps.2.2.2.2.1⟩

/-- **The hypotheses of `KeyStep` hold together.** -/
theorem keyStep_hyps : ‖bell‖ = 1 ∧ S0.Valid ∅ :=
  ⟨norm_bell, valid_S0⟩

end

end QCertBench.GFEUSELESS.Sanity
