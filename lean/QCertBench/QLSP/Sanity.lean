import QCertBench.QLSP.Main
import QCertBench.AA.Main
import QCertBench.BLOCKENC.Sanity

/-!
# QLSP: sanity checks

1. **The hypotheses can hold together.** For every `n`, every `κ ≥ 1` and every `r` with
   `1/κ ≤ |r| ≤ 1`, the matrix `r I` satisfies the QLSP promise (so do `I`, `−I` and `I/κ`; `I/κ`
   has the smallest eigenvalue allowed, `1/κ`, though its condition number is `1`, as for every
   nonzero `r I`). For every unit vector `b` and garbage size `g`
   there is a state-preparation unitary `B`, with any garbage state. All hypotheses of `Solves`
   hold at once, with `A` given by a block encoding (item `BLOCKENC`) as the access model.
2. **`Solves` is not vacuous.** With `κ = 1` and the access model "the box is `A`", the program
   "call `B`, then call `A` on the first `n` wires" solves the QLSP exactly (`ε = 0`), with
   success probability `1` and no flag. Its gate cost is `T_B + T_A` and it makes two queries.
3. **The output criterion is not trivial.** An output whose first `n` wires hold a state
   orthogonal to `|x⟩` is rejected for every `ε < √2`.
4. **How the sources' criteria relate.** The block's `‖|x̃⟩ − |x⟩‖ ≤ ε` implies de Wolf's
   criterion up to phase. An output `|x̃⟩ ⊗ |γ⟩` with `‖|x̃⟩ − |x⟩‖ ≤ ε` meets the output criterion
   (HHL's `|x⟩|000…⟩` convention). With no other wires (`m = 0`), the output criterion is exactly
   de Wolf's criterion up to a global phase.
5. **State preparation sees only the ray of `b`:** `B` prepares `b` iff it prepares `c b`, for
   `c ≠ 0` (the garbage absorbs the scalar).
-/

namespace QCertBench.QLSP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.StatePrep QCertBench.AA Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {n : ℕ}

/-! ## 1. The hypotheses can hold together -/

/-- For `κ ≥ 1` and `1/κ ≤ |r| ≤ 1`, the matrix `r I` satisfies the QLSP promise. -/
theorem isQLSPMatrix_scalar {κ r : ℝ} (hκ : 1 ≤ κ) (hr : κ⁻¹ ≤ |r| ∧ |r| ≤ 1) :
    IsQLSPMatrix κ (algebraMap ℝ (Op n) r) := by
  have hk : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  refine ⟨hκ, ?_, ?_⟩
  · exact (IsSelfAdjoint.algebraMap (Op n) (IsSelfAdjoint.all r)).isHermitian
  · rw [spectrum.scalar_eq]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact (mem_qlspSet_iff hk).2 hr

/-- `I` satisfies the QLSP promise for every `κ ≥ 1`. -/
theorem isQLSPMatrix_one {κ : ℝ} (hκ : 1 ≤ κ) : IsQLSPMatrix κ (1 : Op n) := by
  have h := isQLSPMatrix_scalar (n := n) hκ (r := 1)
    ⟨by rw [abs_one]; exact inv_le_one_of_one_le₀ hκ, by rw [abs_one]⟩
  rwa [map_one] at h

/-- `I/κ`: the smallest eigenvalue allowed. -/
theorem isQLSPMatrix_inv {κ : ℝ} (hκ : 1 ≤ κ) : IsQLSPMatrix κ (algebraMap ℝ (Op n) κ⁻¹) := by
  have hk : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  exact isQLSPMatrix_scalar hκ ⟨by rw [abs_of_pos hk], by
    rw [abs_of_pos hk]; exact inv_le_one_of_one_le₀ hκ⟩

/-- `−I`: the negative part of the interval. -/
theorem isQLSPMatrix_neg_one {κ : ℝ} (hκ : 1 ≤ κ) :
    IsQLSPMatrix κ (algebraMap ℝ (Op n) (-1)) :=
  isQLSPMatrix_scalar hκ ⟨by rw [abs_neg, abs_one]; exact inv_le_one_of_one_le₀ hκ,
    by rw [abs_neg, abs_one]⟩

/-- Every unit vector is `U|0⟩` for a unitary `U` (the argument of `LCUEXACT.exists_prepare`,
for any unit vector). -/
theorem exists_unitary_ket_zero {N : ℕ} {v : State N} (hv : ‖v‖ = 1) :
    ∃ U : Op N, U ∈ unitaryGroup (Qubits N) ℂ ∧ act U (ket 0) = v := by
  have hv' : Orthonormal ℂ (({0} : Set (Qubits N)).domRestrict fun _ => v) := by
    refine ⟨fun _ => hv, fun i j hij => ?_⟩
    exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans
      (Set.mem_singleton_iff.1 j.2).symm)) hij
  obtain ⟨B, hB⟩ := hv'.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (Qubits N) ℂ).toBasis.toMatrix B,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, ?_⟩
  rw [act_ket, ← hB 0 rfl]
  ext x
  simp [Module.Basis.toMatrix_apply]

/-- For every unit vector `b` and every unit garbage state `γ` there is a state-preparation
unitary `B` with `B|0⟩ = |b⟩ ⊗ |γ⟩`. -/
theorem exists_isStatePrep {g : ℕ} {b : State n} {γ : State g} (hb : ‖b‖ = 1) (hγ : ‖γ‖ = 1) :
    ∃ B : Op (n + g), IsStatePrep b B ∧ act B (ket 0) = tensor b γ := by
  obtain ⟨B, hB, h0⟩ := exists_unitary_ket_zero (v := tensor b γ)
    (by rw [norm_tensor, hb, hγ, mul_one])
  exact ⟨B, ⟨hB, γ, h0⟩, h0⟩

/-- The block-encoding access model (item `BLOCKENC`): one box, a `(1, a, 0)`-block-encoding of
`A` on `a + n` qubits. Only an example of an access model `HasA`. -/
def beAccess (a : ℕ) (A : Op n) (U : ∀ _ : Unit, Op (a + n)) : Prop :=
  BLOCKENC.IsBlockEncoding 1 a 0 A (U ())

/-- **All hypotheses of `Solves` hold together**, for every `n`, `g`, `a`, `κ ≥ 1` and unit `b`,
with the block-encoding access model. -/
theorem hypotheses_hold (g a : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) {b : State n} (hb : ‖b‖ = 1) :
    ∃ (A : Op n) (B : Op (n + g)) (UA : ∀ _ : Unit, Op (a + n)),
      IsQLSPMatrix κ A ∧ IsStatePrep b B ∧ (∀ i, UA i ∈ unitaryGroup (Qubits (a + n)) ℂ) ∧
      beAccess a A UA := by
  obtain ⟨B, hB, -⟩ := exists_isStatePrep (g := g) (γ := ket 0) hb (norm_ket 0)
  refine ⟨1, B, fun _ => 1, isQLSPMatrix_one hκ, hB, fun _ => one_mem _, ?_⟩
  · have h := BLOCKENC.isBlockEncoding_one n a (α := 1) (ε := 0) one_pos le_rfl
    show BLOCKENC.IsBlockEncoding 1 a 0 (1 : Op n) (1 : Op (a + n))
    simpa using h

/-! ## 2. `Solves` is not vacuous -/

/-- The access model "the box is `A` itself" (one box on `n` qubits). Only an example: it is
meaningful when `A` is unitary, which for a Hermitian `A` is the case `κ = 1`. -/
def selfAccess (A : Op n) (U : ∀ _ : Unit, Op n) : Prop :=
  U () = A

/-- Forward access only. -/
abbrev fwdOnly : Access := ⟨false, false⟩

/-- The program "call `B` on all `n + g` wires, then call the box of `A` on the first `n`
wires". -/
def selfProgram (n g : ℕ) :
    Program (Box Unit) (boxSize n g (fun _ => n)) (boxAcc fwdOnly (fun _ => fwdOnly)) (n + g) :=
  [{ arity := n + g, gate := Sum.inr ⟨prep, BoxSym.fwd⟩,
      wires := Function.Embedding.refl (Fin (n + g)) },
    { arity := n, gate := Sum.inr ⟨Sum.inr (), BoxSym.fwd⟩, wires := Fin.castAddEmb g }]

/-- Measuring no wires is the identity. -/
lemma measProj_fin_zero {N : ℕ} (w : Fin 0 ↪ Fin N) : measProj w = fun _ => 1 := by
  funext a
  have h : embed w (proj a) = 1 := by
    ext x y
    rw [embed_apply, Matrix.one_apply]
    have hxy : Agree w x y ↔ x = y := by
      constructor
      · intro h
        funext j
        exact h j fun i => Fin.elim0 i
      · rintro rfl
        exact Agree.refl w x
    by_cases h : x = y
    · rw [ite_eq_left (hxy.2 h), ite_eq_left h]
      simp [proj, Subsingleton.elim (x ∘ w) a, Subsingleton.elim (y ∘ w) a]
    · rw [ite_eq_right (fun h' => h (hxy.1 h')), ite_eq_right h]
  rw [measProj, h, act_one]

/-- **`Solves` is not vacuous**: for `κ = 1`, with the box of `A` being `A` itself, the program
`selfProgram` solves the QLSP with `ε = 0` and success probability `1`, measuring no wire. -/
theorem solves_selfProgram (g : ℕ) :
    Solves (n := n) (g := g) (m := g) selfAccess 1 0 1 (selfProgram n g)
      (Function.Embedding.ofIsEmpty) (0 : Qubits 0) := by
  intro A b B UA hA hb hB hU hUA
  obtain ⟨hBu, γ, hB0⟩ := hB
  have hUA' : UA () = A := hUA
  have hAu : A ∈ unitaryGroup (Qubits n) ℂ := hUA' ▸ hU ()
  -- `A` is unitary and Hermitian, so `A⁻¹ = A`.
  have hinv : A⁻¹ = A := by
    have h1 : A * star A = 1 := Matrix.mem_unitaryGroup_iff.1 hAu
    have h2 : star A = A := hA.2.1
    rw [h2] at h1
    exact Matrix.inv_eq_right_inv h1
  have hnb : ‖act A b‖ = 1 := by rw [norm_act_unitary hAu, hb]
  have hsol : solState A b = act A b := by
    rw [solState, hinv, hnb, Complex.ofReal_one, inv_one, one_smul]
  -- The garbage state is a unit vector.
  have hγ : ‖γ‖ = 1 := by
    have h := congrArg norm hB0
    rw [norm_act_unitary hBu, norm_ket, norm_tensor, hb, one_mul] at h
    exact h.symm
  -- The run.
  have hrun : (selfProgram n g).run (boxes B UA) (ket 0) = tensor (act A b) γ := by
    rw [Program.run_eq]
    simp only [selfProgram, Program.eval_cons, Program.eval_nil, Instr.eval, interp, BoxSym.mat,
      boxes]
    rw [one_mul, embed_refl, act_mul, mul_apply_eq_comp, hB0, hUA',
      embed_castAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]
  have hψ : ‖tensor (act A b) γ‖ = 1 := by rw [norm_tensor, hnb, hγ, one_mul]
  rw [hrun, measProj_fin_zero]
  refine ⟨by simp [prob, hψ], γ, hγ, ?_⟩
  rw [post, one_apply_eq_self, hψ, hsol, Complex.ofReal_one, inv_one, one_smul,
    sub_self, norm_zero]

/-- The program's gate cost is `T_B + T_A` when `B` costs `T_B` and the box of `A` costs `T_A`
gates. -/
theorem gateCost_selfProgram (g TB TA : ℕ) :
    gateCost (Sum.elim (fun _ => TB) (fun _ => TA)) (selfProgram n g) = TB + TA := by
  simp [gateCost, instrCost, selfProgram]

/-- The program makes two queries: one to `B`, one to the box of `A`. -/
theorem queries_selfProgram (g : ℕ) : (selfProgram n g).queries = 2 :=
  rfl

/-! ## 3. The output criterion is not trivial -/

/-- `⟨u ⊗ v, u' ⊗ v'⟩ = ⟨u, u'⟩⟨v, v'⟩`. -/
lemma inner_tensor {m k : ℕ} (u u' : State m) (v v' : State k) :
    ⟪tensor u v, tensor u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m k).symm _ _ fun z => ?_
  rw [tensor_apply, tensor_apply, Fin.appendEquiv_symm_apply, map_mul]
  ring

/-- An output whose first `n` wires hold a unit vector orthogonal to `|x⟩` is rejected for every
`ε < √2`. -/
theorem not_isApproxOutput_of_orthogonal {m : ℕ} {ε : ℝ} (hε : ε < Real.sqrt 2)
    {x xt : State n} (γ' : State m) (hx : ‖x‖ = 1) (hxt : ‖xt‖ = 1) (hγ' : ‖γ'‖ = 1)
    (h : ⟪xt, x⟫_ℂ = 0) : ¬ IsApproxOutput ε x (tensor xt γ') := by
  rintro ⟨γ, hγ, hd⟩
  have h2 : ‖tensor xt γ' - tensor x γ‖ = Real.sqrt 2 := by
    rw [errorConvention _ _ _ (by rw [norm_tensor, hxt, hγ', mul_one])
      (by rw [norm_tensor, hx, hγ, mul_one]), inner_tensor, h, zero_mul]
    norm_num
  linarith

/-! ## 4. How the sources' criteria relate -/

/-- The block's criterion implies de Wolf's (take `θ = 0`). -/
theorem isApproxSolPhase_of_isApproxSol {ε : ℝ} {A : Op n} {b xt : State n}
    (h : IsApproxSol ε A b xt) : IsApproxSolPhase ε A b xt :=
  ⟨0, ⟨le_rfl, by positivity⟩, by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, norm_sub_rev]
    exact h⟩

lemma tensor_sub_left {m k : ℕ} (u u' : State m) (v : State k) :
    tensor (u - u') v = tensor u v - tensor u' v := by
  ext z
  simp only [tensor_apply, PiLp.sub_apply]
  ring

/-- An output `|x̃⟩ ⊗ |γ⟩` with a unit `γ` and `‖|x̃⟩ − |x⟩‖ ≤ ε` meets the output criterion. -/
theorem isApproxOutput_tensor {m : ℕ} {ε : ℝ} {A : Op n} {b xt : State n} {γ : State m}
    (hγ : ‖γ‖ = 1) (h : IsApproxSol ε A b xt) :
    IsApproxOutput ε (solState A b) (tensor xt γ) :=
  ⟨γ, hγ, by rw [← tensor_sub_left, norm_tensor, hγ, mul_one]; exact h⟩

/-- Every point of the unit circle is `e^{iθ}` with `θ ∈ [0, 2π)`. -/
lemma exists_angle {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), Complex.exp (θ * Complex.I) = c := by
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at h
  rcases le_or_gt 0 (Complex.arg c) with h0 | h0
  · exact ⟨Complex.arg c, ⟨h0, by linarith [Complex.arg_le_pi c, Real.pi_pos]⟩, h⟩
  · refine ⟨Complex.arg c + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg c], by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact h

/-- With no other wires, `|x⟩ ⊗ |γ⟩` is `γ(0) |x⟩`. -/
lemma tensor_zero_reg (x : State n) (γ : State 0) : tensor x γ = γ 0 • x := by
  ext z
  rw [tensor_apply, PiLp.smul_apply, smul_eq_mul, mul_comm,
    Subsingleton.elim (fun j => z (Fin.natAdd n j)) 0]
  rfl

lemma norm_reg_zero (γ : State 0) : ‖γ‖ = ‖γ 0‖ := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_subsingleton _ (0 : Qubits 0),
    Real.sqrt_sq (norm_nonneg _)]

/-- **With no other wires (`m = 0`), the output criterion is de Wolf's criterion up to a global
phase.** -/
theorem isApproxOutput_zero_iff {ε : ℝ} {A : Op n} {b : State n} (Φ : State (n + 0)) :
    IsApproxOutput ε (solState A b) Φ ↔ IsApproxSolPhase ε A b Φ := by
  set x := solState A b
  constructor
  · rintro ⟨γ, hγ, hd⟩
    rw [tensor_zero_reg] at hd
    rw [norm_reg_zero] at hγ
    set c := γ 0
    have hc' : ‖conj c‖ = 1 := by rw [RCLike.norm_conj]; exact hγ
    obtain ⟨θ, hθ, he⟩ := exists_angle hc'
    refine ⟨θ, hθ, ?_⟩
    have hcc : conj c * c = 1 := by
      rw [Complex.conj_mul', hγ]
      norm_num
    have : x - Complex.exp (θ * Complex.I) • Φ = conj c • (c • x - Φ) := by
      rw [he, smul_sub, smul_smul, hcc, one_smul]
    rw [this, norm_smul, hc', one_mul, norm_sub_rev]
    exact hd
  · rintro ⟨θ, -, hd⟩
    set c := Complex.exp (θ * Complex.I)
    have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hcc : c * conj c = 1 := by
      rw [Complex.mul_conj', hc]
      norm_num
    refine ⟨conj c • ket 0, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_conj, hc, norm_ket, one_mul]
    · rw [tensor_zero_reg, PiLp.smul_apply, smul_eq_mul, ket_apply, ite_eq_left rfl, mul_one]
      have hcc' : conj c * c = 1 := by rw [mul_comm]; exact hcc
      have : Φ - conj c • x = conj c • (c • Φ - x) := by
        rw [smul_sub, smul_smul, hcc', one_smul]
      rw [this, norm_smul, RCLike.norm_conj, hc, one_mul, norm_sub_rev]
      exact hd

/-! ## 5. State preparation sees only the ray of `b` -/

/-- If `B` prepares `b`, it prepares `c b` for every `c ≠ 0`: the garbage absorbs `c⁻¹`. -/
theorem isStatePrep_smul {g : ℕ} {b : State n} {B : Op (n + g)} (h : IsStatePrep b B) {c : ℂ}
    (hc : c ≠ 0) : IsStatePrep (c • b) B := by
  obtain ⟨hB, γ, h0⟩ := h
  refine ⟨hB, c⁻¹ • γ, ?_⟩
  rw [tensor_smul_right, tensor_smul_left, smul_smul, inv_mul_cancel₀ hc, one_smul, h0]

end

end QCertBench.QLSP
