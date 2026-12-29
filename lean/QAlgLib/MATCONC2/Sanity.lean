import QAlgLib.MATCONC.Rademacher
import QAlgLib.MATCONC.Sanity
import QAlgLib.MATCONC2.StatementB1
import QAlgLib.MATCONC2.StatementB2

/-!
# MATCONC2: sanity checks

The hypotheses of each claim hold together, for every parameter range the source covers:

* `isBernsteinFamily_coins`: for all Hermitian `B_p ∈ ℂ^{N×N}` with `‖B_p‖ ≤ R`, the matrices
  `Z_p = ±B_p` with independent fair signs are a Bernstein family; their variance parameter is
  `v = ‖∑_p B_p²‖` (`matVar_coins`).
* `hyps_chernoff`: for every `D` and every integer `s ≥ 1` there is a Binomial(`D`, `1/s`) variable.
* `hyps_hansonWright`: fair coins are uniform signs.
* `hyps_decoupling`: for every finite index set and all laws `μ_y` on `S`, there are a vector of
  independent variables with these laws and an independent copy of it.

Definition checks and edge cases:

* `frobSq_eq_trace`: `‖A‖_F² = tr(AᵀA)`, unnormalized, so `‖I_N‖_F² = N` (`frobSq_one`).
* `not_bernsteinTail_of_neg`: without `0 ≤ R` the second form of matrix Bernstein is false (no summands,
  `N = 1`, `R = −3`, `u = 1`), so reading choice R4 is needed.
-/

namespace QAlgLib.MATCONC2

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Appendix B2 -/

section Bernstein

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- The signed matrices `Z_p = ±B_p`, with one fair coin for each `p`. -/
def signed (B : ι → Matrix n n ℂ) (p : ι) (ω : ι → Bool) : Matrix n n ℂ := MATCONC.sgn (ω p) • B p

omit [Fintype ι] [Fintype n] [DecidableEq n] in
lemma sgn_sq (b : Bool) : MATCONC.sgn b ^ 2 = 1 := by
  cases b <;> norm_num [MATCONC.sgn]

/-- **The hypotheses of matrix Bernstein hold together**, for every `N`, every finite number of Hermitian
matrices `B_p` and every `R` with `‖B_p‖ ≤ R`. -/
theorem isBernsteinFamily_coins {B : ι → Matrix n n ℂ} (hB : ∀ p, (B p).IsHermitian) {R : ℝ}
    (hR : ∀ p, ‖B p‖ ≤ R) : IsBernsteinFamily (MATCONC.coins ι) (signed B) R := by
  have h := MATCONC.isRademacherFamily_coins ι
  have hsm : ∀ p, Measurable fun x : ℝ => x • B p := by
    intro p
    rw [Matrix.measurable_iff]
    intro i j
    simp only [Matrix.smul_apply, Complex.real_smul]
    fun_prop
  refine ⟨fun p => (hsm p).comp (h.measurable p), h.indep.comp (fun p x => x • B p) hsm, ?_, ?_, ?_⟩
  · intro p ω
    exact (hB p).smul (IsSelfAdjoint.all _)
  · intro p
    ext i j
    have e : ∀ ω : ι → Bool, signed B p ω i j = ((MATCONC.sgn (ω p) : ℝ) : ℂ) * B p i j := by
      intro ω
      simp [signed]
    simp only [expect, of_apply, e, Matrix.zero_apply]
    rw [integral_mul_const, integral_complex_ofReal, h.integral_eq_zero p]
    simp
  · intro p
    refine Filter.Eventually.of_forall fun ω => ?_
    have h1 : |MATCONC.sgn (ω p)| = 1 := by cases ω p <;> norm_num [MATCONC.sgn]
    rw [signed, norm_smul, Real.norm_eq_abs, h1, one_mul]
    exact hR p

/-- For `Z_p = ±B_p` the variance parameter is `v = ‖∑_p B_p²‖`. -/
theorem matVar_coins (B : ι → Matrix n n ℂ) :
    matVar (MATCONC.coins ι) (signed B) = ‖∑ p, B p ^ 2‖ := by
  unfold matVar
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ext i j
  have e : ∀ ω : ι → Bool, (signed B p ω ^ 2) i j = (B p ^ 2) i j := by
    intro ω
    rw [signed, smul_pow, sgn_sq, one_smul]
  simp only [expect, of_apply, e, integral_const, probReal_univ, one_smul]

end Bernstein

/-- **The hypotheses of the Chernoff bound hold together**, for every `D` and every integer `s ≥ 1`. -/
theorem hyps_chernoff (D s : ℕ) (hs : 1 ≤ s) :
    ∃ p : unitInterval, (p : ℝ) = 1 / s ∧ HasLaw (id : ℕ → ℕ) (binomial D p) (binomial D p) := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  exact ⟨⟨1 / s, by positivity, (div_le_one (by linarith)).2 h1⟩, rfl, measurable_id.aemeasurable,
    Measure.map_id⟩

/-- Without `0 ≤ R` the second form of matrix Bernstein fails: no summands, `N = 1`, `R = −3`, `u = 1`. -/
theorem not_bernsteinTail_of_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Fin 0 → Ω → Matrix (Fin 1) (Fin 1) ℂ) :
    IsBernsteinFamily P Z (-3) ∧
      ¬ P.real {ω | √(2 * matVar P Z * 1) + 2 / 3 * (-3) * 1 < ‖∑ p, Z p ω‖} ≤
        2 * (Fintype.card (Fin 1) : ℝ) * Real.exp (-1) := by
  refine ⟨⟨fun p => p.elim0, iIndepFun.of_subsingleton, fun p => p.elim0, fun p => p.elim0,
    fun p => p.elim0⟩, ?_⟩
  have h0 : {ω | √(2 * matVar P Z * 1) + 2 / 3 * (-3) * 1 < ‖∑ p, Z p ω‖} = Set.univ := by
    ext ω
    simp [matVar]
  rw [h0, probReal_univ, Fintype.card_fin]
  have h1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num
    linarith
  push_cast
  linarith

/-! ## Appendix B1 -/

/-- **The hypotheses of Hanson–Wright hold together**, for every `N` and every `A`. -/
theorem hyps_hansonWright (N : ℕ) (_A : Matrix (Fin N) (Fin N) ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (σ : Fin N → Ω → ℝ), MATCONC.IsRademacherFamily P σ :=
  ⟨Fin N → Bool, inferInstance, MATCONC.coins (Fin N), inferInstance, _,
    MATCONC.isRademacherFamily_coins (Fin N)⟩

/-- `‖A‖_F² = tr(AᵀA)`: the Frobenius norm is unnormalized. -/
theorem frobSq_eq_trace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : frobSq A = (Aᵀ * A).trace := by
  simp only [frobSq, trace, diag, mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

theorem frobSq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    frobSq (1 : Matrix ι ι ℝ) = Fintype.card ι := by
  simp [frobSq_eq_trace]

/-- **The hypotheses of decoupling hold together**, for every finite index set and all laws `μ_y` on `S`:
the two halves of the product space `(S^ι × S^ι, ⊗μ_y × ⊗μ_y)`. -/
theorem hyps_decoupling {ι S : Type*} [Fintype ι] [MeasurableSpace S] (μ : ι → Measure S)
    [∀ y, IsProbabilityMeasure (μ y)] :
    let P := (Measure.pi μ).prod (Measure.pi μ)
    iIndepFun (fun (y : ι) (ω : (ι → S) × (ι → S)) => ω.1 y) P ∧
      (∀ y, P.map (fun ω => ω.1 y) = μ y) ∧
      IdentDistrib (fun ω : (ι → S) × (ι → S) => fun y => ω.2 y) (fun ω => fun y => ω.1 y) P P ∧
      IndepFun (fun ω : (ι → S) × (ι → S) => fun y => ω.1 y) (fun ω => fun y => ω.2 y) P := by
  intro P
  have hfst : P.map (fun ω => ω.1) = Measure.pi μ := measurePreserving_fst.map_eq
  have hsnd : P.map (fun ω => ω.2) = Measure.pi μ := measurePreserving_snd.map_eq
  have hone : ∀ y, P.map (fun ω => ω.1 y) = μ y := by
    intro y
    have h : (fun ω : (ι → S) × (ι → S) => ω.1 y) = (fun x => x y) ∘ fun ω => ω.1 := rfl
    rw [h, ← Measure.map_map (measurable_pi_apply y) measurable_fst, hfst]
    exact (measurePreserving_eval μ y).map_eq
  refine ⟨?_, hone, ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hsnd.trans hfst.symm⟩,
    ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_pi_map fun y => by fun_prop]
    simp_rw [hone]
    exact hfst
  · exact indepFun_prod (X := fun x : ι → S => x) (Y := fun x : ι → S => x) measurable_id measurable_id

end

end QAlgLib.MATCONC2
