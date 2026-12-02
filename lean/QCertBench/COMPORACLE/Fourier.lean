import QCertBench.COMPORACLE.Runs

/-!
# COMPORACLE: the compressed query in the Fourier basis (proofs)

* `cOxy_eq_Tm`: `cO_{x₁ŷ₁} ⋯ cO_{x_kŷ_k} = ⊗_x cO_{x,χ_x}` (repeated points merge their characters).
* `cO_fourierIn`: `cO^k : |x⟩|ŷ⟩|z⟩ ⊗ |Γ⟩ ↦ |x⟩|ŷ⟩|z⟩ ⊗ cO_{xŷ}|Γ⟩` (`CFHL20` §4.4).
* `fcoef_cO`, `parseval`: the Fourier coefficients of a state on the response registers turn `cO` into
  the blocks `cO_{xŷ}` and keep the norm. They reduce a bound on `cO` to bounds on the blocks.
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

section Fourier

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {k : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

/-! ## The product of the register blocks -/

lemma shiftDiag_add (ψ φ : AddChar Y ℂ) :
    shiftDiag (ψ + φ) = fun d => shiftDiag ψ d * shiftDiag φ d := by
  funext d
  simp [shiftDiag, AddChar.add_apply]

lemma cOreg_mul (ψ φ : AddChar Y ℂ) :
    (cOreg ψ * cOreg φ : Matrix (Option Y) (Option Y) ℂ) = cOreg (ψ + φ) := by
  rw [cOreg_eq, cOreg_eq, cOreg_eq, shiftDiag_add]
  calc compReg * diagonal (shiftDiag ψ) * compReg * (compReg * diagonal (shiftDiag φ) * compReg)
      = compReg * diagonal (shiftDiag ψ) * (compReg * compReg) * diagonal (shiftDiag φ) *
          compReg := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [compReg_mul_compReg, Matrix.mul_one, Matrix.mul_assoc compReg, diagonal_mul_diagonal]

lemma chi_succ {k : ℕ} (xs : Fin (k + 1) → X) (yh : Fin (k + 1) → AddChar Y ℂ) (x : X) :
    chi xs yh x = (if xs 0 = x then yh 0 else 0) + chi (fun i => xs i.succ) (fun i => yh i.succ) x := by
  simp only [chi, Finset.sum_filter]
  rw [Fin.sum_univ_succ]

lemma regOp_mul_tensorOp (a : X) (B : Matrix (Option Y) (Option Y) ℂ)
    (T : X → Matrix (Option Y) (Option Y) ℂ) :
    regOp a B * tensorOp T = tensorOp (Function.update T a (B * T a)) := by
  rw [regOp, tensorOp_mul]
  congr 1
  funext x
  by_cases hx : x = a
  · subst hx; simp
  · simp [Function.update_of_ne hx]

/-- **`CFHL20` §4.4**: `cO_{xŷ} = cO_{x₁ŷ₁} ⋯ cO_{x_kŷ_k}` is `⊗_x cO_{x,χ_x}`. -/
lemma cOxy_eq_Tm : ∀ {k : ℕ} (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ),
    cOxy xs yh = Tm xs yh
  | 0, xs, yh => by
    rw [cOxy, Tm]
    simp only [List.ofFn_zero, List.prod_nil]
    have : ∀ x, chi xs yh x = 0 := fun x => chi_of_not_mem xs yh fun i => Fin.elim0 i
    simp only [this, cOreg_zero]
    exact tensorOp_one.symm
  | k + 1, xs, yh => by
    rw [cOxy, List.ofFn_succ, List.prod_cons]
    have ih := cOxy_eq_Tm (fun i => xs i.succ) (fun i => yh i.succ)
    rw [cOxy] at ih
    rw [ih, Tm, Tm, regOp_mul_tensorOp]
    congr 1
    funext x
    rw [chi_succ]
    by_cases hx : x = xs 0
    · subst hx
      simp [cOreg_mul]
    · rw [Function.update_of_ne hx, if_neg (Ne.symm hx), zero_add]

/-! ## The Fourier basis of the response registers -/

/-- `|ŷ₁⟩ ⊗ ⋯ ⊗ |ŷ_k⟩` at `y`: `∏ᵢ ŷᵢ(yᵢ)*/√M`. -/
def fvec (yh : Fin k → AddChar Y ℂ) (ys : Fin k → Y) : ℂ :=
  ∏ i, fourierVec (yh i) (some (ys i))

lemma prod_sum_ite_eq (a b : Fin k → AddChar Y ℂ) (f : Fin k → ℂ) :
    (∏ i, (if a i = b i then f i else 0)) = if a = b then ∏ i, f i else 0 := by
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma sum_amp_fvec (yh yh' : Fin k → AddChar Y ℂ) (ys' : Fin k → Y) :
    ∑ ys : Fin k → Y, amp yh' ys' ys * fvec yh ys =
      if yh' = yh then (Fintype.card Y : ℂ) ^ k * fvec yh ys' else 0 := by
  simp only [amp, fvec, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => conj (yh' i (ys' i)) * yh' i y * fourierVec (yh i) (some y))]
  have e : ∀ i, ∑ y, conj (yh' i (ys' i)) * yh' i y * fourierVec (yh i) (some y) =
      if yh' i = yh i then (Fintype.card Y : ℂ) * fourierVec (yh i) (some (ys' i)) else 0 := by
    intro i
    simp only [fourierVec_some]
    have : ∀ y, conj (yh' i (ys' i)) * yh' i y * (conj (yh i y) / sq Y) =
        conj (yh' i (ys' i)) / sq Y * (conj (yh i y) * yh' i y) := by
      intro y; ring
    simp only [this, ← Finset.mul_sum, sum_conj_mul]
    split_ifs with h1 h2 h2
    · rw [h2]; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [e]
  rw [prod_sum_ite_eq]
  split_ifs
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rfl

lemma mi_pow_mul_card_pow : mi Y ^ k * (Fintype.card Y : ℂ) ^ k = 1 := by
  rw [← mul_pow, mul_comm, card_mul_mi, one_pow]

lemma fourierIn_apply (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (z : Z)
    (Gamma : EuclideanSpace ℂ (X → Option Y)) (w : Work X Y k Z) (D : X → Option Y) :
    fourierIn xs yh z Gamma (w, D) =
      if w.1 = xs ∧ w.2.2 = z then fvec yh w.2.1 * Gamma D else 0 :=
  rfl

/-- `cO` applied to any state, through its entries. -/
lemma cO_mulVec (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) (w' : Work X Y k Z)
    (D' : X → Option Y) :
    opAct (cO k Z) Ψ (w', D') =
      ∑ ys : Fin k → Y, ∑ D : X → Option Y, ∑ yh' : Fin k → AddChar Y ℂ,
        mi Y ^ k * amp yh' w'.2.1 ys * Tm w'.1 yh' D' D * Ψ ((w'.1, ys, w'.2.2), D) := by
  rw [opAct_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w'.1]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ys _ => ?_
    rw [Finset.sum_eq_single w'.2.2]
    · refine Finset.sum_congr rfl fun D _ => ?_
      rw [cO_apply, if_pos ⟨rfl, rfl⟩, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun yh' _ => ?_
      ring
    · intro z2 _ hz2
      refine Finset.sum_eq_zero fun D _ => ?_
      rw [cO_apply, if_neg, zero_mul]
      rintro ⟨-, h⟩
      exact hz2 h.symm
    · simp
  · intro xs2 _ hxs2
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun D _ => ?_
    rw [cO_apply, if_neg, zero_mul]
    rintro ⟨h, -⟩
    exact hxs2 h.symm
  · simp

lemma opAct_Tm_apply (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ)
    (Gamma : EuclideanSpace ℂ (X → Option Y)) (D' : X → Option Y) :
    opAct (Tm xs yh) Gamma D' = ∑ D, Tm xs yh D' D * Gamma D :=
  opAct_apply _ _ _

/-- **`CFHL20` §4.4**: `cO^k : |x⟩|ŷ⟩|z⟩ ⊗ |Γ⟩ ↦ |x⟩|ŷ⟩|z⟩ ⊗ cO_{xŷ}|Γ⟩`. -/
lemma cO_fourierIn (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (z : Z)
    (Gamma : EuclideanSpace ℂ (X → Option Y)) :
    opAct (cO k Z) (fourierIn xs yh z Gamma) = fourierIn xs yh z (opAct (cOxy xs yh) Gamma) := by
  ext ⟨w', D'⟩
  rw [cO_mulVec, fourierIn_apply, cOxy_eq_Tm]
  simp only [fourierIn_apply]
  by_cases hw : w'.1 = xs ∧ w'.2.2 = z
  · simp only [hw, and_self, if_true]
    rw [Finset.sum_comm, opAct_Tm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ yh' : Fin k → AddChar Y ℂ, ∑ ys : Fin k → Y,
        mi Y ^ k * amp yh' w'.2.1 ys * Tm xs yh' D' D * (fvec yh ys * Gamma D) =
          mi Y ^ k * Tm xs yh' D' D * Gamma D * ∑ ys, amp yh' w'.2.1 ys * fvec yh ys := by
      intro yh'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ys _ => ?_
      ring
    simp only [e, sum_amp_fvec, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination (Tm xs yh D' D * Gamma D * fvec yh w'.2.1) *
      mi_pow_mul_card_pow (Y := Y) (k := k)
  · rw [if_neg hw]
    refine Finset.sum_eq_zero fun ys _ => Finset.sum_eq_zero fun D _ =>
      Finset.sum_eq_zero fun yh' _ => ?_
    rw [if_neg hw, mul_zero]
end Fourier

end

end QCertBench.COMPORACLE
