import QCertBench.COMPORACLE.Fourier

/-!
# COMPORACLE: reducing a bound on `cO` to the blocks `cO_{xŷ}` (proofs)

The Fourier coefficients `fcoef x ŷ z Ψ` of a state on the response registers (`CFHL20` §4.4's basis
`|x⟩|ŷ⟩|z⟩`) satisfy `fcoef (cO Ψ) = cO_{xŷ} (fcoef Ψ)` (`fcoef_cO`), commute with the projections
on the database (`fcoef_restrict`), and keep the norm (`parseval`). So a bound on every block
`P cO_{xŷ}` on vectors supported in `G` bounds `P cO` on states supported in `G` (`cO_bound`). This
is the first inequality in the proof of Lemma 5.6 (`‖P' cO^k P‖ ≤ max_{x,ŷ} ‖P' cO_{xŷ} P‖`).
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

/-- The squared norm of a vector as a sum. -/
lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ‖ψ‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ ψ

section Decomp

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {k : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The Fourier coefficient of `Ψ` at `|x⟩|ŷ⟩|z⟩`, a vector on the database. -/
def fcoef (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (z : Z)
    (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) : (X → Option Y) → ℂ :=
  fun D => ∑ ys : Fin k → Y, conj (fvec yh ys) * Ψ ((xs, ys, z), D)

/-- `Ψ` with its components outside the databases `S` set to `0` (the projection `S`). -/
def restrict (S : (X → Option Y) → Prop) [DecidablePred S]
    (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)) :=
  WithLp.toLp 2 fun p => if S p.2 then Ψ p else 0

lemma restrict_apply (S : (X → Option Y) → Prop) [DecidablePred S]
    (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) (p : Work X Y k Z × (X → Option Y)) :
    restrict S Ψ p = if S p.2 then Ψ p else 0 :=
  rfl

lemma fcoef_restrict (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (z : Z)
    (S : (X → Option Y) → Prop) [DecidablePred S]
    (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) (D : X → Option Y) :
    fcoef xs yh z (restrict S Ψ) D = if S D then fcoef xs yh z Ψ D else 0 := by
  simp only [fcoef, restrict_apply]
  split_ifs <;> simp

lemma conj_fvec (yh : Fin k → AddChar Y ℂ) (ys : Fin k → Y) :
    conj (fvec yh ys) = ∏ i, yh i (ys i) / sq Y := by
  rw [fvec, map_prod]
  simp only [conj_fourierVec_some]

lemma sum_conjfvec_amp (yh yh' : Fin k → AddChar Y ℂ) (ys : Fin k → Y) :
    ∑ ys' : Fin k → Y, conj (fvec yh ys') * amp yh' ys' ys =
      if yh' = yh then (Fintype.card Y : ℂ) ^ k * conj (fvec yh ys) else 0 := by
  simp only [conj_fvec, amp, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => yh i y / sq Y * (conj (yh' i y) * yh' i (ys i)))]
  have e : ∀ i, ∑ y, yh i y / sq Y * (conj (yh' i y) * yh' i (ys i)) =
      if yh' i = yh i then (Fintype.card Y : ℂ) * (yh i (ys i) / sq Y) else 0 := by
    intro i
    have : ∀ y, yh i y / sq Y * (conj (yh' i y) * yh' i (ys i)) =
        yh' i (ys i) / sq Y * (conj (yh' i y) * yh i y) := by
      intro y; ring
    simp only [this, ← Finset.mul_sum, sum_conj_mul]
    split_ifs with h
    · rw [h]; ring
    · simp
  simp only [e]
  rw [prod_sum_ite_eq]
  split_ifs
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rfl

/-- **The blocks of `cO`**: `fcoef x ŷ z (cO Ψ) = cO_{xŷ} (fcoef x ŷ z Ψ)`. -/
lemma fcoef_cO (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (z : Z)
    (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) (D' : X → Option Y) :
    fcoef xs yh z (opAct (cO k Z) Ψ) D' = ∑ D, Tm xs yh D' D * fcoef xs yh z Ψ D := by
  simp only [fcoef, cO_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  have step : ∀ ys : Fin k → Y,
      ∑ ys' : Fin k → Y, ∑ D : X → Option Y, ∑ yh' : Fin k → AddChar Y ℂ,
        conj (fvec yh ys') * (mi Y ^ k * amp yh' ys' ys * Tm xs yh' D' D * Ψ ((xs, ys, z), D)) =
      ∑ D : X → Option Y, Tm xs yh D' D * (conj (fvec yh ys) * Ψ ((xs, ys, z), D)) := by
    intro ys
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ yh' : Fin k → AddChar Y ℂ, ∑ ys' : Fin k → Y,
        conj (fvec yh ys') * (mi Y ^ k * amp yh' ys' ys * Tm xs yh' D' D * Ψ ((xs, ys, z), D)) =
          mi Y ^ k * Tm xs yh' D' D * Ψ ((xs, ys, z), D) *
            ∑ ys', conj (fvec yh ys') * amp yh' ys' ys := by
      intro yh'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ys' _ => ?_
      ring
    simp only [e, sum_conjfvec_amp, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    linear_combination (Tm xs yh D' D * Ψ ((xs, ys, z), D) * conj (fvec yh ys)) *
      mi_pow_mul_card_pow (Y := Y) (k := k)
  simp only [step]
  rw [Finset.sum_comm]

lemma sum_conjfvec_fvec (ys ys' : Fin k → Y) :
    ∑ yh : Fin k → AddChar Y ℂ, conj (fvec yh ys) * fvec yh ys' = if ys' = ys then 1 else 0 := by
  rw [ind_eq_chars, Finset.mul_sum]
  refine Finset.sum_congr rfl fun yh _ => ?_
  rw [conj_fvec, fvec, ← Finset.prod_mul_distrib]
  have e : ∀ S : Fin k → ℂ, mi Y ^ k * ∏ i, S i = ∏ i, mi Y * S i := by
    intro S
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourierVec_some]
  linear_combination (yh i (ys i) * conj (yh i (ys' i))) * si_mul_si (Y := Y)

lemma parseval_slice (g : (Fin k → Y) → ℂ) :
    ∑ yh : Fin k → AddChar Y ℂ, ‖∑ ys, conj (fvec yh ys) * g ys‖ ^ 2 = ∑ ys, ‖g ys‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ys _ => ?_
  rw [Finset.sum_comm]
  have e : ∀ ys' : Fin k → Y, ∑ yh : Fin k → AddChar Y ℂ,
      conj (fvec yh ys) * g ys * (fvec yh ys' * conj (g ys')) =
        g ys * conj (g ys') * ∑ yh, conj (fvec yh ys) * fvec yh ys' := by
    intro ys'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yh _ => ?_
    ring
  simp only [e, sum_conjfvec_fvec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **Parseval** for the Fourier basis of the response registers. -/
lemma parseval (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    ∑ xs : Fin k → X, ∑ yh : Fin k → AddChar Y ℂ, ∑ z : Z, ∑ D : X → Option Y,
      ‖fcoef xs yh z Ψ D‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Fintype.sum_prod_type]
  calc ∑ yh : Fin k → AddChar Y ℂ, ∑ z : Z, ∑ D : X → Option Y, ‖fcoef xs yh z Ψ D‖ ^ 2
      = ∑ z : Z, ∑ D : X → Option Y, ∑ yh : Fin k → AddChar Y ℂ, ‖fcoef xs yh z Ψ D‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ z : Z, ∑ D : X → Option Y, ∑ ys : Fin k → Y, ‖Ψ ((xs, ys, z), D)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun D _ => ?_
        exact parseval_slice fun ys => Ψ ((xs, ys, z), D)
    _ = ∑ z : Z, ∑ ys : Fin k → Y, ∑ D : X → Option Y, ‖Ψ ((xs, ys, z), D)‖ ^ 2 :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ ys : Fin k → Y, ∑ z : Z, ∑ D : X → Option Y, ‖Ψ ((xs, ys, z), D)‖ ^ 2 :=
        Finset.sum_comm

/-- **From the blocks to `cO`**: if every block `S · cO_{xŷ}` is bounded by `β` on vectors supported in
`G`, then `S · cO` is bounded by `β` on states supported in `G`. -/
lemma cO_bound (S G : (X → Option Y) → Prop) [DecidablePred S] (β : ℝ) (hβ : 0 ≤ β)
    (hblock : ∀ (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (f : (X → Option Y) → ℂ),
      (∀ D, ¬ G D → f D = 0) →
      ∑ D', ‖if S D' then ∑ D, Tm xs yh D' D * f D else 0‖ ^ 2 ≤ β ^ 2 * ∑ D, ‖f D‖ ^ 2)
    (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) (hΨ : ∀ p, ¬ G p.2 → Ψ p = 0) :
    ‖restrict S (opAct (cO k Z) Ψ)‖ ≤ β * ‖Ψ‖ := by
  have hsq : ‖restrict S (opAct (cO k Z) Ψ)‖ ^ 2 ≤ (β * ‖Ψ‖) ^ 2 := by
    rw [← parseval, mul_pow, ← parseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun xs _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun yh _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [fcoef_restrict, fcoef_cO]
    apply hblock
    intro D hD
    refine Finset.sum_eq_zero fun ys _ => ?_
    rw [hΨ _ hD, mul_zero]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
end Decomp

end

end QCertBench.COMPORACLE
