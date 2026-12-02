import QCertBench.COMPORACLE.Basic
import QCertBench.ADVPOS.Basic

/-!
# COMPORACLE: tensor products over the database registers (proofs)

`tensorOp B = ⊗_x B_x` multiplies entrywise (`tensorOp_mul`), so `Comp = ⊗_x Comp_x` is a unitary
involution (`comp_mul_comp`, `comp_mem_unitaryGroup`). The purified start is `⊗_x |0̂⟩`
(`purStart_apply`) and `Comp` maps it to `|⊥⟩` (`comp_purStart`). A register operator acts on one
entry of the database (`regOp_mulVec`).
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

section Tensor

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

lemma tensorOp_apply (B : X → Matrix (Option Y) (Option Y) ℂ) (D' D : X → Option Y) :
    tensorOp B D' D = ∏ x, B x (D' x) (D x) :=
  rfl

lemma tensorOp_mul (B B' : X → Matrix (Option Y) (Option Y) ℂ) :
    tensorOp B * tensorOp B' = tensorOp (fun x => B x * B' x) := by
  ext D' D
  simp only [Matrix.mul_apply, tensorOp_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma tensorOp_one : (tensorOp (fun _ => 1) : Matrix (X → Option Y) (X → Option Y) ℂ) = 1 := by
  ext D' D
  simp only [tensorOp_apply, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp only [funext_iff]

lemma tensorOp_conjTranspose (B : X → Matrix (Option Y) (Option Y) ℂ) :
    (tensorOp B)ᴴ = tensorOp (fun x => (B x)ᴴ) := by
  ext D' D
  simp only [Matrix.conjTranspose_apply, tensorOp_apply, star_prod]

lemma tensorOp_mulVec_prod (B : X → Matrix (Option Y) (Option Y) ℂ) (v : X → Option Y → ℂ) :
    tensorOp B *ᵥ (fun D => ∏ x, v x (D x)) = fun D' => ∏ x, (B x *ᵥ v x) (D' x) := by
  funext D'
  simp only [Matrix.mulVec, dotProduct, tensorOp_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma comp_eq : (comp : Matrix (X → Option Y) (X → Option Y) ℂ) = tensorOp fun _ => compReg :=
  rfl

lemma comp_conjTranspose : (comp : Matrix (X → Option Y) (X → Option Y) ℂ)ᴴ = comp := by
  rw [comp_eq, tensorOp_conjTranspose]
  simp only [compReg_conjTranspose]

lemma comp_mul_comp : (comp * comp : Matrix (X → Option Y) (X → Option Y) ℂ) = 1 := by
  rw [comp_eq, tensorOp_mul]
  simp only [compReg_mul_compReg]
  exact tensorOp_one

/-- **`CFHL20` §4.3**: `Comp` is unitary. -/
lemma comp_mem_unitaryGroup :
    (comp : Matrix (X → Option Y) (X → Option Y) ℂ) ∈ Matrix.unitaryGroup (X → Option Y) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, comp_conjTranspose, comp_mul_comp]

/-! ## The purified start -/

lemma sqrt_card_fun :
    Real.sqrt (Fintype.card (X → Y)) = Real.sqrt (Fintype.card Y) ^ Fintype.card X := by
  have ha : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
  have hb : (Real.sqrt (Fintype.card Y) ^ Fintype.card X) ^ 2 = (Fintype.card (X → Y) : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ha, Fintype.card_fun, Nat.cast_pow]
  rw [← hb, Real.sqrt_sq (by positivity)]

lemma tableDB_injective : Function.Injective (tableDB : (X → Y) → X → Option Y) := by
  intro H H' h
  funext x
  exact Option.some_injective _ (congrFun h x)

/-- **`CFHL20` (6)**: the uniform superposition of the function tables is `⊗_x |0̂⟩`. -/
lemma purStart_apply (D : X → Option Y) :
    (purStart : EuclideanSpace ℂ (X → Option Y)) D = ∏ x, fourierVec (0 : AddChar Y ℂ) (D x) := by
  simp only [purStart, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply,
    smul_eq_mul]
  by_cases hD : ∃ x, D x = none
  · obtain ⟨x, hx⟩ := hD
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx]; rfl)]
    rw [Finset.sum_eq_zero, mul_zero]
    intro H _
    rw [if_neg]
    intro h
    rw [h] at hx
    simp [tableDB] at hx
  · simp only [not_exists] at hD
    have hsome : ∀ x, ∃ y, D x = some y := fun x => Option.ne_none_iff_exists'.1 (hD x)
    choose H hH using hsome
    have hDH : D = tableDB H := funext hH
    subst hDH
    rw [Finset.sum_eq_single H]
    · simp only [if_true, mul_one]
      simp only [tableDB, fourierVec_some, AddChar.zero_apply, map_one, Finset.prod_const,
        Finset.card_univ, one_div]
      rw [sqrt_card_fun, Complex.ofReal_pow, inv_pow]
    · intro H' _ hH'
      rw [if_neg]
      intro h
      exact hH' (tableDB_injective h).symm
    · simp

lemma compReg_mulVec_zeroHat :
    (compReg : Matrix (Option Y) (Option Y) ℂ) *ᵥ fourierVec 0 = botVec := by
  funext u
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, compReg_apply, fourierVec_none,
    mul_zero, zero_add, fourierVec_some, AddChar.zero_apply, map_one]
  have hc := card_mul_mi (Y := Y)
  rcases u with _ | u
  · simp only [compEntry, botVec_none]
    rw [sum_const_Y]
    linear_combination (Fintype.card Y : ℂ) * si_mul_si (Y := Y) + hc
  · simp only [compEntry, botVec_some]
    have e : ∀ h : Y, ((if u = h then (1 : ℂ) else 0) - mi Y) * (1 / sq Y) =
        si Y * ((if u = h then (1 : ℂ) else 0) * 1) - si Y * mi Y := by
      intro h; rw [one_div]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind_left, sum_const_Y]
    linear_combination (-si Y) * hc

/-- **`CFHL20` §4.1, p. 9**: `Comp|Π₀⟩ = ⊗_x Comp_x|0̂⟩ = |⊥⟩`. -/
lemma comp_purStart :
    opAct (comp : Matrix (X → Option Y) (X → Option Y) ℂ) purStart =
      EuclideanSpace.single emptyDB 1 := by
  have hp : (WithLp.ofLp (purStart : EuclideanSpace ℂ (X → Option Y))) =
      fun D => ∏ x, fourierVec (0 : AddChar Y ℂ) (D x) := funext purStart_apply
  rw [opAct_eq, hp, comp_eq, tensorOp_mulVec_prod]
  simp only [compReg_mulVec_zeroHat]
  ext D
  simp only [PiLp.single_apply, botVec, Pi.single_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h x => congrFun h x⟩

/-! ## Register operators -/

lemma update_one_apply (a : X) (B : Matrix (Option Y) (Option Y) ℂ) (D' D : X → Option Y) :
    (∏ x, (Function.update (fun _ => (1 : Matrix (Option Y) (Option Y) ℂ)) a B) x (D' x) (D x)) =
      if ∀ x, x ≠ a → D' x = D x then B (D' a) (D a) else 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  simp only [Function.update_self]
  have : ∀ x ∈ Finset.univ.erase a,
      (Function.update (fun _ => (1 : Matrix (Option Y) (Option Y) ℂ)) a B) x (D' x) (D x) =
        if D' x = D x then 1 else 0 := by
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx), Matrix.one_apply]
  rw [Finset.prod_congr rfl this, Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  split_ifs <;> simp

/-- A register operator changes only the entry at its register:
`(B_a w)(D') = ∑_r B(D'(a), r) w(D'[a ↦ r])`. -/
lemma regOp_mulVec (a : X) (B : Matrix (Option Y) (Option Y) ℂ) (w : (X → Option Y) → ℂ)
    (D' : X → Option Y) :
    (regOp a B *ᵥ w) D' = ∑ r, B (D' a) r * w (Function.update D' a r) := by
  simp only [Matrix.mulVec, dotProduct, regOp, tensorOp_apply, update_one_apply, ite_mul, zero_mul]
  have key : ∀ D : X → Option Y, (if ∀ x, x ≠ a → D' x = D x then B (D' a) (D a) * w D else 0) =
      ∑ r, if D = Function.update D' a r then B (D' a) r * w (Function.update D' a r) else 0 := by
    intro D
    rw [Finset.sum_eq_single (D a)]
    · by_cases h : ∀ x, x ≠ a → D' x = D x
      · have hD : D = Function.update D' a (D a) := by
          funext x
          by_cases hx : x = a
          · subst hx; simp
          · rw [Function.update_of_ne hx, h x hx]
        rw [if_pos h, if_pos hD, ← hD]
      · rw [if_neg h, if_neg]
        intro hD
        apply h
        intro x hx
        rw [hD, Function.update_of_ne hx]
    · intro r _ hr
      rw [if_neg]
      intro hD
      apply hr
      rw [hD, Function.update_self]
    · simp
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_ite_eq']
  simp

end Tensor

end

end QCertBench.COMPORACLE
