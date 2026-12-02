import QCertBench.COMPORACLE.Block

/-!
# COMPORACLE: Lemma 4.1 (proofs)

`CFHL20` Lemma 4.1, along the source's route: `‖P_x|Π⟩‖ − ‖P_x Comp|Π⟩‖ = ‖P_x|Π⟩‖ − ‖P_x Comp_x|Π⟩‖
≤ ‖(P_x − P_x Comp_x)|Π⟩‖` (the `Comp_x` of the other registers are unitary and commute with
`P_x`). The source bounds `‖P_x − P_x Comp_x‖` by the Frobenius norm in the Fourier basis; here the
same operator is computed in the computational basis: on the registers `x`, `P_x − P_x Comp_x` is the
rank-one `|y⟩⟨q|` with `‖q‖² = 1 − (1 − 1/M)^ℓ ≤ ℓ/M` (`q_sum`, `one_sub_pow_le`), which gives the same
bound `√(ℓ/M)` by the Cauchy–Schwarz inequality on each block of tables that agree off `x`
(`lemma41_hom`). For points that repeat, `lemma41_any` reduces to the distinct points (issue
COMPORACLE-4).
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

section Ext

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {ℓ : ℕ} {xs : Fin ℓ → X}

/-- `H` with its values at the points `xs` replaced by `h`. -/
def ext (xs : Fin ℓ → X) (h : Fin ℓ → Y) (H : X → Y) : X → Y :=
  Function.extend xs h H

lemma ext_apply_xs (hxs : Function.Injective xs) (h : Fin ℓ → Y) (H : X → Y) (i : Fin ℓ) :
    ext xs h H (xs i) = h i :=
  hxs.extend_apply h H i

lemma ext_apply_out (h : Fin ℓ → Y) (H : X → Y) {x : X} (hx : ∀ i, xs i ≠ x) :
    ext xs h H x = H x :=
  Function.extend_apply' h H x fun ⟨i, hi⟩ => hx i hi

lemma ext_comp (hxs : Function.Injective xs) (h : Fin ℓ → Y) (H : X → Y) :
    (fun i => ext xs h H (xs i)) = h :=
  funext (ext_apply_xs hxs h H)

lemma ext_self (hxs : Function.Injective xs) (H : X → Y) : ext xs (fun i => H (xs i)) H = H := by
  funext x
  by_cases hx : ∃ i, xs i = x
  · obtain ⟨i, rfl⟩ := hx
    exact ext_apply_xs hxs _ H i
  · simp only [not_exists] at hx
    exact ext_apply_out _ H hx

lemma ext_ext (hxs : Function.Injective xs) (h h' : Fin ℓ → Y) (H : X → Y) :
    ext xs h' (ext xs h H) = ext xs h' H := by
  funext x
  by_cases hx : ∃ i, xs i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [ext_apply_xs hxs, ext_apply_xs hxs]
  · simp only [not_exists] at hx
    rw [ext_apply_out _ _ hx, ext_apply_out _ _ hx, ext_apply_out _ _ hx]

/-- The involution `(H, h) ↦ (H[x ↦ h], H(x))`. -/
def swapExt (hxs : Function.Injective xs) :
    ((X → Y) × (Fin ℓ → Y)) ≃ ((X → Y) × (Fin ℓ → Y)) where
  toFun p := (ext xs p.2 p.1, fun i => p.1 (xs i))
  invFun p := (ext xs p.2 p.1, fun i => p.1 (xs i))
  left_inv p := by
    obtain ⟨H, h⟩ := p
    simp only [Prod.mk.injEq]
    exact ⟨by rw [ext_ext hxs, ext_self hxs], ext_comp hxs h H⟩
  right_inv p := by
    obtain ⟨H, h⟩ := p
    simp only [Prod.mk.injEq]
    exact ⟨by rw [ext_ext hxs, ext_self hxs], ext_comp hxs h H⟩

/-- `∑_{H'} ∑_h φ(H', H'[x ↦ h]) = ∑_H ∑_h φ(H[x ↦ h], H)`. -/
lemma sum_ext_swap (hxs : Function.Injective xs) (φ : (X → Y) → (X → Y) → ℝ) :
    ∑ H', ∑ h, φ H' (ext xs h H') = ∑ H, ∑ h, φ (ext xs h H) H := by
  rw [← Fintype.sum_prod_type' (f := fun H' h => φ H' (ext xs h H')),
    ← Fintype.sum_prod_type' (f := fun H h => φ (ext xs h H) H), ← (swapExt hxs).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨H', h⟩ := p
  simp only [swapExt, Equiv.coe_fn_mk, ext_ext hxs, ext_self hxs]

end Ext

/-! ## The vector `q` and its norm -/

section QNorm

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup Y] {ℓ : ℕ}

/-- `⟨y|Comp_x|h⟩` on the registers `x`, for tables: `∏ᵢ ([yᵢ = hᵢ] − 1/M)`. -/
def wR (ys h : Fin ℓ → Y) : ℝ :=
  ∏ i, ((if ys i = h i then (1 : ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹)

lemma sum_ind_sub_sq (u : Y) :
    ∑ y : Y, ((if u = y then (1 : ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹) ^ 2 =
      1 - (Fintype.card Y : ℝ)⁻¹ := by
  have hM : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast card_pos_Y.ne'
  have e : ∀ y : Y, ((if u = y then (1 : ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹) ^ 2 =
      (if u = y then (1 : ℝ) else 0) * (1 - 2 * (Fintype.card Y : ℝ)⁻¹) +
        (Fintype.card Y : ℝ)⁻¹ ^ 2 := by
    intro y
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- `‖q‖² = 1 − (1 − 1/M)^ℓ` for `q = |y⟩ − ⊗ᵢ (|yᵢ⟩ − |0̂⟩/√M)` in the computational basis. -/
lemma q_sum (ys : Fin ℓ → Y) :
    ∑ h : Fin ℓ → Y, ((if h = ys then (1 : ℝ) else 0) - wR ys h) ^ 2 =
      1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ ℓ := by
  have e : ∀ h : Fin ℓ → Y, ((if h = ys then (1 : ℝ) else 0) - wR ys h) ^ 2 =
      (if h = ys then (1 : ℝ) else 0) - 2 * ((if h = ys then (1 : ℝ) else 0) * wR ys h) +
        wR ys h ^ 2 := by
    intro h
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ h : Fin ℓ → Y, (if h = ys then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ h : Fin ℓ → Y, (if h = ys then (1 : ℝ) else 0) * wR ys h =
      (1 - (Fintype.card Y : ℝ)⁻¹) ^ ℓ := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, wR]
    simp
  have h3 : ∑ h : Fin ℓ → Y, wR ys h ^ 2 = (1 - (Fintype.card Y : ℝ)⁻¹) ^ ℓ := by
    simp only [wR, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun i y => ((if ys i = y then (1 : ℝ) else 0) -
      (Fintype.card Y : ℝ)⁻¹) ^ 2)]
    simp only [sum_ind_sub_sq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2, h3]
  ring

lemma one_sub_pow_le (ℓ : ℕ) :
    1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ ℓ ≤ ℓ / Fintype.card Y := by
  have hM : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast card_pos_Y
  have hm : (Fintype.card Y : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hm0 : 0 ≤ (Fintype.card Y : ℝ)⁻¹ := inv_nonneg.2 (by positivity)
  have := one_add_mul_le_pow (a := -(Fintype.card Y : ℝ)⁻¹) (by linarith) ℓ
  rw [← sub_eq_add_neg] at this
  rw [div_eq_mul_inv]
  linarith

end QNorm

/-! ## Lemma 4.1 for distinct points -/

section Lemma41

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {ℓ : ℕ}

/-- `|Π⟩ ∈ ℂ[𝔥]` as a vector of `ℂ[𝔇]`. -/
def embH (Pi : EuclideanSpace ℂ (X → Y)) : (X → Option Y) → ℂ :=
  fun D => ∑ H : X → Y, if D = tableDB H then Pi H else 0

lemma comp_mulVec_embH (Pi : EuclideanSpace ℂ (X → Y)) (D : X → Option Y) :
    ((comp : Matrix (X → Option Y) (X → Option Y) ℂ) *ᵥ embH Pi) D =
      ∑ H : X → Y, comp D (tableDB H) * Pi H := by
  simp only [Matrix.mulVec, dotProduct, embH, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_ite_eq']
  simp

lemma compress_eq (Pi : EuclideanSpace ℂ (X → Y)) :
    compress Pi = WithLp.toLp 2 ((comp : Matrix (X → Option Y) (X → Option Y) ℂ) *ᵥ embH Pi) := by
  ext D
  rw [compress]
  exact (comp_mulVec_embH Pi D).symm

/-- `Comp` on the registers `x` only. -/
def compS (xs : Fin ℓ → X) : Matrix (X → Option Y) (X → Option Y) ℂ :=
  tensorOp fun x => if x ∈ univ.image xs then compReg else 1

/-- `Comp` on the other registers. -/
def compR (xs : Fin ℓ → X) : Matrix (X → Option Y) (X → Option Y) ℂ :=
  tensorOp fun x => if x ∈ univ.image xs then 1 else compReg

lemma comp_eq_R_S (xs : Fin ℓ → X) :
    (comp : Matrix (X → Option Y) (X → Option Y) ℂ) = compR xs * compS xs := by
  rw [compR, compS, tensorOp_mul, comp_eq]
  congr 1
  funext x
  split_ifs <;> simp

lemma compR_mem (xs : Fin ℓ → X) :
    (compR xs : Matrix (X → Option Y) (X → Option Y) ℂ) ∈
      Matrix.unitaryGroup (X → Option Y) ℂ := by
  apply tensorOp_mem_unitaryGroup
  intro x
  split_ifs
  · exact one_mem _
  · exact compReg_mem_unitaryGroup

/-- The property `D(xᵢ) = yᵢ` for all `i`. -/
def Pxy (xs : Fin ℓ → X) (ys : Fin ℓ → Y) (D : X → Option Y) : Prop :=
  ∀ i, D (xs i) = some (ys i)

instance (xs : Fin ℓ → X) (ys : Fin ℓ → Y) : DecidablePred (Pxy xs ys) := by
  unfold Pxy
  infer_instance

lemma norm_projD_compress (xs : Fin ℓ → X) (ys : Fin ℓ → Y) (Pi : EuclideanSpace ℂ (X → Y)) :
    ‖projD xs ys (compress Pi)‖ = nrm (rst (Pxy xs ys) (compS xs *ᵥ embH Pi)) := by
  have h1 : projD xs ys (compress Pi) =
      WithLp.toLp 2 (rst (Pxy xs ys) ((comp : Matrix (X → Option Y) (X → Option Y) ℂ) *ᵥ
        embH Pi)) := by
    rw [compress_eq]
    rfl
  have hcomm : compR xs *ᵥ rst (Pxy xs ys) (compS xs *ᵥ embH Pi) =
      rst (Pxy xs ys) (compR xs *ᵥ (compS xs *ᵥ embH Pi)) := by
    refine tensorOp_mulVec_rst _ (univ.image xs) ?_ _ ?_ _
    · intro x hx
      simp [hx]
    · intro D D' h
      simp only [Pxy]
      constructor
      · intro hD i; rw [← h (xs i) (by simp)]; exact hD i
      · intro hD i; rw [h (xs i) (by simp)]; exact hD i
  rw [h1, comp_eq_R_S, ← Matrix.mulVec_mulVec, ← hcomm]
  exact nrm_mulVec_unitary (compR_mem xs) _

lemma compS_table (hxs : Function.Injective (xs : Fin ℓ → X)) (H' : X → Y)
    (h : Fin ℓ → Y) :
    compS xs (tableDB H') (tableDB (ext xs h H')) =
      ∏ i, ((if H' (xs i) = h i then (1 : ℂ) else 0) - mi Y) := by
  rw [compS, tensorOp_apply]
  have : ∀ x, (if x ∈ univ.image xs then compReg else (1 : Matrix (Option Y) (Option Y) ℂ))
      (tableDB H' x) (tableDB (ext xs h H') x) =
      if x ∈ univ.image xs then compEntry (some (H' x)) (some (ext xs h H' x)) else 1 := by
    intro x
    split_ifs with hx
    · rw [compReg_apply]; rfl
    · rw [Finset.mem_image] at hx
      simp only [not_exists, Finset.mem_univ, true_and] at hx
      rw [Matrix.one_apply, if_pos]
      simp only [tableDB, ext_apply_out h H' hx]
  rw [Finset.prod_congr rfl fun x _ => this x, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_image (fun i _ j _ e => hxs e)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ext_apply_xs hxs]
  simp [compEntry]

lemma compS_table_zero (xs : Fin ℓ → X) {H' H : X → Y}
    (h : ∃ x, x ∉ univ.image xs ∧ H' x ≠ H x) :
    compS xs (tableDB H') (tableDB H) = (0 : ℂ) := by
  obtain ⟨x, hx, hne⟩ := h
  rw [compS, tensorOp_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
  rw [if_neg hx, Matrix.one_apply, if_neg]
  simp [tableDB, hne]

/-- On the block of tables that agree with `H'` off `x`, `Comp_x` acts through `wR`. -/
lemma compS_embH_table (hxs : Function.Injective (xs : Fin ℓ → X)) (Pi : EuclideanSpace ℂ (X → Y))
    (H' : X → Y) :
    (compS xs *ᵥ embH Pi) (tableDB H') =
      ∑ h : Fin ℓ → Y, (∏ i, ((if H' (xs i) = h i then (1 : ℂ) else 0) - mi Y)) *
        Pi (ext xs h H') := by
  have h1 : (compS xs *ᵥ embH Pi) (tableDB H') =
      ∑ H : X → Y, compS xs (tableDB H') (tableDB H) * Pi H := by
    simp only [Matrix.mulVec, dotProduct, embH, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  rw [h1]
  have h2 : ∀ H : X → Y, compS xs (tableDB H') (tableDB H) * Pi H =
      ∑ h : Fin ℓ → Y, if H = ext xs h H' then compS xs (tableDB H') (tableDB H) * Pi H else 0 := by
    intro H
    by_cases hag : ∀ x, x ∉ univ.image xs → H' x = H x
    · rw [Finset.sum_eq_single (fun i => H (xs i))]
      · rw [if_pos]
        funext x
        by_cases hx : ∃ i, xs i = x
        · obtain ⟨i, rfl⟩ := hx
          rw [ext_apply_xs hxs]
        · simp only [not_exists] at hx
          rw [ext_apply_out _ _ hx, hag x (by simpa using hx)]
      · intro h _ hh
        rw [if_neg]
        intro e
        apply hh
        rw [e, ext_comp hxs]
      · simp
    · push Not at hag
      obtain ⟨x, hx, hne⟩ := hag
      rw [compS_table_zero xs ⟨x, hx, hne⟩, zero_mul]
      simp
  rw [Finset.sum_congr rfl fun H _ => h2 H, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), compS_table hxs]

/-- **`CFHL20` Lemma 4.1**, homogeneous form, for distinct points:
`‖P_x|Π⟩‖ ≤ ‖P_x Comp|Π⟩‖ + √(ℓ/M) ‖Π‖`. -/
lemma lemma41_hom (xs : Fin ℓ → X) (hxs : Function.Injective xs) (ys : Fin ℓ → Y)
    (Pi : EuclideanSpace ℂ (X → Y)) :
    ‖projH xs ys Pi‖ ≤ ‖projD xs ys (compress Pi)‖ + Real.sqrt (ℓ / Fintype.card Y) * ‖Pi‖ := by
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  set A : EuclideanSpace ℂ (X → Y) := WithLp.toLp 2 fun H' =>
    if ∀ i, H' (xs i) = ys i then (compS xs *ᵥ embH Pi) (tableDB H') else 0 with hA
  -- `‖A‖ ≤ ‖P_x Comp|Π⟩‖`
  have hAle : ‖A‖ ≤ ‖projD xs ys (compress Pi)‖ := by
    rw [norm_projD_compress]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (nrm_nonneg _) two_ne_zero).1
    rw [norm_sq_eq_sum, nrm_sq]
    have hsub : ∑ H', ‖A H'‖ ^ 2 =
        ∑ D ∈ univ.image tableDB, ‖rst (Pxy xs ys) (compS xs *ᵥ embH Pi) D‖ ^ 2 := by
      rw [Finset.sum_image (fun H _ H' _ h => tableDB_injective h)]
      refine Finset.sum_congr rfl fun H' _ => ?_
      simp only [hA, rst, Pxy, tableDB, Option.some.injEq]
    rw [hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => by positivity
  -- `‖P_x|Π⟩ − A‖ ≤ √(ℓ/M) ‖Π‖`
  have hdiff : ∀ H', (projH xs ys Pi - A) H' =
      if ∀ i, H' (xs i) = ys i then
        ∑ h : Fin ℓ → Y, (((if h = ys then (1 : ℝ) else 0) - wR ys h : ℝ) : ℂ) * Pi (ext xs h H')
      else 0 := by
    intro H'
    simp only [hA, projH, PiLp.sub_apply]
    split_ifs with hH
    · rw [compS_embH_table hxs]
      have hself : Pi H' = ∑ h : Fin ℓ → Y, (if h = ys then (1 : ℂ) else 0) * Pi (ext xs h H') := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have : ys = fun i => H' (xs i) := funext fun i => (hH i).symm
        rw [this, ext_self hxs]
      rw [hself, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hc : ∀ (p : Prop) [Decidable p], (((if p then (1 : ℝ) else 0 : ℝ)) : ℂ) =
          if p then 1 else 0 := by
        intro p _
        split_ifs <;> simp
      simp only [wR, hH]
      push_cast
      simp only [hc]
      ring
    · simp
  have hQ := q_sum (Y := Y) ys
  have hdiff_sq : ‖projH xs ys Pi - A‖ ^ 2 ≤ (ℓ / Fintype.card Y) * ‖Pi‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    calc ∑ H', ‖(projH xs ys Pi - A) H'‖ ^ 2
        ≤ ∑ H', (if ∀ i, H' (xs i) = ys i then
            (1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ ℓ) * ∑ h : Fin ℓ → Y, ‖Pi (ext xs h H')‖ ^ 2
            else 0) := by
          refine Finset.sum_le_sum fun H' _ => ?_
          rw [hdiff]
          split_ifs
          · rw [← hQ]
            calc ‖∑ h : Fin ℓ → Y, (((if h = ys then (1 : ℝ) else 0) - wR ys h : ℝ) : ℂ) *
                  Pi (ext xs h H')‖ ^ 2
                ≤ (∑ h : Fin ℓ → Y, |(if h = ys then (1 : ℝ) else 0) - wR ys h| *
                    ‖Pi (ext xs h H')‖) ^ 2 := by
                  gcongr
                  refine (norm_sum_le _ _).trans (le_of_eq ?_)
                  refine Finset.sum_congr rfl fun h _ => ?_
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ (∑ h : Fin ℓ → Y, |(if h = ys then (1 : ℝ) else 0) - wR ys h| ^ 2) *
                  ∑ h : Fin ℓ → Y, ‖Pi (ext xs h H')‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
              _ = _ := by simp only [sq_abs]
          · simp
      _ = (1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ ℓ) * ∑ H', ∑ h : Fin ℓ → Y,
            (if ∀ i, H' (xs i) = ys i then ‖Pi (ext xs h H')‖ ^ 2 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun H' _ => ?_
          split_ifs with hc
          · rfl
          · simp
      _ = (1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ ℓ) * ∑ H, ‖Pi H‖ ^ 2 := by
          congr 1
          have hsw := sum_ext_swap hxs
            (fun H' H => if ∀ i, H' (xs i) = ys i then ‖Pi H‖ ^ 2 else 0)
          simp only at hsw
          rw [hsw]
          refine Finset.sum_congr rfl fun H _ => ?_
          simp only [ext_apply_xs hxs]
          have hiff : ∀ h : Fin ℓ → Y, (∀ i, h i = ys i) ↔ h = ys :=
            fun h => ⟨fun e => funext e, fun e i => by rw [e]⟩
          simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ ≤ (ℓ / Fintype.card Y) * ∑ H, ‖Pi H‖ ^ 2 := by
          gcongr
          exact one_sub_pow_le ℓ
  have hdiff_le : ‖projH xs ys Pi - A‖ ≤ Real.sqrt (ℓ / Fintype.card Y) * ‖Pi‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hdiff_sq
  calc ‖projH xs ys Pi‖ = ‖A + (projH xs ys Pi - A)‖ := by rw [add_sub_cancel]
    _ ≤ ‖A‖ + ‖projH xs ys Pi - A‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hAle hdiff_le

end Lemma41

end

end QCertBench.COMPORACLE
