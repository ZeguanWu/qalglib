import QCertBench.QREJSAMP.Boundary
import QCertBench.ROT2.Main

/-!
# QREJSAMP: Lemma 3 (the upper bound), part 1: the operators of `A_QRS`

ORR13 (arXiv:1103.2774v4) §4.1–4.2 (pp. 8–9): the state `|0̄⟩_d|0̄⟩_n|0⟩`, `U_ε = (Id ⊗ R_ε)(O ⊗ I₂)`
with `R_ε = ∑_k |k⟩⟨k| ⊗ R_ε(k)` and (12) `R_ε(k) = (1/π_k)[[√(π_k² − ε_k²), −ε_k], [ε_k, √(π_k² − ε_k²)]]`
(the identity when `π_k = 0`), `ref_{Id⊗In⊗|1⟩⟨1|} = Id ⊗ In ⊗ Z`, and (16)
`ref_{|π^ξ⟩|0⟩} = (O ⊗ I₂)(I − 2|0̄, 0̄, 0⟩⟨0̄, 0̄, 0|)(O† ⊗ I₂)`.

* `coinVec a b ξ = ∑_k |ξ_k⟩|k⟩(a_k|0⟩ + b_k|1⟩)`.
* `coinRot co si`: the rotation `|0⟩ ↦ co_k|0⟩ + si_k|1⟩`, `|1⟩ ↦ −si_k|0⟩ + co_k|1⟩` controlled by `k`.
* `goodSub`: the coin-`1` subspace `K`; ROT2's `reflSub K` is `Id ⊗ In ⊗ Z` (`reflSub_goodSub_apply`).
* `reflState_conj`: `(I ⊗ R)(O ⊗ I) R_{|0̄00⟩} (O† ⊗ I)(I ⊗ R)† = R_{|Ψ⟩}` with `|Ψ⟩ = (I ⊗ R)(O ⊗ I)|0̄00⟩`
  (ROT2's `reflState`, item ROT2's reading 4 "left to the item that uses it").
-/

namespace QCertBench.QREJSAMP

open Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {d n : ℕ}

/-- `ℂ^d ⊗ ℂ^n ⊗ ℂ²`. -/
abbrev C2 (d n : ℕ) := Full d n (Fin 2)

/-! ## Vectors with a coin -/

/-- `∑_k |ξ_k⟩|k⟩(a_k|0⟩ + b_k|1⟩)`. -/
def coinVec (a b : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) : C2 d n :=
  (WithLp.equiv 2 _).symm fun rw =>
    ((if rw.2 = 0 then a rw.1.2 else b rw.1.2 : ℝ) : ℂ) * ξ rw.1.2 rw.1.1

@[simp]
theorem coinVec_apply (a b : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d))
    (rw : (Fin d × Fin n) × Fin 2) :
    coinVec a b ξ rw = ((if rw.2 = 0 then a rw.1.2 else b rw.1.2 : ℝ) : ℂ) * ξ rw.1.2 rw.1.1 :=
  rfl

theorem fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

theorem inner_coinVec (a b a' b' : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d))
    (hξ : ∀ k, ‖ξ k‖ = 1) :
    ⟪coinVec a b ξ, coinVec a' b' ξ⟫_ℂ = ((∑ k, (a k * a' k + b k * b' k) : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type_right, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  have hk := Sanity.sum_conj_mul_self (ξ k) (hξ k)
  calc ∑ i, ∑ c : Fin 2, ⟪coinVec a b ξ ((i, k), c), coinVec a' b' ξ ((i, k), c)⟫_ℂ
      = ∑ i, ((a k * a' k + b k * b' k : ℝ) : ℂ) * ((starRingEnd ℂ) (ξ k i) * ξ k i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_two]
        simp only [coinVec_apply, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
        simp only [if_pos rfl, show ((1 : Fin 2) = 0) = False from by decide, if_false]
        push_cast
        ring
    _ = ((a k * a' k + b k * b' k : ℝ) : ℂ) := by rw [← mul_sum, hk, mul_one]

theorem norm_sq_coinVec (a b : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d))
    (hξ : ∀ k, ‖ξ k‖ = 1) : ‖coinVec a b ξ‖ ^ 2 = ∑ k, (a k ^ 2 + b k ^ 2) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_coinVec a b a b ξ hξ, RCLike.re_to_complex,
    Complex.ofReal_re]
  exact sum_congr rfl fun k _ => by ring

theorem coinVec_add (a b a' b' : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) :
    coinVec a b ξ + coinVec a' b' ξ = coinVec (fun k => a k + a' k) (fun k => b k + b' k) ξ := by
  ext rw
  simp only [PiLp.add_apply, coinVec_apply]
  split_ifs <;> push_cast <;> ring

theorem coinVec_smul (r : ℝ) (a b : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) :
    (r : ℂ) • coinVec a b ξ = coinVec (fun k => r * a k) (fun k => r * b k) ξ := by
  ext rw
  simp only [PiLp.smul_apply, smul_eq_mul, coinVec_apply]
  split_ifs <;> push_cast <;> ring

/-! ## The controlled rotation `R_ε` -/

/-- The linear map of `coinRot`. -/
def coinRotLM (co si : Fin n → ℝ) : C2 d n →ₗ[ℂ] C2 d n where
  toFun v := (WithLp.equiv 2 _).symm fun rw =>
    if rw.2 = 0 then (co rw.1.2 : ℂ) * v (rw.1, 0) - (si rw.1.2 : ℂ) * v (rw.1, 1)
    else (si rw.1.2 : ℂ) * v (rw.1, 0) + (co rw.1.2 : ℂ) * v (rw.1, 1)
  map_add' x y := by
    ext rw
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext rw
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

/-- `|k⟩|0⟩ ↦ co_k|k⟩|0⟩ + si_k|k⟩|1⟩`, `|k⟩|1⟩ ↦ −si_k|k⟩|0⟩ + co_k|k⟩|1⟩`. -/
def coinRot (co si : Fin n → ℝ) : C2 d n →L[ℂ] C2 d n :=
  LinearMap.toContinuousLinearMap (coinRotLM co si)

theorem coinRot_apply (co si : Fin n → ℝ) (v : C2 d n) (rw : (Fin d × Fin n) × Fin 2) :
    coinRot co si v rw =
      if rw.2 = 0 then (co rw.1.2 : ℂ) * v (rw.1, 0) - (si rw.1.2 : ℂ) * v (rw.1, 1)
      else (si rw.1.2 : ℂ) * v (rw.1, 0) + (co rw.1.2 : ℂ) * v (rw.1, 1) := rfl

theorem coinRot_coinVec (co si a b : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) :
    coinRot co si (coinVec a b ξ) =
      coinVec (fun k => co k * a k - si k * b k) (fun k => si k * a k + co k * b k) ξ := by
  ext ⟨r, c⟩
  rcases fin2_cases c with rfl | rfl <;> simp [coinRot_apply] <;> push_cast <;> ring

variable {co si : Fin n → ℝ} (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1)
include hcs

theorem coinRot_neg_coinRot (v : C2 d n) : coinRot co (fun k => -si k) (coinRot co si v) = v := by
  ext ⟨r, c⟩
  have h := hcs r.2
  have h' : ((co r.2 : ℂ)) ^ 2 + (si r.2 : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rcases fin2_cases c with rfl | rfl
  · simp [coinRot_apply]
    linear_combination (v (r, 0)) * h'
  · simp [coinRot_apply]
    linear_combination (v (r, 1)) * h'

theorem coinRot_coinRot_neg (v : C2 d n) : coinRot co si (coinRot co (fun k => -si k) v) = v := by
  have hcs' : ∀ k, co k ^ 2 + (-si k) ^ 2 = 1 := fun k => by rw [neg_sq]; exact hcs k
  have h := coinRot_neg_coinRot (co := co) (si := fun k => -si k) hcs' v
  simp only [neg_neg] at h
  exact h

theorem norm_coinRot (v : C2 d n) : ‖coinRot co si v‖ = ‖v‖ := by
  have hsq : ‖coinRot co si v‖ ^ 2 = ‖v‖ ^ 2 := by
    have e1 := EuclideanSpace.norm_sq_eq (coinRot co si v)
    have e2 := EuclideanSpace.norm_sq_eq v
    rw [Fintype.sum_prod_type] at e1 e2
    rw [e1, e2]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [coinRot_apply, show ((0 : Fin 2) = 0) = True from by decide,
      show ((1 : Fin 2) = 0) = False from by decide, ite_true, ite_false]
    have h := hcs r.2
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination ((v (r, 0)).re ^ 2 + (v (r, 0)).im ^ 2 + (v (r, 1)).re ^ 2 +
      (v (r, 1)).im ^ 2) * h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

omit hcs

/-! ## The good subspace and `Z` -/

/-- `K`: the vectors with coin `|1⟩` (ORR13's "accept" state). -/
def goodSub : Submodule ℂ (C2 d n) where
  carrier := {v | ∀ r, v (r, 0) = 0}
  add_mem' {a b} ha hb r := by
    rw [PiLp.add_apply, ha r, hb r, add_zero]
  zero_mem' r := rfl
  smul_mem' c v hv r := by
    rw [PiLp.smul_apply, hv r, smul_zero]

/-- The coin-`1` part of `v`. -/
def mask1 (v : C2 d n) : C2 d n := (WithLp.equiv 2 _).symm fun rw => if rw.2 = 0 then 0 else v rw

theorem starProjection_goodSub (v : C2 d n) : (goodSub (d := d) (n := n)).starProjection v = mask1 v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fun r => ?_) fun w hw => ?_
  · simp [mask1]
  · rw [PiLp.inner_apply]
    refine sum_eq_zero fun ⟨r, c⟩ _ => ?_
    rcases fin2_cases c with rfl | rfl
    · simp [show w (r, 0) = 0 from hw r]
    · simp [mask1]

/-- ROT2's `reflSub K` is `Id ⊗ In ⊗ Z`. -/
theorem reflSub_goodSub_apply (v : C2 d n) (rw : (Fin d × Fin n) × Fin 2) :
    ROT2.reflSub (goodSub (d := d) (n := n)) v rw = if rw.2 = 0 then v rw else -v rw := by
  simp only [ROT2.reflSub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, starProjection_goodSub, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, mask1, WithLp.equiv_symm_apply, PiLp.toLp_apply]
  split_ifs <;> ring

theorem norm_reflSub_goodSub (v : C2 d n) : ‖ROT2.reflSub (goodSub (d := d) (n := n)) v‖ = ‖v‖ := by
  have hsq : ‖ROT2.reflSub (goodSub (d := d) (n := n)) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun rw _ => ?_
    rw [reflSub_goodSub_apply]
    split_ifs <;> simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-! ## Reflections through a state -/

theorem reflState_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e x : E) :
    ROT2.reflState (𝕜 := ℂ) e x = x - (2 * ⟪e, x⟫_ℂ) • e := by
  simp only [ROT2.reflState, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul]

theorem norm_reflState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : E}
    (he : ‖e‖ = 1) (x : E) : ‖ROT2.reflState (𝕜 := ℂ) e x‖ = ‖x‖ := by
  have hsq : ‖ROT2.reflState (𝕜 := ℂ) e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [reflState_apply, @norm_sub_sq ℂ, norm_smul, he, mul_one, inner_smul_right,
      ← inner_conj_symm x e, RCLike.re_to_complex]
    have : ((2 * ⟪e, x⟫_ℂ) * conj ⟪e, x⟫_ℂ).re = 2 * ‖⟪e, x⟫_ℂ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [this, norm_mul, Complex.norm_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- **The conjugated reflection.** For an isometry `U` with inverse `U'`, `U R_e U' = R_{Ue}`. -/
theorem reflState_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U U' : E →L[ℂ] E) (hU : ∀ x, ‖U x‖ = ‖x‖) (hUU' : ∀ x, U (U' x) = x)
    (e x : E) : U (ROT2.reflState (𝕜 := ℂ) e (U' x)) = ROT2.reflState (𝕜 := ℂ) (U e) x := by
  have hin : ⟪e, U' x⟫_ℂ = ⟪U e, x⟫_ℂ := by
    have := Unitary.inner_map_map (unitaryOfIsometry U hU) e (U' x)
    rw [unitaryOfIsometry_apply, unitaryOfIsometry_apply, hUU'] at this
    exact this.symm
  rw [reflState_apply, reflState_apply, map_sub, map_smul, hUU', hin]

end

end QCertBench.QREJSAMP
