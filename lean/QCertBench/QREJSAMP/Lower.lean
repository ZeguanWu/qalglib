import QCertBench.QREJSAMP.Haar
import QCertBench.QREJSAMP.Boundary

/-!
# QREJSAMP: Lemma 2 (the lower bound)

ORR13 (arXiv:1103.2774v4) Lemma 2 and its proof (pp. 6–8), along the source's route:

* The hard oracles (p. 6): `O_{y,v} = V_y O₀ v` for `y ∈ F₂ⁿ` and `v ∈ S`, where `O₀|0̄⟩ = |π⟩` and
  `V_y` multiplies `|i, k⟩` by `(−1)^{y_k}`; they hide `ξ_k = (−1)^{y_k}|0⟩` (`oracle`).
* `γ_k(y, v) = (−1)^{y_k} ℜ⟨0, k|⟨0̄|ψ_T(y, v)⟩` (`gam`); success gives `σᵀγ ≥ √p` and Bessel's
  inequality `‖γ‖ ≤ 1`.
* `γ̄`, the average of `γ(y, v)` over the uniform `y` and the Haar measure on `S` (`gamBar`): then
  `σᵀγ̄ ≥ √p` and `‖γ̄‖ ≤ 1`.
* The hybrid argument (pp. 7–8): with `u'_l = O₀⁻¹ V_{e_l} R_l O₀ ∈ S`, where `R_l` is the rotation of
  `|π⟩` to `V_{e_l}|π⟩` (`‖I − R_l‖ ≤ 2π_l`), the oracles `O_{y,v}` and `O_{y+e_l, u'_l v}` differ by
  at most `2π_l` in norm, so `|γ_l(y, v) + γ_l(y + e_l, u'_l v)| ≤ 2Tπ_l`; the average is invariant
  under `(y, v) ↦ (y + e_l, u'_l v)`, so `|γ̄_l| ≤ Tπ_l` (ORR13 (8)). (ORR13 bounds the symmetrized
  states with (10) and Cauchy–Schwarz; here the bound is taken for each `(y, v)` and then averaged.)
* Program (9) (p. 7–8): `T ≥ 1`, and a vector between `|γ̄|` and `Tπ` of norm `1` (the source's
  "increase `γ̄_j`" step, here by the intermediate value theorem), divided by `T`, is feasible for
  the weak-duality bound of Lemma 1 (`Admissible.wd`), so `1/T² ≤ ‖ε^p‖²`.
-/

namespace QCertBench.QREJSAMP

open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## Signs -/

/-- `(−1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem abs_sgn (a : Bool) : |sgn a| = 1 := by cases a <;> simp [sgn]

theorem sgn_sq (a : Bool) : sgn a ^ 2 = 1 := by cases a <;> simp [sgn]

variable {d n : ℕ}

/-- `y ↦ y + e_l` on `F₂ⁿ`. -/
def flipAt (l : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun y k := xor (y k) (decide (k = l))
  invFun y k := xor (y k) (decide (k = l))
  left_inv y := by funext k; simp
  right_inv y := by funext k; simp

/-- `e_l ∈ F₂ⁿ`. -/
def unitVec (l : Fin n) : Fin n → Bool := fun k => decide (k = l)

/-! ## The sign unitaries `V_y` -/

/-- `V_y`: `|i, k⟩ ↦ (−1)^{y_k}|i, k⟩`. -/
def signLM (y : Fin n → Bool) : H d n →ₗ[ℂ] H d n where
  toFun x := (WithLp.equiv 2 _).symm fun r => (sgn (y r.2) : ℂ) * x r
  map_add' x x' := by
    ext r
    simp [mul_add]
  map_smul' c x := by
    ext r
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- `V_y` as a continuous linear map. -/
def signCLM (y : Fin n → Bool) : H d n →L[ℂ] H d n := LinearMap.toContinuousLinearMap (signLM y)

@[simp]
theorem signCLM_apply (y : Fin n → Bool) (x : H d n) (r : Fin d × Fin n) :
    signCLM y x r = (sgn (y r.2) : ℂ) * x r := rfl

theorem norm_signCLM (y : Fin n → Bool) (x : H d n) : ‖signCLM y x‖ = ‖x‖ := by
  have : ‖signCLM y x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun r _ => ?_
    rw [signCLM_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sgn, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- `V_y` as a unitary. -/
def signU (y : Fin n → Bool) : unitary (H d n →L[ℂ] H d n) :=
  unitaryOfIsometry (signCLM y) (norm_signCLM y)

@[simp]
theorem signU_apply (y : Fin n → Bool) (x : H d n) :
    (signU (d := d) y : H d n →L[ℂ] H d n) x = signCLM y x := rfl

theorem signCLM_signCLM (y z : Fin n → Bool) (x : H d n) :
    signCLM y (signCLM z x) = signCLM (fun k => xor (y k) (z k)) x := by
  ext r
  simp only [signCLM_apply, sgn_xor]
  push_cast
  ring

theorem signCLM_stateOf (y : Fin n → Bool) (a : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) :
    signCLM y (stateOf a ξ) = stateOf (fun k => sgn (y k) * a k) ξ := by
  ext r
  simp only [signCLM_apply, stateOf, WithLp.equiv_symm_apply, PiLp.toLp_apply]
  push_cast
  ring

theorem stateOf_smul (s : Fin n → ℝ) (a : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) :
    stateOf (fun k => s k * a k) ξ = stateOf a (fun k => (s k : ℂ) • ξ k) := by
  ext r
  simp only [stateOf, WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem stateOf_sub (a b : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) :
    stateOf a ξ - stateOf b ξ = stateOf (fun k => a k - b k) ξ := by
  ext r
  simp only [stateOf, WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.sub_apply]
  push_cast
  ring

/-! ## Amplitudes on `|0, k⟩ ⊗ std` -/

section Amp

variable [NeZero d] {W : Type} [Fintype W]

/-- `|0, k⟩ ∈ ℂ^d ⊗ ℂ^n`. -/
def ek (k : Fin n) : H d n := EuclideanSpace.single ((0 : Fin d), k) 1

theorem orthonormal_ek : Orthonormal ℂ (ek (d := d) (n := n)) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin d × Fin n)).comp
    (fun k => ((0 : Fin d), k)) fun _ _ h => (Prod.ext_iff.1 h).2

theorem inner_tens_tens (x x' : H d n) (y : EuclideanSpace ℂ W) :
    ⟪tens x y, tens x' y⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y⟫_ℂ := by
  rw [inner_tens_left, PiLp.inner_apply y y, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [slice_tens, inner_smul_right, RCLike.inner_apply']
  ring

theorem orthonormal_tens (std : EuclideanSpace ℂ W) (hstd : ‖std‖ = 1) :
    Orthonormal ℂ fun k : Fin n => tens (ek (d := d) k) std := by
  rw [orthonormal_iff_ite]
  intro k k'
  rw [inner_tens_tens, inner_self_eq_norm_sq_to_K, hstd, orthonormal_iff_ite.1 orthonormal_ek k k']
  simp

theorem norm_tens_ek (std : EuclideanSpace ℂ W) (hstd : ‖std‖ = 1) (k : Fin n) :
    ‖tens (ek (d := d) k) std‖ = 1 :=
  (orthonormal_tens std hstd).1 k

theorem inner_stateOf_e0 (a : Fin n → ℝ) (z : H d n) :
    ⟪stateOf a (fun _ => e0 d), z⟫_ℂ = ∑ k, (a k : ℂ) * ⟪ek k, z⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun k _ => ?_
  rw [ek, EuclideanSpace.inner_single_left, Finset.sum_eq_single (0 : Fin d)]
  · simp [stateOf, e0, RCLike.inner_apply']
    ring
  · intro i _ hi
    simp [stateOf, e0, PiLp.single_apply, hi]
  · simp

theorem inner_tens_stateOf (a : Fin n → ℝ) (std : EuclideanSpace ℂ W) (ψ : Full d n W) :
    ⟪tens (stateOf a (fun _ => e0 d)) std, ψ⟫_ℂ = ∑ k, (a k : ℂ) * ⟪tens (ek k) std, ψ⟫_ℂ := by
  rw [inner_tens_left]
  simp_rw [inner_stateOf_e0, inner_tens_left, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun w _ => ?_
  ring

end Amp

/-! ## The averaged vector `γ̄` -/

section Avg

variable [NeZero d] [NeZero n] {π σ : Fin n → ℝ}

/-- `|π⟩ = ∑_k π_k|0⟩|k⟩`. -/
abbrev piHat (π : Fin n → ℝ) : H d n := stateOf π (fun _ => e0 d)

/-- The unknown states of `O_{y,v}`: `ξ_k = (−1)^{y_k}|0⟩`. -/
def xiSign (y : Fin n → Bool) : Fin n → EuclideanSpace ℂ (Fin d) :=
  fun k => ((sgn (y k) : ℝ) : ℂ) • e0 d

theorem norm_xiSign (y : Fin n → Bool) (k : Fin n) : ‖xiSign (d := d) y k‖ = 1 := by
  rw [xiSign, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sgn, norm_e0, one_mul]

theorem stateOf_xiSign (a : Fin n → ℝ) (y : Fin n → Bool) :
    stateOf a (xiSign (d := d) y) = stateOf (fun k => sgn (y k) * a k) (fun _ => e0 d) := by
  rw [stateOf_smul]
  rfl

theorem signCLM_piHat (y : Fin n → Bool) :
    signCLM y (piHat (d := d) π) = stateOf π (xiSign y) := by
  rw [signCLM_stateOf, stateOf_smul]
  rfl

/-- `S = {v : v|0̄⟩ = |0̄⟩}`. -/
abbrev S (d n : ℕ) [NeZero d] [NeZero n] := stab (zeroBar d n)

/-- `μ`, the Haar measure on `S`. -/
abbrev μS (d n : ℕ) [NeZero d] [NeZero n] := haarS (zeroBar d n)

variable (O₀ : unitary (H d n →L[ℂ] H d n))

/-- `O_{y,v} = V_y O₀ v`. -/
def oracle (y : Fin n → Bool) (v : S d n) : unitary (H d n →L[ℂ] H d n) :=
  signU y * O₀ * (v : unitary (H d n →L[ℂ] H d n))

theorem oracle_apply (y : Fin n → Bool) (v : S d n) (x : H d n) :
    (oracle O₀ y v : H d n →L[ℂ] H d n) x =
      signCLM y ((O₀ : H d n →L[ℂ] H d n)
        (((v : unitary (H d n →L[ℂ] H d n)) : H d n →L[ℂ] H d n) x)) := rfl

theorem oracle_zeroBar (hO₀ : (O₀ : H d n →L[ℂ] H d n) (zeroBar d n) = piHat π) (y : Fin n → Bool)
    (v : S d n) : (oracle O₀ y v : H d n →L[ℂ] H d n) (zeroBar d n) = stateOf π (xiSign y) := by
  rw [oracle_apply, show ((v : unitary (H d n →L[ℂ] H d n)) : H d n →L[ℂ] H d n) (zeroBar d n) =
    zeroBar d n from v.2, hO₀, signCLM_piHat]

variable (A : Algorithm d n)

/-- `γ_k(y, v) = (−1)^{y_k} ℜ⟨0, k, std|ψ_T(y, v)⟩`. -/
def gam (k : Fin n) (y : Fin n → Bool) (v : S d n) : ℝ :=
  sgn (y k) * (⟪tens (ek k) A.std, A.run (oracle O₀ y v : H d n →L[ℂ] H d n)⟫_ℂ).re

/-- The final state is Lipschitz in the oracle (the hybrid bound). -/
theorem continuous_run :
    Continuous fun O : unitary (H d n →L[ℂ] H d n) => A.run (O : H d n →L[ℂ] H d n) := by
  refine (LipschitzWith.of_dist_le_mul (K := (A.T : NNReal)) fun O O' => ?_).continuous
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, NNReal.coe_natCast]
  exact A.hybrid_run O O'

theorem continuous_gam (k : Fin n) (y : Fin n → Bool) : Continuous (gam O₀ A k y) := by
  have h1 : Continuous fun v : S d n => oracle O₀ y v :=
    continuous_const.mul (continuous_subtype_val)
  have h2 := (continuous_run A).comp h1
  exact continuous_const.mul (Complex.continuous_re.comp (continuous_const.inner h2))

theorem integrable_gam (k : Fin n) (y : Fin n → Bool) : Integrable (gam O₀ A k y) (μS d n) :=
  integrable_haarS (continuous_gam O₀ A k y)

variable {p : ℝ} (hO₀ : (O₀ : H d n →L[ℂ] H d n) (zeroBar d n) = piHat π) (hA : A.Solves π σ p)
include hO₀ hA

/-- Success for `O_{y,v}`: `σᵀγ(y, v) ≥ √p`. -/
theorem sqrt_le_gam (y : Fin n → Bool) (v : S d n) :
    Real.sqrt p ≤ ∑ k, σ k * gam O₀ A k y v := by
  have h1 := hA.2 (xiSign y) (oracle O₀ y v) (norm_xiSign y) (oracle_zeroBar O₀ hO₀ y v)
  rw [target_eq, stateOf_xiSign, inner_tens_stateOf, Complex.re_sum] at h1
  refine h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
  rw [gam, Complex.re_ofReal_mul]
  ring

omit hO₀ in
/-- Bessel: `‖γ(y, v)‖² ≤ 1`. -/
theorem sum_gam_sq_le (y : Fin n → Bool) (v : S d n) : ∑ k, gam O₀ A k y v ^ 2 ≤ 1 := by
  have hB := (orthonormal_tens A.std hA.1).sum_inner_products_le (s := univ)
    (A.run (oracle O₀ y v : H d n →L[ℂ] H d n))
  rw [A.norm_run, one_pow] at hB
  refine le_trans (sum_le_sum fun k _ => ?_) hB
  rw [gam, mul_pow, sgn_sq, one_mul]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end Avg

/-! ## The hybrid pair `(y, v)`, `(y + e_l, u'_l v)` -/

section Hybrid

variable [NeZero d] [NeZero n] {π σ : Fin n → ℝ}

theorem unitary_apply_inv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (U : unitary (E →L[ℂ] E)) (x : E) :
    (U : E →L[ℂ] E) (((U⁻¹ : unitary (E →L[ℂ] E)) : E →L[ℂ] E) x) = x := by
  rw [← unitary_mul_apply, mul_inv_cancel]
  rfl

theorem signCLM_xor_self (y : Fin n → Bool) (x : H d n) :
    signCLM (fun k => xor (y k) (y k)) x = x := by
  ext r
  simp [sgn]

theorem flipAt_xor (l : Fin n) (y : Fin n → Bool) :
    (fun k => xor (flipAt l y k) (unitVec l k)) = y := by
  funext k
  simp [flipAt, unitVec]

theorem sgn_flipAt_self (l : Fin n) (y : Fin n → Bool) : sgn (flipAt l y l) = -sgn (y l) := by
  simp only [flipAt, Equiv.coe_fn_mk, decide_true]
  rw [sgn_xor]
  simp [sgn]

theorem norm_piHat (h : Admissible π σ) : ‖piHat (d := d) π‖ = 1 :=
  norm_stateOf h.2.2.1 _ fun _ => norm_e0

/-- `‖|π⟩ − V_{e_l}|π⟩‖ = 2π_l`. -/
theorem norm_piHat_sub (h : Admissible π σ) (l : Fin n) :
    ‖piHat (d := d) π - signCLM (unitVec l) (piHat π)‖ = 2 * π l := by
  rw [piHat, signCLM_stateOf, stateOf_sub]
  have hsq := norm_sq_stateOf (fun k => π k - sgn (unitVec l k) * π k) (fun _ => e0 d)
    (fun _ => norm_e0)
  have e : ∑ k, (π k - sgn (unitVec l k) * π k) ^ 2 = (2 * π l) ^ 2 := by
    rw [Finset.sum_eq_single l]
    · simp [unitVec, sgn]
      ring
    · intro k _ hk
      simp [unitVec, sgn, hk]
    · simp
  rw [e] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (by linarith [h.1 l])).1 hsq

/-- ORR13's rotation `R_l` of `|π⟩` to `V_{e_l}|π⟩`, with `‖I − R_l‖ ≤ 2π_l` (p. 7). -/
theorem exists_Rl (h : Admissible π σ) (l : Fin n) :
    ∃ R : unitary (H d n →L[ℂ] H d n),
      (R : H d n →L[ℂ] H d n) (piHat π) = signCLM (unitVec l) (piHat π) ∧
        ∀ x, ‖x - (R : H d n →L[ℂ] H d n) x‖ ≤ 2 * π l * ‖x‖ := by
  have hb : ‖signCLM (unitVec l) (piHat (d := d) π)‖ = 1 := by rw [norm_signCLM, norm_piHat h]
  have him : (⟪piHat (d := d) π, signCLM (unitVec l) (piHat π)⟫_ℂ).im = 0 := by
    rw [PiLp.inner_apply, Complex.im_sum]
    refine sum_eq_zero fun r _ => ?_
    simp [stateOf, e0, PiLp.single_apply, RCLike.inner_apply', apply_ite]
  obtain ⟨R, hR, hR2⟩ := exists_rot (norm_piHat h) hb him
  exact ⟨R, hR, fun x => (hR2 x).trans_eq (by rw [norm_piHat_sub h l])⟩

variable (O₀ : unitary (H d n →L[ℂ] H d n))

/-- `u'_l = O₀⁻¹ V_{e_l} R_l O₀`. -/
def uPrime (R : unitary (H d n →L[ℂ] H d n)) (l : Fin n) : unitary (H d n →L[ℂ] H d n) :=
  O₀⁻¹ * signU (unitVec l) * R * O₀

theorem uPrime_mem (hO₀ : (O₀ : H d n →L[ℂ] H d n) (zeroBar d n) = piHat π)
    {R : unitary (H d n →L[ℂ] H d n)} {l : Fin n}
    (hR : (R : H d n →L[ℂ] H d n) (piHat π) = signCLM (unitVec l) (piHat π)) :
    uPrime O₀ R l ∈ S d n := by
  rw [mem_stab]
  change ((O₀⁻¹ : unitary (H d n →L[ℂ] H d n)) : H d n →L[ℂ] H d n)
    (signCLM (unitVec l) ((R : H d n →L[ℂ] H d n) ((O₀ : H d n →L[ℂ] H d n) (zeroBar d n)))) =
      zeroBar d n
  rw [hO₀, hR, signCLM_signCLM, signCLM_xor_self, ← hO₀]
  exact unitary_inv_apply_apply O₀ _

theorem oracle_flip_apply {R : unitary (H d n →L[ℂ] H d n)} {l : Fin n} (y : Fin n → Bool)
    (u v : S d n) (hu : (u : unitary (H d n →L[ℂ] H d n)) = uPrime O₀ R l) (x : H d n) :
    (oracle O₀ (flipAt l y) (u * v) : H d n →L[ℂ] H d n) x =
      signCLM y ((R : H d n →L[ℂ] H d n) ((O₀ : H d n →L[ℂ] H d n)
        (((v : unitary (H d n →L[ℂ] H d n)) : H d n →L[ℂ] H d n) x))) := by
  rw [oracle_apply, Subgroup.coe_mul, unitary_mul_apply, hu]
  change signCLM (flipAt l y) ((O₀ : H d n →L[ℂ] H d n)
    (((O₀⁻¹ : unitary (H d n →L[ℂ] H d n)) : H d n →L[ℂ] H d n) (signCLM (unitVec l)
      ((R : H d n →L[ℂ] H d n) ((O₀ : H d n →L[ℂ] H d n)
        (((v : unitary (H d n →L[ℂ] H d n)) : H d n →L[ℂ] H d n) x)))))) = _
  rw [unitary_apply_inv_apply, signCLM_signCLM, flipAt_xor]

theorem norm_oracle_sub {R : unitary (H d n →L[ℂ] H d n)} {l : Fin n}
    (hR2 : ∀ x, ‖x - (R : H d n →L[ℂ] H d n) x‖ ≤ 2 * π l * ‖x‖) (hπ : 0 ≤ π l)
    (y : Fin n → Bool) (u v : S d n) (hu : (u : unitary (H d n →L[ℂ] H d n)) = uPrime O₀ R l) :
    ‖(oracle O₀ y v : H d n →L[ℂ] H d n) - oracle O₀ (flipAt l y) (u * v)‖ ≤ 2 * π l := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ContinuousLinearMap.sub_apply, oracle_apply, oracle_flip_apply O₀ y u v hu, ← map_sub,
    norm_signCLM]
  refine (hR2 _).trans_eq ?_
  rw [Unitary.norm_map, Unitary.norm_map]

/-- The hybrid bound for the pair: `|γ_l(y, v) + γ_l(y + e_l, u'_l v)| ≤ 2Tπ_l`. -/
theorem abs_gam_add_le (A : Algorithm d n) {p : ℝ} (hA : A.Solves π σ p)
    {R : unitary (H d n →L[ℂ] H d n)} {l : Fin n}
    (hR2 : ∀ x, ‖x - (R : H d n →L[ℂ] H d n) x‖ ≤ 2 * π l * ‖x‖) (hπ : 0 ≤ π l)
    (y : Fin n → Bool) (u v : S d n) (hu : (u : unitary (H d n →L[ℂ] H d n)) = uPrime O₀ R l) :
    |gam O₀ A l y v + gam O₀ A l (flipAt l y) (u * v)| ≤ 2 * A.T * π l := by
  set ψ := A.run (oracle O₀ y v : H d n →L[ℂ] H d n)
  set ψ' := A.run (oracle O₀ (flipAt l y) (u * v) : H d n →L[ℂ] H d n)
  have e : gam O₀ A l y v + gam O₀ A l (flipAt l y) (u * v) =
      sgn (y l) * (⟪tens (ek l) A.std, ψ - ψ'⟫_ℂ).re := by
    rw [gam, gam, sgn_flipAt_self, inner_sub_right, Complex.sub_re]
    ring
  rw [e, abs_mul, abs_sgn, one_mul]
  calc |(⟪tens (ek l) A.std, ψ - ψ'⟫_ℂ).re| ≤ ‖⟪tens (ek l) A.std, ψ - ψ'⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖tens (ek (d := d) l) A.std‖ * ‖ψ - ψ'‖ := norm_inner_le_norm _ _
    _ = ‖ψ - ψ'‖ := by rw [norm_tens_ek _ hA.1, one_mul]
    _ ≤ A.T * ‖(oracle O₀ y v : H d n →L[ℂ] H d n) - oracle O₀ (flipAt l y) (u * v)‖ :=
        A.hybrid_run _ _
    _ ≤ A.T * (2 * π l) :=
        mul_le_mul_of_nonneg_left (norm_oracle_sub O₀ hR2 hπ y u v hu) (Nat.cast_nonneg _)
    _ = 2 * A.T * π l := by ring

end Hybrid

/-! ## The average `γ̄` and ORR13 (8) -/

section GamBar

variable [NeZero d] [NeZero n] {π σ : Fin n → ℝ} (O₀ : unitary (H d n →L[ℂ] H d n))
  (A : Algorithm d n)

/-- `γ̄_k = (1/2ⁿ) ∑_y ∫_S γ_k(y, v) dμ(v)`. -/
def gamBar (k : Fin n) : ℝ := avg (μS d n) (gam O₀ A k)

/-- **ORR13 (8)**: `‖γ̄‖₂ ≤ 1`, `σᵀγ̄ ≥ √p`, `|γ̄_l| ≤ Tπ_l`. -/
theorem gamBar_props (h : Admissible π σ)
    (hO₀ : (O₀ : H d n →L[ℂ] H d n) (zeroBar d n) = piHat π) {p : ℝ} (hA : A.Solves π σ p) :
    Real.sqrt p ≤ ∑ k, σ k * gamBar O₀ A k ∧ ∑ k, gamBar O₀ A k ^ 2 ≤ 1 ∧
      ∀ l, |gamBar O₀ A l| ≤ A.T * π l := by
  have hint := integrable_gam O₀ A
  refine ⟨?_, ?_, fun l => ?_⟩
  · -- `σᵀγ̄ ≥ √p`
    have e : ∑ k, σ k * gamBar O₀ A k = avg (μS d n) fun y v => ∑ k, σ k * gam O₀ A k y v :=
      (avg_sum univ σ (fun k => gam O₀ A k) hint).symm
    rw [e]
    calc Real.sqrt p = avg (μS d n) (fun (_ : Fin n → Bool) (_ : S d n) => Real.sqrt p) :=
          (avg_const _).symm
      _ ≤ _ := avg_mono (fun _ => integrable_const _)
          (fun y => integrable_finset_sum _ fun k _ => (hint k y).const_mul (σ k))
          fun y v => sqrt_le_gam O₀ A hO₀ hA y v
  · -- `‖γ̄‖ ≤ 1`
    set G := ∑ k, gamBar O₀ A k ^ 2 with hG
    have hG0 : 0 ≤ G := sum_nonneg fun k _ => sq_nonneg _
    have e : G = avg (μS d n) fun y v => ∑ k, gamBar O₀ A k * gam O₀ A k y v := by
      rw [avg_sum univ (gamBar O₀ A) (fun k => gam O₀ A k) hint, hG]
      exact sum_congr rfl fun k _ => sq _
    have hpt : ∀ y v, ∑ k, gamBar O₀ A k * gam O₀ A k y v ≤ Real.sqrt G := by
      intro y v
      have cs := sum_mul_sq_le_sq_mul_sq univ (gamBar O₀ A) (fun k => gam O₀ A k y v)
      have hb := sum_gam_sq_le O₀ A hA y v
      have : (∑ k, gamBar O₀ A k * gam O₀ A k y v) ^ 2 ≤ G := by
        refine cs.trans ?_
        rw [← hG]
        nlinarith
      calc _ ≤ |∑ k, gamBar O₀ A k * gam O₀ A k y v| := le_abs_self _
        _ = Real.sqrt ((∑ k, gamBar O₀ A k * gam O₀ A k y v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt G := Real.sqrt_le_sqrt this
    have hGle : G ≤ Real.sqrt G := by
      calc G = avg (μS d n) (fun y v => ∑ k, gamBar O₀ A k * gam O₀ A k y v) := e
        _ ≤ avg (μS d n) (fun (_ : Fin n → Bool) (_ : S d n) => Real.sqrt G) :=
            avg_mono (fun y => integrable_finset_sum _ fun k _ => (hint k y).const_mul _)
              (fun _ => integrable_const _) hpt
        _ = Real.sqrt G := avg_const _
    nlinarith [Real.sq_sqrt hG0, Real.sqrt_nonneg G]
  · -- `|γ̄_l| ≤ Tπ_l`
    obtain ⟨R, hR, hR2⟩ := exists_Rl (d := d) h l
    let u : S d n := ⟨uPrime O₀ R l, uPrime_mem O₀ hO₀ hR⟩
    have hint' : ∀ y, Integrable (fun v : S d n => gam O₀ A l (flipAt l y) (u * v)) (μS d n) :=
      fun y => integrable_haarS ((continuous_gam O₀ A l _).comp (continuous_const.mul continuous_id))
    have hshift : avg (μS d n) (fun y v => gam O₀ A l (flipAt l y) (u * v)) = gamBar O₀ A l :=
      avg_shift (gam O₀ A l) (flipAt l) u
    have hsum := abs_avg_le (μ := μS d n)
      (f := fun y v => gam O₀ A l y v + gam O₀ A l (flipAt l y) (u * v))
      (fun y => (hint l y).add (hint' y))
      (fun y v => abs_gam_add_le O₀ A hA hR2 (h.1 l) y u v rfl)
    rw [avg_add (hint l) hint', hshift,
      show avg (μS d n) (gam O₀ A l) = gamBar O₀ A l from rfl] at hsum
    have : |gamBar O₀ A l + gamBar O₀ A l| = 2 * |gamBar O₀ A l| := by
      rw [← two_mul, abs_mul, abs_two]
    rw [this] at hsum
    linarith

end GamBar

/-! ## Lemma 2 -/

/-- **ORR13 Lemma 2**, with the constant `1` of its proof. -/
theorem lemma2 : Lemma2 := by
  intro d n _ _ π σ p ε h hp1 hp2 hw A hA
  obtain ⟨γ, hγ1, -, hpγ, rfl⟩ := hw
  obtain ⟨O₀, hO₀⟩ := exists_oracle (d := d) h
  obtain ⟨hP1, hP2, hP3⟩ := gamBar_props O₀ A h hO₀ hA
  set gb := gamBar O₀ A with hgb
  set T : ℝ := (A.T : ℝ) with hT
  have hγ0 : 0 < γ := h.gammaMin_pos.trans_le hγ1
  have hdot : 0 < dotR σ π := by
    obtain ⟨k, hk⟩ := h.exists_pos
    exact sum_pos' (fun j _ => mul_nonneg (h.2.1 j).le (h.1 j))
      ⟨k, mem_univ _, mul_pos (h.2.1 k) hk⟩
  have hp0 : 0 < p := lt_of_lt_of_le (pow_pos hdot 2) hp1
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  -- `T ≥ 1`: with no query `γ̄ = 0`
  have hT1 : 1 ≤ T := by
    by_contra hlt
    have hT0 : A.T = 0 := by
      have : (A.T : ℝ) < 1 := not_le.1 hlt
      exact Nat.lt_one_iff.1 (by exact_mod_cast this)
    have hz : ∀ k, gb k = 0 := fun k => by
      have := hP3 k
      rw [hT, hT0, Nat.cast_zero, zero_mul] at this
      exact abs_nonpos_iff.1 this
    simp only [hz, mul_zero, sum_const_zero] at hP1
    linarith
  have hT0 : 0 < T := by linarith
  -- a vector between `|γ̄|` and `Tπ` of norm `1`
  set F : ℝ → ℝ := fun t => ∑ k, (|gb k| + t * (T * π k - |gb k|)) ^ 2 with hF
  have hFc : Continuous F := by
    simp only [hF]
    fun_prop
  have hF0 : F 0 ≤ 1 := by
    simp only [hF, zero_mul, add_zero, sq_abs]
    exact hP2
  have hF1 : 1 ≤ F 1 := by
    have : F 1 = T ^ 2 := by
      simp only [hF, one_mul, add_sub_cancel, mul_pow]
      rw [← mul_sum, h.sum_sq_pi, mul_one]
    rw [this]
    nlinarith
  have hmem : (1 : ℝ) ∈ Set.Icc (F 0) (F 1) := ⟨hF0, hF1⟩
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc zero_le_one hFc.continuousOn hmem
  set g : Fin n → ℝ := fun k => |gb k| + t * (T * π k - |gb k|) with hg
  have hgap : ∀ k, 0 ≤ T * π k - |gb k| := fun k => sub_nonneg.2 (hP3 k)
  have hg_lo : ∀ k, |gb k| ≤ g k := fun k => le_add_of_nonneg_right (mul_nonneg ht.1 (hgap k))
  have hg_hi : ∀ k, g k ≤ T * π k := fun k => by
    have := mul_le_mul_of_nonneg_right ht.2 (hgap k)
    simp only [hg]
    linarith
  have hg_sum : ∑ k, g k ^ 2 = 1 := hFt
  have hσg : Real.sqrt p ≤ ∑ k, σ k * g k :=
    hP1.trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg_lo k))
      (h.2.1 k).le)
  -- `g/T` is feasible for the weak-duality bound
  have hdiag : ∀ k, ∑ _u : Unit, (g k / T) ^ 2 ≤ π k ^ 2 := fun k => by
    simp only [Finset.univ_unique, sum_singleton]
    have h0 : 0 ≤ g k / T := div_nonneg ((abs_nonneg _).trans (hg_lo k)) hT0.le
    have h1 : g k / T ≤ π k := by rw [div_le_iff₀ hT0, mul_comm]; exact hg_hi k
    exact pow_le_pow_left₀ h0 h1 2
  have hsumT : ∑ k, (g k / T) ^ 2 = 1 / T ^ 2 := by
    simp_rw [div_pow]
    rw [← sum_div, hg_sum]
  have hcone : pOf π σ γ * ∑ _u : Unit, ∑ k, (g k / T) ^ 2 ≤
      ∑ _u : Unit, (∑ k, σ k * (g k / T)) ^ 2 := by
    simp only [Finset.univ_unique, sum_singleton]
    rw [hpγ, hsumT]
    have e : ∑ k, σ k * (g k / T) = (∑ k, σ k * g k) / T := by
      rw [sum_div]
      exact sum_congr rfl fun k _ => by ring
    rw [e, div_pow]
    have : p ≤ (∑ k, σ k * g k) ^ 2 := by
      have := pow_le_pow_left₀ hsp.le hσg 2
      rwa [Real.sq_sqrt hp0.le] at this
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right this (by positivity)
  have hwd := h.wd hγ1 (fun (_ : Unit) k => g k / T) hdiag hcone
  simp only [Finset.univ_unique, sum_singleton] at hwd
  rw [hsumT, ← norm2_sq] at hwd
  -- `1/T ≤ ‖ε^p‖`, so `1/‖ε^p‖ ≤ T`
  have hn0 : 0 < norm2 (epsVec π σ γ) := Real.sqrt_pos.2 (h.sum_sq_eps_pos hγ0)
  have h1 : 1 / T ≤ norm2 (epsVec π σ γ) := by
    rw [← one_div_pow] at hwd
    exact (pow_le_pow_iff_left₀ (by positivity) hn0.le two_ne_zero).1 hwd
  exact (one_div_le hT0 hn0).1 h1

end

end QCertBench.QREJSAMP
