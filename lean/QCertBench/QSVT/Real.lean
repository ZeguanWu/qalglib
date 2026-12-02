import QCertBench.QSVT.Theorem17
import QCertBench.QSPREAL.Cor10
import QCertBench.CIRCUIT.Gates

/-!
# QSVT: parity, and Corollary 18

* `parityOfAchieves`: `P` related to some `Φ` by (14) is an odd or an even function (derivation D3), so
  `P^{(SV)}` is an instance of Definition 16.
* `achieves_neg`: "`−Φ` gives rise to `P*`" (GSLW, proof of Corollary 18).
* `averaged_apply`: the right side of (33) is `(Π'U_ΦΠ + Π'U_{−Φ}Π)/2`.
* `corollary18`: GSLW Corollary 18, by Corollary 10 and Theorem 17, on the source's route.
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace TensorProduct
open QCertBench.QSPREAL QCertBench.QSPCHAR QCertBench.CIRCUIT Polynomial

noncomputable section

set_option linter.unusedSectionVars false

/-! ### Parity -/

/-- `R(−x) = −σ_zR(x)σ_z`, through the product (14): each entry at `−x` is the entry at `x` times
`(−1)^n`, and also `−1` off the diagonal. -/
theorem rp_neg_arg (L : List ℝ) (x : ℝ) :
    rp L (-x) 0 0 = (-1) ^ L.length * rp L x 0 0 ∧
    rp L (-x) 1 0 = -((-1) ^ L.length * rp L x 1 0) ∧
    rp L (-x) 0 1 = -((-1) ^ L.length * rp L x 0 1) ∧
    rp L (-x) 1 1 = (-1) ^ L.length * rp L x 1 1 := by
  induction L with
  | nil => simp [rp]
  | cons φ L ih =>
    obtain ⟨h00, h10, h01, h11⟩ := ih
    have hs : (-x) ^ 2 = x ^ 2 := neg_sq x
    simp only [rp_cons, phase_R_mul_zero, phase_R_mul_one, hs, h00, h10, h01, h11,
      List.length_cons, pow_succ]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- `P(−x) = (−1)^n P(x)` on `[−1, 1]` by (14), so everywhere (derivation D3). -/
theorem achieves_parity {n : ℕ} {Φ : Fin n → ℝ} {P : ℂ[X]} (hA : Achieves Φ P) (x : ℝ) :
    polyFun P (-x) = (-1) ^ n * polyFun P x := by
  have hI : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      P.eval ((-y : ℝ) : ℂ) = (-1) ^ n * P.eval (y : ℂ) := by
    intro y hy
    have hy' : -y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [← hA y hy, ← hA (-y) hy', reflProd_eq_rp, reflProd_eq_rp, (rp_neg_arg _ y).1]
    simp
  have hpoly : P.comp (-X) = C ((-1) ^ n) * P := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono ?_ ((Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).image
      (Complex.ofReal_injective.injOn))
    rintro _ ⟨y, hy, rfl⟩
    have := hI y hy
    simpa using this
  have := congrArg (Polynomial.eval (x : ℂ)) hpoly
  simpa [polyFun] using this

/-- **`P^{(SV)}` is an instance of Definition 16.** -/
theorem parityOfAchieves : ParityOfAchieves := by
  intro n Φ P hA
  refine ⟨fun hn x => ?_, fun hn x => ?_⟩
  · rw [achieves_parity hA x, hn.neg_one_pow]; ring
  · rw [achieves_parity hA x, hn.neg_one_pow]; ring

/-! ### `−Φ` gives `P*` -/

/-- Entrywise, the product (14) with `−Φ` is the conjugate of the product with `Φ`. -/
theorem rp_neg_phases_rows (L : List ℝ) (x : ℝ) :
    (∀ j, rp (L.map fun φ => -φ) x 0 j = (starRingEnd ℂ) (rp L x 0 j)) ∧
    (∀ j, rp (L.map fun φ => -φ) x 1 j = (starRingEnd ℂ) (rp L x 1 j)) := by
  induction L with
  | nil =>
    simp only [List.map_nil, rp, List.prod_nil]
    constructor <;> intro j <;> (rw [Matrix.one_apply]; split_ifs <;> simp)
  | cons φ L ih =>
    have hexp : ∀ a : ℝ, (starRingEnd ℂ) (Complex.exp ((a : ℂ) * Complex.I)) =
        Complex.exp (-((a : ℂ) * Complex.I)) := by
      intro a
      rw [← Complex.exp_conj]
      simp
    have hexp' : ∀ a : ℝ, (starRingEnd ℂ) (Complex.exp (-((a : ℂ) * Complex.I))) =
        Complex.exp ((a : ℂ) * Complex.I) := by
      intro a
      rw [← Complex.exp_conj]
      simp
    rw [List.map_cons]
    constructor <;> intro j
    · rw [rp_cons, rp_cons, phase_R_mul_zero, phase_R_mul_zero, map_mul, map_add, map_mul, map_mul,
        hexp, Complex.conj_ofReal, Complex.conj_ofReal, ih.1, ih.2]
      push_cast
      rw [neg_mul]
    · rw [rp_cons, rp_cons, phase_R_mul_one, phase_R_mul_one, map_mul, map_sub, map_mul, map_mul,
        hexp', Complex.conj_ofReal, Complex.conj_ofReal, ih.1, ih.2]
      push_cast
      rw [neg_mul, neg_neg]

theorem rp_neg_phases (L : List ℝ) (x : ℝ) (j : Fin 2) :
    rp (L.map fun φ => -φ) x 0 j = (starRingEnd ℂ) (rp L x 0 j) :=
  (rp_neg_phases_rows L x).1 j

/-- `P*` at a real point is the conjugate of `P`. -/
theorem conjPoly_eval (P : ℂ[X]) (x : ℝ) :
    (conjPoly P).eval (x : ℂ) = (starRingEnd ℂ) (P.eval (x : ℂ)) := by
  have := Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (x : ℂ)
  rwa [Complex.conj_ofReal] at this

/-- "`−Φ` gives rise to `P*` in Corollary 8 as can be seen from equation (14)." -/
theorem achieves_neg {n : ℕ} {Φ : Fin n → ℝ} {P : ℂ[X]} (hA : Achieves Φ P) :
    Achieves (fun j => -Φ j) (conjPoly P) := by
  intro x hx
  rw [conjPoly_eval, ← hA x hx, reflProd_eq_rp, reflProd_eq_rp, ← rp_neg_phases, List.map_ofFn]
  rfl

/-- `P_ℜ = (P + P*)/2` as functions on `ℝ`. -/
theorem realPolyFun_eq {Pt : ℝ[X]} {P : ℂ[X]} (h : IsRePart Pt P) (x : ℝ) :
    realPolyFun Pt x = (1 / 2 : ℂ) * (polyFun P x + polyFun (conjPoly P) x) := by
  have h1 := isRePart_eval h x
  simp only [realPolyFun, polyFun, conjPoly_eval]
  rw [h1, Complex.add_conj]
  push_cast
  ring

/-! ### The right side of (33) -/

theorem ketPlus_apply (b : Fin 2) : ketPlus ![b] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [ketPlus, act_ket]
  fin_cases b <;> simp [Gate.mat, op1, hadamardMat]

theorem act_proj_apply {m : ℕ} (a : Qubits m) (v : State m) : act (proj a) v = v a • ket a := by
  ext y
  rw [act_apply]
  simp only [proj, Matrix.single_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : y = a
  · subst h; simp
  · have h' : ¬ a = y := Ne.symm h
    simp [h, h']

/-- `⟨+|b⟩⟨b|+⟩ = 1/2`. -/
theorem plus_proj_plus (b : Fin 2) : ⟪ketPlus, act (proj ![b]) ketPlus⟫_ℂ = 1 / 2 := by
  rw [act_proj_apply, inner_smul_right, ket, EuclideanSpace.inner_single_right, ketPlus_apply]
  simp only [one_mul, map_inv₀, Complex.conj_ofReal]
  exact inv_sqrt_two_mul_self

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **The averaging.** `(⟨+| ⊗ Π')(|0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B)(|+⟩ ⊗ Π) = (Π'AΠ + Π'BΠ)/2`. -/
theorem bra_select_ket (A B Pi Pi' : E →L[ℂ] E) (w : E) :
    plusBraTensor Pi' (selectOp A B (plusKetTensor Pi w)) =
      (1 / 2 : ℂ) • (Pi' (A (Pi w)) + Pi' (B (Pi w))) := by
  simp only [plusKetTensor, selectOp, plusBraTensor, LinearMap.comp_apply, LinearMap.add_apply,
    TensorProduct.mk_apply, TensorProduct.map_tmul, map_add, TensorProduct.lid_tmul,
    LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, innerₛₗ_apply_apply, plus_proj_plus, smul_add]

/-- The right side of (33). -/
theorem averaged_apply (U Pi Pit Pi' : E →L[ℂ] E) {n : ℕ} (Φ : Fin n → ℝ) (w : E) :
    averaged U Pi Pit Pi' Φ w =
      (1 / 2 : ℂ) • ((Pi' * Uphi U Pi Pit Φ * Pi) w + (Pi' * Uphi U Pi Pit (fun j => -Φ j) * Pi) w) := by
  exact bra_select_ket _ _ _ _ w

variable {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}

theorem svOdd_congr_half {f g h : ℝ → ℂ} (hf : ∀ x, f x = (1 / 2 : ℂ) * (g x + h x)) (x : E) :
    svOdd f d dt ς ψ ψt x =
      (1 / 2 : ℂ) • (svOdd g d dt ς ψ ψt x + svOdd h d dt ς ψ ψt x) := by
  simp only [svOdd_apply, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf]
  module

theorem svEven_congr_half {f g h : ℝ → ℂ} (hf : ∀ x, f x = (1 / 2 : ℂ) * (g x + h x)) (x : E) :
    svEven f d ς ψ x = (1 / 2 : ℂ) • (svEven g d ς ψ x + svEven h d ς ψ x) := by
  simp only [svEven_apply, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf]
  module

/-- `Φ` from `P` by (14): Corollary 18's identity for the given `Φ`, in the form with `deg ≤ n` that the
source's later uses need. -/
theorem corollary18_of_achieves {n : ℕ} {Pt : ℝ[X]} {P : ℂ[X]} {Φ : Fin n → ℝ}
    (hre : IsRePart Pt P) (hA : Achieves Φ P) {U Pi Pit : E →L[ℂ] E}
    (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) :
    (Odd n → (svOdd (realPolyFun Pt) d dt ς ψ ψt : E →ₗ[ℂ] E) = averaged U Pi Pit Pit Φ) ∧
    (Even n → (svEven (realPolyFun Pt) d ς ψ : E →ₗ[ℂ] E) = averaged U Pi Pit Pi Φ) := by
  have hA' := achieves_neg hA
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · refine LinearMap.ext fun w => ?_
    rw [averaged_apply, ContinuousLinearMap.coe_coe, svOdd_congr_half (realPolyFun_eq hre),
      theorem17_odd hU hP hPt h hA hn, theorem17_odd hU hP hPt h hA' hn]
  · refine LinearMap.ext fun w => ?_
    rw [averaged_apply, ContinuousLinearMap.coe_coe, svEven_congr_half (realPolyFun_eq hre),
      theorem17_even hU hP hPt h hA hn, theorem17_even hU hP hPt h hA' hn]

/-- **GSLW Corollary 18.** -/
theorem corollary18 : Corollary18.{u} := by
  intro n hn Pt hdeg hpar hbd
  obtain ⟨P, hre, -, Φ, hA⟩ := QSPREAL.corollary10 n hn Pt hdeg hpar hbd
  exact ⟨Φ, fun E _ _ _ U Pi Pit hU hP hPt d dt ς ψ ψt h =>
    corollary18_of_achieves hre hA hU hP hPt h⟩

end

end QCertBench.QSVT
