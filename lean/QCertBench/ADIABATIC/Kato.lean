import QCertBench.ADIABATIC.Family
import QCertBench.TORDERED.Lemmas

/-!
# ADIABATIC: comparison with Kato's adiabatic evolution

JRS07 (arXiv:quant-ph/0603175v3) §III–§IV, with `Ω = (U^A)†U` the wave operator.
* `exists_kato`, `unitary_of_solves`: the propagators and their unitarity, from `TORDERED`.
* `intertwine`: **Lemma 1**, `U^A(s)P(0) = P(s)U^A(s)`, as JRS07's sketch says: both sides solve the
  same initial value problem, using Eq. (5) (ADIA-1).
* `core_estimate`: **Eq. (11)**. Lemma 3 and the Volterra equation (10) are used in the form of one
  derivative: with `W = Q₀ Y[s] P₀`, `D = P₀ΩP₀`, `C = Q₀ΩP₀`,
  `Z = C + (i/τ) W D` has `Z' = (i/τ)(Q₀Ẏ[s]P₀ D + W P₀Ṗ[s]Q₀ C)`. Integrating this is (11), with the
  boundary term `W D` moved to the left. It is stated for a family `R` of projections, so that `R = P`
  gives `Q₀ΩP₀` and `R = 1 - P` gives `P₀ΩQ₀`: JRS07's "the same method".
-/

namespace QCertBench.ADIABATIC

open Set Matrix Filter Topology MeasureTheory QCertBench.TORDERED
open scoped Matrix.Norms.L2Operator

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _

/-! ### Propagators -/

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_extend {G : ℝ → Matrix ι ι ℂ} {T : ℝ} (hT : 0 < T)
    (hG : ContinuousOn G (Icc 0 T)) :
    Continuous fun t => G (projIcc 0 T hT.le t) :=
  hG.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc 0 T hT.le t).2

omit [Fintype ι] [DecidableEq ι] in
theorem extend_eq {G : ℝ → Matrix ι ι ℂ} {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    G (projIcc 0 T hT.le s) = G s := by
  rw [projIcc_of_mem hT.le hs]

theorem exists_kato {G : ℝ → Matrix ι ι ℂ} {T : ℝ} (hT : 0 < T) (hG : ContinuousOn G (Icc 0 T))
    (hanti : ∀ s ∈ Icc 0 T, star (G s) = -G s) :
    ∃ V : ℝ → Matrix ι ι ℂ, V 0 = 1 ∧ (∀ s ∈ Icc 0 T, HasDerivWithinAt V (G s * V s) (Icc 0 T) s) ∧
      ∀ s ∈ Icc 0 T, star (V s) * V s = 1 ∧ V s * star (V s) = 1 := by
  have hc := continuous_extend hT hG
  have hanti' : ∀ t, (G (projIcc 0 T hT.le t))ᴴ = -G (projIcc 0 T hT.le t) := fun t => by
    rw [← Matrix.star_eq_conjTranspose]
    exact hanti _ (projIcc 0 T hT.le t).2
  refine ⟨texp (fun t => G (projIcc 0 T hT.le t)) 0, texp_self hc 0, fun s hs => ?_, fun s _ => ?_⟩
  · have := (hasDerivAt_texp hc 0 s).hasDerivWithinAt (s := Icc 0 T)
    simpa only [extend_eq hT hs] using this
  · have h := star_texp_mul_texp hc hanti' 0 s
    exact ⟨h, mul_eq_one_comm.1 h⟩

theorem unitary_of_solves {G U : ℝ → Matrix ι ι ℂ} {T : ℝ} (hT : 0 < T)
    (hG : ContinuousOn G (Icc 0 T)) (hanti : ∀ s ∈ Icc 0 T, star (G s) = -G s) (hU0 : U 0 = 1)
    (hU : ∀ s ∈ Icc 0 T, HasDerivWithinAt U (G s * U s) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, star (U s) * U s = 1 ∧ U s * star (U s) = 1 := by
  have hc := continuous_extend hT hG
  have hanti' : ∀ t, (G (projIcc 0 T hT.le t))ᴴ = -G (projIcc 0 T hT.le t) := fun t => by
    rw [← Matrix.star_eq_conjTranspose]
    exact hanti _ (projIcc 0 T hT.le t).2
  have hsol : SolvesOn 0 T (fun t => G (projIcc 0 T hT.le t)) 0 U := fun t ht => by
    simpa [extend_eq hT ht] using hU t ht
  intro s hs
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  rw [eq_texp_of_solvesOn hc h0 hU0 hsol s hs]
  have h := star_texp_mul_texp hc hanti' 0 s
  exact ⟨h, mul_eq_one_comm.1 h⟩

/-- Two solutions of the same linear equation, with the same value at `0`, agree. -/
theorem eq_of_solves {G X Y : ℝ → Matrix ι ι ℂ} {T : ℝ} (hT : 0 < T)
    (hG : ContinuousOn G (Icc 0 T)) (h0 : X 0 = Y 0)
    (hX : ∀ s ∈ Icc 0 T, HasDerivWithinAt X (G s * X s) (Icc 0 T) s)
    (hY : ∀ s ∈ Icc 0 T, HasDerivWithinAt Y (G s * Y s) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, X s = Y s := by
  have hc := continuous_extend hT hG
  have hl := (lemma1 (ι := ι) _ 0 hc continuous_const (X 0)).2 0 T
  have hsolX : SolvesOn 0 T (fun t => G (projIcc 0 T hT.le t)) 0 X := fun t ht => by
    simpa [extend_eq hT ht] using hX t ht
  have hsolY : SolvesOn 0 T (fun t => G (projIcc 0 T hT.le t)) 0 Y := fun t ht => by
    simpa [extend_eq hT ht] using hY t ht
  have hmem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  intro s hs
  rw [hl X hmem rfl hsolX s hs, hl Y hmem h0.symm hsolY s hs]

/-! ### Algebra of Eq. (11) -/

theorem alg_M {M : Type*} [Ring M] (v' v y y' g : M) :
    (-(v' * g) * y + v' * y') * v + v' * y * (g * v) = v' * (y' + y * g - g * y) * v := by
  noncomm_ring

theorem alg_Omega {M : Type*} [Ring M] [Algebra ℂ M] (v' h u E : M) (κ : ℂ) :
    -(v' * (κ • h + E)) * u + v' * (κ • (h * u)) = -(v' * E * u) := by
  simp only [mul_add, add_mul, neg_add, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

theorem alg_Z {M : Type*} [Ring M] [Algebra ℂ M] (a b D W f C : M) (μ κ : ℂ) (h : μ * κ = 1) :
    -(a * D) + μ • ((b + κ • a) * D + W * (f * C)) = μ • (b * D + W * (f * C)) := by
  simp only [add_mul, smul_mul_assoc, smul_add, smul_smul, h, one_smul]
  abel

section Algebra

variable {v v' r r0 q q0 e y y' h w : Matrix ι ι ℂ} {κ : ℂ}

theorem alg_C (hvr0 : v * r0 = r * v) (hq0 : q0 * v' = v' * q) (hqr : q * r = 0) (hrr : r * r = r) :
    q0 * (-(v' * (e * r - r * e) * (v * w))) * r0 = -(v' * (q * e * r) * v * (r0 * w * r0)) := by
  have h1 : q * (e * r - r * e) = q * e * r := by
    rw [mul_sub, ← mul_assoc q r, hqr, zero_mul, sub_zero, mul_assoc]
  have h2 : q * e * r * r = q * e * r := by rw [mul_assoc, hrr]
  calc q0 * (-(v' * (e * r - r * e) * (v * w))) * r0
      = -((q0 * v') * (e * r - r * e) * (v * w) * r0) := by
        simp only [mul_assoc, neg_mul, mul_neg]
    _ = -(v' * (q * (e * r - r * e)) * (v * w) * r0) := by
        rw [hq0]
        simp only [mul_assoc]
    _ = -(v' * (q * e * r * r) * v * w * r0) := by
        rw [h1, h2]
        simp only [mul_assoc]
    _ = -(v' * (q * e * r) * (r * v) * w * r0) := by
        simp only [mul_assoc]
    _ = -(v' * (q * e * r) * (v * r0) * w * r0) := by rw [hvr0]
    _ = -(v' * (q * e * r) * v * (r0 * w * r0)) := by
        simp only [mul_assoc]

theorem alg_D (hr0v : r0 * v' = v' * r) (hvq0 : v * q0 = q * v) (hq : q = 1 - r) (hrr : r * r = r)
    (hrer : r * e * r = 0) :
    r0 * (-(v' * (e * r - r * e) * (v * w))) * r0 = v' * (r * e) * v * (q0 * w * r0) := by
  have h1 : r * (e * r - r * e) = -(r * e) := by
    rw [mul_sub, ← mul_assoc r e r, hrer, ← mul_assoc r r e, hrr, zero_sub]
  have h2 : r * e * q = r * e := by
    rw [hq, mul_sub, mul_one, hrer, sub_zero]
  calc r0 * (-(v' * (e * r - r * e) * (v * w))) * r0
      = -((r0 * v') * (e * r - r * e) * (v * w) * r0) := by
        simp only [mul_assoc, neg_mul, mul_neg]
    _ = -(v' * (r * (e * r - r * e)) * (v * w) * r0) := by
        rw [hr0v]
        simp only [mul_assoc]
    _ = v' * (r * e * q) * v * w * r0 := by
        rw [h1, h2]
        simp only [mul_assoc, neg_mul, mul_neg, neg_neg]
    _ = v' * (r * e) * (q * v) * w * r0 := by
        simp only [mul_assoc]
    _ = v' * (r * e) * (v * q0) * w * r0 := by rw [hvq0]
    _ = v' * (r * e) * v * (q0 * w * r0) := by
        simp only [mul_assoc]

theorem alg_W (hq0 : q0 * v' = v' * q) (hvr0 : v * r0 = r * v) (hq : q = 1 - r) (hrr : r * r = r)
    (hqr : q * r = 0) (hrer : r * e * r = 0) (hryr : r * y * r = 0) (hqyq : q * y * q = 0)
    (hcY : h * y - y * h = r * e - e * r) :
    q0 * (v' * (y' + y * (κ • h + (e * r - r * e)) - (κ • h + (e * r - r * e)) * y) * v) * r0 =
      v' * (q * y' * r) * v + κ • (v' * (q * e * r) * v) := by
  have hEr : (e * r - r * e) * r = e * r := by
    rw [sub_mul, mul_assoc e r r, hrr, hrer, sub_zero]
  have hqE : q * (e * r - r * e) = q * e * r := by
    rw [mul_sub, ← mul_assoc q r, hqr, zero_mul, sub_zero, mul_assoc]
  have hqy : q * y = q * y * r := by
    have e1 : (1 : Matrix ι ι ℂ) = r + q := by rw [hq]; abel
    calc q * y = q * y * (r + q) := by rw [← e1, mul_one]
      _ = q * y * r + q * y * q := by rw [mul_add]
      _ = q * y * r := by rw [hqyq, add_zero]
  have h1 : q * (y * (e * r - r * e)) * r = 0 := by
    calc q * (y * (e * r - r * e)) * r = q * y * ((e * r - r * e) * r) := by simp only [mul_assoc]
      _ = q * y * r * (e * r) := by rw [hEr, ← hqy]
      _ = q * y * (r * e * r) := by simp only [mul_assoc]
      _ = 0 := by rw [hrer, mul_zero]
  have h2 : q * ((e * r - r * e) * y) * r = 0 := by
    calc q * ((e * r - r * e) * y) * r = (q * (e * r - r * e)) * y * r := by simp only [mul_assoc]
      _ = q * e * (r * y * r) := by rw [hqE]; simp only [mul_assoc]
      _ = 0 := by rw [hryr, mul_zero]
  have h3 : q * (y * h - h * y) * r = q * e * r := by
    have e1 : y * h - h * y = e * r - r * e := by
      have := congrArg Neg.neg hcY
      rw [neg_sub, neg_sub] at this
      exact this
    rw [e1, hqE, mul_assoc (q * e) r r, hrr]
  have hmid : q * (y' + y * (κ • h + (e * r - r * e)) - (κ • h + (e * r - r * e)) * y) * r =
      q * y' * r + κ • (q * e * r) := by
    calc q * (y' + y * (κ • h + (e * r - r * e)) - (κ • h + (e * r - r * e)) * y) * r
        = q * y' * r + κ • (q * (y * h - h * y) * r) + q * (y * (e * r - r * e)) * r -
            q * ((e * r - r * e) * y) * r := by
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
          abel
      _ = q * y' * r + κ • (q * e * r) := by
          rw [h1, h2, h3, add_zero, sub_zero]
  calc q0 * (v' * (y' + y * (κ • h + (e * r - r * e)) - (κ • h + (e * r - r * e)) * y) * v) * r0
      = (q0 * v') * (y' + y * (κ • h + (e * r - r * e)) - (κ • h + (e * r - r * e)) * y) *
          (v * r0) := by simp only [mul_assoc]
    _ = v' * (q * (y' + y * (κ • h + (e * r - r * e)) - (κ • h + (e * r - r * e)) * y) * r) * v := by
        rw [hq0, hvr0]
        simp only [mul_assoc]
    _ = _ := by
        rw [hmid, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

end Algebra

/-- `‖x y z‖ ≤ ‖y‖` for `‖x‖, ‖z‖ ≤ 1`. -/
theorem norm_sandwich {x y z : Matrix ι ι ℂ} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖x * y * z‖ ≤ ‖y‖ := by
  calc ‖x * y * z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖ := norm_mul₃_le
    _ ≤ 1 * ‖y‖ * 1 := by gcongr
    _ = ‖y‖ := by ring

set_option maxHeartbeats 1000000 in
/-- **Eq. (11)** and the bound on it. `R` is a family of projections, `U` the propagator, `V` Kato's
adiabatic evolution and `Y` JRS07's `(Ṙ)~`. -/
theorem core_estimate {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    {H U V R R' Y Y' : ℝ → Matrix ι ι ℂ}
    (hU : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt U ((-(Complex.I * (τ : ℂ))) • (H s * U s)) (Icc 0 T) s)
    (hV : ∀ s ∈ Icc 0 T, HasDerivWithinAt V
      (((-(Complex.I * (τ : ℂ))) • H s + (R' s * R s - R s * R' s)) * V s) (Icc 0 T) s)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hUu : ∀ s ∈ Icc 0 T, star (U s) * U s = 1)
    (hVu : ∀ s ∈ Icc 0 T, star (V s) * V s = 1 ∧ V s * star (V s) = 1)
    (hanti : ∀ s ∈ Icc 0 T, star ((-(Complex.I * (τ : ℂ))) • H s + (R' s * R s - R s * R' s)) =
      -((-(Complex.I * (τ : ℂ))) • H s + (R' s * R s - R s * R' s)))
    (hRi : ∀ s ∈ Icc 0 T, R s * R s = R s)
    (hRn : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ 1) (hQn : ∀ s ∈ Icc 0 T, ‖1 - R s‖ ≤ 1)
    (hrer : ∀ s ∈ Icc 0 T, R s * R' s * R s = 0)
    (hint : ∀ s ∈ Icc 0 T, V s * R 0 = R s * V s)
    (hcY : ∀ s ∈ Icc 0 T, H s * Y s - Y s * H s = R s * R' s - R' s * R s)
    (hY1 : ∀ s ∈ Icc 0 T, R s * Y s * R s = 0)
    (hY2 : ∀ s ∈ Icc 0 T, (1 - R s) * Y s * (1 - R s) = 0)
    (hY' : ∀ s ∈ Icc 0 T, HasDerivWithinAt Y (Y' s) (Icc 0 T) s)
    (hRc : ContinuousOn R (Icc 0 T)) (hR'c : ContinuousOn R' (Icc 0 T))
    (hYc : ContinuousOn Y (Icc 0 T)) (hY'c : ContinuousOn Y' (Icc 0 T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖(1 - R 0) * (star (V s) * U s) * R 0‖ ≤
      (1 / τ) * (‖Y s‖ + ‖Y 0‖ +
        ∫ u in (0 : ℝ)..s, (‖(1 - R u) * Y' u * R u‖ + ‖Y u‖ * ‖R' u‖)) := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  set κ : ℂ := -(Complex.I * (τ : ℂ)) with hκ
  set r0 := R 0 with hr0
  set q0 := 1 - R 0 with hq0
  let G : ℝ → Matrix ι ι ℂ := fun s => κ • H s + (R' s * R s - R s * R' s)
  let μ : ℂ := κ⁻¹
  have hκ0 : κ ≠ 0 := by
    rw [hκ, neg_ne_zero]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hτ.ne')
  have hμκ : μ * κ = 1 := inv_mul_cancel₀ hκ0
  have hμn : ‖μ‖ = 1 / τ := by
    simp only [μ, hκ, norm_inv, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
      Real.norm_eq_abs, abs_of_pos hτ, one_div]
  have hVc : ContinuousOn V (Icc 0 T) := fun t ht => (hV t ht).continuousWithinAt
  have hUc : ContinuousOn U (Icc 0 T) := fun t ht => (hU t ht).continuousWithinAt
  have hVsc : ContinuousOn (fun t => star (V t)) (Icc 0 T) := hVc.star
  -- pointwise facts
  have hq : ∀ t ∈ Icc 0 T, (1 - R t) * R t = 0 := fun t ht => by
    rw [sub_mul, one_mul, hRi t ht, sub_self]
  have hq0v : ∀ t ∈ Icc 0 T, q0 * star (V t) = star (V t) * (1 - R t) := fun t ht => by
    have e1 : r0 * star (V t) = star (V t) * R t := by
      calc r0 * star (V t) = star (V t) * (V t * r0) * star (V t) := by
            rw [← mul_assoc (star (V t)), (hVu t ht).1, one_mul]
        _ = star (V t) * R t * (V t * star (V t)) := by
            rw [hint t ht]
            simp only [mul_assoc]
        _ = star (V t) * R t := by rw [(hVu t ht).2, mul_one]
    rw [hq0, sub_mul, one_mul, e1, mul_sub, mul_one]
  have hr0v : ∀ t ∈ Icc 0 T, r0 * star (V t) = star (V t) * R t := fun t ht => by
    calc r0 * star (V t) = star (V t) * (V t * r0) * star (V t) := by
          rw [← mul_assoc (star (V t)), (hVu t ht).1, one_mul]
      _ = star (V t) * R t * (V t * star (V t)) := by
          rw [hint t ht]
          simp only [mul_assoc]
      _ = star (V t) * R t := by rw [(hVu t ht).2, mul_one]
  have hvq0 : ∀ t ∈ Icc 0 T, V t * q0 = (1 - R t) * V t := fun t ht => by
    rw [hq0, mul_sub, mul_one, hint t ht, sub_mul, one_mul]
  have hUw : ∀ t ∈ Icc 0 T, U t = V t * (star (V t) * U t) := fun t ht => by
    rw [← mul_assoc, (hVu t ht).2, one_mul]
  -- derivatives
  have hVs : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => star (V t)) (-(star (V t) * G t)) (Icc 0 T) t :=
    fun t ht => (hV t ht).star.congr_deriv (by rw [star_mul, hanti t ht, mul_neg])
  have hΩ : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => star (V t) * U t)
      (-(star (V t) * (R' t * R t - R t * R' t) * U t)) (Icc 0 T) t := fun t ht =>
    ((hVs t ht).fun_mul (hU t ht)).congr_deriv (alg_Omega _ _ _ _ _)
  let a : ℝ → Matrix ι ι ℂ := fun t => star (V t) * ((1 - R t) * R' t * R t) * V t
  let b : ℝ → Matrix ι ι ℂ := fun t => star (V t) * ((1 - R t) * Y' t * R t) * V t
  let f : ℝ → Matrix ι ι ℂ := fun t => star (V t) * (R t * R' t) * V t
  let C : ℝ → Matrix ι ι ℂ := fun t => q0 * (star (V t) * U t) * r0
  let D : ℝ → Matrix ι ι ℂ := fun t => r0 * (star (V t) * U t) * r0
  let W : ℝ → Matrix ι ι ℂ := fun t => q0 * (star (V t) * Y t * V t) * r0
  have hC : ∀ t ∈ Icc 0 T, HasDerivWithinAt C (-(a t * D t)) (Icc 0 T) t := fun t ht =>
    (((hΩ t ht).const_mul q0).mul_const r0).congr_deriv (by
      conv_lhs => rw [hUw t ht]
      exact alg_C (hint t ht) (hq0v t ht) (hq t ht) (hRi t ht))
  have hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt D (f t * C t) (Icc 0 T) t := fun t ht =>
    (((hΩ t ht).const_mul r0).mul_const r0).congr_deriv (by
      conv_lhs => rw [hUw t ht]
      exact alg_D (hr0v t ht) (hvq0 t ht) rfl (hRi t ht) (hrer t ht))
  have hM : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => star (V t) * Y t * V t)
      (star (V t) * (Y' t + Y t * G t - G t * Y t) * V t) (Icc 0 T) t := fun t ht =>
    (((hVs t ht).fun_mul (hY' t ht)).fun_mul (hV t ht)).congr_deriv (alg_M _ _ _ _ _)
  have hW : ∀ t ∈ Icc 0 T, HasDerivWithinAt W (b t + κ • a t) (Icc 0 T) t := fun t ht =>
    (((hM t ht).const_mul q0).mul_const r0).congr_deriv
      (alg_W (hq0v t ht) (hint t ht) rfl (hRi t ht) (hq t ht) (hrer t ht) (hY1 t ht) (hY2 t ht)
        (hcY t ht))
  let z : ℝ → Matrix ι ι ℂ := fun t => μ • (b t * D t + W t * (f t * C t))
  let Z : ℝ → Matrix ι ι ℂ := fun t => C t + μ • (W t * D t)
  have hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (z t) (Icc 0 T) t := fun t ht =>
    ((hC t ht).add (((hW t ht).fun_mul (hD t ht)).const_smul μ)).congr_deriv
      (alg_Z _ _ _ _ _ _ _ _ hμκ)
  -- norms
  have hVn : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ 1 := fun t ht =>
    HYBRID.norm_le_one_of_mem_unitaryGroup (mem_unitaryGroup_iff'.2 (hVu t ht).1)
  have hVsn : ∀ t ∈ Icc 0 T, ‖star (V t)‖ ≤ 1 := fun t ht =>
    HYBRID.norm_le_one_of_mem_unitaryGroup (mem_unitaryGroup_iff'.2 (by
      rw [star_star]
      exact (hVu t ht).2))
  have hUn : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ 1 := fun t ht =>
    HYBRID.norm_le_one_of_mem_unitaryGroup (mem_unitaryGroup_iff'.2 (hUu t ht))
  have hΩn : ∀ t ∈ Icc 0 T, ‖star (V t) * U t‖ ≤ 1 := fun t ht =>
    (norm_mul_le _ _).trans (by
      have := hVsn t ht
      have := hUn t ht
      have := norm_nonneg (U t)
      have := norm_nonneg (star (V t))
      nlinarith)
  have hr0n : ‖r0‖ ≤ 1 := hRn 0 h00
  have hq0n : ‖q0‖ ≤ 1 := hQn 0 h00
  have hCn : ∀ t ∈ Icc 0 T, ‖C t‖ ≤ 1 := fun t ht => (norm_sandwich hq0n hr0n).trans (hΩn t ht)
  have hDn : ∀ t ∈ Icc 0 T, ‖D t‖ ≤ 1 := fun t ht => (norm_sandwich hr0n hr0n).trans (hΩn t ht)
  have hWn : ∀ t ∈ Icc 0 T, ‖W t‖ ≤ ‖Y t‖ := fun t ht =>
    (norm_sandwich hq0n hr0n).trans (norm_sandwich (hVsn t ht) (hVn t ht))
  have hbn : ∀ t ∈ Icc 0 T, ‖b t‖ ≤ ‖(1 - R t) * Y' t * R t‖ := fun t ht =>
    norm_sandwich (hVsn t ht) (hVn t ht)
  have hfn : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ ‖R' t‖ := fun t ht =>
    (norm_sandwich (hVsn t ht) (hVn t ht)).trans ((norm_mul_le _ _).trans (by
      have := hRn t ht
      have := norm_nonneg (R' t)
      have := norm_nonneg (R t)
      nlinarith))
  let F : ℝ → ℝ := fun u => ‖(1 - R u) * Y' u * R u‖ + ‖Y u‖ * ‖R' u‖
  have hzn : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ (1 / τ) * F t := fun t ht => by
    have h1 : ‖b t * D t + W t * (f t * C t)‖ ≤ F t := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖b t * D t‖ ≤ ‖b t‖ * ‖D t‖ := norm_mul_le _ _
          _ ≤ ‖(1 - R t) * Y' t * R t‖ * 1 := by
              gcongr
              · exact hbn t ht
              · exact hDn t ht
          _ = _ := mul_one _
      · calc ‖W t * (f t * C t)‖ ≤ ‖W t‖ * (‖f t‖ * ‖C t‖) :=
              (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
          _ ≤ ‖Y t‖ * (‖R' t‖ * 1) := by
              gcongr
              · exact hWn t ht
              · exact hfn t ht
              · exact hCn t ht
          _ = _ := by rw [mul_one]
    rw [norm_smul, hμn]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- continuity
  have hFc : ContinuousOn F (Icc 0 T) :=
    ((((continuousOn_const.sub hRc).mul hY'c).mul hRc).norm).add (hYc.norm.mul hR'c.norm)
  have hQc : ContinuousOn (fun t => 1 - R t) (Icc 0 T) := continuousOn_const.sub hRc
  have hΩc : ContinuousOn (fun t => star (V t) * U t) (Icc 0 T) := hVsc.mul hUc
  have hCc : ContinuousOn C (Icc 0 T) := (continuousOn_const.mul hΩc).mul continuousOn_const
  have hDc : ContinuousOn D (Icc 0 T) := (continuousOn_const.mul hΩc).mul continuousOn_const
  have hWc : ContinuousOn W (Icc 0 T) :=
    (continuousOn_const.mul ((hVsc.mul hYc).mul hVc)).mul continuousOn_const
  have hbc : ContinuousOn b (Icc 0 T) := (hVsc.mul ((hQc.mul hY'c).mul hRc)).mul hVc
  have hfc : ContinuousOn f (Icc 0 T) := (hVsc.mul (hRc.mul hR'c)).mul hVc
  have hzc : ContinuousOn z (Icc 0 T) :=
    ((hbc.mul hDc).add (hWc.mul (hfc.mul hCc))).const_smul μ
  have hZc : ContinuousOn Z (Icc 0 T) := hCc.add ((hWc.mul hDc).const_smul μ)
  -- the fundamental theorem on `[0, s]`
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hFTC : ∫ u in (0 : ℝ)..s, z u = Z s - Z 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hZc.mono hsub) ?_
      ((hzc.mono hsub).intervalIntegrable_of_Icc hs.1)
    intro x hx
    have hx' : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le.trans hs.2⟩
    exact (hZ x hx').hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le hs.2))
  have hFi : IntervalIntegrable F volume 0 s := (hFc.mono hsub).intervalIntegrable_of_Icc hs.1
  have hint' : ‖Z s - Z 0‖ ≤ (1 / τ) * ∫ u in (0 : ℝ)..s, F u := by
    rw [← hFTC, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ (hFi.const_mul _)
    exact Eventually.of_forall fun u hu => hzn u (hsub (Ioc_subset_Icc_self hu))
  -- the boundary terms
  have hbd : ∀ t ∈ Icc 0 T, ‖μ • (W t * D t)‖ ≤ (1 / τ) * ‖Y t‖ := fun t ht => by
    rw [norm_smul, hμn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖W t * D t‖ ≤ ‖W t‖ * ‖D t‖ := norm_mul_le _ _
      _ ≤ ‖Y t‖ * 1 := by
          gcongr
          · exact hWn t ht
          · exact hDn t ht
      _ = ‖Y t‖ := mul_one _
  have hC0 : C 0 = 0 := by
    simp only [C, hV0, hU0, star_one, mul_one]
    rw [hq0, hr0, hq 0 h00]
  have hZ0 : ‖Z 0‖ ≤ (1 / τ) * ‖Y 0‖ := by
    simp only [Z, hC0, zero_add]
    exact hbd 0 h00
  have hfinal : C s = (Z s - Z 0) + Z 0 - μ • (W s * D s) := by
    simp only [Z]
    abel
  have hgoal : ‖C s‖ ≤ (1 / τ) * (‖Y s‖ + ‖Y 0‖ + ∫ u in (0 : ℝ)..s, F u) := by
    rw [hfinal]
    calc ‖(Z s - Z 0) + Z 0 - μ • (W s * D s)‖
        ≤ ‖Z s - Z 0‖ + ‖Z 0‖ + ‖μ • (W s * D s)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (1 / τ) * (∫ u in (0 : ℝ)..s, F u) + (1 / τ) * ‖Y 0‖ + (1 / τ) * ‖Y s‖ :=
          add_le_add (add_le_add hint' hZ0) (hbd s hs)
      _ = _ := by ring
  exact hgoal

end QCertBench.ADIABATIC
