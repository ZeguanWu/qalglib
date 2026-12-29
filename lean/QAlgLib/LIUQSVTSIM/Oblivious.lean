import QAlgLib.LIUQSVTSIM.Robust
import QAlgLib.EXACTAMP.Amplify
import QAlgLib.QSPREAL.Cheb

/-!
# LIUQSVTSIM: robust oblivious amplitude amplification (GSLW Theorem 28)

GSLW (arXiv:1806.01838v1) Theorem 28, pp. 27–28 (the proof of Theorem 58 calls it "Corollary 28"). Let
`n` be odd, `W : img Π → img Π̃` an isometry, written here as an operator on the whole space with
`Π̃W = W = WΠ` and `‖Wx‖ = ‖Πx‖`, and let `‖sin(π/(2n)) W − Π̃UΠ‖ ≤ ε`. Then some unitary `Ũ` has
`‖W − Π̃ŨΠ‖ ≤ 2nε`.

The printed proof:
* `Ũ` is `U_Φ` with the phases of Lemma 9, so that `Π̃U_ΦΠ = T_n^{(SV)}(Π̃UΠ)` (Theorem 17), up to the
  sign of `T_n(sin(π/(2n))) = cos((n − 1)π/2)`;
* for `n = 1` or `ε > 1/3` take `Ũ = U`;
* otherwise Lemma 23 for `A = sin(π/(2n))W`, `Ã = Π̃UΠ`: `‖(A + Ã)/2‖² ≤ 4/9`, the sum in its hypothesis
  is at most `7/9`, and `√(2/(1 − 4/9)) < 2`.

Lemma 23 needs `A + Ã ≠ 0`. In the other case `2 sin(π/(2n)) ≤ ε` or `W = 0`, and the bound is trivial.

`amplify_three` is the case `n = 3` that Theorem 58 uses. There `Ũ = U e^{i(π/2)(2Π−I)} U†
e^{i(π/2)(2Π̃−I)} U`: the first phase of Lemma 9 is `−π`, which is the sign `−1`.
-/

namespace QAlgLib.LIUQSVTSIM

open Polynomial QAlgLib.QSVT
open QAlgLib.QSPREAL (Achieves chebPhases lemma9)

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {U Pi Pit W : E →L[ℂ] E}

/-- For an isometry `W : img Π → img Π̃`, all singular values of `cW` are `c`: `f^{(SV)}(cW) = f(c)W`. -/
theorem svOdd_smul_isometry (hP : IsStarProjection Pi) (hW : ∀ x, ‖W x‖ = ‖Pi x‖) {c : ℝ}
    (hc : 0 < c) {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}
    (h : IsSVD Pi Pit ((c : ℂ) • W) d dt ς ψ ψt) (f : ℝ → ℂ) :
    svOdd f d dt ς ψ ψt = f c • W := by
  have hς : ∀ i ∈ Finset.range (min d dt), ς i = c := by
    intro i hi
    have hi' : i < d := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)
    have h1 : ‖((c : ℂ) • W) (ψ i)‖ = ς i := by rw [h.A_ψ hi', norm_smul_ψt h i]
    rw [← h1]
    show ‖(c : ℂ) • W (ψ i)‖ = c
    rw [norm_smul, hW, h.fix hP hi', h.norm_ψ hi', mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hsum : W = ∑ i ∈ Finset.range (min d dt), InnerProductSpace.rankOne ℂ (ψt i) (ψ i) := by
    have h2 : (c : ℂ) • W =
        (c : ℂ) • ∑ i ∈ Finset.range (min d dt), InnerProductSpace.rankOne ℂ (ψt i) (ψ i) := by
      rw [h.A_eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [hς i hi]
    have h3 := congrArg (fun T => (c : ℂ)⁻¹ • T) h2
    simpa only [smul_smul, inv_mul_cancel₀ hcc, one_smul] using h3
  conv_rhs => rw [hsum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hς i hi]

theorem norm_isometry_le (hP : IsStarProjection Pi) (hW : ∀ x, ‖W x‖ = ‖Pi x‖) : ‖W‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [hW, one_mul]
    exact norm_proj_le hP x

theorem norm_proj_mul_mul_le (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (hU : U ∈ unitary (E →L[ℂ] E)) : ‖Pit * U * Pi‖ ≤ 1 :=
  SVROBUST.norm_mul_le_one
    (SVROBUST.norm_mul_le_one hPt.norm_le (SVROBUST.norm_le_one_of_mem_unitary hU)) hP.norm_le

/-- **The main case of GSLW's proof of Theorem 28**, for any `P` achieved by phases `Φ` and any
`c ≤ 1/2` in place of `sin(π/(2n))`. -/
theorem norm_sub_le_of_achieves {n : ℕ} {Φ : Fin n → ℝ} {P : ℂ[X]} (hA : Achieves Φ P) (hn : Odd n)
    (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (hWP : W * Pi = W) (hPW : Pit * W = W) (hW : ∀ x, ‖W x‖ = ‖Pi x‖) {c ε : ℝ} (hc0 : 0 < c)
    (hc : c ≤ 1 / 2) (hε : ε ≤ 1 / 3) (h : ‖(c : ℂ) • W - Pit * U * Pi‖ ≤ ε)
    (h0 : (c : ℂ) • W + Pit * U * Pi ≠ 0) :
    ‖P.eval (c : ℂ) • W - Pit * Uphi U Pi Pit Φ * Pi‖ ≤ 2 * n * ε := by
  obtain ⟨d, dt, ς, ψ, ψt, hS⟩ := exists_svd Pi Pit ((c : ℂ) • W) hP hPt
    (by rw [smul_mul_assoc, hWP]) (by rw [mul_smul_comm, hPW])
  obtain ⟨d', dt', ς', ψ', ψt', hS'⟩ := exists_svd Pi Pit (Pit * U * Pi) hP hPt
    (by rw [mul_assoc, hP.isIdempotentElem.eq])
    (by rw [← mul_assoc, ← mul_assoc, hPt.isIdempotentElem.eq])
  have hs : ‖(1 / 2 : ℂ) • ((c : ℂ) • W + Pit * U * Pi)‖ ≤ 2 / 3 := by
    have e : (1 / 2 : ℂ) • ((c : ℂ) • W + Pit * U * Pi) =
        (c : ℂ) • W - (1 / 2 : ℂ) • ((c : ℂ) • W - Pit * U * Pi) := by module
    have h1 : ‖(c : ℂ) • W‖ ≤ 1 / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      nlinarith [norm_isometry_le hP hW, norm_nonneg W]
    have h2 : ‖(1 / 2 : ℂ) • ((c : ℂ) • W - Pit * U * Pi)‖ ≤ 1 / 6 := by
      rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith
    rw [e]
    linarith [norm_sub_le ((c : ℂ) • W) ((1 / 2 : ℂ) • ((c : ℂ) • W - Pit * U * Pi))]
  have hs0 := norm_nonneg ((1 / 2 : ℂ) • ((c : ℂ) • W + Pit * U * Pi))
  have h23 := (lemma23_of_achieves hA hP hPt h0 (by linarith) (by nlinarith) hS hS').1 hn
  rw [svOdd_smul_isometry hP hW hc0 hS, theorem17_odd hU hP hPt hS' hA hn] at h23
  refine h23.trans ?_
  have hsq : √(2 / (1 - ‖(1 / 2 : ℂ) • ((c : ℂ) • W + Pit * U * Pi)‖ ^ 2)) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by nlinarith)]
    nlinarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h
  calc (n : ℝ) * (√(2 / (1 - ‖(1 / 2 : ℂ) • ((c : ℂ) • W + Pit * U * Pi)‖ ^ 2)) *
        ‖(c : ℂ) • W - Pit * U * Pi‖) ≤ n * (2 * ε) := by gcongr
    _ = 2 * n * ε := by ring

/-! ### The Chebyshev polynomial at `sin(π/(2n))` -/

/-- GSLW Lemma 9 as `Achieves`. -/
theorem achieves_chebyshev (n : ℕ) (hn : 1 ≤ n) :
    Achieves (chebPhases n) ((Chebyshev.T ℝ (n : ℤ)).map Complex.ofRealHom) := by
  intro x hx
  rw [lemma9 n hn x hx, eval_map, ← Complex.ofRealHom_eq_coe, ← eval₂_at_apply]
  rfl

/-- `T_n(sin(π/(2n))) = cos((n − 1)π/2)`, for `n = 2k + 1`. -/
theorem chebyshev_at_sin (k : ℕ) :
    ((Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).map Complex.ofRealHom).eval
      ((Real.sin (Real.pi / (2 * (2 * k + 1 : ℕ))) : ℝ) : ℂ) = (-1) ^ k := by
  have h1 : (Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval
      (Real.sin (Real.pi / (2 * (2 * k + 1 : ℕ)))) = (-1) ^ k := by
    have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [← Real.cos_pi_div_two_sub, Chebyshev.T_real_cos, ← Real.cos_nat_mul_pi]
    congr 1
    push_cast
    field_simp
    ring
  rw [← Complex.ofRealHom_eq_coe, eval_map, eval₂_at_apply, h1]
  simp

/-! ### Theorem 28 -/

theorem smul_mem_unitary_of_sign {V : E →L[ℂ] E} (hV : V ∈ unitary (E →L[ℂ] E)) (k : ℕ) :
    ((-1 : ℂ) ^ k) • V ∈ unitary (E →L[ℂ] E) := by
  rcases Nat.even_or_odd k with hk | hk
  · rwa [hk.neg_one_pow, one_smul]
  · rw [hk.neg_one_pow, neg_smul, one_smul, Unitary.mem_iff, star_neg, neg_mul_neg, neg_mul_neg]
    exact Unitary.mem_iff.1 hV

theorem Uphi_mem_unitary (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) {n : ℕ} (Φ : Fin n → ℝ) :
    Uphi U Pi Pit Φ ∈ unitary (E →L[ℂ] E) := by
  rw [Uphi_eq_alt]
  generalize List.ofFn Φ = L
  induction L with
  | nil =>
    rw [alt_nil]
    exact one_mem _
  | cons φ L ih =>
    by_cases hL : Even L.length
    · rw [alt_cons_even _ _ _ _ hL]
      exact mul_mem (mul_mem (EXACTAMP.phaseOp_mem_unitary hPt φ) hU) ih
    · rw [alt_cons_odd _ _ _ _ hL]
      exact mul_mem (mul_mem (EXACTAMP.phaseOp_mem_unitary hP φ) (Unitary.star_mem hU)) ih

/-- **GSLW Theorem 28 for `n = 2k + 1 ≥ 3` and `ε ≤ 1/3`**, with the unitary of the proof: `±U_Φ` for
the phases `Φ` of Lemma 9. -/
theorem theorem28_of_le {k : ℕ} (hk : 1 ≤ k) (hU : U ∈ unitary (E →L[ℂ] E))
    (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit) (hWP : W * Pi = W) (hPW : Pit * W = W)
    (hW : ∀ x, ‖W x‖ = ‖Pi x‖) {ε : ℝ} (hε : ε ≤ 1 / 3)
    (h : ‖((Real.sin (Real.pi / (2 * (2 * k + 1 : ℕ))) : ℝ) : ℂ) • W - Pit * U * Pi‖ ≤ ε) :
    ‖W - Pit * ((-1 : ℂ) ^ k • Uphi U Pi Pit (chebPhases (2 * k + 1))) * Pi‖ ≤
      2 * (2 * k + 1 : ℕ) * ε := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.sin (Real.pi / (2 * (2 * k + 1 : ℕ))) := ⟨_, rfl⟩
  have hTc := chebyshev_at_sin k
  rw [← hcdef] at h hTc
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
  have hN3 : (3 : ℝ) ≤ (2 * k + 1 : ℕ) := by
    push_cast
    linarith
  have hpi := Real.pi_pos
  have hx0 : 0 < Real.pi / (2 * (2 * k + 1 : ℕ)) := by positivity
  have hx1 : Real.pi / (2 * (2 * k + 1 : ℕ)) ≤ Real.pi / 6 :=
    div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  -- `1/n ≤ c ≤ 1/2`
  have hc1 : 1 / ((2 * k + 1 : ℕ) : ℝ) ≤ c := by
    have h1 := Real.mul_le_sin hx0.le (by linarith)
    rw [← hcdef] at h1
    refine le_of_eq_of_le ?_ h1
    field_simp
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc1
  have hc2 : c ≤ 1 / 2 := by
    rw [hcdef, ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx1
  have hsg : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hV := smul_mem_unitary_of_sign (Uphi_mem_unitary hU hP hPt (chebPhases (2 * k + 1))) k
  by_cases h0 : (c : ℂ) • W + Pit * U * Pi = 0
  · -- the degenerate case
    have h2 : ‖((2 * c : ℝ) : ℂ) • W‖ ≤ ε := by
      have e : ((2 * c : ℝ) : ℂ) • W =
          ((c : ℂ) • W - Pit * U * Pi) + ((c : ℂ) • W + Pit * U * Pi) := by
        push_cast
        module
      rwa [e, h0, add_zero]
    by_cases hW0 : ∃ x, Pi x ≠ 0
    · obtain ⟨x, hx⟩ := hW0
      have hW1 : 1 ≤ ‖W‖ := by
        have h3 := W.le_opNorm (Pi x)
        rw [hW, proj_proj hP] at h3
        exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hx)).mp h3
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
      have h4 : 2 * c ≤ ε := by nlinarith
      have h5 : 1 ≤ (2 * k + 1 : ℕ) * c := by rwa [div_le_iff₀' hN] at hc1
      have h6 := norm_isometry_le hP hW
      have h7 := norm_proj_mul_mul_le hP hPt hV
      have h8 := norm_sub_le W
        (Pit * ((-1 : ℂ) ^ k • Uphi U Pi Pit (chebPhases (2 * k + 1))) * Pi)
      have h9 : ((2 * k + 1 : ℕ) : ℝ) * (2 * c) ≤ (2 * k + 1 : ℕ) * ε :=
        mul_le_mul_of_nonneg_left h4 hN.le
      nlinarith
    · have hPi : Pi = 0 := by
        ext x
        exact not_not.mp (not_exists.mp hW0 x)
      have hW' : W = 0 := by rw [← hWP, hPi, mul_zero]
      rw [hW', hPi, mul_zero, sub_zero, norm_zero]
      positivity
  · have h3 := norm_sub_le_of_achieves (achieves_chebyshev (2 * k + 1) (by omega))
      (odd_two_mul_add_one k) hU hP hPt hWP hPW hW hc0 hc2 hε h h0
    rw [hTc] at h3
    have e : W - Pit * ((-1 : ℂ) ^ k • Uphi U Pi Pit (chebPhases (2 * k + 1))) * Pi =
        (-1 : ℂ) ^ k •
          ((-1 : ℂ) ^ k • W - Pit * Uphi U Pi Pit (chebPhases (2 * k + 1)) * Pi) := by
      rw [smul_sub, smul_smul, hsg, one_smul, mul_smul_comm, smul_mul_assoc]
    rw [e, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact h3

/-- **GSLW Theorem 28.** -/
theorem theorem28 {n : ℕ} (hn : Odd n) (hU : U ∈ unitary (E →L[ℂ] E))
    (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit) (hWP : W * Pi = W) (hPW : Pit * W = W)
    (hW : ∀ x, ‖W x‖ = ‖Pi x‖) {ε : ℝ}
    (h : ‖((Real.sin (Real.pi / (2 * n)) : ℝ) : ℂ) • W - Pit * U * Pi‖ ≤ ε) :
    ∃ Ut ∈ unitary (E →L[ℂ] E), ‖W - Pit * Ut * Pi‖ ≤ 2 * n * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h
  obtain ⟨k, rfl⟩ := hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨U, hU, ?_⟩
    norm_num at h ⊢
    linarith
  · rcases le_or_gt ε (1 / 3) with hε | hε
    · exact ⟨_, smul_mem_unitary_of_sign (Uphi_mem_unitary hU hP hPt _) k,
        theorem28_of_le hk hU hP hPt hWP hPW hW hε h⟩
    · refine ⟨U, hU, ?_⟩
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 := norm_sub_le W (Pit * U * Pi)
      have h2 := norm_isometry_le hP hW
      have h3 := norm_proj_mul_mul_le hP hPt hU
      push_cast
      nlinarith

/-! ### Three steps -/

theorem phaseOp_neg_pi (hPt : IsStarProjection Pit) : phaseOp Pit (-Real.pi) = -1 := by
  rw [phaseOp_eq _ _ hPt]
  have h1 : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h2 : Complex.exp (-(((-Real.pi : ℝ) : ℂ) * Complex.I)) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, neg_neg, Complex.exp_pi_mul_I]
  rw [h1, h2]
  module

/-- **Theorem 28 with three steps**, as Theorem 58 uses it: a unitary whose block is close to `W/2`
gives one whose block is close to `W`. -/
theorem amplify_three (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (hWP : W * Pi = W) (hPW : Pit * W = W)
    (hW : ∀ x, ‖W x‖ = ‖Pi x‖) {ε : ℝ} (hε : ε ≤ 1 / 3)
    (h : ‖(1 / 2 : ℂ) • W - Pit * U * Pi‖ ≤ ε) :
    ‖W - Pit * (U * phaseOp Pi (Real.pi / 2) * star U * phaseOp Pit (Real.pi / 2) * U) * Pi‖ ≤
      6 * ε := by
  have hs : Real.sin (Real.pi / (2 * (2 * 1 + 1 : ℕ))) = 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    norm_num
  have h1 := theorem28_of_le (k := 1) le_rfl hU hP hPt hWP hPW hW hε (by
    rw [hs]
    push_cast
    exact h)
  have p1 : phaseAt (chebPhases (2 * 1 + 1)) 1 = -Real.pi := by
    simp [phaseAt, chebPhases]
    ring
  have p2 : phaseAt (chebPhases (2 * 1 + 1)) (2 * (0 + 1)) = Real.pi / 2 := by
    simp [phaseAt, chebPhases]
  have p3 : phaseAt (chebPhases (2 * 1 + 1)) (2 * (0 + 1) + 1) = Real.pi / 2 := by
    simp [phaseAt, chebPhases]
  have e : (-1 : ℂ) ^ 1 • Uphi U Pi Pit (chebPhases (2 * 1 + 1)) =
      U * phaseOp Pi (Real.pi / 2) * star U * phaseOp Pit (Real.pi / 2) * U := by
    have hne : ¬ Even (2 * 1 + 1) := by decide
    rw [Uphi, ite_eq_right hne, show (2 * 1 + 1 - 1) / 2 = 1 from rfl, List.range_one,
      List.map_singleton, List.prod_singleton, p1, p2, p3, phaseOp_neg_pi hPt, pow_one, neg_smul,
      one_smul]
    noncomm_ring
  rw [e] at h1
  refine h1.trans (le_of_eq ?_)
  push_cast
  ring

end

end QAlgLib.LIUQSVTSIM
