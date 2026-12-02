import QCertBench.MATPOWER.Cor54

/-!
# MATPOWER: CGJ Lemmas 9–10 from Lemma 52 and Corollaries 54–55

CGJ p. 56: Lemma 52 implements the `(1, a + 3, ε/(4κ^c))`-block-encoding `V` of the controlled `(2^J, γ)`-simulation
that Corollary 54 asks for (`ε/4` and Corollary 55 for Lemma 10); the algorithm is Corollary 54's (55's) with its
single use of `V` replaced by Lemma 52's algorithm (`Alg.bind`).

* **Precision.** With `2^J = O(κ(1 + c)G)` and `J + 1 = O(G)` for `G = log(κ^{1+c}/ε)`, Lemma 52's condition
  `8(J + 1)² 2^J |γ| δ ≤ ε/(4κ^c)` follows from `δ ≤ ε/(C₀ κ^{1+c}(1 + c) G³)` (R4).
* **Cost.** `O(α 2^J |γ| + J log(J/ε)) = O(ακ(1 + c)G² + G²)`. The second term is `O(ακ(1 + c)G²)` because the
  hypotheses force `ακ ≥ 1/2`: `1/κ ≤ ‖H‖ ≤ α + δ` and `κδ ≤ 1/2` (`half_le_alpha_kappa`). For `ακ < 1/2` no `H, U`
  satisfy the hypotheses, and the algorithm is the empty one.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-! ## The hypotheses give `ακ ≥ 1/2` -/

open scoped MatrixOrder in
lemma inv_le_norm {s : ℕ} {κ : ℝ} {H : Op s} (hκ : 0 < κ) (h : Sandwiched κ H) : κ⁻¹ ≤ ‖H‖ := by
  have h1 : ((κ⁻¹ : ℝ) : ℂ) • (1 : Op s) ≤ H := Matrix.le_iff.2 h.1
  have h0 : 0 ≤ ((κ⁻¹ : ℝ) : ℂ) • (1 : Op s) := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact PosSemidef.one.smul (Complex.zero_le_real.2 (inv_pos.2 hκ).le)
  have h2 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h0
  rwa [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hκ).le] at h2

lemma inv_le_alpha_add {s a : ℕ} {κ α δ : ℝ} {H : Op s} {U : Op (a + s)} (hκ : 0 < κ)
    (hS : Sandwiched κ H) (hU : IsBlockEncoding α a δ H U) : κ⁻¹ ≤ α + δ := by
  obtain ⟨hu, hα, -, hb⟩ := hU
  have h1 := inv_le_norm hκ hS
  have h2 : ‖H‖ ≤ ‖H - (α : ℂ) • block U‖ + ‖(α : ℂ) • block U‖ := by
    calc ‖H‖ = ‖(H - (α : ℂ) • block U) + (α : ℂ) • block U‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h3 : ‖(α : ℂ) • block U‖ ≤ α := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    calc α * ‖block U‖ ≤ α * 1 := mul_le_mul_of_nonneg_left (norm_block_le_one hu) hα.le
      _ = α := mul_one α
  linarith

lemma half_le_alpha_kappa {s a : ℕ} {κ α δ ε D : ℝ} {H : Op s} {U : Op (a + s)} (hκ : 0 < κ)
    (hS : Sandwiched κ H) (hU : IsBlockEncoding α a δ H U) (hD : 2 * κ ≤ D) (hε1 : ε < 1)
    (hδ : δ ≤ ε / D) : 1 / 2 ≤ α * κ := by
  have h1 := inv_le_alpha_add hκ hS hU
  have hδ0 : 0 ≤ δ := hU.2.2.1
  have hD0 : 0 < D := by linarith
  have h2 : δ * D ≤ ε := (le_div_iff₀ hD0).1 hδ
  have h3 : δ * (2 * κ) ≤ δ * D := mul_le_mul_of_nonneg_left hD hδ0
  have h4 : 1 ≤ α * κ + δ * κ := by
    have := mul_le_mul_of_nonneg_right h1 hκ.le
    rwa [inv_mul_cancel₀ hκ.ne', add_mul] at this
  linarith

/-! ## Real inequalities -/

lemma half_le_log {κ : ℝ} (hκ : 2 ≤ κ) : 1 / 2 ≤ Real.log κ := by
  have h1 := Real.log_two_gt_d9
  have h2 : Real.log 2 ≤ Real.log κ := Real.log_le_log (by norm_num) hκ
  linarith

lemma log_one_div_nonneg {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 0 ≤ Real.log (1 / ε) := by
  rw [one_div]
  exact Real.log_nonneg (one_le_inv_iff₀.2 ⟨hε, hε1.le⟩)

lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith [log_two_le_one]

lemma nat_le_of_two_pow_le {J : ℕ} {K X : ℝ} (hK : 0 < K) (hX : 0 < X) (h : (2 : ℝ) ^ J ≤ K * X) :
    (J : ℝ) ≤ 2 * |Real.log K| + 2 * Real.log X := by
  have h1 : (J : ℝ) * Real.log 2 ≤ Real.log K + Real.log X := by
    rw [← Real.log_pow, ← Real.log_mul hK.ne' hX.ne']
    exact Real.log_le_log (by positivity) h
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h3 := le_abs_self (Real.log K)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  nlinarith

/-- `J + 1 = O(G)` from `2^J ≤ 3C · P` and `log P ≤ 4G`. -/
lemma succ_le_of_two_pow_le {J : ℕ} {C P G : ℝ} (hC : 0 < C) (hP : 1 ≤ P) (hG : 1 / 2 ≤ G)
    (hT : (2 : ℝ) ^ J ≤ 3 * C * P) (hlogP : Real.log P ≤ 4 * G) :
    (J : ℝ) + 1 ≤ (4 * |Real.log (3 * C)| + 10) * G := by
  have h := nat_le_of_two_pow_le (by positivity : 0 < 3 * C) (by linarith : 0 < P) hT
  have ha := abs_nonneg (Real.log (3 * C))
  nlinarith

/-- The cost of Lemma 52's algorithm, `α 2^J |γ| + (J + 1)(log((J + 1)/ε′) + 1)`, as `O(αQG²)`. -/
lemma uses_core {α Q G T g J Lg C K : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) (hG : 1 / 2 ≤ G) (hC : 0 < C)
    (hK : 0 ≤ K) (hT : T ≤ 3 * C * (Q * G)) (hg : g ≤ C) (hg0 : 0 ≤ g) (hJ : J ≤ K * G)
    (hLg : Lg ≤ (K + 7) * G) (hLg0 : 0 ≤ Lg) (hαQ : 1 ≤ 2 * (α * Q)) :
    α * T * g + J * Lg ≤ (6 * C ^ 2 + 2 * K * (K + 7)) * (α * Q * G ^ 2) := by
  have t1 := mul_le_mul (mul_le_mul_of_nonneg_left hT hα.le) hg hg0
    (by positivity : 0 ≤ α * (3 * C * (Q * G)))
  have hG2 : G ≤ 2 * G ^ 2 := by nlinarith
  have t1' : α * (3 * C * (Q * G)) * C ≤ 6 * C ^ 2 * (α * Q * G ^ 2) := by
    have := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ 3 * C ^ 2 * (α * Q))
    calc α * (3 * C * (Q * G)) * C = 3 * C ^ 2 * (α * Q) * G := by ring
      _ ≤ 3 * C ^ 2 * (α * Q) * (2 * G ^ 2) := this
      _ = _ := by ring
  have t2 := mul_le_mul hJ hLg hLg0 (by positivity : 0 ≤ K * G)
  have t2' : K * G * ((K + 7) * G) ≤ 2 * K * (K + 7) * (α * Q * G ^ 2) := by
    have := mul_le_mul_of_nonneg_left hαQ (by positivity : 0 ≤ K * (K + 7) * G ^ 2)
    calc K * G * ((K + 7) * G) = K * (K + 7) * G ^ 2 * 1 := by ring
      _ ≤ K * (K + 7) * G ^ 2 * (2 * (α * Q)) := this
      _ = _ := by ring
  calc α * T * g + J * Lg ≤ 6 * C ^ 2 * (α * Q * G ^ 2) + 2 * K * (K + 7) * (α * Q * G ^ 2) :=
        add_le_add (t1.trans t1') (t2.trans t2')
    _ = _ := by ring

/-- Lemma 52's precision condition, `8(J + 1)² 2^J |γ| δ`, as `O(Q G³ δ)`. -/
lemma delta_core {J T g K C Q G δ : ℝ} (hJ0 : 0 ≤ J) (hJ : J ≤ K * G) (hT0 : 0 ≤ T)
    (hT : T ≤ 3 * C * (Q * G)) (hg0 : 0 ≤ g) (hg : g ≤ C) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hG : 0 ≤ G) :
    8 * J ^ 2 * T * g * δ ≤ 24 * K ^ 2 * C ^ 2 * (Q * G ^ 3) * δ := by
  have h1 : J ^ 2 ≤ (K * G) ^ 2 := pow_le_pow_left₀ hJ0 hJ 2
  have h2 : J ^ 2 * T ≤ (K * G) ^ 2 * (3 * C * (Q * G)) := mul_le_mul h1 hT hT0 (by positivity)
  have h3 : J ^ 2 * T * g ≤ (K * G) ^ 2 * (3 * C * (Q * G)) * C :=
    mul_le_mul h2 hg hg0 (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h3 hδ
  calc 8 * J ^ 2 * T * g * δ = 8 * (J ^ 2 * T * g * δ) := by ring
    _ ≤ 8 * ((K * G) ^ 2 * (3 * C * (Q * G)) * C * δ) := by linarith
    _ = _ := by ring

/-- `log((J + 1)/ε′) ≤ J + log(1/ε′)` with `ε′ = ε/(4X)`: the logarithm in Lemma 52's cost. -/
lemma log_succ_div_le {J : ℕ} {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X) :
    Real.log (((J : ℝ) + 1) / (ε / (4 * X))) ≤ J + 2 + Real.log (X / ε) := by
  have he : ((J : ℝ) + 1) / (ε / (4 * X)) = ((J : ℝ) + 1) * (4 * (X / ε)) := by
    field_simp
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (J : ℝ) + 1 by positivity)
  have h2 := log_four_le_two
  linarith

/-- Lemma 9's ancilla count: `log(κ max(1, c)(log(κ^c/ε) + 1)) ≤ 3 log(κ^{1+c}(log(1/ε) + 1))`, with
`ℓ = log(1/ε)`. -/
lemma anc9 {a b C₄ Y c κ ℓ : ℝ} (hC₄ : 0 < C₄) (hY : 0 ≤ Y) (hc : 0 < c) (hκ : 2 ≤ κ) (hℓ : 0 ≤ ℓ)
    (hb : b ≤ a + 3 + C₄ * (Real.log (κ * max 1 c * (c * Real.log κ + ℓ + 1)) + 1)) :
    b ≤ a + (4 * C₄ + 3 + Y) * (Real.log κ + c * Real.log κ + Real.log (ℓ + 1) + 1) := by
  have hκ0 : 0 < κ := by linarith
  have hlk := half_le_log hκ
  have hclk : 0 ≤ c * Real.log κ := mul_nonneg hc.le (by linarith)
  have hc2 : c * (1 / 2) ≤ c * Real.log κ := mul_le_mul_of_nonneg_left hlk hc.le
  have hℓ1 : 0 ≤ Real.log (ℓ + 1) := Real.log_nonneg (by linarith)
  have hX : 0 < c * Real.log κ + ℓ + 1 := by linarith
  have hlogX : Real.log (c * Real.log κ + ℓ + 1) ≤ c * Real.log κ + Real.log (ℓ + 1) := by
    have h1 : c * Real.log κ + ℓ + 1 ≤ (c * Real.log κ + 1) * (ℓ + 1) := by
      linarith [mul_nonneg hclk hℓ]
    have h2 := Real.log_le_log hX h1
    rw [Real.log_mul (show (0 : ℝ) < c * Real.log κ + 1 by linarith).ne'
      (show (0 : ℝ) < ℓ + 1 by linarith).ne'] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < c * Real.log κ + 1 by linarith)
    linarith
  have hm : 0 < max 1 c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlog : Real.log (κ * max 1 c * (c * Real.log κ + ℓ + 1)) ≤
      3 * (Real.log κ + c * Real.log κ + Real.log (ℓ + 1)) := by
    rw [Real.log_mul (mul_pos hκ0 hm).ne' hX.ne', Real.log_mul hκ0.ne' hm.ne']
    have h1 := Real.log_le_sub_one_of_pos hm
    have h2 : max 1 c ≤ 1 + c := max_le (by linarith) (by linarith)
    linarith
  set Λ := Real.log κ + c * Real.log κ + Real.log (ℓ + 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have h1 := mul_le_mul_of_nonneg_left (show Real.log (κ * max 1 c * (c * Real.log κ + ℓ + 1)) + 1 ≤
    3 * Λ + 1 by linarith) hC₄.le
  linarith [mul_nonneg hC₄.le hΛ0, mul_nonneg hY hΛ0]

/-! ## Lemma 9 -/

/-- **CGJ Lemma 9**, from Theorem 53. -/
theorem lemma9_of (h53 : Thm53) : Lemma9 := by
  obtain ⟨C₄, hC₄, h54⟩ := corollary54_of h53
  obtain ⟨C₂, hC₂, h52⟩ := lemma52
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * |Real.log (3 * C₄)| + 10 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  refine ⟨96 * K ^ 2 * C₄ ^ 2 + 16, 4 * C₄ + 3 + C₂ * (6 * C₄ ^ 2 + 2 * K * (K + 7)),
    by positivity, by positivity, ?_⟩
  intro a s c κ α ε hc hκ hα hε hε1
  have hκ0 : 0 < κ := by linarith
  have hlk := half_le_log hκ
  have hℓ := log_one_div_nonneg hε hε1
  have hclk : 0 ≤ c * Real.log κ := mul_nonneg hc.le (by linarith)
  have hκc : 1 ≤ κ ^ c := Real.one_le_rpow (by linarith) hc.le
  have hκ1c : κ ^ (1 + c) = κ * κ ^ c := by rw [Real.rpow_add hκ0, Real.rpow_one]
  have hGe : Real.log (κ ^ (1 + c) / ε) = Real.log κ + c * Real.log κ + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity), Real.log_rpow hκ0]
    ring
  have hLe : Real.log (κ ^ c / ε) = c * Real.log κ + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity), Real.log_rpow hκ0]
  have hℓ1 : 0 ≤ Real.log (Real.log (1 / ε) + 1) := Real.log_nonneg (by linarith)
  have hℓ2 : Real.log (Real.log (1 / ε) + 1) ≤ Real.log (1 / ε) := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log (1 / ε) + 1 by linarith)
    linarith
  have hΛe : Real.log (κ ^ (1 + c) * (Real.log (1 / ε) + 1)) =
      Real.log κ + c * Real.log κ + Real.log (Real.log (1 / ε) + 1) := by
    rw [Real.log_mul (by positivity) (show (0 : ℝ) < Real.log (1 / ε) + 1 by linarith).ne',
      Real.log_rpow hκ0]
    ring
  generalize Real.log (κ ^ (1 + c) / ε) = G at hGe ⊢
  generalize Real.log (κ ^ (1 + c) * (Real.log (1 / ε) + 1)) = Λ at hΛe ⊢
  have hG : 1 / 2 ≤ G := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hY : 0 ≤ C₂ * (6 * C₄ ^ 2 + 2 * K * (K + 7)) := by positivity
  have hD : 2 * κ ≤ (96 * K ^ 2 * C₄ ^ 2 + 16) * κ ^ (1 + c) * (1 + c) * G ^ 3 := by
    have hG3 : (1 / 2 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    have h1 : κ ≤ κ ^ (1 + c) := by
      rw [hκ1c]
      exact le_mul_of_one_le_right hκ0.le hκc
    have h16 : (16 : ℝ) ≤ 96 * K ^ 2 * C₄ ^ 2 + 16 := le_add_of_nonneg_left (by positivity)
    calc 2 * κ = 16 * κ * 1 * (1 / 2) ^ 3 := by ring
      _ ≤ (96 * K ^ 2 * C₄ ^ 2 + 16) * κ ^ (1 + c) * (1 + c) * G ^ 3 := by
        gcongr
        linarith
  by_cases hακ : 1 / 2 ≤ α * κ
  swap
  · -- no `H, U` satisfy the hypotheses: the empty algorithm
    refine ⟨a, .free 1 (one_mem _), ?_, ?_, ?_⟩
    · have : 0 ≤ (4 * C₄ + 3 + C₂ * (6 * C₄ ^ 2 + 2 * K * (K + 7))) * (Λ + 1) := by positivity
      linarith
    · show ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
    · intro H U δ hH hS hU hδ
      exact absurd (half_le_alpha_kappa hκ0 hS hU hD hε1 hδ) hακ
  have hκc0 : 0 < κ ^ c := by positivity
  have hε₂ : 0 < ε / (4 * κ ^ c) := by positivity
  have hε₂1 : ε / (4 * κ ^ c) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨J, γ, b, A₄, hJ, hγ, hb, hA₄, hE₄⟩ := h54 (a + 3) s κ c ε hκ hc hε hε1
  obtain ⟨A₂, hA₂, hE₂⟩ := h52 a s J α γ (ε / (4 * κ ^ c)) hα hε₂ hε₂1
  rw [hLe] at hJ hb
  have hm1 : 1 ≤ max 1 c := le_max_left _ _
  have hm2 : max 1 c ≤ 1 + c := max_le (by linarith) (by linarith)
  -- `2^J ≤ 3C₄ · κ(1 + c)G` and `J + 1 ≤ KG`
  have hL3 : c * Real.log κ + Real.log (1 / ε) + 1 ≤ 3 * G := by linarith
  have hT : (2 : ℝ) ^ J ≤ 3 * C₄ * (κ * (1 + c) * G) := by
    have h1 : max 1 c * (c * Real.log κ + Real.log (1 / ε) + 1) ≤ (1 + c) * (3 * G) :=
      mul_le_mul hm2 hL3 (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₄ * κ)
    calc (2 : ℝ) ^ J ≤ C₄ * κ * max 1 c * (c * Real.log κ + Real.log (1 / ε) + 1) := hJ
      _ = C₄ * κ * (max 1 c * (c * Real.log κ + Real.log (1 / ε) + 1)) := by ring
      _ ≤ C₄ * κ * ((1 + c) * (3 * G)) := h2
      _ = 3 * C₄ * (κ * (1 + c) * G) := by ring
  have hP : 1 ≤ κ * (1 + c) * G := by
    have h1 : 2 ≤ κ * (1 + c) := by linarith [mul_nonneg hκ0.le hc.le]
    linarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ G)]
  have hlogP : Real.log (κ * (1 + c) * G) ≤ 4 * G := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + c by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < G by linarith)
    linarith [mul_le_mul_of_nonneg_left hlk hc.le]
  have hJ1 := succ_le_of_two_pow_le hC₄ hP hG hT hlogP
  rw [← hK] at hJ1
  refine ⟨b, Alg.bind A₂ A₄, ?_, ?_, ?_⟩
  · -- the ancilla count
    rw [hΛe]
    push_cast at hb
    exact anc9 hC₄ hY hc hκ hℓ hb
  · -- the cost
    rw [Alg.uses_bind]
    push_cast
    have hA₄' : ((A₄.uses : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hA₄
    have hA₂0 : (0 : ℝ) ≤ A₂.uses := Nat.cast_nonneg _
    have hLg0 : 0 ≤ Real.log (((J : ℝ) + 1) / (ε / (4 * κ ^ c))) + 1 := by
      have : (1 : ℝ) ≤ ((J : ℝ) + 1) / (ε / (4 * κ ^ c)) := by
        rw [le_div_iff₀ hε₂]
        have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        linarith
      linarith [Real.log_nonneg this]
    have hLg : Real.log (((J : ℝ) + 1) / (ε / (4 * κ ^ c))) + 1 ≤ (K + 7) * G := by
      have := log_succ_div_le (J := J) hε hκc0
      rw [hLe] at this
      linarith
    have hαQ : 1 ≤ 2 * (α * (κ * (1 + c))) := by
      linarith [mul_nonneg (mul_nonneg hα.le hκ0.le) hc.le]
    have hcore := uses_core hα (by positivity) hG hC₄ hK0 hT hγ (abs_nonneg γ) hJ1 hLg hLg0 hαQ
    have h2 := mul_le_mul_of_nonneg_left hcore hC₂.le
    have hW : 0 ≤ α * (κ * (1 + c)) * G ^ 2 := by positivity
    calc (A₄.uses : ℝ) * A₂.uses ≤ 1 * A₂.uses := mul_le_mul_of_nonneg_right hA₄' hA₂0
      _ ≤ C₂ * ((6 * C₄ ^ 2 + 2 * K * (K + 7)) * (α * (κ * (1 + c)) * G ^ 2)) := by linarith
      _ ≤ (4 * C₄ + 3 + C₂ * (6 * C₄ ^ 2 + 2 * K * (K + 7))) * α * κ * (1 + c) * G ^ 2 := by
        linarith [mul_nonneg hW (by positivity : (0 : ℝ) ≤ 4 * C₄ + 3)]
  · -- correctness
    intro H U δ hH hS hU hδ
    have hδ0 : 0 ≤ δ := hU.2.2.1
    have hdc := delta_core (J := (J : ℝ) + 1) (by positivity) hJ1 (by positivity) hT (abs_nonneg γ)
      hγ hδ0 hC₄.le (by positivity) (by linarith)
    have hD0 : 0 < (96 * K ^ 2 * C₄ ^ 2 + 16) * κ ^ (1 + c) * (1 + c) * G ^ 3 := by positivity
    have hDδ := (le_div_iff₀ hD0).1 hδ
    have hδ' : 8 * ((J : ℝ) + 1) ^ 2 * 2 ^ J * |γ| * δ ≤ ε / (4 * κ ^ c) := by
      rw [le_div_iff₀ (by positivity)]
      have hF : 96 * K ^ 2 * C₄ ^ 2 * (κ ^ (1 + c) * (1 + c) * G ^ 3 * δ) ≤
          (96 * K ^ 2 * C₄ ^ 2 + 16) * (κ ^ (1 + c) * (1 + c) * G ^ 3 * δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc 8 * ((J : ℝ) + 1) ^ 2 * 2 ^ J * |γ| * δ * (4 * κ ^ c)
          ≤ 24 * K ^ 2 * C₄ ^ 2 * (κ * (1 + c) * G ^ 3) * δ * (4 * κ ^ c) :=
            mul_le_mul_of_nonneg_right hdc (by positivity)
        _ = 96 * K ^ 2 * C₄ ^ 2 * (κ ^ (1 + c) * (1 + c) * G ^ 3 * δ) := by
            rw [hκ1c]
            ring
        _ ≤ (96 * K ^ 2 * C₄ ^ 2 + 16) * (κ ^ (1 + c) * (1 + c) * G ^ 3 * δ) := hF
        _ = δ * ((96 * K ^ 2 * C₄ ^ 2 + 16) * κ ^ (1 + c) * (1 + c) * G ^ 3) := by ring
        _ ≤ ε := hDδ
    have hV := hE₂ H U δ hH hU hδ'
    rw [Alg.eval_bind]
    exact hE₄ H (A₂.eval U) hH hS hV

/-! ## Lemma 10 -/

/-- **CGJ Lemma 10**, from Theorem 53. -/
theorem lemma10_of (h53 : Thm53) : Lemma10 := by
  obtain ⟨C₅, hC₅, h55⟩ := corollary55_of h53
  obtain ⟨C₂, hC₂, h52⟩ := lemma52
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * |Real.log (3 * C₅)| + 10 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  refine ⟨96 * K ^ 2 * C₅ ^ 2 + 16, 4 * C₅ + 3 + C₂ * (6 * C₅ ^ 2 + 2 * K * (K + 7)),
    by positivity, by positivity, ?_⟩
  intro a s c κ α ε hc hc1 hκ hα hε hε1
  have hκ0 : 0 < κ := by linarith
  have hlk := half_le_log hκ
  have hℓ := log_one_div_nonneg hε hε1
  have hGe : Real.log (κ / ε) = Real.log κ + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  have hΛ0 : 0 ≤ Real.log (κ * (Real.log (1 / ε) + 1)) :=
    Real.log_nonneg (by linarith [mul_nonneg hκ0.le hℓ])
  generalize Real.log (κ / ε) = G at hGe ⊢
  generalize hΛ : Real.log (κ * (Real.log (1 / ε) + 1)) = Λ at hΛ0 ⊢
  have hG : 1 / 2 ≤ G := by linarith
  have hY : 0 ≤ C₂ * (6 * C₅ ^ 2 + 2 * K * (K + 7)) := by positivity
  have hD : 2 * κ ≤ (96 * K ^ 2 * C₅ ^ 2 + 16) * κ * G ^ 3 := by
    have hG3 : (1 / 2 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    have h16 : (16 : ℝ) ≤ 96 * K ^ 2 * C₅ ^ 2 + 16 := le_add_of_nonneg_left (by positivity)
    calc 2 * κ = 16 * κ * (1 / 2) ^ 3 := by ring
      _ ≤ (96 * K ^ 2 * C₅ ^ 2 + 16) * κ * G ^ 3 := by gcongr
  by_cases hακ : 1 / 2 ≤ α * κ
  swap
  · refine ⟨a, .free 1 (one_mem _), ?_, ?_, ?_⟩
    · have : 0 ≤ (4 * C₅ + 3 + C₂ * (6 * C₅ ^ 2 + 2 * K * (K + 7))) * (Λ + 1) := by positivity
      linarith
    · show ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
    · intro H U δ hH hS hU hδ
      exact absurd (half_le_alpha_kappa hκ0 hS hU hD hε1 hδ) hακ
  have hε₂ : 0 < ε / 4 := by positivity
  have hε₂1 : ε / 4 < 1 := by linarith
  obtain ⟨J, γ, b, A₅, hJ, hγ, hb, hA₅, hE₅⟩ := h55 (a + 3) s κ c ε hκ hc hc1 hε hε1
  obtain ⟨A₂, hA₂, hE₂⟩ := h52 a s J α γ (ε / 4) hα hε₂ hε₂1
  have hT : (2 : ℝ) ^ J ≤ 3 * C₅ * (κ * G) := by
    have h1 := mul_le_mul_of_nonneg_left (show Real.log (1 / ε) + 1 ≤ 3 * G by linarith)
      (by positivity : 0 ≤ C₅ * κ)
    calc (2 : ℝ) ^ J ≤ C₅ * κ * (Real.log (1 / ε) + 1) := hJ
      _ ≤ C₅ * κ * (3 * G) := h1
      _ = 3 * C₅ * (κ * G) := by ring
  have hP : 1 ≤ κ * G := by linarith [mul_le_mul_of_nonneg_left hG hκ0.le]
  have hlogP : Real.log (κ * G) ≤ 4 * G := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < G by linarith)
    linarith
  have hJ1 := succ_le_of_two_pow_le hC₅ hP hG hT hlogP
  rw [← hK] at hJ1
  refine ⟨b, Alg.bind A₂ A₅, ?_, ?_, ?_⟩
  · rw [hΛ] at hb
    push_cast at hb
    linarith [mul_nonneg hC₅.le hΛ0, mul_nonneg hY hΛ0]
  · rw [Alg.uses_bind]
    push_cast
    have hA₅' : ((A₅.uses : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hA₅
    have hA₂0 : (0 : ℝ) ≤ A₂.uses := Nat.cast_nonneg _
    have hLg0 : 0 ≤ Real.log (((J : ℝ) + 1) / (ε / 4)) + 1 := by
      have : (1 : ℝ) ≤ ((J : ℝ) + 1) / (ε / 4) := by
        rw [le_div_iff₀ hε₂]
        have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        linarith
      linarith [Real.log_nonneg this]
    have hLg : Real.log (((J : ℝ) + 1) / (ε / 4)) + 1 ≤ (K + 7) * G := by
      have := log_succ_div_le (J := J) (X := 1) hε one_pos
      rw [mul_one] at this
      linarith
    have hαQ : 1 ≤ 2 * (α * κ) := by linarith
    have hcore := uses_core hα hκ0.le hG hC₅ hK0 hT hγ (abs_nonneg γ) hJ1 hLg hLg0 hαQ
    have h2 := mul_le_mul_of_nonneg_left hcore hC₂.le
    have hW : 0 ≤ α * κ * G ^ 2 := by positivity
    calc (A₅.uses : ℝ) * A₂.uses ≤ 1 * A₂.uses := mul_le_mul_of_nonneg_right hA₅' hA₂0
      _ ≤ C₂ * ((6 * C₅ ^ 2 + 2 * K * (K + 7)) * (α * κ * G ^ 2)) := by linarith
      _ ≤ (4 * C₅ + 3 + C₂ * (6 * C₅ ^ 2 + 2 * K * (K + 7))) * α * κ * G ^ 2 := by
        linarith [mul_nonneg hW (by positivity : (0 : ℝ) ≤ 4 * C₅ + 3)]
  · intro H U δ hH hS hU hδ
    have hδ0 : 0 ≤ δ := hU.2.2.1
    have hdc := delta_core (J := (J : ℝ) + 1) (by positivity) hJ1 (by positivity) hT (abs_nonneg γ)
      hγ hδ0 hC₅.le hκ0.le (by linarith)
    have hD0 : 0 < (96 * K ^ 2 * C₅ ^ 2 + 16) * κ * G ^ 3 := by positivity
    have hDδ := (le_div_iff₀ hD0).1 hδ
    have hδ' : 8 * ((J : ℝ) + 1) ^ 2 * 2 ^ J * |γ| * δ ≤ ε / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      have hF : 96 * K ^ 2 * C₅ ^ 2 * (κ * G ^ 3 * δ) ≤
          (96 * K ^ 2 * C₅ ^ 2 + 16) * (κ * G ^ 3 * δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc 8 * ((J : ℝ) + 1) ^ 2 * 2 ^ J * |γ| * δ * 4
          ≤ 24 * K ^ 2 * C₅ ^ 2 * (κ * G ^ 3) * δ * 4 :=
            mul_le_mul_of_nonneg_right hdc (by norm_num)
        _ = 96 * K ^ 2 * C₅ ^ 2 * (κ * G ^ 3 * δ) := by ring
        _ ≤ (96 * K ^ 2 * C₅ ^ 2 + 16) * (κ * G ^ 3 * δ) := hF
        _ = δ * ((96 * K ^ 2 * C₅ ^ 2 + 16) * κ * G ^ 3) := by ring
        _ ≤ ε := hDδ
    have hV := hE₂ H U δ hH hU hδ'
    rw [Alg.eval_bind]
    exact hE₅ H (A₂.eval U) hH hS hV

end

end QCertBench.MATPOWER
