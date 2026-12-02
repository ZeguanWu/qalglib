import QCertBench.KODIST.Statement

/-!
# KODIST: the weights of the eigenphases (the real-number core of Theorem 3.18)

For an eigendecomposition `|1⟩ = ∑_k u_k` of `𝒰` with weights `q_k = ‖u_k‖²`, amplitudes
`a_k = |⟨u_k|1 + iy⟩|` and eigenphases `θ_k`, the quantum facts used are:
* (H1) `∑_k a_k ≥ |⟨1|1 + iy⟩| = |1 + iμ| ≥ 1`;
* (H2) Bessel: `∑_{q_k > 0} a_k²/q_k ≤ ‖|1 + iy⟩‖² = 1 + s²`;
* (H3) `|sin(θ_k/2)| a_k = |μ| q_k` (Proposition 3.15 along `u_k`);
* (H4) `a_k = 0` when `q_k = 0`.

`weights_window` concludes KO Theorem 3.18 with `s₀ = 1/16`, `c₀ = 4/5`, `C₀ = 5/4`: the weight of
`(4/5) · 2|μ| ≤ |θ_k| ≤ (5/4) · 2|μ|` is at least `1 − 2/9`. With `λ_k = a_k/(q_k √(1 + s²))`
(KO's `λ_j = √(r_j/q_j)`), (H3) gives `λ_k = |μ|/(|sin(θ_k/2)| √(1 + s²)) = 1/h_k`, and
`∑ q (1 − λ)² ≤ 2(1 − 1/√(1 + s²)) ≤ s²` ((49)); Markov with `C = 3` (Theorem 3.21) and the numeric
estimates of Corollary 3.23 (`t = 1`) finish. For `μ = 0` the window is `θ = 0`, and
Cauchy–Schwarz with (H1), (H2) gives weight at least `1/(1 + s²)`.
-/

namespace QCertBench.KODIST

open Finset

/-- `2 − 2/√(1 + x) ≤ x` for `x ≥ 0` (the last step of KO (49)). -/
lemma two_sub_two_div_sqrt_le {x : ℝ} (hx : 0 ≤ x) : 2 - 2 / Real.sqrt (1 + x) ≤ x := by
  set t := Real.sqrt (1 + x) with ht
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact Real.one_le_sqrt.2 (by linarith)
  have htx : t ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have htpos : 0 < t := by linarith
  have key : 2 - 2 / t = 2 * (t - 1) / t := by
    field_simp
  rw [key, div_le_iff₀ htpos]
  nlinarith [mul_nonneg (sq_nonneg (t - 1)) (by linarith : (0 : ℝ) ≤ t + 2)]

/-- `|x| ≤ |sin x|/cos x` for `|x| < π/2`. -/
lemma abs_le_abs_sin_div_cos {x : ℝ} (hx : |x| < Real.pi / 2) :
    |x| ≤ |Real.sin x| / Real.cos x := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le x], by
    linarith [le_abs_self x]⟩
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    have := Real.le_tan h hx
    rw [Real.tan_eq_sin_div_cos] at this
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
    exact this
  · rw [abs_of_nonpos h] at hx ⊢
    have := Real.le_tan (neg_nonneg.2 h) hx
    rw [Real.tan_eq_sin_div_cos, Real.sin_neg, Real.cos_neg] at this
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 h) (by linarith : -x ≤ Real.pi)
    rw [Real.sin_neg] at hsn
    rw [abs_of_nonpos (by linarith)]
    exact this

/-- **The window for one eigenphase.** For `0 < |μ| ≤ s ≤ 1/16` and `|sin(θ/2)| = |μ|/(λ √(1+s²))`
with `|1 − λ| ≤ 3s`, `θ ∈ (−π, π]`: `(4/5) · 2|μ| ≤ |θ| ≤ (5/4) · 2|μ|`. -/
lemma window_of_lambda {μ s θ l : ℝ} (hμ : 0 < |μ|) (hμs : |μ| ≤ s) (hs : s ≤ 1 / 16)
    (hθ : -Real.pi < θ ∧ θ ≤ Real.pi) (hl : |1 - l| ≤ 3 * s)
    (hsin : |Real.sin (θ / 2)| * (l * Real.sqrt (1 + s ^ 2)) = |μ|) :
    4 / 5 * (2 * |μ|) ≤ |θ| ∧ |θ| ≤ 5 / 4 * (2 * |μ|) := by
  have hs0 : 0 ≤ s := le_trans (abs_nonneg _) hμs
  have hsq1 : 1 ≤ Real.sqrt (1 + s ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hsq2 : Real.sqrt (1 + s ^ 2) ≤ 1 + s ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hl1 : 1 - 3 * s ≤ l := by linarith [le_abs_self (1 - l)]
  have hl2 : l ≤ 1 + 3 * s := by linarith [neg_abs_le (1 - l)]
  have hlpos : 0 < l := by linarith
  have hsinx : 0 ≤ |Real.sin (θ / 2)| := abs_nonneg _
  constructor
  · -- `|θ| ≥ 2|sin(θ/2)|` and `l √(1+s²) ≤ (1 + 3s)(1 + s²) ≤ 5/4`
    have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have h2 : l * Real.sqrt (1 + s ^ 2) ≤ 5 / 4 := by
      calc l * Real.sqrt (1 + s ^ 2) ≤ (1 + 3 * s) * (1 + s ^ 2) :=
            mul_le_mul hl2 hsq2 (by positivity) (by linarith)
        _ ≤ 5 / 4 := by nlinarith
    have h3 : |μ| ≤ |Real.sin (θ / 2)| * (5 / 4) := by
      rw [← hsin]
      exact mul_le_mul_of_nonneg_left h2 hsinx
    rw [abs_div, abs_two] at h1
    nlinarith
  · -- `|sin(θ/2)| ≤ (16/13)|μ| ≤ 1/13`, then `|θ/2| ≤ |sin(θ/2)|/cos(θ/2)`
    have hden : 13 / 16 ≤ l * Real.sqrt (1 + s ^ 2) := by
      calc (13 / 16 : ℝ) ≤ 1 - 3 * s := by linarith
        _ ≤ l := hl1
        _ = l * 1 := (mul_one l).symm
        _ ≤ l * Real.sqrt (1 + s ^ 2) := mul_le_mul_of_nonneg_left hsq1 hlpos.le
    have hS : |Real.sin (θ / 2)| ≤ 16 / 13 * |μ| := by
      rw [← hsin]
      nlinarith
    have hS13 : |Real.sin (θ / 2)| ≤ 1 / 13 := by linarith
    have hhalf : |θ / 2| < Real.pi / 2 := by
      rw [abs_div, abs_two]
      rcases lt_or_eq_of_le (abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩ : |θ| ≤ Real.pi) with h | h
      · linarith
      · exfalso
        have hθπ : θ / 2 = Real.pi / 2 ∨ θ / 2 = -(Real.pi / 2) := by
          rcases abs_eq (Real.pi_pos.le) |>.1 h with h' | h'
          · left; rw [h']
          · right; rw [h']; ring
        rcases hθπ with h' | h'
        · rw [h', Real.sin_pi_div_two, abs_one] at hS13
          norm_num at hS13
        · rw [h', Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one] at hS13
          norm_num at hS13
    have hcos : Real.cos (θ / 2) = Real.sqrt (1 - Real.sin (θ / 2) ^ 2) := by
      rw [← Real.cos_sq']
      exact (Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le (θ / 2)],
        by linarith [le_abs_self (θ / 2)]⟩)).symm
    have hcos2 : Real.sqrt 168 / 13 ≤ Real.cos (θ / 2) := by
      rw [hcos, show Real.sqrt 168 / 13 = Real.sqrt (168 / 169) by
        rw [Real.sqrt_div' 168 (by norm_num : (0 : ℝ) ≤ 169),
          show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      have : Real.sin (θ / 2) ^ 2 ≤ (1 / 13) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hS13 2
      linarith
    have h168 : (12.8 : ℝ) ≤ Real.sqrt 168 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hcospos : 0 < Real.cos (θ / 2) := by
      have : (0 : ℝ) < Real.sqrt 168 / 13 := by positivity
      linarith
    have hx := abs_le_abs_sin_div_cos hhalf
    rw [abs_div, abs_two] at hx
    rw [le_div_iff₀ hcospos] at hx
    -- `|θ|/2 · cos ≤ |sin| ≤ (16/13)|μ|`, `cos ≥ 12.8/13`
    have : |θ| / 2 * (12.8 / 13) ≤ 16 / 13 * |μ| := by
      calc |θ| / 2 * (12.8 / 13) ≤ |θ| / 2 * Real.cos (θ / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ ≤ |Real.sin (θ / 2)| := hx
        _ ≤ 16 / 13 * |μ| := hS
    nlinarith


/-- **The weight of the window** (KO Theorem 3.18 with `s₀ = 1/16`, `c₀ = 4/5`, `C₀ = 5/4`,
`δ₀ = 2/9`), from (H1)–(H4). -/
lemma weights_window {ι : Type*} (S : Finset ι) (q a θ : ι → ℝ) (μ s : ℝ)
    (hq : ∀ k ∈ S, 0 ≤ q k) (hq1 : ∑ k ∈ S, q k = 1)
    (hθ : ∀ k ∈ S, -Real.pi < θ k ∧ θ k ≤ Real.pi) (hs : s ≤ 1 / 16) (hμs : |μ| ≤ s)
    (H1 : 1 ≤ ∑ k ∈ S, a k)
    (H2 : ∑ k ∈ S.filter (fun k => 0 < q k), a k ^ 2 / q k ≤ 1 + s ^ 2)
    (H3 : ∀ k ∈ S, |Real.sin (θ k / 2)| * a k = |μ| * q k)
    (H4 : ∀ k ∈ S, q k = 0 → a k = 0) :
    1 - 2 / 9 ≤ ∑ k ∈ S.filter (fun k => 4 / 5 * (2 * |μ|) ≤ |θ k| ∧
      |θ k| ≤ 5 / 4 * (2 * |μ|)), q k := by
  classical
  have hs0 : 0 ≤ s := le_trans (abs_nonneg _) hμs
  set Sp := S.filter (fun k => 0 < q k) with hSp
  -- only positive weights matter
  have ha_sum : ∑ k ∈ S, a k = ∑ k ∈ Sp, a k := by
    rw [hSp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : 0 < q k
    · rw [ite_eq_left_iff.2 (fun h' => absurd h h')]
    · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
      exact H4 k hk (le_antisymm (not_lt.1 h) (hq k hk))
  have hq_sum : ∑ k ∈ Sp, q k = 1 := by
    rw [← hq1, hSp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : 0 < q k
    · rw [ite_eq_left_iff.2 (fun h' => absurd h h')]
    · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
      exact (le_antisymm (not_lt.1 h) (hq k hk)).symm
  have hwin_mono : ∀ T ⊆ Sp, (∀ k ∈ T, 4 / 5 * (2 * |μ|) ≤ |θ k| ∧ |θ k| ≤ 5 / 4 * (2 * |μ|)) →
      ∑ k ∈ T, q k ≤ ∑ k ∈ S.filter (fun k => 4 / 5 * (2 * |μ|) ≤ |θ k| ∧
        |θ k| ≤ 5 / 4 * (2 * |μ|)), q k := by
    intro T hT hTw
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k hk _ => ?_)
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hT hk)).1, hTw k hk⟩
    · exact hq k (Finset.mem_filter.1 hk).1
  by_cases hμ : μ = 0
  · -- the window is `θ = 0`
    subst hμ
    set T := Sp.filter (fun k => θ k = 0) with hT
    have haT : ∑ k ∈ Sp, a k = ∑ k ∈ T, a k := by
      rw [hT, Finset.sum_filter (fun k => θ k = 0)]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases h : θ k = 0
      · rw [ite_eq_left_iff.2 (fun h' => absurd h h')]
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
        have hkS := (Finset.mem_filter.1 hk).1
        have hsin : Real.sin (θ k / 2) ≠ 0 := by
          intro h0
          obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
          have h1 := hθ k hkS
          have hn1 : (n : ℝ) * Real.pi < Real.pi := by
            rw [hn]; linarith [h1.2, Real.pi_pos]
          have hn2 : -Real.pi < (n : ℝ) * Real.pi := by
            rw [hn]; linarith [h1.1, Real.pi_pos]
          have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have h4 : -1 < (n : ℝ) := by nlinarith [Real.pi_pos]
          have h5 : n < 1 := by exact_mod_cast h3
          have h6 : -1 < n := by exact_mod_cast h4
          have h7 : n = 0 := by omega
          rw [h7] at hn
          apply h
          simp at hn
          linarith
        have h3 := H3 k hkS
        rw [abs_zero, zero_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_left (abs_ne_zero.2 hsin)
    have hTq : ∀ k ∈ T, 0 < q k := fun k hk =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
    -- Cauchy–Schwarz on `T`
    have hCS : (∑ k ∈ T, a k) ^ 2 ≤ (∑ k ∈ T, q k) * ∑ k ∈ T, a k ^ 2 / q k := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun k => Real.sqrt (q k))
        (fun k => a k / Real.sqrt (q k))
      have e1 : ∑ k ∈ T, Real.sqrt (q k) * (a k / Real.sqrt (q k)) = ∑ k ∈ T, a k :=
        Finset.sum_congr rfl fun k hk => by
          field_simp [(Real.sqrt_pos.2 (hTq k hk)).ne']
      have e2 : ∑ k ∈ T, Real.sqrt (q k) ^ 2 = ∑ k ∈ T, q k :=
        Finset.sum_congr rfl fun k hk => Real.sq_sqrt (hTq k hk).le
      have e3 : ∑ k ∈ T, (a k / Real.sqrt (q k)) ^ 2 = ∑ k ∈ T, a k ^ 2 / q k :=
        Finset.sum_congr rfl fun k hk => by rw [div_pow, Real.sq_sqrt (hTq k hk).le]
      rw [e1, e2, e3] at h
      exact h
    have hT2 : ∑ k ∈ T, a k ^ 2 / q k ≤ 1 + s ^ 2 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun k hk _ => ?_) H2
      have := (Finset.mem_filter.1 hk).2
      positivity
    have h1 : 1 ≤ ∑ k ∈ T, a k := by rw [← haT, ← ha_sum]; exact H1
    have hQ0 : 0 ≤ ∑ k ∈ T, q k := Finset.sum_nonneg fun k hk => (hTq k hk).le
    have hQ : 1 ≤ (∑ k ∈ T, q k) * (1 + s ^ 2) := by
      have : 1 ≤ (∑ k ∈ T, a k) ^ 2 := by nlinarith
      nlinarith
    have hTw : ∑ k ∈ T, q k ≤ ∑ k ∈ S.filter (fun k => 4 / 5 * (2 * |(0 : ℝ)|) ≤ |θ k| ∧
        |θ k| ≤ 5 / 4 * (2 * |(0 : ℝ)|)), q k := by
      refine hwin_mono T (Finset.filter_subset _ _) fun k hk => ?_
      rw [(Finset.mem_filter.1 hk).2]
      simp
    have hs2 : s ^ 2 ≤ 1 / 256 := by nlinarith
    have hQ1 : 1 - 2 / 9 ≤ ∑ k ∈ T, q k := by nlinarith
    linarith
  · -- `μ ≠ 0`: `λ_k = a_k/(q_k √(1+s²))`, `∑ q(1 − λ)² ≤ s²`, Markov
    have hμpos : 0 < |μ| := abs_pos.2 hμ
    have hspos : 0 < s := lt_of_lt_of_le hμpos hμs
    set r := Real.sqrt (1 + s ^ 2) with hr
    have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by nlinarith)
    have hrpos : 0 < r := by linarith
    have hr2 : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    set l : ι → ℝ := fun k => a k / (q k * r) with hl
    have hSpq : ∀ k ∈ Sp, 0 < q k := fun k hk => (Finset.mem_filter.1 hk).2
    have hql : ∀ k ∈ Sp, q k * l k = a k / r := by
      intro k hk
      simp only [hl]
      field_simp [(hSpq k hk).ne']
    have hql2 : ∀ k ∈ Sp, q k * l k ^ 2 = a k ^ 2 / q k / (1 + s ^ 2) := by
      intro k hk
      simp only [hl]
      rw [← hr2]
      field_simp [(hSpq k hk).ne']
    have hsum1 : 1 / r ≤ ∑ k ∈ Sp, q k * l k := by
      rw [Finset.sum_congr rfl hql, ← Finset.sum_div, ← ha_sum]
      exact div_le_div_of_nonneg_right H1 hrpos.le
    have hsum2 : ∑ k ∈ Sp, q k * l k ^ 2 ≤ 1 := by
      rw [Finset.sum_congr rfl hql2, ← Finset.sum_div, div_le_one (by positivity)]
      exact H2
    have hvar : ∑ k ∈ Sp, q k * (1 - l k) ^ 2 ≤ s ^ 2 := by
      have hexp : ∑ k ∈ Sp, q k * (1 - l k) ^ 2 =
          ∑ k ∈ Sp, q k - 2 * ∑ k ∈ Sp, q k * l k + ∑ k ∈ Sp, q k * l k ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hexp, hq_sum]
      have := two_sub_two_div_sqrt_le (sq_nonneg s)
      rw [← hr] at this
      have h2r : 2 / r = 2 * (1 / r) := by ring
      linarith
    -- Markov: the weight of `(1 − λ)² > 9s²` is at most `1/9`
    set B := Sp.filter (fun k => 9 * s ^ 2 < (1 - l k) ^ 2) with hB
    have hBq : ∑ k ∈ B, q k ≤ 1 / 9 := by
      have h9 : ∑ k ∈ B, q k * (9 * s ^ 2) ≤ ∑ k ∈ Sp, q k * (1 - l k) ^ 2 := by
        calc ∑ k ∈ B, q k * (9 * s ^ 2) ≤ ∑ k ∈ B, q k * (1 - l k) ^ 2 :=
              Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                (Finset.mem_filter.1 hk).2.le (hSpq k (Finset.mem_filter.1 hk).1).le
          _ ≤ ∑ k ∈ Sp, q k * (1 - l k) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun k hk _ => mul_nonneg (hSpq k hk).le (sq_nonneg _)
      rw [← Finset.sum_mul] at h9
      have hs9 : 0 < s ^ 2 := by positivity
      have h9' : (∑ k ∈ B, q k) * (9 * s ^ 2) ≤ 1 / 9 * (9 * s ^ 2) := by nlinarith
      exact le_of_mul_le_mul_right h9' (by positivity)
    -- the good indices lie in the window
    set G := Sp.filter (fun k => ¬ 9 * s ^ 2 < (1 - l k) ^ 2) with hG
    have hGw : ∀ k ∈ G, 4 / 5 * (2 * |μ|) ≤ |θ k| ∧ |θ k| ≤ 5 / 4 * (2 * |μ|) := by
      intro k hk
      have hkSp := (Finset.mem_filter.1 hk).1
      have hkS := (Finset.mem_filter.1 hkSp).1
      have hgood := not_lt.1 (Finset.mem_filter.1 hk).2
      have habs : |1 - l k| ≤ 3 * s := by
        have h9 : (1 - l k) ^ 2 ≤ (3 * s) ^ 2 := by nlinarith
        exact abs_le_of_sq_le_sq' h9 (by positivity) |> fun h => abs_le.2 h
      have hsinl : |Real.sin (θ k / 2)| * (l k * r) = |μ| := by
        have h3 := H3 k hkS
        have hqk := hSpq k hkSp
        simp only [hl]
        rw [show a k / (q k * r) * r = a k / q k by field_simp]
        rw [mul_div_assoc', h3]
        field_simp
      exact window_of_lambda hμpos hμs hs (hθ k hkS) habs hsinl
    have hsplit : ∑ k ∈ Sp, q k = ∑ k ∈ B, q k + ∑ k ∈ G, q k :=
      (Finset.sum_filter_add_sum_filter_not Sp _ q).symm
    have hGq : 1 - 1 / 9 ≤ ∑ k ∈ G, q k := by linarith
    linarith [hwin_mono G (Finset.filter_subset _ _) hGw]

end QCertBench.KODIST
