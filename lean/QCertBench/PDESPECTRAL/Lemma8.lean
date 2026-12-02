import QCertBench.PDESPECTRAL.Lemma8Alg
import QCertBench.PDESPECTRAL.Norms

/-!
# PDESPECTRAL: Lemma 8 (non-periodic conditions)

The source's proof (pp. 38–40), with the corrections of PSP-3 and R8.

* **`σ_max ≤ n⁴` for `n ≥ 2`** (B.5): `σ_max ≤ ‖D̄‖_F`. Rows `k ≤ n − 2` have entries
  `|r(r² − k²)/σ_k| ≤ n³`, and the two boundary rows have entries of size `1`. So
  `‖D̄‖_F² ≤ (n + 1)((n − 1)n⁶ + 2) ≤ n⁸`.
* **`σ_min ≥ 1/16` for `n ≥ 1`** (B.6)–(B.19): back-substitution. With `b = D̄x`, `y = D_n x` and
  `b′ = D_n y`:
  - `b′_k = b_k` for `k ≤ n − 2`, and `b′_{n−1} = b′_n = 0`;
  - (B.11) `2(l+1) y_{l+1} = σ_l b′_l − b′_{l+2}`, so `Y = ∑_{l=1}^n |y_l|² ≤ (5/2)‖b‖²`;
  - (B.15) `2r x_r = y_{r−1} − y_{r+1}` for `r ≥ 2`, so `∑_{r≥2} |x_r|² ≤ Y/4` and, since
    `∑_{r≥2} 1/r² ≤ 1`, `(∑_{r≥2} |x_r|)² ≤ Y`;
  - (B.17) the boundary rows `b_n = ∑ x_r` and `b_{n−1} = ∑ (−1)^r x_r` with the parallelogram law
    give `|x₀|² + |x₁|² ≤ |b_n|² + |b_{n−1}|² + 2Y`.

  Altogether `‖x‖² ≤ 7‖b‖²`, so `‖x‖ ≤ √7 ‖b‖ ≤ 16‖b‖`.
-/

namespace QCertBench.PDESPECTRAL

open Matrix Finset

noncomputable section

/-! ### `σ_max`: the Frobenius norm -/

/-- `σ_max(M) ≤ ‖M‖_F`. -/
lemma sigmaMaxLe_of_frob {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∑ i, ∑ k, ‖M i k‖ ^ 2 ≤ s ^ 2) : SigmaMaxLe M s := by
  refine sigmaMaxLe_of_sq hs fun v => ?_
  have hv0 : 0 ≤ ∑ k, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow : ∀ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ (∑ k, ‖M i k‖ ^ 2) * ∑ k, ‖v k‖ ^ 2 := by
    intro i
    have h1 : ‖(M *ᵥ v) i‖ ≤ ∑ k, ‖M i k‖ * ‖v k‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    calc ‖(M *ᵥ v) i‖ ^ 2 ≤ (∑ k, ‖M i k‖ * ‖v k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ k, ‖M i k‖ ^ 2) * ∑ k, ‖v k‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ ∑ i, (∑ k, ‖M i k‖ ^ 2) * ∑ k, ‖v k‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i, ∑ k, ‖M i k‖ ^ 2) * ∑ k, ‖v k‖ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ s ^ 2 * ∑ k, ‖v k‖ ^ 2 := mul_le_mul_of_nonneg_right h hv0

/-- Each entry of `D̄^{(2)}_n` (4.60): at most `n³` in rows `k ≤ n − 2`, and of size `1` in the two
boundary rows. -/
lemma dbarCheb_entry_sq_le (n : ℕ) (k r : Fin (n + 1)) :
    ‖dbarCheb n k r‖ ^ 2 ≤ if (k : ℕ) + 1 < n then (n : ℝ) ^ 6 else 1 := by
  have hk := k.isLt
  have hr := r.isLt
  rw [eq460]
  by_cases h1 : (k : ℕ) = n
  · rw [ite_eq_left h1, ite_eq_right (show ¬ ((k : ℕ) + 1 < n) by omega)]
    simp
  by_cases h2 : (k : ℕ) + 1 = n
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (show ¬ ((k : ℕ) + 1 < n) by omega)]
    simp
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (show (k : ℕ) + 1 < n by omega)]
  split_ifs with h3
  · -- the `D_n²` part
    have hσ : 1 ≤ sigmaC k := by unfold sigmaC; split_ifs <;> norm_num
    have hK : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    have hKR : ((k : ℕ) : ℝ) ≤ (r : ℕ) := by exact_mod_cast (by omega : (k : ℕ) ≤ r)
    have hRn : ((r : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : (r : ℕ) ≤ n)
    have hR0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
    set R : ℝ := ((r : ℕ) : ℝ)
    set K : ℝ := ((k : ℕ) : ℝ)
    have hnum0 : 0 ≤ R * (R ^ 2 - K ^ 2) := mul_nonneg hR0 (by nlinarith)
    have hval0 : 0 ≤ R * (R ^ 2 - K ^ 2) / sigmaC k := div_nonneg hnum0 (by linarith)
    have hval : R * (R ^ 2 - K ^ 2) / sigmaC k ≤ (n : ℝ) ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      have : R * (R ^ 2 - K ^ 2) ≤ R ^ 3 := by nlinarith
      have h3' : R ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hR0 hRn 3
      nlinarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hval0]
    calc (R * (R ^ 2 - K ^ 2) / sigmaC k) ^ 2 ≤ ((n : ℝ) ^ 3) ^ 2 :=
          pow_le_pow_left₀ hval0 hval 2
      _ = (n : ℝ) ^ 6 := by ring
  · simp

theorem lemma8_max (n : ℕ) (hn : 2 ≤ n) : SigmaMaxLe (dbarCheb n) ((n : ℝ) ^ 4) := by
  refine sigmaMaxLe_of_frob _ (by positivity) ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set g : ℕ → ℝ := fun k => if k + 1 < m + 2 then ((m + 2 : ℕ) : ℝ) ^ 6 else 1 with hg
  calc ∑ i, ∑ k, ‖dbarCheb (m + 2) i k‖ ^ 2 ≤ ∑ i : Fin (m + 2 + 1), ∑ _k : Fin (m + 2 + 1), g i :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => dbarCheb_entry_sq_le _ i k
    _ = ((m + 2 + 1 : ℕ) : ℝ) * ∑ i ∈ range (m + 2 + 1), g i := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range g]
    _ = ((m + 2 + 1 : ℕ) : ℝ) * ((m + 1) * ((m + 2 : ℕ) : ℝ) ^ 6 + 2) := by
        congr 1
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have : ∑ x ∈ range (m + 1), g x = ∑ _x ∈ range (m + 1), ((m + 2 : ℕ) : ℝ) ^ 6 :=
          Finset.sum_congr rfl fun x hx => by
            rw [Finset.mem_range] at hx
            simp only [hg]
            rw [ite_eq_left (by omega)]
        rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [hg]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        push_cast
        ring
    _ ≤ (((m + 2 : ℕ) : ℝ) ^ 4) ^ 2 := by
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ m + 2) 5,
          pow_nonneg hm 5, pow_nonneg (by linarith : (0 : ℝ) ≤ m + 2) 5]

/-! ### `σ_min`: back-substitution -/

/-- `∑_{r < M} 1/(r+2)² ≤ 1 − 1/(M+1)`. -/
lemma sum_inv_sq_le (M : ℕ) : ∑ r ∈ range M, 1 / ((r : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have key : 1 / ((M : ℝ) + 2) ^ 2 ≤ 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast
    rw [show (M : ℝ) + 1 + 1 = M + 2 by ring]
    linarith

/-- Shift by two: `∑_{l < N} g(l + 2) ≤ ∑_{k < N + 2} g k` for `g ≥ 0`. -/
lemma sum_shift_two_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (N : ℕ) :
    ∑ l ∈ range N, g (l + 2) ≤ ∑ k ∈ range (N + 2), g k := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  linarith [hg 0, hg 1]

/-- `(2a + c)² ≤ 5(a² + c²)`. -/
lemma two_add_sq_le (a c : ℝ) : (2 * a + c) ^ 2 ≤ 5 * (a ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - 2 * c)]

/-- **The lower bound** `‖x‖² ≤ 7‖D̄x‖²` for `n ≥ 1`. -/
lemma lemma8_min_sq (n : ℕ) (hn : 1 ≤ n) (v : Fin (n + 1) → ℂ) :
    ∑ i, ‖v i‖ ^ 2 ≤ 7 * ∑ i, ‖(dbarCheb n *ᵥ v) i‖ ^ 2 := by
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  set x := extZ n v with hx
  set y := dop n x with hy
  set bp := dop n y with hbp
  set bb := extZ n (dbarCheb n *ᵥ v) with hbb
  -- the sums over `Fin (n + 1)` as sums over `range (n + 1)`
  have hX : ∑ i, ‖v i‖ ^ 2 = ∑ r ∈ range (n + 1), ‖x r‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => ‖x r‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx, extZ, dite_eq_left i.isLt]
  have hBdef : ∑ i, ‖(dbarCheb n *ᵥ v) i‖ ^ 2 = ∑ k ∈ range (n + 1), ‖bb k‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => ‖bb r‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbb, extZ, dite_eq_left i.isLt]
  rw [hX, hBdef]
  set B := ∑ k ∈ range (n + 1), ‖bb k‖ ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- facts from the algebra
  have hy0 : ∀ k, n ≤ k → y k = 0 := fun k hk => dop_eq_zero_of_ge n x hk
  have hbp0 : ∀ k, n ≤ k → bp k = 0 := fun k hk => dop_eq_zero_of_ge n y hk
  have hbpn0 : bp n₀ = 0 := dop_eq_zero_of n y n₀ fun s h1 h2 => hy0 s (by omega)
  have hrows : ∀ k, k < n + 1 → bb k = bp k +
      (if k = n then ∑ r ∈ range (n + 1), x r
       else if k + 1 = n then ∑ r ∈ range (n + 1), (-1) ^ r * x r else 0) :=
    fun k hk => dbarCheb_mulVec_ext n v k hk
  have hbp_le : ∀ k, k < n + 1 → ‖bp k‖ ≤ ‖bb k‖ := by
    intro k hk
    by_cases h1 : k = n
    · rw [hbp0 k (by omega), norm_zero]; exact norm_nonneg _
    · by_cases h2 : k + 1 = n
      · have : k = n₀ := by omega
        rw [this, hbpn0, norm_zero]; exact norm_nonneg _
      · rw [hrows k hk, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hbp_sq : ∀ k, ‖bp k‖ ^ 2 ≤ (if k < n + 1 then ‖bb k‖ ^ 2 else 0) := by
    intro k
    split_ifs with hk
    · exact pow_le_pow_left₀ (norm_nonneg _) (hbp_le k hk) 2
    · rw [hbp0 k (by omega), norm_zero]; norm_num
  have hyrel : ∀ l, l + 1 ≤ n →
      2 * ((l + 1 : ℕ) : ℂ) * y (l + 1) = ((sigmaC l : ℝ) : ℂ) * bp l - bp (l + 2) :=
    fun l hl => (dop_telescope n y l hl).symm
  have hxrel : ∀ r, r + 2 ≤ n → 2 * ((r + 2 : ℕ) : ℂ) * x (r + 2) = y (r + 1) - y (r + 3) := by
    intro r hr
    have := dop_telescope n x (r + 1) (by omega)
    rw [sigmaC_succ, Complex.ofReal_one, one_mul, show r + 1 + 2 = r + 3 from rfl,
      show r + 1 + 1 = r + 2 from rfl] at this
    exact this.symm
  -- the sums of `‖b′‖²`
  have hS1 : ∑ l ∈ range n, ‖bp l‖ ^ 2 ≤ B := by
    calc ∑ l ∈ range n, ‖bp l‖ ^ 2 ≤ ∑ l ∈ range (n + 1), ‖bp l‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => sq_nonneg _
      _ ≤ B := Finset.sum_le_sum fun k hk => by
          have := hbp_sq k
          rwa [ite_eq_left (Finset.mem_range.1 hk)] at this
  have hS2 : ∑ l ∈ range n, ‖bp (l + 2)‖ ^ 2 ≤ B := by
    calc ∑ l ∈ range n, ‖bp (l + 2)‖ ^ 2 ≤ ∑ k ∈ range (n + 2), ‖bp k‖ ^ 2 :=
          sum_shift_two_le (fun k => ‖bp k‖ ^ 2) (fun _ => sq_nonneg _) n
      _ = ∑ k ∈ range (n + 1), ‖bp k‖ ^ 2 := by
          rw [Finset.sum_range_succ, hbp0 (n + 1) (by omega), norm_zero]; ring
      _ ≤ B := Finset.sum_le_sum fun k hk => by
          have := hbp_sq k
          rwa [ite_eq_left (Finset.mem_range.1 hk)] at this
  -- (B.11): the bound on `Y`
  set Y := ∑ l ∈ range n, ‖y (l + 1)‖ ^ 2 with hYdef
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hYb : Y ≤ 5 / 2 * B := by
    have hterm : ∀ l ∈ range n, ‖y (l + 1)‖ ^ 2 ≤ 5 / 4 * (‖bp l‖ ^ 2 + ‖bp (l + 2)‖ ^ 2) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have h1 := congrArg norm (hyrel l (by omega))
      rw [norm_mul, norm_mul] at h1
      have hσ : ‖((sigmaC l : ℝ) : ℂ)‖ ≤ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sigmaC_pos l)]
        exact sigmaC_le_two l
      have h2 : ‖((sigmaC l : ℝ) : ℂ) * bp l - bp (l + 2)‖ ≤ 2 * ‖bp l‖ + ‖bp (l + 2)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        nlinarith [norm_nonneg (bp l)]
      have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
      have hc : (2 : ℝ) ≤ ‖(2 : ℂ)‖ * ‖((l + 1 : ℕ) : ℂ)‖ := by
        rw [hn2, Complex.norm_natCast]
        have : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l + 1)
        linarith
      have h3 : 2 * ‖y (l + 1)‖ ≤ 2 * ‖bp l‖ + ‖bp (l + 2)‖ := by
        have := mul_le_mul_of_nonneg_right hc (norm_nonneg (y (l + 1)))
        linarith [h1, h2]
      have h4 := pow_le_pow_left₀ (by positivity) h3 2
      have h5 := two_add_sq_le ‖bp l‖ ‖bp (l + 2)‖
      nlinarith
    calc Y ≤ ∑ l ∈ range n, 5 / 4 * (‖bp l‖ ^ 2 + ‖bp (l + 2)‖ ^ 2) := Finset.sum_le_sum hterm
      _ = 5 / 4 * (∑ l ∈ range n, ‖bp l‖ ^ 2 + ∑ l ∈ range n, ‖bp (l + 2)‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 5 / 4 * (B + B) := by gcongr
      _ = 5 / 2 * B := by ring
  -- the sums of `‖y‖²` used below
  have hT1 : ∑ r ∈ range n₀, ‖y (r + 1)‖ ^ 2 ≤ Y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _
  have hT2 : ∑ r ∈ range n₀, ‖y (r + 3)‖ ^ 2 ≤ Y := by
    calc ∑ r ∈ range n₀, ‖y (r + 3)‖ ^ 2 ≤ ∑ k ∈ range (n₀ + 2), ‖y (k + 1)‖ ^ 2 :=
          sum_shift_two_le (fun k => ‖y (k + 1)‖ ^ 2) (fun _ => sq_nonneg _) n₀
      _ = Y := by
          rw [hYdef, show n₀ + 2 = n + 1 by omega, Finset.sum_range_succ, hy0 (n + 1) (by omega),
            norm_zero]
          ring
  -- (B.15): the entries `x_r`, `r ≥ 2`
  have hxr : ∀ r ∈ range n₀, ‖x (r + 2)‖ ≤ (1 / (2 * ((r : ℝ) + 2))) *
      (‖y (r + 1)‖ + ‖y (r + 3)‖) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have h1 := congrArg norm (hxrel r (by omega))
    rw [norm_mul, norm_mul, Complex.norm_natCast] at h1
    simp only [Complex.norm_ofNat] at h1
    have h2 : ‖y (r + 1) - y (r + 3)‖ ≤ ‖y (r + 1)‖ + ‖y (r + 3)‖ := norm_sub_le _ _
    rw [← h1] at h2
    push_cast at h2
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  set X := ∑ r ∈ range n₀, ‖x (r + 2)‖ ^ 2 with hXdef
  have hXb : X ≤ Y / 4 := by
    have hterm : ∀ r ∈ range n₀, ‖x (r + 2)‖ ^ 2 ≤ (‖y (r + 1)‖ ^ 2 + ‖y (r + 3)‖ ^ 2) / 8 := by
      intro r hr
      have h := hxr r hr
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hc : 1 / (2 * ((r : ℝ) + 2)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h' : ‖x (r + 2)‖ ≤ 1 / 4 * (‖y (r + 1)‖ + ‖y (r + 3)‖) :=
        h.trans (mul_le_mul_of_nonneg_right hc (by positivity))
      have h'' := pow_le_pow_left₀ (norm_nonneg _) h' 2
      nlinarith [sq_nonneg (‖y (r + 1)‖ - ‖y (r + 3)‖)]
    calc X ≤ ∑ r ∈ range n₀, (‖y (r + 1)‖ ^ 2 + ‖y (r + 3)‖ ^ 2) / 8 := Finset.sum_le_sum hterm
      _ = (∑ r ∈ range n₀, ‖y (r + 1)‖ ^ 2 + ∑ r ∈ range n₀, ‖y (r + 3)‖ ^ 2) / 8 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (Y + Y) / 8 := by gcongr
      _ = Y / 4 := by ring
  -- `A = ∑_{r ≥ 2} |x_r|` and `A² ≤ Y`
  set A := ∑ r ∈ range n₀, ‖x (r + 2)‖ with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hAb : A ^ 2 ≤ Y := by
    have h1 : A ≤ ∑ r ∈ range n₀, (1 / (2 * ((r : ℝ) + 2))) * (‖y (r + 1)‖ + ‖y (r + 3)‖) :=
      Finset.sum_le_sum hxr
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range n₀) (fun r => 1 / (2 * ((r : ℝ) + 2)))
      (fun r => ‖y (r + 1)‖ + ‖y (r + 3)‖)
    have hc : ∑ r ∈ range n₀, (1 / (2 * ((r : ℝ) + 2))) ^ 2 ≤ 1 / 4 := by
      have := sum_inv_sq_le n₀
      have hpos : (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) := by positivity
      calc ∑ r ∈ range n₀, (1 / (2 * ((r : ℝ) + 2))) ^ 2
          = 1 / 4 * ∑ r ∈ range n₀, 1 / ((r : ℝ) + 2) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            field_simp
            ring
        _ ≤ 1 / 4 * 1 := by gcongr; linarith
        _ = 1 / 4 := by ring
    have hw : ∑ r ∈ range n₀, (‖y (r + 1)‖ + ‖y (r + 3)‖) ^ 2 ≤ 4 * Y := by
      calc ∑ r ∈ range n₀, (‖y (r + 1)‖ + ‖y (r + 3)‖) ^ 2
          ≤ ∑ r ∈ range n₀, 2 * (‖y (r + 1)‖ ^ 2 + ‖y (r + 3)‖ ^ 2) :=
            Finset.sum_le_sum fun r _ => by
              nlinarith [sq_nonneg (‖y (r + 1)‖ - ‖y (r + 3)‖)]
        _ = 2 * (∑ r ∈ range n₀, ‖y (r + 1)‖ ^ 2 + ∑ r ∈ range n₀, ‖y (r + 3)‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 2 * (Y + Y) := by gcongr
        _ = 4 * Y := by ring
    have hsum0 : 0 ≤ ∑ r ∈ range n₀, (1 / (2 * ((r : ℝ) + 2))) * (‖y (r + 1)‖ + ‖y (r + 3)‖) :=
      Finset.sum_nonneg fun r _ => by positivity
    calc A ^ 2 ≤ (∑ r ∈ range n₀, (1 / (2 * ((r : ℝ) + 2))) * (‖y (r + 1)‖ + ‖y (r + 3)‖)) ^ 2 :=
          pow_le_pow_left₀ hA0 h1 2
      _ ≤ (∑ r ∈ range n₀, (1 / (2 * ((r : ℝ) + 2))) ^ 2) *
            ∑ r ∈ range n₀, (‖y (r + 1)‖ + ‖y (r + 3)‖) ^ 2 := hcs
      _ ≤ 1 / 4 * (4 * Y) := by gcongr
      _ = Y := by ring
  -- (B.17): `x₀` and `x₁` from the boundary rows
  have hsplit : ∀ f : ℕ → ℂ, ∑ r ∈ range (n + 1), f r = f 0 + f 1 + ∑ r ∈ range n₀, f (r + 2) := by
    intro f
    rw [show n + 1 = n₀ + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    ring
  have hrow_n : bb n = x 0 + x 1 + ∑ r ∈ range n₀, x (r + 2) := by
    rw [hrows n (by omega), ite_eq_left rfl, hbp0 n le_rfl, zero_add, hsplit]
  have hrow_n1 : bb n₀ = x 0 - x 1 + ∑ r ∈ range n₀, (-1) ^ r * x (r + 2) := by
    rw [hrows n₀ (by omega), ite_eq_right (show ¬ (n₀ = n) by omega), ite_eq_left (show n₀ + 1 = n by omega),
      hbpn0, zero_add, hsplit]
    simp only [pow_zero, one_mul, pow_one, neg_one_mul, pow_add]
    norm_num
    ring
  have hplus : ‖x 0 + x 1‖ ≤ ‖bb n‖ + A := by
    have : x 0 + x 1 = bb n - ∑ r ∈ range n₀, x (r + 2) := by rw [hrow_n]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have hminus : ‖x 0 - x 1‖ ≤ ‖bb n₀‖ + A := by
    have : x 0 - x 1 = bb n₀ - ∑ r ∈ range n₀, (-1) ^ r * x (r + 2) := by rw [hrow_n1]; ring
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (le_of_eq ?_)))
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hpar : ‖x 0 + x 1‖ ^ 2 + ‖x 0 - x 1‖ ^ 2 = 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ (x 0) (x 1)
    nlinarith [this]
  have hbn : ‖bb n‖ ^ 2 + ‖bb n₀‖ ^ 2 ≤ B := by
    rw [hB, show n + 1 = n₀ + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have : 0 ≤ ∑ k ∈ range n₀, ‖bb k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show n₀ + 1 = n by omega]
    linarith
  have hx01 : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ B + 2 * Y := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hplus 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hminus 2
    nlinarith [sq_nonneg (‖bb n‖ - A), sq_nonneg (‖bb n₀‖ - A)]
  -- altogether
  have htot : ∑ r ∈ range (n + 1), ‖x r‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + X := by
    rw [show n + 1 = n₀ + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    ring
  rw [htot]
  nlinarith

theorem lemma8 : Lemma8 := by
  refine ⟨lemma8_max, fun n hn => ?_⟩
  refine sigmaMinGe_of_sq (by norm_num) fun v => ?_
  have h := lemma8_min_sq n hn v
  have h0 : 0 ≤ ∑ i, ‖(dbarCheb n *ᵥ v) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end

end QCertBench.PDESPECTRAL
