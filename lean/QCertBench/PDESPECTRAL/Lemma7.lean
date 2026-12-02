import QCertBench.PDESPECTRAL.Fourier
import QCertBench.PDESPECTRAL.Norms

/-!
# PDESPECTRAL: Lemma 7 (periodic conditions)

The source's proof (p. 38), with the corrections of PSP-7.
* `σ_max`: every column of `D̄^{(2)}_n` has absolute sum at most `1 + ((k − m)π)² ≤ (2n)²` for
  `n ≥ 4` (`m = ⌊n/2⌋`, `|k − m| ≤ (n+1)/2`, `π < 3.15`). By the column-sum bound,
  `σ_max ≤ √(n+1)(2n)² ≤ (2n)^{2.5}`.
* `σ_min`: with `b = D̄v`, `b_k = −((k − m)π)² v_k` for `k ≠ m` and `b_m = ∑_k v_k` (B.2). So
  `v_k = −c_k b_k` with `c_k = 1/((k − m)π)²`, and `v_m = b_m + ∑_{k≠m} c_k b_k`. By Cauchy–Schwarz,
  `‖v‖² ≤ (1 + 2S)‖b‖²` with `S = ∑_{k≠m} c_k²` (the Frobenius norm of the inverse (B.3)), and
  `S ≤ 2ζ(4)/π⁴ = 1/45`.
-/

namespace QCertBench.PDESPECTRAL

open Matrix Finset

noncomputable section

/-- The middle index `⌊n/2⌋` as an element of `Fin (n + 1)`. -/
def mid (n : ℕ) : Fin (n + 1) := ⟨n / 2, by omega⟩

lemma val_eq_mid_iff (n : ℕ) (i : Fin (n + 1)) : (i : ℕ) = n / 2 ↔ i = mid n := by
  rw [Fin.ext_iff]
  rfl

/-- `p_k = ((k − ⌊n/2⌋)π)²`. -/
def pw (n : ℕ) (k : Fin (n + 1)) : ℝ := ((((k : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ)) * Real.pi) ^ 2

lemma pw_pos (n : ℕ) {k : Fin (n + 1)} (hk : k ≠ mid n) : 0 < pw n k := by
  have h : (((k : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ)) ≠ 0 := by
    intro h
    apply hk
    rw [← val_eq_mid_iff]
    exact_mod_cast sub_eq_zero.1 h
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero h Real.pi_ne_zero)))

/-- The entries of `D̄^{(2)}_n` (4.59), with `Fin` conditions. -/
lemma dbarPer_apply (n : ℕ) (k r : Fin (n + 1)) :
    dbarPer n k r = if k = mid n then 1 else if k = r then ((-pw n k : ℝ) : ℂ) else 0 := by
  have h := eq459 n k r
  by_cases hk : k = mid n
  · rw [h, ite_eq_left ((val_eq_mid_iff n k).2 hk), ite_eq_left hk]
  · rw [h, ite_eq_right (fun e => hk ((val_eq_mid_iff n k).1 e)), ite_eq_right hk, pw]

/-- `D̄^{(2)}_n v`, row by row (from (4.59)). -/
lemma dbarPer_mulVec_apply (n : ℕ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (dbarPer n *ᵥ v) i = if i = mid n then ∑ k, v k else ((-pw n i : ℝ) : ℂ) * v i := by
  simp only [mulVec, dotProduct, dbarPer_apply]
  split_ifs with h
  · simp
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The column sums of `D̄^{(2)}_n`. -/
lemma colSum_dbarPer (n : ℕ) (k : Fin (n + 1)) : ∑ i, ‖dbarPer n i k‖ ≤ 1 + pw n k := by
  have h : ∀ i, ‖dbarPer n i k‖ ≤ (if i = mid n then 1 else 0) + (if i = k then pw n k else 0) := by
    intro i
    rw [dbarPer_apply]
    by_cases h1 : i = mid n
    · rw [ite_eq_left h1, ite_eq_left h1, norm_one]
      have : 0 ≤ (if i = k then pw n k else 0) := by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      linarith
    · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
      by_cases h2 : i = k
      · subst h2
        rw [ite_eq_left rfl, ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (sq_nonneg _)]
      · rw [ite_eq_right h2, ite_eq_right h2, norm_zero]
  calc ∑ i, ‖dbarPer n i k‖ ≤ ∑ i, ((if i = mid n then 1 else 0) + (if i = k then pw n k else 0)) :=
        Finset.sum_le_sum fun i _ => h i
    _ = 1 + pw n k := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (mem_univ _),
          ite_eq_left (mem_univ _)]

lemma pw_le (n : ℕ) (k : Fin (n + 1)) : pw n k ≤ (((n : ℝ) + 1) / 2) ^ 2 * Real.pi ^ 2 := by
  have hk := k.isLt
  have h1 : 2 * (k : ℕ) ≤ 2 * (n / 2) + n + 1 := by omega
  have h2 : 2 * (n / 2) ≤ 2 * (k : ℕ) + n + 1 := by omega
  have h1' : 2 * ((k : ℕ) : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + n + 1 := by exact_mod_cast h1
  have h2' : 2 * ((n / 2 : ℕ) : ℝ) ≤ 2 * ((k : ℕ) : ℝ) + n + 1 := by exact_mod_cast h2
  have hsq : (((k : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ)) ^ 2 ≤ (((n : ℝ) + 1) / 2) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  rw [pw, mul_pow]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

lemma colSum_le (n : ℕ) (hn : 4 ≤ n) (k : Fin (n + 1)) :
    ∑ i, ‖dbarPer n i k‖ ≤ (2 * (n : ℝ)) ^ 2 := by
  refine (colSum_dbarPer n k).trans ?_
  have hpi : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have := pw_le n k
  have h3 : (((n : ℝ) + 1) / 2) ^ 2 * Real.pi ^ 2 ≤ (((n : ℝ) + 1) / 2) ^ 2 * 3.15 ^ 2 :=
    mul_le_mul_of_nonneg_left hpi (sq_nonneg _)
  nlinarith

/-- `√(n+1)(2n)² ≤ (2n)^{5/2}` for `n ≥ 1`. -/
lemma sqrt_mul_le_rpow (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ)) ^ 2 ≤ (2 * (n : ℝ)) ^ ((5 : ℝ) / 2) := by
  have hpos : (0 : ℝ) < 2 * n := by positivity
  rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_two,
    ← Real.sqrt_eq_rpow, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (sq_nonneg _)
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  linarith

/-- `∑_{k ≠ m} 1/(k − m)⁴ ≤ π⁴/45`: each side of `m` is a partial sum of `ζ(4) = π⁴/90`. -/
lemma sum_inv_pow_four_le (n : ℕ) :
    ∑ k ∈ univ.erase (mid n), 1 / ((((k : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ)) ^ 4) ≤ Real.pi ^ 4 / 45 := by
  set m := n / 2 with hm
  set f : ℕ → ℝ := fun j => 1 / (j : ℝ) ^ 4 with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
  have hz : ∀ s : Finset ℕ, ∑ j ∈ s, f j ≤ Real.pi ^ 4 / 90 :=
    fun s => sum_le_hasSum s (fun j _ => hf0 j) hasSum_zeta_four
  -- the two sides
  set E := univ.erase (mid n)
  have hsplit := (Finset.sum_filter_add_sum_filter_not E (fun k : Fin (n + 1) => m < (k : ℕ))
    (fun k => 1 / ((((k : ℕ) : ℝ) - (m : ℝ)) ^ 4))).symm
  rw [hsplit]
  have hA : ∑ k ∈ E.filter (fun k : Fin (n + 1) => m < (k : ℕ)),
      1 / ((((k : ℕ) : ℝ) - (m : ℝ)) ^ 4) ≤ Real.pi ^ 4 / 90 := by
    have hinj : Set.InjOn (fun k : Fin (n + 1) => (k : ℕ) - m)
        (E.filter (fun k : Fin (n + 1) => m < (k : ℕ)) : Set (Fin (n + 1))) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      exact Fin.ext (by omega)
    calc ∑ k ∈ E.filter (fun k : Fin (n + 1) => m < (k : ℕ)), 1 / ((((k : ℕ) : ℝ) - (m : ℝ)) ^ 4)
        = ∑ k ∈ E.filter (fun k : Fin (n + 1) => m < (k : ℕ)), f ((k : ℕ) - m) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_filter] at hk
          simp only [hf]
          rw [Nat.cast_sub hk.2.le]
      _ = ∑ j ∈ (E.filter (fun k : Fin (n + 1) => m < (k : ℕ))).image
            (fun k : Fin (n + 1) => (k : ℕ) - m), f j := (Finset.sum_image hinj).symm
      _ ≤ Real.pi ^ 4 / 90 := hz _
  have hB : ∑ k ∈ E.filter (fun k : Fin (n + 1) => ¬ m < (k : ℕ)),
      1 / ((((k : ℕ) : ℝ) - (m : ℝ)) ^ 4) ≤ Real.pi ^ 4 / 90 := by
    have hinj : Set.InjOn (fun k : Fin (n + 1) => m - (k : ℕ))
        (E.filter (fun k : Fin (n + 1) => ¬ m < (k : ℕ)) : Set (Fin (n + 1))) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      exact Fin.ext (by omega)
    calc ∑ k ∈ E.filter (fun k : Fin (n + 1) => ¬ m < (k : ℕ)), 1 / ((((k : ℕ) : ℝ) - (m : ℝ)) ^ 4)
        = ∑ k ∈ E.filter (fun k : Fin (n + 1) => ¬ m < (k : ℕ)), f (m - (k : ℕ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_filter] at hk
          simp only [hf]
          rw [Nat.cast_sub (by omega)]
          ring
      _ = ∑ j ∈ (E.filter (fun k : Fin (n + 1) => ¬ m < (k : ℕ))).image
            (fun k : Fin (n + 1) => m - (k : ℕ)), f j := (Finset.sum_image hinj).symm
      _ ≤ Real.pi ^ 4 / 90 := hz _
  linarith

/-- `S = ∑_{k≠m} c_k² ≤ 1/45` with `c_k = 1/p_k`. -/
lemma sum_inv_pw_sq_le (n : ℕ) : ∑ k ∈ univ.erase (mid n), (1 / pw n k) ^ 2 ≤ 1 / 45 := by
  have hpi : 0 < Real.pi ^ 4 := by positivity
  have h := sum_inv_pow_four_le n
  have heq : ∀ k : Fin (n + 1), (1 / pw n k) ^ 2 =
      (1 / Real.pi ^ 4) * (1 / ((((k : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ)) ^ 4)) := by
    intro k
    rw [pw]
    field_simp
  simp_rw [heq]
  rw [← Finset.mul_sum]
  calc 1 / Real.pi ^ 4 * ∑ k ∈ univ.erase (mid n), 1 / ((((k : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ)) ^ 4)
      ≤ 1 / Real.pi ^ 4 * (Real.pi ^ 4 / 45) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / 45 := by field_simp

/-- **The lower bound** `‖v‖² ≤ 2‖D̄v‖²`. -/
lemma norm_sq_le_dbarPer (n : ℕ) (v : Fin (n + 1) → ℂ) :
    ∑ i, ‖v i‖ ^ 2 ≤ 2 * ∑ i, ‖(dbarPer n *ᵥ v) i‖ ^ 2 := by
  set b := dbarPer n *ᵥ v with hb
  set m := mid n
  set E := univ.erase m
  have hm : m ∈ (univ : Finset (Fin (n + 1))) := mem_univ m
  -- `v_k = −c_k b_k` off the middle row
  have hoff : ∀ k ∈ E, ‖v k‖ = (1 / pw n k) * ‖b k‖ := by
    intro k hk
    have hk' : k ≠ m := Finset.ne_of_mem_erase hk
    have hp := pw_pos n hk'
    rw [hb, dbarPer_mulVec_apply, ite_eq_right hk', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos hp]
    field_simp
  -- the middle row: `v_m = b_m − ∑_{k≠m} v_k`
  have hmid : ‖v m‖ ≤ ‖b m‖ + ∑ k ∈ E, (1 / pw n k) * ‖b k‖ := by
    have hbm : b m = ∑ k, v k := by rw [hb, dbarPer_mulVec_apply, ite_eq_left rfl]
    have : v m = b m - ∑ k ∈ E, v k := by
      rw [hbm, ← Finset.add_sum_erase _ _ hm]
      ring
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (le_of_eq ?_)))
    exact Finset.sum_congr rfl fun k hk => hoff k hk
  -- Cauchy–Schwarz with the weights `1` (middle) and `c_k`
  set w : Fin (n + 1) → ℝ := fun i => if i = m then 1 else 1 / pw n i with hw
  have hS := sum_inv_pw_sq_le n
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (n + 1))) w (fun i => ‖b i‖)
  have hw1 : ∑ i, w i * ‖b i‖ = ‖b m‖ + ∑ k ∈ E, (1 / pw n k) * ‖b k‖ := by
    rw [← Finset.add_sum_erase _ _ hm]
    simp only [hw, ↓reduceIte, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  have hw2 : ∑ i, w i ^ 2 = 1 + ∑ k ∈ E, (1 / pw n k) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ hm]
    simp only [hw, ↓reduceIte, one_pow]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  rw [hw1, hw2] at hcs
  set B := ∑ i, ‖b i‖ ^ 2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmid2 : ‖v m‖ ^ 2 ≤ (1 + ∑ k ∈ E, (1 / pw n k) ^ 2) * B :=
    (pow_le_pow_left₀ (norm_nonneg _) hmid 2).trans hcs
  have hrest : ∑ k ∈ E, ‖v k‖ ^ 2 ≤ (∑ k ∈ E, (1 / pw n k) ^ 2) * B := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hoff k hk, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Finset.single_le_sum (f := fun i => ‖b i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ k)
  rw [← Finset.add_sum_erase _ _ hm]
  nlinarith

theorem lemma7 : Lemma7 := by
  intro n hn
  refine ⟨?_, ?_⟩
  · have h := sigmaMaxLe_of_colSum (dbarPer n) (by positivity) (colSum_le n hn)
    exact sigmaMaxLe_mono h (sqrt_mul_le_rpow n (by omega))
  · refine sigmaMinGe_of_sq (by positivity) fun v => ?_
    have h := norm_sq_le_dbarPer n v
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

end

end QCertBench.PDESPECTRAL
