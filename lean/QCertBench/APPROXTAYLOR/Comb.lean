import QCertBench.APPROXTAYLOR.Cor66

/-!
# APPROXTAYLOR: the inductive combination of Theorem 68's proof

`f_{[1,k+1]} = ½(1 − S_k) f_{[1,k]} + ½(1 + S_k) f_{k+1}` (`comb`), with `S_k` a real polynomial near
`sign(x − g_k)` away from `g_k`, `g_k = (x_k + r_k + x_{k+1} − r_{k+1})/2` the midpoint of the gap or overlap
between the `k`-th and `(k+1)`-th intervals (R11, APPROXTAYLOR-6; the printed "`(x_i + x_j)/2`" has `i`
undefined). With the ends `x_j ± r_j` nondecreasing (R10) and adjacent gaps of size at least `δ`, the
switching zone `(g_k − δ/2, g_k + δ/2)` lies in the gap or in `I_k ∩ I_{k+1}` (`geom_left`, `geom_right`,
`geom_zone`). `comb_bounds` is the induction (65)–(67) of the proof: the error grows by at most `e` per step,
and the bounds by `m + e` and, away from the intervals, by `e` are kept because `f_{[1,k+1]}` is a
point-wise convex combination.
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial

noncomputable section

/-- `g_k = (x_k + r_k + x_{k+1} − r_{k+1})/2`: the midpoint of the gap (or overlap) between the `k`-th and
`(k+1)`-th intervals. -/
def gmid (x r : ℕ → ℝ) (j : ℕ) : ℝ := (x j + r j + x (j + 1) - r (j + 1)) / 2

/-- `f_{[1,1]} = f_1`, `f_{[1,k+1]} = ½(1 − S_k) f_{[1,k]} + ½(1 + S_k) f_{k+1}` (indices from `0`). -/
def comb (P : ℕ → ℂ[X]) (S : ℕ → ℝ[X]) : ℕ → ℂ[X]
  | 0 => P 0
  | k + 1 => C (1 / 2 : ℂ) * ((1 - (S k).map Complex.ofRealHom) * comb P S k +
      (1 + (S k).map Complex.ofRealHom) * P (k + 1))

theorem comb_eval (P : ℕ → ℂ[X]) (S : ℕ → ℝ[X]) (k : ℕ) (y : ℝ) :
    (comb P S (k + 1)).eval (y : ℂ) =
      (((1 - (S k).eval y) / 2 : ℝ) : ℂ) * (comb P S k).eval (y : ℂ) +
        (((1 + (S k).eval y) / 2 : ℝ) : ℂ) * (P (k + 1)).eval (y : ℂ) := by
  simp only [comb, eval_mul, eval_C, eval_add, eval_sub, eval_one, eval_map_ofReal]
  push_cast
  ring

theorem natDegree_comb {P : ℕ → ℂ[X]} {S : ℕ → ℝ[X]} {N : ℕ} (hP : ∀ j, (P j).natDegree ≤ N)
    (hS : ∀ j, (S j).natDegree ≤ N) : ∀ k, (comb P S k).natDegree ≤ (2 * k + 1) * N
  | 0 => by simpa [comb] using hP 0
  | k + 1 => by
    have ih := natDegree_comb hP hS k
    have hSm : ((S k).map Complex.ofRealHom).natDegree ≤ N := natDegree_map_le.trans (hS k)
    have h1 : (1 - (S k).map Complex.ofRealHom).natDegree ≤ N :=
      (natDegree_sub_le _ _).trans (max_le (by simp) hSm)
    have h2 : (1 + (S k).map Complex.ofRealHom).natDegree ≤ N :=
      (natDegree_add_le _ _).trans (max_le (by simp) hSm)
    have e : (2 * (k + 1) + 1) * N = N + (2 * k + 1) * N + N := by ring
    simp only [comb]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · calc ((1 - (S k).map Complex.ofRealHom) * comb P S k).natDegree
          ≤ N + (2 * k + 1) * N := natDegree_mul_le.trans (Nat.add_le_add h1 ih)
        _ ≤ (2 * (k + 1) + 1) * N := by rw [e]; exact Nat.le_add_right _ _
    · calc ((1 + (S k).map Complex.ofRealHom) * P (k + 1)).natDegree
          ≤ N + N := natDegree_mul_le.trans (Nat.add_le_add h2 (hP _))
        _ ≤ (2 * (k + 1) + 1) * N := by rw [e]; omega

/-! ### The convex combination -/

theorem norm_comb_sub_le {s : ℝ} (hs : |s| ≤ 1) (u v w : ℂ) :
    ‖(((1 - s) / 2 : ℝ) : ℂ) * u + (((1 + s) / 2 : ℝ) : ℂ) * v - w‖ ≤
      (1 - s) / 2 * ‖u - w‖ + (1 + s) / 2 * ‖v - w‖ := by
  have h := abs_le.mp hs
  have h1 : 0 ≤ (1 - s) / 2 := by linarith
  have h2 : 0 ≤ (1 + s) / 2 := by linarith
  have e : (((1 - s) / 2 : ℝ) : ℂ) * u + (((1 + s) / 2 : ℝ) : ℂ) * v - w =
      (((1 - s) / 2 : ℝ) : ℂ) * (u - w) + (((1 + s) / 2 : ℝ) : ℂ) * (v - w) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1,
    Real.norm_of_nonneg h2]

theorem norm_comb_le {s : ℝ} (hs : |s| ≤ 1) (u v : ℂ) :
    ‖(((1 - s) / 2 : ℝ) : ℂ) * u + (((1 + s) / 2 : ℝ) : ℂ) * v‖ ≤
      (1 - s) / 2 * ‖u‖ + (1 + s) / 2 * ‖v‖ := by
  simpa using norm_comb_sub_le hs u v 0

/-! ### Geometry of the switching zone -/

/-- Left of the zone, a point of the `(k+1)`-th interval lies in the `k`-th. -/
theorem geom_left {xk rk xk1 rk1 δ y : ℝ} (hgap : δ ≤ |xk1 - xk - (rk1 + rk)|) (hδ : 0 < δ)
    (hl : xk - rk ≤ xk1 - rk1) (hy : y ∈ Set.Icc (xk1 - rk1) (xk1 + rk1))
    (hyg : y ≤ (xk + rk + xk1 - rk1) / 2 - δ / 2) : y ∈ Set.Icc (xk - rk) (xk + rk) := by
  rcases le_abs.mp hgap with h | h
  · exfalso
    linarith [hy.1]
  · exact ⟨by linarith [hy.1], by linarith⟩

/-- Right of the zone, a point at most `x_k + r_k` lies in the `(k+1)`-th interval. -/
theorem geom_right {xk rk xk1 rk1 δ y : ℝ} (hgap : δ ≤ |xk1 - xk - (rk1 + rk)|) (hδ : 0 < δ)
    (hr : xk + rk ≤ xk1 + rk1) (hy : y ≤ xk + rk)
    (hyg : (xk + rk + xk1 - rk1) / 2 + δ / 2 ≤ y) : y ∈ Set.Icc (xk1 - rk1) (xk1 + rk1) := by
  rcases le_abs.mp hgap with h | h
  · exfalso
    linarith
  · exact ⟨by linarith, by linarith⟩

/-- In the zone, a point of `I_{≤k}` (at most `x_k + r_k`) or of `I_{k+1}` (at least
`x_{k+1} − r_{k+1}`) lies in both `I_k` and `I_{k+1}`. -/
theorem geom_zone {xk rk xk1 rk1 δ y : ℝ} (hgap : δ ≤ |xk1 - xk - (rk1 + rk)|)
    (hl : xk - rk ≤ xk1 - rk1) (hr : xk + rk ≤ xk1 + rk1)
    (hy : y ≤ xk + rk ∨ xk1 - rk1 ≤ y)
    (hlo : (xk + rk + xk1 - rk1) / 2 - δ / 2 < y) (hhi : y < (xk + rk + xk1 - rk1) / 2 + δ / 2) :
    y ∈ Set.Icc (xk - rk) (xk + rk) ∧ y ∈ Set.Icc (xk1 - rk1) (xk1 + rk1) := by
  rcases le_abs.mp hgap with h | h
  · exfalso
    rcases hy with hy | hy <;> linarith
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The right ends `x_j + r_j` are nondecreasing along the indices. -/
theorem right_end_mono {J : ℕ} {x r : ℕ → ℝ}
    (hends : ∀ j, j + 1 < J → x j - r j ≤ x (j + 1) - r (j + 1) ∧ x j + r j ≤ x (j + 1) + r (j + 1))
    {i k : ℕ} (hik : i ≤ k) (hk : k < J) : x i + r i ≤ x k + r k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ n hin ih => exact (ih (by omega)).trans (hends n (by omega)).2

/-! ### The induction -/

/-- **The induction (65)–(67) of Theorem 68's proof**, with the corrected switching points. For `k < J`:
the error on `I_{≤k}` is at most `(k + 1) e`, the polynomial is bounded by `m + e` on `[−1, 1]`, and by `e`
away from every `I_i + [−δ/2, δ/2]`, `i ≤ k`. -/
theorem comb_bounds {J : ℕ} {x r : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hends : ∀ j, j + 1 < J → x j - r j ≤ x (j + 1) - r (j + 1) ∧ x j + r j ≤ x (j + 1) + r (j + 1))
    (hgap : ∀ j, j + 1 < J → δ ≤ |gapAt x r j|)
    (hin : ∀ j < J, -1 ≤ x j - r j ∧ x j + r j ≤ 1)
    {f : ℝ → ℂ} {m e B η : ℝ} (hmB : m ≤ B) (heB : e ≤ B) (he0 : 0 ≤ e) (hη0 : 0 ≤ η)
    (hηe : η / 2 * (3 * B) ≤ e)
    (hfI : ∀ j < J, ∀ y ∈ Set.Icc (x j - r j) (x j + r j), ‖f y‖ ≤ m)
    {P : ℕ → ℂ[X]} {S : ℕ → ℝ[X]}
    (hP62 : ∀ j < J, ∀ y ∈ Set.Icc (x j - r j) (x j + r j), ‖f y - (P j).eval (y : ℂ)‖ ≤ e)
    (hP63 : ∀ j < J, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖(P j).eval (y : ℂ)‖ ≤ m + e)
    (hP64 : ∀ j < J, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      y ∉ Set.Icc (x j - r j - δ / 2) (x j + r j + δ / 2) → ‖(P j).eval (y : ℂ)‖ ≤ e)
    (hS1 : ∀ j, j + 1 < J → ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(S j).eval y| ≤ 1)
    (hS2 : ∀ j, j + 1 < J → ∀ y ∈ Set.Icc (-1 : ℝ) 1, y ≤ gmid x r j - δ / 2 →
      |(S j).eval y + 1| ≤ η)
    (hS3 : ∀ j, j + 1 < J → ∀ y ∈ Set.Icc (-1 : ℝ) 1, gmid x r j + δ / 2 ≤ y →
      |(S j).eval y - 1| ≤ η) :
    ∀ k < J,
      (∀ y : ℝ, (∃ i ≤ k, y ∈ Set.Icc (x i - r i) (x i + r i)) →
        ‖f y - (comb P S k).eval (y : ℂ)‖ ≤ ((k : ℝ) + 1) * e) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖(comb P S k).eval (y : ℂ)‖ ≤ m + e) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ i ≤ k, y ∉ Set.Icc (x i - r i - δ / 2) (x i + r i + δ / 2)) →
        ‖(comb P S k).eval (y : ℂ)‖ ≤ e) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun y ⟨i, hi, hy⟩ => ?_, fun y hy => hP63 0 hk y hy, fun y hy hny => ?_⟩
    · have : i = 0 := by omega
      subst this
      simp only [comb, Nat.cast_zero, zero_add, one_mul]
      exact hP62 0 hk y hy
    · exact hP64 0 hk y hy (hny 0 le_rfl)
  | succ k ih =>
    intro hk
    obtain ⟨iha, ihb, ihc⟩ := ih (by omega)
    have hk' : k + 1 < J := hk
    have hgk := hgap k hk'
    obtain ⟨hl, hr⟩ := hends k hk'
    have hgap' : δ ≤ |x (k + 1) - x k - (r (k + 1) + r k)| := hgk
    refine ⟨fun y ⟨i, hi, hyi⟩ => ?_, fun y hy => ?_, fun y hy hny => ?_⟩
    · have hiJ : i < J := by omega
      have hy1 : y ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hyi.1, (hin i hiJ).1], by linarith [hyi.2, (hin i hiJ).2]⟩
      have hs := hS1 k hk' y hy1
      have hsl := abs_le.mp hs
      set s := (S k).eval y with hsdef
      rw [comb_eval, norm_sub_rev]
      refine (norm_comb_sub_le hs _ _ _).trans ?_
      have hfy : ‖f y‖ ≤ m := hfI i hiJ y hyi
      have hPy : ‖(P (k + 1)).eval (y : ℂ)‖ ≤ m + e := hP63 (k + 1) hk y hy1
      have hFy : ‖(comb P S k).eval (y : ℂ)‖ ≤ m + e := ihb y hy1
      have hPf : ‖(P (k + 1)).eval (y : ℂ) - f y‖ ≤ 3 * B := by
        have := norm_sub_le ((P (k + 1)).eval (y : ℂ)) (f y)
        linarith
      have hFf : ‖(comb P S k).eval (y : ℂ) - f y‖ ≤ 3 * B := by
        have := norm_sub_le ((comb P S k).eval (y : ℂ)) (f y)
        linarith
      have hα0 : 0 ≤ (1 - s) / 2 := by linarith
      have hβ0 : 0 ≤ (1 + s) / 2 := by linarith
      have hke : (0 : ℝ) ≤ (k : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he0
      push_cast
      unfold gmid at hS2 hS3
      by_cases hA : y ≤ gmid x r k - δ / 2
      · -- left of the zone: `S ≈ −1`
        have hβ : (1 + s) / 2 ≤ η / 2 := by
          have := (abs_le.mp (hS2 k hk' y hy1 hA)).2
          linarith
        have hyk : ∃ i' ≤ k, y ∈ Set.Icc (x i' - r i') (x i' + r i') := by
          by_cases hik : i ≤ k
          · exact ⟨i, hik, hyi⟩
          · have : i = k + 1 := by omega
            subst this
            exact ⟨k, le_rfl, geom_left hgap' hδ hl hyi hA⟩
        have h1 := iha y hyk
        rw [norm_sub_rev] at h1
        have h2 : (1 - s) / 2 * ‖(comb P S k).eval (y : ℂ) - f y‖ ≤ 1 * (((k : ℝ) + 1) * e) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) zero_le_one
        have h3 : (1 + s) / 2 * ‖(P (k + 1)).eval (y : ℂ) - f y‖ ≤ η / 2 * (3 * B) :=
          mul_le_mul hβ hPf (norm_nonneg _) (by positivity)
        linarith
      · by_cases hB' : gmid x r k + δ / 2 ≤ y
        · -- right of the zone: `S ≈ +1`
          have hα : (1 - s) / 2 ≤ η / 2 := by
            have := (abs_le.mp (hS3 k hk' y hy1 hB')).1
            linarith
          have hyk1 : y ∈ Set.Icc (x (k + 1) - r (k + 1)) (x (k + 1) + r (k + 1)) := by
            by_cases hik : i ≤ k
            · exact geom_right hgap' hδ hr
                (hyi.2.trans (right_end_mono hends hik (by omega))) hB'
            · have : i = k + 1 := by omega
              subst this
              exact hyi
          have h1 := hP62 (k + 1) hk y hyk1
          rw [norm_sub_rev] at h1
          have h2 : (1 - s) / 2 * ‖(comb P S k).eval (y : ℂ) - f y‖ ≤ η / 2 * (3 * B) :=
            mul_le_mul hα hFf (norm_nonneg _) (by positivity)
          have h3 : (1 + s) / 2 * ‖(P (k + 1)).eval (y : ℂ) - f y‖ ≤ 1 * e :=
            mul_le_mul (by linarith) h1 (norm_nonneg _) zero_le_one
          linarith
        · -- in the zone: both approximations hold
          rw [not_le] at hA hB'
          have hor : y ≤ x k + r k ∨ x (k + 1) - r (k + 1) ≤ y := by
            by_cases hik : i ≤ k
            · exact Or.inl (hyi.2.trans (right_end_mono hends hik (by omega)))
            · have : i = k + 1 := by omega
              subst this
              exact Or.inr hyi.1
          obtain ⟨hyk, hyk1⟩ := geom_zone hgap' hl hr hor hA hB'
          have h1 := iha y ⟨k, le_rfl, hyk⟩
          rw [norm_sub_rev] at h1
          have h1' := hP62 (k + 1) hk y hyk1
          rw [norm_sub_rev] at h1'
          have h2 : (1 - s) / 2 * ‖(comb P S k).eval (y : ℂ) - f y‖ ≤ (1 - s) / 2 * (((k : ℝ) + 1) * e) :=
            mul_le_mul_of_nonneg_left h1 hα0
          have h3 : (1 + s) / 2 * ‖(P (k + 1)).eval (y : ℂ) - f y‖ ≤ (1 + s) / 2 * (((k : ℝ) + 1) * e) :=
            mul_le_mul_of_nonneg_left (h1'.trans (by nlinarith)) hβ0
          nlinarith
    · have hs := hS1 k hk' y hy
      have hsl := abs_le.mp hs
      rw [comb_eval]
      refine (norm_comb_le hs _ _).trans ?_
      have h1 := ihb y hy
      have h2 := hP63 (k + 1) hk y hy
      have h3 : (1 - (S k).eval y) / 2 * ‖(comb P S k).eval (y : ℂ)‖ ≤ (1 - (S k).eval y) / 2 * (m + e) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h4 : (1 + (S k).eval y) / 2 * ‖(P (k + 1)).eval (y : ℂ)‖ ≤ (1 + (S k).eval y) / 2 * (m + e) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      nlinarith
    · have hs := hS1 k hk' y hy
      have hsl := abs_le.mp hs
      rw [comb_eval]
      refine (norm_comb_le hs _ _).trans ?_
      have h1 := ihc y hy (fun i hi => hny i (by omega))
      have h2 := hP64 (k + 1) hk y hy (hny (k + 1) le_rfl)
      have h3 : (1 - (S k).eval y) / 2 * ‖(comb P S k).eval (y : ℂ)‖ ≤ (1 - (S k).eval y) / 2 * e :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h4 : (1 + (S k).eval y) / 2 * ‖(P (k + 1)).eval (y : ℂ)‖ ≤ (1 + (S k).eval y) / 2 * e :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      nlinarith

end

end QCertBench.APPROXTAYLOR
