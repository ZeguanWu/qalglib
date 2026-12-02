import QCertBench.APPROXSIGN.Sign

/-!
# APPROXSIGN: the rectangle function (`LC17a` Corollary 7, corrected)

`p_{rect,w,κ,n}(x) = ½(q(x) + q(−x))` with `q = p_{sgn,κ,−(w+κ)/2,n+1}`, which approximates
`sgn(x + (w + κ)/2)` on `[−1, −w/2 − κ] ∪ [−w/2, 1]` (Lemma 11's construction, R10).
* `rectShape`: `pRect` is even (`pRect_even`); its degree is at most `n + 1` and its coefficient of
  `x^{n+1}` vanishes, so it is at most `n`.
* `eq74`: for `|x| ≤ w/2` both `x` and `−x` lie in `[−w/2, 1]`, where `q ≈ 1`; for
  `w/2 + κ ≤ |x| ≤ 1` one of `±x` lies in `[w/2 + κ, 1]` (`q ≈ 1`) and the other in `[−1, −w/2 − κ]`
  (`q ≈ −1`).
* `corollary7`: Corollary 6 at the centre `−(w + κ)/2` with an odd `n + 1`.
-/

namespace QCertBench.APPROXSIGN

open Polynomial QCertBench.APPROXERF QCertBench.QSPCHAR

noncomputable section

/-- **`LC17a` Corollary 7, the shape of `p_{rect}`** (from `APPROXERF.ErfShape`). -/
theorem rectShape (hS : ErfShape) : RectShape := by
  intro κ w ε₁ n hn
  refine ⟨pRect_even κ w ε₁ n, ?_⟩
  have hq := sgnShape hS κ (-(w + κ) / 2) ε₁ (n + 1) hn.add_one
  have hle : (pRect κ w ε₁ n).natDegree ≤ n + 1 := by
    unfold pRect
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le hq ?_))
    refine (natDegree_comp_le_of_le_one ?_).trans hq
    simp
  exact natDegree_le_of_coeff_succ hle (pRect_even κ w ε₁ n (n + 1) hn.add_one)

theorem eval_pRect (κ w ε₁ : ℝ) (n : ℕ) (x : ℝ) :
    (pRect κ w ε₁ n).eval x =
      1 / 2 * ((pSgn κ (-(w + κ) / 2) ε₁ (n + 1)).eval x +
        (pSgn κ (-(w + κ) / 2) ε₁ (n + 1)).eval (-x)) := by
  simp [pRect, eval_comp]

/-- **`LC17a` (74), the first inequality, corrected.** -/
theorem eq74 : Eq74 := by
  intro κ w ε₁ n B hκ hκ2 hw _ hB
  set q := pSgn κ (-(w + κ) / 2) ε₁ (n + 1) with hqdef
  have hw2 : w / 2 ≤ 1 := by linarith [hw.2]
  have hw0 : 0 ≤ w := hw.1
  -- `q ≈ 1` on `[−w/2, 1]` and `q ≈ −1` on `[−1, −w/2 − κ]`
  have hplus : ∀ y, -(w / 2) ≤ y → y ≤ 1 → -B ≤ q.eval y - 1 ∧ q.eval y - 1 ≤ B := by
    intro y h1 h2
    have h := hB y (Or.inr ⟨by linarith, h2⟩)
    rw [Real.sign_of_pos (by linarith)] at h
    exact abs_le.1 h
  have hminus : ∀ y, -1 ≤ y → y ≤ -(w / 2) - κ → -B ≤ q.eval y + 1 ∧ q.eval y + 1 ≤ B := by
    intro y h1 h2
    have h := hB y (Or.inl ⟨h1, by linarith⟩)
    rw [Real.sign_of_neg (by linarith), sub_neg_eq_add] at h
    exact abs_le.1 h
  constructor
  · intro x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx.2
    obtain ⟨a1, a2⟩ := hplus x (by linarith) (by linarith)
    obtain ⟨b1, b2⟩ := hplus (-x) (by linarith) (by linarith)
    rw [eval_pRect, abs_le]
    constructor <;> linarith
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    rw [eval_pRect, abs_le]
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at h1 h2
      obtain ⟨a1, a2⟩ := hplus x (by linarith) h2
      obtain ⟨b1, b2⟩ := hminus (-x) (by linarith) (by linarith)
      constructor <;> linarith
    · rw [abs_of_nonpos h0] at h1 h2
      obtain ⟨a1, a2⟩ := hminus x (by linarith) (by linarith)
      obtain ⟨b1, b2⟩ := hplus (-x) (by linarith) h2
      constructor <;> linarith

/-- **`LC17a` Corollary 7, corrected** (from `APPROXERF.ErfShape` and `APPROXERF.Corollary5`). -/
theorem corollary7 (hS : ErfShape) (h5 : APPROXERF.Corollary5) : Corollary7 := by
  obtain ⟨C, hC⟩ := corollary6 h5
  refine ⟨C, ?_⟩
  intro κ w ε hκ hκ2 hw hε hε2
  have hδ : -(w + κ) / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  obtain ⟨m, ε₁, hm, hmC, hε₁, hε₁2, -, -, hsgn⟩ :=
    hC κ (-(w + κ) / 2) ε hκ (by linarith) hδ hε hε2
  obtain ⟨j, hj⟩ := hm
  have hn : Even (2 * j) := even_two_mul j
  have hm' : m = 2 * j + 1 := hj
  subst hm'
  obtain ⟨hev, hdeg⟩ := rectShape hS κ w ε₁ (2 * j) hn
  obtain ⟨hin, hout⟩ := eq74 κ w ε₁ (2 * j) ε hκ hκ2 hw hn hsgn
  refine ⟨2 * j, ε₁, hn, ?_, hε₁, hε₁2, hev, hdeg, hsgn, hin, hout⟩
  have : ((2 * j : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  linarith

end

end QCertBench.APPROXSIGN
