import QCertBench.QSPCHAR.Roots

/-!
# QSPCHAR: GSLW Lemma 6

GSLW (arXiv:1806.01838v1) Lemma 6, pp. 11–12, on GSLW's route: factor `A` over its roots and
write each factor as `B'(x)² + (1 − x²)C'(x)²`, that is `|B' + i√(1 − x²)C'|²`, with `B'` and `C'`
of opposite parities; such expressions are closed under products (`HasPair.mul`), and a final
factor `x + i√(1 − x²)` of norm one fixes the parity.

The roots are taken in `y = x²` (`A(x) = t(x²)`), one root or conjugate pair at a time:
* a nonreal pair `z, z̄`: GSLW (12), with `c = |z| + |1 − z|` (`hasPair_quad`);
* a real root `r ≤ 0` (GSLW's `S_I` and `S₀`): GSLW (11), `x² − r = (1 − r)x² + (−r)(1 − x²)`
  (`hasPair_X_sub_C`);
* a real root `r ≥ 1` (GSLW's `S_{[1,∞)}`): GSLW (10), `r − x² = (r − 1)x² + r(1 − x²)`
  (`hasPair_C_sub_X`);
* a real root `0 < r < 1` (GSLW's `S_{(0,1)}`): a double root, since `t ≥ 0` around it
  (`hasPair_sq`).
-/

namespace QCertBench.QSPCHAR

open Polynomial Complex Set

/-- `t(x²) = B(x)² + (1 − x²)C(x)²`, with `B` of degree and parity `deg t` and `C` of degree and
parity `deg t − 1`. -/
def HasPair (t : ℝ[X]) : Prop :=
  ∃ B C : ℝ[X], expand ℝ 2 t = B ^ 2 + (1 - X ^ 2) * C ^ 2 ∧
    Sh (t.natDegree : ℤ) B ∧ Sh ((t.natDegree : ℤ) - 1) C

/-- The product of `B₁ + i√(1 − x²)C₁` and `B₂ + i√(1 − x²)C₂` (GSLW, proof of Lemma 6). -/
theorem HasPair.mul {t₁ t₂ : ℝ[X]} (h₁ : HasPair t₁) (h₂ : HasPair t₂) (ht₁ : t₁ ≠ 0)
    (ht₂ : t₂ ≠ 0) : HasPair (t₁ * t₂) := by
  obtain ⟨B₁, C₁, e₁, hB₁, hC₁⟩ := h₁
  obtain ⟨B₂, C₂, e₂, hB₂, hC₂⟩ := h₂
  refine ⟨B₁ * B₂ - (1 - X ^ 2) * C₁ * C₂, B₁ * C₂ + C₁ * B₂, ?_, ?_, ?_⟩
  · rw [map_mul, e₁, e₂]
    ring
  · rw [natDegree_mul ht₁ ht₂]
    push_cast
    exact (hB₁.mul hB₂).sub (((sh_one_sub_X_sq.mul hC₁).mul hC₂).congr (by ring))
  · rw [natDegree_mul ht₁ ht₂]
    push_cast
    exact ((hB₁.mul hC₂).congr (by ring)).add ((hC₁.mul hB₂).congr (by ring))

theorem hasPair_C {c : ℝ} (hc : 0 ≤ c) : HasPair (C c) := by
  refine ⟨C (√c), 0, ?_, ?_, Sh.zero _⟩
  · rw [expand_C, ← C_pow, Real.sq_sqrt hc]
    ring
  · rw [natDegree_C]
    exact (sh_C _).congr (by simp)

theorem natDegree_C_sub_X (r : ℝ) : (C r - X).natDegree = 1 := by
  rw [show C r - X = -(X - C r) by ring, natDegree_neg, natDegree_X_sub_C]

/-- GSLW (11) for a root `r ≤ 0` of `t`: `x² − r = (1 − r)x² + (−r)(1 − x²)`. -/
theorem hasPair_X_sub_C {r : ℝ} (hr : r ≤ 0) : HasPair (X - C r) := by
  refine ⟨C (√(1 - r)) * X, C (√(-r)), ?_, ?_, ?_⟩
  · have h1 : C (√(1 - r)) ^ 2 = C (1 - r) := by
      rw [← C_pow, Real.sq_sqrt (by linarith)]
    have h2 : C (√(-r)) ^ 2 = C (-r) := by
      rw [← C_pow, Real.sq_sqrt (by linarith)]
    simp only [map_sub, expand_X, expand_C]
    rw [mul_pow, h1, h2, C_sub, C_neg, C_1]
    ring
  · rw [natDegree_X_sub_C]
    exact ((sh_C _).mul sh_X).congr (by norm_num)
  · rw [natDegree_X_sub_C]
    exact (sh_C _).congr (by norm_num)

/-- GSLW (10) for a root `r ≥ 1` of `t`: `r − x² = (r − 1)x² + r(1 − x²)`. -/
theorem hasPair_C_sub_X {r : ℝ} (hr : 1 ≤ r) : HasPair (C r - X) := by
  refine ⟨C (√(r - 1)) * X, C (√r), ?_, ?_, ?_⟩
  · have h1 : C (√(r - 1)) ^ 2 = C (r - 1) := by
      rw [← C_pow, Real.sq_sqrt (by linarith)]
    have h2 : C (√r) ^ 2 = C r := by
      rw [← C_pow, Real.sq_sqrt (by linarith)]
    simp only [map_sub, expand_X, expand_C]
    rw [mul_pow, h1, h2, C_sub, C_1]
    ring
  · rw [natDegree_C_sub_X]
    exact ((sh_C _).mul sh_X).congr (by norm_num)
  · rw [natDegree_C_sub_X]
    exact (sh_C _).congr (by norm_num)

/-- A double root `r` of `t`: `(x² − r)² = (x² − r)² + (1 − x²)·0²`. -/
theorem hasPair_sq (r : ℝ) : HasPair ((X - C r) ^ 2) := by
  refine ⟨X ^ 2 - C r, 0, ?_, ?_, Sh.zero _⟩
  · simp only [map_pow, map_sub, expand_X, expand_C]
    ring
  · rw [natDegree_pow, natDegree_X_sub_C]
    exact ((sh_X_pow 2).sub ((sh_C r).add_two.congr (by norm_num))).congr (by norm_num)

/-- GSLW (12) for a nonreal pair `z, z̄` of roots of `t`, with `c = |z| + |1 − z|`
(GSLW's `c` with `z = (a + bi)²`; `c ≥ 1` is GSLW's footnote 4). -/
theorem hasPair_quad (z : ℂ) : HasPair (quadOf z) := by
  set a := ‖z‖
  set c := ‖z‖ + ‖1 - z‖
  have hc1 : 1 ≤ c := by
    have := norm_add_le z (1 - z)
    simp only [add_sub_cancel, norm_one] at this
    exact this
  have hkey : c ^ 2 - 2 * c * a = 1 - 2 * z.re := by
    have h1 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      ring
    have h2 : a ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simp only [c]
    linear_combination h1 - h2
  have E1 : C c ^ 2 - 2 * C c * C a = 1 - 2 * C z.re := by
    have := congrArg C hkey
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one] at this
    exact this
  have E2 : C (Complex.normSq z) = C a ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, C_pow]
  have E3 : C (√(c ^ 2 - 1)) ^ 2 = C c ^ 2 - 1 := by
    rw [← C_pow, Real.sq_sqrt (by nlinarith), C_sub, C_pow, C_1]
  refine ⟨C c * X ^ 2 - C a, C (√(c ^ 2 - 1)) * X, ?_, ?_, ?_⟩
  · simp only [quadOf, map_add, map_sub, map_mul, map_pow, expand_X, expand_C, map_ofNat]
    linear_combination E2 - X ^ 2 * E1 - (1 - X ^ 2) * X ^ 2 * E3
  · rw [quadOf_natDegree]
    exact (((sh_C c).mul (sh_X_pow 2)).sub ((sh_C a).add_two)).congr (by norm_num)
  · rw [quadOf_natDegree]
    exact ((sh_C _).mul sh_X).congr (by norm_num)

/-- Every `t ≥ 0` on `[0, 1]` has a pair (GSLW's (9)–(12), one root at a time). -/
theorem hasPair_of_nonneg : ∀ (n : ℕ) (t : ℝ[X]), t.natDegree = n →
    (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ t.eval y) → HasPair t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn ht
  rcases Nat.eq_zero_or_pos t.natDegree with h0 | hpos
  · have hC := eq_C_of_natDegree_eq_zero h0
    rw [hC]
    apply hasPair_C
    have := ht 0 ⟨le_rfl, zero_le_one⟩
    rwa [hC, eval_C] at this
  · have ht0 : t ≠ 0 := by
      rintro rfl
      simp at hpos
    have step : ∀ f h : ℝ[X], t = f * h → HasPair f → 0 < f.natDegree →
        (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ h.eval y) → HasPair t := by
      intro f h hfh hf hfd hh
      have hf0 : f ≠ 0 := by
        rintro rfl
        simp at hfd
      have hh0 : h ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hfh
        exact ht0 hfh
      have hdeg : t.natDegree = f.natDegree + h.natDegree := by
        rw [hfh, natDegree_mul hf0 hh0]
      rw [hfh]
      exact hf.mul (ih h.natDegree (by omega) h rfl hh) hf0 hh0
    obtain ⟨z, hz⟩ := exists_root_map hpos
    by_cases him : z.im ≠ 0
    · obtain ⟨h, hth⟩ := quadOf_dvd hz him
      refine step _ h hth (hasPair_quad z) (by rw [quadOf_natDegree]; norm_num) fun y hy => ?_
      have := ht y hy
      rw [hth, eval_mul] at this
      exact nonneg_of_mul_nonneg_right this (quadOf_eval_pos him y)
    · have him : z.im = 0 := not_not.mp him
      have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      set r := z.re
      have hr : t.eval r = 0 := by
        have := hz.eq_zero
        rw [hzr, eval_map_ofReal] at this
        exact_mod_cast this
      have h1 : (X - C r) * (t /ₘ (X - C r)) = t := mul_divByMonic_eq_iff_isRoot.mpr hr
      rcases le_or_gt r 0 with hr0 | hr0
      · refine step _ _ h1.symm (hasPair_X_sub_C hr0) (by rw [natDegree_X_sub_C]; norm_num) ?_
        have hoff : ∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ (t /ₘ (X - C r)).eval y := fun y hy => by
          have := ht y ⟨hy.1.le, hy.2⟩
          rw [← h1, eval_mul, eval_sub, eval_X, eval_C] at this
          exact nonneg_of_mul_nonneg_right this (by linarith [hy.1])
        intro y hy
        exact nonneg_of_mem_closure _ hoff (by rw [closure_Ioc (by norm_num)]; exact hy)
      · rcases le_or_gt 1 r with hr1 | hr1
        · refine step (C r - X) (-(t /ₘ (X - C r))) (by linear_combination -h1)
            (hasPair_C_sub_X hr1)
            (by rw [natDegree_C_sub_X]; norm_num) ?_
          have hoff : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ (-(t /ₘ (X - C r))).eval y := fun y hy => by
            have := ht y ⟨hy.1, hy.2.le⟩
            rw [← h1, eval_mul, eval_sub, eval_X, eval_C] at this
            rw [eval_neg]
            have hyr : y - r < 0 := by linarith [hy.2]
            nlinarith
          intro y hy
          exact nonneg_of_mem_closure _ hoff (by rw [closure_Ico (by norm_num)]; exact hy)
        · have hmin : IsLocalMin (fun y => t.eval y) r := by
            filter_upwards [Icc_mem_nhds hr0 hr1] with y hy
            rw [hr]
            exact ht y hy
          obtain ⟨h2, hth2⟩ := sq_dvd_of_isLocalMin hr hmin
          refine step _ h2 hth2 (hasPair_sq r) (by rw [natDegree_pow, natDegree_X_sub_C]; norm_num) ?_
          have hoff : ∀ y ∈ Icc (0 : ℝ) 1, y ≠ r → 0 ≤ h2.eval y := fun y hy hne => by
            have := ht y hy
            rw [hth2, eval_mul] at this
            have hp : 0 < ((X - C r) ^ 2).eval y := by
              have : y - r ≠ 0 := sub_ne_zero.mpr hne
              simp only [eval_pow, eval_sub, eval_X, eval_C]
              positivity
            exact nonneg_of_mul_nonneg_right this hp
          intro y hy
          by_cases hyr : y = r
          · rw [hyr]
            refine nonneg_of_mem_closure h2 (T := Ioo r 1)
              (fun y hy' => hoff y ⟨by linarith [hy'.1], hy'.2.le⟩ (ne_of_gt hy'.1)) ?_
            rw [closure_Ioo hr1.ne]
            exact ⟨le_rfl, hr1.le⟩
          · exact hoff y hy hyr

theorem lemma6 : Lemma6 := by
  intro k A hAeven hAdeg hApos
  set t := contract 2 A
  have hAt : expand ℝ 2 t = A := expand_contract_of_even hAeven
  have htdeg : t.natDegree ≤ k := by
    have : A.natDegree ≤ 2 * k := natDegree_le_of_degree_le hAdeg
    rw [← hAt, natDegree_expand] at this
    omega
  have htpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ t.eval y := fun y hy => by
    have := hApos (√y) ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_le_one.mpr hy.2⟩
    rwa [← hAt, expand_eval, Real.sq_sqrt hy.1] at this
  obtain ⟨B, C', hBC, hB, hC⟩ := hasPair_of_nonneg _ t rfl htpos
  rw [hAt] at hBC
  set m := t.natDegree
  have finish : ∀ B C : ℝ[X], A = B ^ 2 + (1 - X ^ 2) * C ^ 2 → Sh (k : ℤ) B →
      Sh ((k : ℤ) - 1) C → ∃ B C : ℝ[X], A = B ^ 2 + (1 - X ^ 2) * C ^ 2 ∧
        B.degree ≤ k ∧ C.degree < k ∧ HasParity B k ∧ HasParity C ((k : ℤ) - 1) := by
    intro B C e hB hC
    obtain ⟨h1, h2⟩ := (sh_iff B k).mp hB
    obtain ⟨h3, h4⟩ := (sh_sub_one_iff C k).mp hC
    exact ⟨B, C, e, h1, h3, h2, h4⟩
  by_cases hpar : Even ((m : ℤ) + k)
  · refine finish B C' hBC (hB.mono (by omega) hpar) (hC.mono (by omega) ?_)
    obtain ⟨s, hs⟩ := hpar
    exact ⟨s - 1, by omega⟩
  · -- Multiply by `x + i√(1 − x²)`, of norm one (GSLW's `W̃`).
    have hmk : m + 1 ≤ k := by
      rcases Nat.lt_or_ge m k with h | h
      · omega
      · exfalso
        apply hpar
        have : m = k := le_antisymm htdeg h
        rw [this]
        exact ⟨k, rfl⟩
    have hpar' : Even ((m : ℤ) + 1 + k) := by
      rcases Int.even_or_odd ((m : ℤ) + k) with h | h
      · exact absurd h hpar
      · obtain ⟨s, hs⟩ := h
        exact ⟨s + 1, by omega⟩
    refine finish (X * B - (1 - X ^ 2) * C') (B + X * C') (by rw [hBC]; ring) ?_ ?_
    · have h1 : Sh ((m : ℤ) + 1) (X * B) := hB.X_mul
      have h2 : Sh ((m : ℤ) + 1) ((1 - X ^ 2) * C') := (sh_one_sub_X_sq.mul hC).congr (by ring)
      exact (h1.sub h2).mono (by omega) hpar'
    · have h1 : Sh (m : ℤ) (X * C') := hC.X_mul.congr (by ring)
      refine (hB.add h1).mono (by omega) ?_
      obtain ⟨s, hs⟩ := hpar'
      exact ⟨s - 1, by omega⟩

end QCertBench.QSPCHAR
