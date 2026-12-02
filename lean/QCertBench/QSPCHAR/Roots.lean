import QCertBench.QSPCHAR.Basic

/-!
# QSPCHAR: roots of real polynomials

The root facts behind GSLW's factorizations (proofs of Theorem 4 and Lemma 6):

* a nonconstant real polynomial has a complex root (`exists_root_map`), and its nonreal roots come
  in conjugate pairs, so it is divisible by the real quadratic `quadOf z` (`quadOf_dvd`);
* a real root where the polynomial has a local minimum is a double root (`sq_dvd_of_isLocalMin`);
* `sos`: a real polynomial that is `≥ 0` on `ℝ` equals `w w*` for a complex `w` with
  `2 deg w = deg g` (GSLW: "`Ã(y) = (1 − y)K² ∏_{s∈S}(y − s)(y − s*)`", p. 10).
-/

namespace QCertBench.QSPCHAR

open Polynomial Complex Set

theorem exists_root_map {g : ℝ[X]} (hg : 0 < g.natDegree) :
    ∃ z : ℂ, (g.map ofRealHom).IsRoot z := by
  apply Complex.exists_root
  rw [degree_map_eq_of_injective Complex.ofReal_injective]
  exact natDegree_pos_iff_degree_pos.mp hg

theorem isRoot_conj {g : ℝ[X]} {z : ℂ} (h : (g.map ofRealHom).IsRoot z) :
    (g.map ofRealHom).IsRoot ((starRingEnd ℂ) z) := by
  have := eval_conjPoly (g.map ofRealHom) ((starRingEnd ℂ) z)
  rw [conjPoly_map_ofReal, Complex.conj_conj, h.eq_zero, map_zero] at this
  exact this

/-- The real quadratic `(y − z)(y − z̄) = y² − 2ℜ(z) y + |z|²`. -/
noncomputable def quadOf (z : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)

theorem quadOf_monic (z : ℂ) : (quadOf z).Monic := by
  unfold quadOf
  monicity!

theorem quadOf_natDegree (z : ℂ) : (quadOf z).natDegree = 2 := by
  unfold quadOf
  compute_degree!

theorem quadOf_map (z : ℂ) :
    (quadOf z).map ofRealHom = (X - C z) * (X - C ((starRingEnd ℂ) z)) := by
  have h1 : ((2 * z.re : ℝ) : ℂ) = z + (starRingEnd ℂ) z := by
    rw [Complex.add_conj]
  have h2 : ((Complex.normSq z : ℝ) : ℂ) = z * (starRingEnd ℂ) z := (Complex.mul_conj z).symm
  simp only [quadOf, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  rw [h1, h2, C_add, C_mul]
  ring

theorem quadOf_eval_pos {z : ℂ} (hz : z.im ≠ 0) (y : ℝ) : 0 < (quadOf z).eval y := by
  simp only [quadOf, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, Complex.normSq_apply]
  have : 0 < z.im * z.im := mul_self_pos.mpr hz
  nlinarith [sq_nonneg (y - z.re)]

theorem quadOf_dvd {g : ℝ[X]} {z : ℂ} (h : (g.map ofRealHom).IsRoot z) (hz : z.im ≠ 0) :
    quadOf z ∣ g := by
  rw [← map_dvd_map ofRealHom Complex.ofReal_injective (quadOf_monic z), quadOf_map]
  have h1 : (X - C z) * (g.map ofRealHom /ₘ (X - C z)) = g.map ofRealHom :=
    mul_divByMonic_eq_iff_isRoot.mpr h
  have hne : (starRingEnd ℂ) z - z ≠ 0 := by
    intro h0
    apply hz
    have := congrArg Complex.im h0
    simp at this
    linarith
  have h2 : (g.map ofRealHom /ₘ (X - C z)).eval ((starRingEnd ℂ) z) = 0 := by
    have := (isRoot_conj h).eq_zero
    rw [← h1, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left hne
  have h3 := mul_divByMonic_eq_iff_isRoot.mpr h2
  refine ⟨(g.map ofRealHom /ₘ (X - C z)) /ₘ (X - C ((starRingEnd ℂ) z)), ?_⟩
  rw [mul_assoc, h3, h1]

theorem sq_dvd_of_isLocalMin {g : ℝ[X]} {r : ℝ} (hr : g.eval r = 0)
    (hmin : IsLocalMin (fun y => g.eval y) r) : (X - C r) ^ 2 ∣ g := by
  have h1 : (X - C r) * (g /ₘ (X - C r)) = g := mul_divByMonic_eq_iff_isRoot.mpr hr
  have hd : g.derivative.eval r = 0 := by
    rw [← Polynomial.deriv]
    exact hmin.deriv_eq_zero
  have h2 : (g /ₘ (X - C r)).eval r = 0 := by
    rw [← h1, derivative_mul] at hd
    simpa using hd
  have h3 := mul_divByMonic_eq_iff_isRoot.mpr h2
  exact ⟨(g /ₘ (X - C r)) /ₘ (X - C r), by rw [sq, mul_assoc, h3, h1]⟩

/-- A real polynomial that is `≥ 0` on `ℝ` is `w w*` with `2 deg w = deg g`. -/
theorem sos : ∀ (n : ℕ) (g : ℝ[X]), g.natDegree = n → (∀ y : ℝ, 0 ≤ g.eval y) →
    ∃ w : ℂ[X], g.map ofRealHom = w * conjPoly w ∧ 2 * w.natDegree = g.natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hg
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · set a := g.coeff 0
    have hgC : g = C a := eq_C_of_natDegree_eq_zero h0
    have ha : 0 ≤ a := by
      have := hg 0
      rwa [hgC, eval_C] at this
    refine ⟨C ((√a : ℝ) : ℂ), ?_, by simp [h0]⟩
    rw [hgC, Polynomial.map_C, conjPoly_C, Complex.conj_ofReal, ← C_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ha, Complex.ofRealHom_eq_coe]
  · obtain ⟨z, hz⟩ := exists_root_map hpos
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp at hpos
    by_cases him : z.im ≠ 0
    · obtain ⟨h, rfl⟩ := quadOf_dvd hz him
      have hh0 : h ≠ 0 := by
        rintro rfl
        simp at hg0
      have hdeg : (quadOf z * h).natDegree = 2 + h.natDegree := by
        rw [natDegree_mul (quadOf_monic z).ne_zero hh0, quadOf_natDegree]
      have hhpos : ∀ y, 0 ≤ h.eval y := fun y =>
        nonneg_of_mul_nonneg_right (by simpa [eval_mul] using hg y) (quadOf_eval_pos him y)
      obtain ⟨w1, hw1, hw1d⟩ := ih h.natDegree (by omega) h rfl hhpos
      have hw10 : w1 ≠ 0 := by
        rintro rfl
        apply hh0
        simpa using hw1
      refine ⟨(X - C z) * w1, ?_, ?_⟩
      · rw [Polynomial.map_mul, quadOf_map, hw1]
        simp only [conjPoly_mul, conjPoly_sub, conjPoly_X, conjPoly_C]
        ring
      · rw [natDegree_mul (X_sub_C_ne_zero z) hw10, natDegree_X_sub_C, hdeg]
        omega
    · have him : z.im = 0 := not_not.mp him
      have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      set r := z.re
      have hr : g.eval r = 0 := by
        have := hz.eq_zero
        rw [hzr, eval_map_ofReal] at this
        exact_mod_cast this
      have hmin : IsLocalMin (fun y => g.eval y) r :=
        Filter.Eventually.of_forall fun y => by simp only [hr]; exact hg y
      obtain ⟨h, rfl⟩ := sq_dvd_of_isLocalMin hr hmin
      have hh0 : h ≠ 0 := by
        rintro rfl
        simp at hg0
      have hX0 : (X - C r) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero r)
      have hdeg : ((X - C r) ^ 2 * h).natDegree = 2 + h.natDegree := by
        rw [natDegree_mul hX0 hh0, natDegree_pow, natDegree_X_sub_C]
      have hoff : ∀ y, y ≠ r → 0 ≤ h.eval y := fun y hy => by
        have hpos' : 0 < (y - r) ^ 2 := by
          have : y - r ≠ 0 := sub_ne_zero.mpr hy
          positivity
        have := hg y
        simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at this
        exact nonneg_of_mul_nonneg_right this hpos'
      have hhpos : ∀ y, 0 ≤ h.eval y := fun y => by
        by_cases hy : y = r
        · subst hy
          refine nonneg_of_mem_closure h (T := Ioi r) (fun y hy => hoff y (ne_of_gt hy)) ?_
          rw [closure_Ioi]
          exact Set.mem_Ici.mpr le_rfl
        · exact hoff y hy
      obtain ⟨w1, hw1, hw1d⟩ := ih h.natDegree (by omega) h rfl hhpos
      have hw10 : w1 ≠ 0 := by
        rintro rfl
        apply hh0
        simpa using hw1
      refine ⟨(X - C (r : ℂ)) * w1, ?_, ?_⟩
      · rw [Polynomial.map_mul, hw1]
        simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Complex.ofRealHom_eq_coe, conjPoly_mul, conjPoly_sub, conjPoly_X, conjPoly_C,
          Complex.conj_ofReal]
        ring
      · rw [natDegree_mul (X_sub_C_ne_zero _) hw10, natDegree_X_sub_C, hdeg]
        omega

end QCertBench.QSPCHAR
