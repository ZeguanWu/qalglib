import QCertBench.QSPCHAR.Thm4

/-!
# QSPREAL: GSLW Theorem 4, "⟸", first part, `k` even (local lemma)

GSLW (arXiv:1806.01838v1) p. 10 proves Theorem 4 "⟸" only for the first part with `k` odd, and says
"The other cases can be proven similarly". `QSPCHAR` excludes those cases (issue QSP-3, rule 5).
Corollary 8's proof uses the first part with `k` even, so it is proved here (rule 4). It is a local
lemma of this item, built on `QSPCHAR`'s accepted tools; `QSPCHAR`'s frozen statement is unchanged.

The derivation is the one recorded in `items/QSPCHAR/ITEM.md`, reading 2. `A = 1 − PP*` is a real
even polynomial, `A(x) = t(x²)`. Now `t ≥ 0` on `[0, 1]`, `t ≤ 0` on `[1, ∞)`, and `t ≤ 0` on
`(−∞, 0]` by (iv.c). So `t = (1 − y) y g` with `g ≥ 0` on `ℝ`, `g = ww*` (`sos`), and
`Q := x w(x²)`.
-/

namespace QCertBench.QSPREAL

open Polynomial Complex Set
open QCertBench.QSPCHAR
open scoped ComplexOrder

/-- **GSLW Theorem 4, "⟸", first part, `k` even.** Local to this item. -/
theorem theorem4BwdEvenP (k : ℕ) (hk : Even k) (P : ℂ[X]) (hCond : CondP k P) :
    ∃ Q : ℂ[X], Props k P Q := by
  obtain ⟨⟨hdeg, hpar⟩, hiva, hivb, hivc⟩ := hCond
  have hivc := hivc hk
  have hP : Sh (k : ℤ) P := (sh_iff P k).mpr ⟨hdeg, hpar⟩
  have hkz : Even (k : ℤ) := (Int.even_coe_nat k).mpr hk
  -- `A = 1 − PP*` is real and even: `A(x) = t(x²)`.
  set A : ℂ[X] := 1 - P * conjPoly P with hA
  have hAc : conjPoly A = A := by simp [hA, mul_comm]
  obtain ⟨a, ha⟩ := exists_real_of_conjPoly_eq hAc
  have hAsh : Sh ((2 * k : ℕ) : ℤ) A := by
    have h1 : Sh ((k : ℤ) + k) (P * conjPoly P) := hP.mul hP.conjPoly
    have h2 : Sh ((2 * k : ℕ) : ℤ) (1 : ℂ[X]) :=
      sh_one.mono (by positivity) ⟨k, by push_cast; ring⟩
    exact h2.sub (h1.congr (by push_cast; ring))
  have hash : Sh ((2 * k : ℕ) : ℤ) a := fun n hn =>
    hAsh n (by rw [← ha, coeff_map, Complex.ofRealHom_eq_coe]; exact_mod_cast hn)
  have haeven : IsEvenPoly a := isEvenPoly_of_sh ⟨k, by push_cast; ring⟩ hash
  set t := contract 2 a
  have hat : expand ℝ 2 t = a := expand_contract_of_even haeven
  have htdeg : t.natDegree ≤ k := by
    have h1 := hash.natDegree_le
    rw [← hat, natDegree_expand] at h1
    omega
  have hb : ∀ (z : ℂ) (y : ℝ), z ^ 2 = y → ((t.eval y : ℝ) : ℂ) = A.eval z := by
    intro z y hzy
    rw [← ha, ← hat, Polynomial.map_expand, expand_eval, hzy, eval_map_ofReal]
  -- The signs of `t`.
  have hnonneg : ∀ y : ℝ, 0 ≤ y → t.eval y = 1 - ‖P.eval ((√y : ℝ) : ℂ)‖ ^ 2 := by
    intro y hy
    have h := hb ((√y : ℝ) : ℂ) y (by rw [← Complex.ofReal_pow, Real.sq_sqrt hy])
    simp only [hA, eval_sub, eval_one, eval_mul, mul_conjPoly_eval_ofReal] at h
    exact_mod_cast h
  have hneg : ∀ y : ℝ, y ≤ 0 → t.eval y ≤ 0 := by
    intro y hy
    have hz2 : (I * ((√(-y) : ℝ) : ℂ)) ^ 2 = (y : ℂ) := by
      simp only [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith : 0 ≤ -y)]
      push_cast
      ring
    have h := hb _ y hz2
    have hc := hivc (√(-y))
    rw [Complex.le_def] at hc
    have hre := congrArg Complex.re h
    simp only [hA, eval_sub, eval_one, eval_mul, Complex.ofReal_re, Complex.sub_re,
      Complex.one_re] at hre
    linarith [hc.1, hc.2, Complex.one_re]
  have hmid : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ t.eval y := by
    intro y h0 h1
    rw [hnonneg y h0]
    have h2 := hiva (√y) ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_le_one.mpr h1⟩
    nlinarith [norm_nonneg (P.eval ((√y : ℝ) : ℂ))]
  have hhigh : ∀ y : ℝ, 1 ≤ y → t.eval y ≤ 0 := by
    intro y hy
    rw [hnonneg y (by linarith)]
    have h1 := hivb (√y) (Or.inr (Real.one_le_sqrt.mpr hy))
    nlinarith [norm_nonneg (P.eval ((√y : ℝ) : ℂ))]
  have ht1 : t.eval 1 = 0 := le_antisymm (hhigh 1 le_rfl) (hmid 1 zero_le_one le_rfl)
  have ht0 : t.eval 0 = 0 := le_antisymm (hneg 0 le_rfl) (hmid 0 le_rfl zero_le_one)
  -- `t = (1 − y) y g` with `g ≥ 0` on `ℝ`.
  have hg1 : (X - C 1) * (t /ₘ (X - C 1)) = t := mul_divByMonic_eq_iff_isRoot.mpr ht1
  set g1 := -(t /ₘ (X - C 1)) with hg1def
  have htg1 : t = (1 - X) * g1 := by
    rw [← hg1]
    simp only [hg1def, map_one]
    ring
  have hg10 : g1.eval 0 = 0 := by
    have := congrArg (eval 0) htg1
    simpa [ht0] using this.symm
  have hg2 : (X - C 0) * (g1 /ₘ (X - C 0)) = g1 := mul_divByMonic_eq_iff_isRoot.mpr hg10
  set g := g1 /ₘ (X - C 0) with hgdef
  have htg : t = (1 - X) * (X * g) := by
    rw [htg1]
    congr 1
    rw [← hg2]
    simp
  have heval : ∀ y : ℝ, t.eval y = (1 - y) * y * g.eval y := fun y => by
    conv_lhs => rw [htg]
    simp only [eval_mul, eval_sub, eval_one, eval_X]
    ring
  have hgmid : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ g.eval y := by
    intro y hy
    have h := hmid y hy.1.le hy.2.le
    rw [heval] at h
    have hc : 0 < (1 - y) * y := mul_pos (by linarith [hy.2]) hy.1
    exact nonneg_of_mul_nonneg_right h hc
  have hgoff : ∀ y : ℝ, y ≠ 0 → y ≠ 1 → 0 ≤ g.eval y := by
    intro y h0 h1
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have h := hneg y hlt.le
      rw [heval] at h
      have hc : (1 - y) * y < 0 := mul_neg_of_pos_of_neg (by linarith) hlt
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos_of_neg_of_neg hc hcon]
    · rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
      · exact hgmid y ⟨hgt, hlt1⟩
      · have h := hhigh y hgt1.le
        rw [heval] at h
        have hc : (1 - y) * y < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos_of_neg_of_neg hc hcon]
  have hgpos : ∀ y : ℝ, 0 ≤ g.eval y := by
    intro y
    by_cases h0 : y = 0
    · subst h0
      refine nonneg_of_mem_closure g hgmid ?_
      rw [closure_Ioo (by norm_num)]
      exact ⟨le_rfl, zero_le_one⟩
    · by_cases h1 : y = 1
      · subst h1
        refine nonneg_of_mem_closure g hgmid ?_
        rw [closure_Ioo (by norm_num)]
        exact ⟨zero_le_one, le_rfl⟩
      · exact hgoff y h0 h1
  by_cases hg0 : g = 0
  · -- `A = 0`, so `Q = 0` works.
    have htzero : t = 0 := by rw [htg, hg0]; simp
    have hazero : a = 0 := by rw [← hat, htzero]; simp
    have hAzero : A = 0 := by rw [← ha, hazero]; simp
    refine ⟨0, (props_iff_good k P _).mpr ⟨hP, Sh.zero _, ?_⟩⟩
    rw [unitExpr]
    simp only [conjPoly_zero, mul_zero, add_zero]
    rw [hA, sub_eq_zero] at hAzero
    exact hAzero.symm
  obtain ⟨w, hw, hwd⟩ := sos g.natDegree g rfl hgpos
  -- Degrees: `deg t = 2 + deg g ≤ k`.
  have htdeg' : t.natDegree = 2 + g.natDegree := by
    have hne1 : (1 - X : ℝ[X]) ≠ 0 := by
      intro h1
      have := congrArg (eval 0) h1
      simp at this
    rw [htg, natDegree_mul hne1 (mul_ne_zero X_ne_zero hg0), natDegree_X_mul hg0]
    rw [show (1 - X : ℝ[X]) = -(X - C 1) by simp, natDegree_neg, natDegree_X_sub_C]
    omega
  -- `Q := x W(x²)`.
  refine ⟨X * expand ℂ 2 w, (props_iff_good k P _).mpr ⟨hP, ?_, ?_⟩⟩
  · have hle : ((2 * w.natDegree : ℕ) : ℤ) + 1 ≤ (k : ℤ) - 1 := by push_cast; omega
    have hev : Even (((2 * w.natDegree : ℕ) : ℤ) + 1 + ((k : ℤ) - 1)) := by
      have e : ((2 * w.natDegree : ℕ) : ℤ) + 1 + ((k : ℤ) - 1) =
          2 * (w.natDegree : ℤ) + (k : ℤ) := by push_cast; ring
      rw [e]
      exact (even_two_mul _).add hkz
    exact (sh_expand w).X_mul.mono hle hev
  · have hQQ : (1 - X ^ 2) * (X * expand ℂ 2 w * conjPoly (X * expand ℂ 2 w)) = A := by
      rw [conjPoly_mul, conjPoly_X, conjPoly_expand]
      have h1 : (1 - X ^ 2) * (X * expand ℂ 2 w * (X * expand ℂ 2 (conjPoly w))) =
          expand ℂ 2 ((1 - X) * (X * (w * conjPoly w))) := by
        simp only [map_mul, map_sub, map_one, expand_X]
        ring
      rw [h1, ← hw,
        show (1 - X : ℂ[X]) * (X * g.map ofRealHom) = ((1 - X) * (X * g)).map ofRealHom by simp,
        ← htg, ← Polynomial.map_expand, hat, ha]
    rw [unitExpr, hQQ, hA]
    ring

end QCertBench.QSPREAL
