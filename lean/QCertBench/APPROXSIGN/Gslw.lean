import QCertBench.APPROXSIGN.Sign

/-!
# APPROXSIGN: `GSLW` Lemmas 25 and 29

* `lemma25` (R2, a local derivation from `LC17a`): for `δ ≤ 2`, take Corollary 6 at the centre `0`, with
  `κ = δ` and error `ε/2`, giving `q = p_{sgn,δ,0,m}` with `|q − erf(k·)| ≤ ε/4` on `[−1, 1]` and
  `|q − sgn| ≤ ε/2` on `|y| ∈ [δ/2, 1]`. Put `P(x) = q(x/2)/(1 + ε/4)`: it is odd (`p_{erf}` is odd),
  `|P| ≤ 1` on `[−2, 2]` (as `|erf| ≤ 1`; the rescaling of `LC17a`'s remark after Corollary 8), and
  `|P − sign| ≤ (ε/2 + ε/4)/(1 + ε/4) ≤ ε` off `(−δ, δ)`. For `δ > 2` the error clause is empty and `P = 0`.
* `lemma29` (R11): for `t ≥ 0`, `P' = (1 − ε'/2)(P(x + t) + P(−x + t))/2 + ε'/2` with `P` from Lemma 25
  at `ε'/2`; for `t < 0` (empty inner piece) the constant `ε'/2`.
-/

namespace QCertBench.APPROXSIGN

open Polynomial QCertBench.APPROXERF QCertBench.QSPCHAR

noncomputable section

/-! ### Lemma 25 -/

/-- Dividing by `1 + e/4` keeps an `e/2`-approximation of `±1` within `e`. -/
theorem rescale_err {v s e : ℝ} (hs : s = 1 ∨ s = -1) (he : 0 ≤ e) (hv : |v - s| ≤ e / 2) :
    |1 / (1 + e / 4) * v - s| ≤ e := by
  have hc : 0 < 1 + e / 4 := by linarith
  have key : 1 / (1 + e / 4) * v - s = (v - (1 + e / 4) * s) / (1 + e / 4) := by
    field_simp
  rw [key, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rcases hs with rfl | rfl <;> rw [abs_le] <;> constructor <;> nlinarith

/-- Dividing by `1 + e/4` maps `[−1 − e/4, 1 + e/4]` into `[−1, 1]`. -/
theorem rescale_bound {v e : ℝ} (he : 0 ≤ e) (hv : |v| ≤ 1 + e / 4) : |1 / (1 + e / 4) * v| ≤ 1 := by
  have hc : 0 < 1 + e / 4 := by linarith
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + e / 4)), one_div, inv_mul_le_iff₀ hc,
    mul_one]
  exact hv

/-- **`GSLW` Lemma 25**, derived from `LC17a` (R2). -/
theorem lemma25 (hS : ErfShape) (h5 : APPROXERF.Corollary5) : Lemma25 := by
  obtain ⟨C, hC⟩ := corollary6 h5
  refine ⟨2 * max C 0, ?_⟩
  intro δ ε hδ hε hε2
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε (by linarith))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  by_cases hδ2 : δ ≤ 2
  · obtain ⟨m, ε₁, hm, hmC, -, -, -, herf, hsgn⟩ :=
      hC δ 0 (ε / 2) hδ (by linarith) ⟨by norm_num, by norm_num⟩ (by positivity) (by linarith)
    set q := pSgn δ 0 ε₁ m with hqdef
    have hX : (Polynomial.C (1 / 2 : ℝ) * (X - Polynomial.C 0)) = Polynomial.C (1 / 2) * X := by simp
    have hev : ∀ x, (Polynomial.C (1 / (1 + ε / 4)) * q.comp (Polynomial.C (1 / 2) * X)).eval x =
        1 / (1 + ε / 4) * q.eval (1 / 2 * x) := by
      intro x; simp [eval_comp]
    refine ⟨Polynomial.C (1 / (1 + ε / 4)) * q.comp (Polynomial.C (1 / 2) * X), ?_, ?_, ?_, ?_⟩
    · apply isOddPoly_C_mul
      apply isOddPoly_comp_C_mul_X
      rw [hqdef, pSgn, pErfShift, hX]
      exact isOddPoly_comp_C_mul_X (hS _ _ hm).1 _
    · have hd : (Polynomial.C (1 / (1 + ε / 4)) * q.comp (Polynomial.C (1 / 2) * X)).natDegree ≤ m :=
        (natDegree_C_mul_le _ _).trans
          ((natDegree_comp_le_of_le_one ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans
            (sgnShape hS δ 0 ε₁ m hm))
      have hlog := log_two_div_le hε (by linarith)
      have hlog0 := log_two_div_nonneg hε (by linarith)
      calc ((Polynomial.C (1 / (1 + ε / 4)) * q.comp (Polynomial.C (1 / 2) * X)).natDegree : ℝ)
          ≤ m := by exact_mod_cast hd
        _ ≤ C * (1 / δ * Real.log (1 / (ε / 2))) := hmC
        _ ≤ max C 0 * (1 / δ * Real.log (1 / (ε / 2))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C 0 * (1 / δ * (2 * Real.log (1 / ε))) := by gcongr
        _ = 2 * max C 0 * (Real.log (1 / ε) / δ) := by ring
    · intro x hx
      have hy : 1 / 2 * x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1 := herf _ hy
      have h2 := abs_erf_le_one (kSgn δ ε₁ * (1 / 2 * x - 0))
      have h3 := abs_sub_abs_le_abs_sub (q.eval (1 / 2 * x)) (erf (kSgn δ ε₁ * (1 / 2 * x - 0)))
      rw [hev]
      exact rescale_bound hε.le (by linarith)
    · intro x hx
      obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
      have hfar : δ ≤ |x| := by
        by_contra h
        have h' := not_le.mp h
        exact hx3 ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      rw [hev]
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hfar
        have h := hsgn (1 / 2 * x) (Or.inr ⟨by linarith, by linarith⟩)
        rw [sub_zero, Real.sign_of_pos (by linarith)] at h
        rw [Real.sign_of_pos (by linarith)]
        exact rescale_err (Or.inl rfl) hε.le h
      · rw [abs_of_neg h0] at hfar
        have h := hsgn (1 / 2 * x) (Or.inl ⟨by linarith, by linarith⟩)
        rw [sub_zero, Real.sign_of_neg (by linarith)] at h
        rw [Real.sign_of_neg h0]
        exact rescale_err (Or.inr rfl) hε.le h
  · refine ⟨0, isOddPoly_zero', ?_, fun x _ => by simp, fun x hx => ?_⟩
    · rw [natDegree_zero, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hC0) (div_nonneg hl.le hδ.le)
    · exfalso
      obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
      exact hx3 ⟨by linarith, by linarith⟩

/-! ### Lemma 29 -/

/-- **`GSLW` Lemma 29** (R11). -/
theorem lemma29 (hS : ErfShape) (h5 : APPROXERF.Corollary5) : Lemma29 := by
  obtain ⟨C, hC⟩ := lemma25 hS h5
  refine ⟨2 * max C 0, ?_⟩
  intro δ' ε' t hδ hδ2 hε hε2 ht
  have hl : 0 < Real.log (1 / ε') := Real.log_pos (one_lt_one_div hε (by linarith))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hbase : 0 ≤ 2 * max C 0 * (Real.log (1 / ε') / δ') :=
    mul_nonneg (mul_nonneg (by norm_num) hC0) (div_nonneg hl.le hδ.le)
  rcases le_or_gt 0 t with ht0 | ht0
  · obtain ⟨P, hPodd, hPdeg, hPb, hPs⟩ := hC δ' (ε' / 2) hδ (by positivity) (by linarith)
    set S := P.comp (X + Polynomial.C t) + P.comp (-X + Polynomial.C t) with hSdef
    set P' := Polynomial.C (1 - ε' / 2) * (Polynomial.C (1 / 2) * S) + Polynomial.C (ε' / 2) with hP'def
    have hev : ∀ x, P'.eval x =
        (1 - ε' / 2) * (1 / 2 * (P.eval (x + t) + P.eval (-x + t))) + ε' / 2 := by
      intro x; simp [hP'def, hSdef, eval_comp]
    -- the values of `P`
    have hbd : ∀ y, -2 ≤ y → y ≤ 2 → -1 ≤ P.eval y ∧ P.eval y ≤ 1 :=
      fun y h1 h2 => abs_le.1 (hPb y ⟨h1, h2⟩)
    have hpos : ∀ y, δ' ≤ y → y ≤ 2 → 1 - ε' / 2 ≤ P.eval y := by
      intro y h1 h2
      have hs := hPs y ⟨⟨by linarith, h2⟩, fun h => by linarith [h.2]⟩
      rw [Real.sign_of_pos (by linarith)] at hs
      linarith [(abs_le.1 hs).1]
    have hneg : ∀ y, -2 ≤ y → y ≤ -δ' → P.eval y ≤ -1 + ε' / 2 := by
      intro y h1 h2
      have hs := hPs y ⟨⟨h1, by linarith⟩, fun h => by linarith [h.1]⟩
      rw [Real.sign_of_neg (by linarith)] at hs
      linarith [(abs_le.1 hs).2]
    have hc0 : 0 < 1 - ε' / 2 := by linarith
    refine ⟨P', ?_, ?_, ?_, ?_, ?_⟩
    · -- even
      have hSeven : IsEvenPoly S := by
        have : S = P.comp (X + Polynomial.C t) + (P.comp (X + Polynomial.C t)).comp (-X) := by
          rw [hSdef, comp_assoc]; simp
        rw [this]; exact isEvenPoly_add_comp_neg _
      intro m hm
      rw [hP'def, coeff_add, coeff_C_mul, coeff_C_mul, hSeven m hm,
        coeff_C_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hm)]
      ring
    · -- degree
      have hSd : S.natDegree ≤ P.natDegree :=
        (natDegree_add_le _ _).trans (max_le
          (natDegree_comp_le_of_le_one (by rw [natDegree_add_C, natDegree_X]))
          (natDegree_comp_le_of_le_one (by rw [natDegree_add_C, natDegree_neg, natDegree_X])))
      have hd : P'.natDegree ≤ P.natDegree :=
        (natDegree_add_le _ _).trans (max_le
          ((natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans hSd))
          (by rw [natDegree_C]; exact Nat.zero_le _))
      have hlog := log_two_div_le hε (by linarith)
      have hlog0 := log_two_div_nonneg hε (by linarith)
      calc (P'.natDegree : ℝ) ≤ P.natDegree := by exact_mod_cast hd
        _ ≤ C * (Real.log (1 / (ε' / 2)) / δ') := hPdeg
        _ ≤ max C 0 * (Real.log (1 / (ε' / 2)) / δ') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hlog0 hδ.le)
        _ ≤ max C 0 * (2 * Real.log (1 / ε') / δ') := by gcongr
        _ = 2 * max C 0 * (Real.log (1 / ε') / δ') := by ring
    · -- `|P'| ≤ 1` on `[−1, 1]`
      intro x hx
      obtain ⟨a1, a2⟩ := hbd (x + t) (by linarith [hx.1, ht.1]) (by linarith [hx.2, ht.2])
      obtain ⟨b1, b2⟩ := hbd (-x + t) (by linarith [hx.2, ht.1]) (by linarith [hx.1, ht.2])
      rw [hev, abs_le]
      constructor
      · nlinarith [mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ P.eval (x + t) + P.eval (-x + t) + 2)]
      · nlinarith [mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ 2 - (P.eval (x + t) + P.eval (-x + t)))]
    · -- the outer pieces
      intro x hx
      rw [hev]
      have hc1 : 1 - ε' / 2 ≤ 1 := by linarith
      rcases hx with hx | hx
      · have a1 := hneg (x + t) (by linarith [hx.1, ht0]) (by linarith [hx.2])
        have a2 := (hbd (x + t) (by linarith [hx.1, ht0]) (by linarith [hx.2, ht.2])).1
        have b1 := hpos (-x + t) (by linarith [hx.2]) (by linarith [hx.1, ht.2])
        have b2 := (hbd (-x + t) (by linarith [hx.2]) (by linarith [hx.1, ht.2])).2
        constructor
        · nlinarith [mul_nonneg hc0.le
            (by linarith : (0 : ℝ) ≤ P.eval (x + t) + P.eval (-x + t) + ε' / 2)]
        · nlinarith [mul_nonneg hc0.le
            (by linarith : (0 : ℝ) ≤ ε' / 2 - (P.eval (x + t) + P.eval (-x + t))), sq_nonneg ε']
      · have a1 := hpos (x + t) (by linarith [hx.1]) (by linarith [hx.2, ht.2])
        have a2 := (hbd (x + t) (by linarith [hx.1]) (by linarith [hx.2, ht.2])).2
        have b1 := hneg (-x + t) (by linarith [hx.2, ht0]) (by linarith [hx.1])
        have b2 := (hbd (-x + t) (by linarith [hx.2, ht0]) (by linarith [hx.1])).1
        constructor
        · nlinarith [mul_nonneg hc0.le
            (by linarith : (0 : ℝ) ≤ P.eval (x + t) + P.eval (-x + t) + ε' / 2)]
        · nlinarith [mul_nonneg hc0.le
            (by linarith : (0 : ℝ) ≤ ε' / 2 - (P.eval (x + t) + P.eval (-x + t))), sq_nonneg ε']
    · -- the inner piece
      intro x hx
      obtain ⟨h1, h2⟩ := hx
      rw [hev]
      have a1 := hpos (x + t) (by linarith) (by linarith [ht.2])
      have a2 := (hbd (x + t) (by linarith) (by linarith [ht.2])).2
      have b1 := hpos (-x + t) (by linarith) (by linarith [ht.2])
      have b2 := (hbd (-x + t) (by linarith) (by linarith [ht.2])).2
      constructor
      · nlinarith [mul_nonneg hc0.le
          (by linarith : (0 : ℝ) ≤ P.eval (x + t) + P.eval (-x + t) - 2 * (1 - ε' / 2)), sq_nonneg ε']
      · nlinarith [mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ 2 - (P.eval (x + t) + P.eval (-x + t)))]
  · refine ⟨Polynomial.C (ε' / 2), ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      exact coeff_C_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hm)
    · rw [natDegree_C, Nat.cast_zero]; exact hbase
    · intro x _; rw [eval_C, abs_of_pos (by positivity)]; linarith
    · intro x _; rw [eval_C]; exact ⟨by positivity, by linarith⟩
    · intro x hx; exfalso; linarith [hx.1, hx.2]

end

end QCertBench.APPROXSIGN
