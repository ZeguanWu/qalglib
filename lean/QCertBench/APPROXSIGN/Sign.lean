import QCertBench.APPROXSIGN.Statement
import QCertBench.APPROXSIGN.Erf
import QCertBench.APPROXSIGN.Parity
import QCertBench.APPROXERF.Statement

/-!
# APPROXSIGN: the sign function (`LC17a` Lemma 10, Corollary 6)

* `lemma10`: the source's proof with the explicit `k`. Put `L = log(2/(πε²))`, so `L ≥ 1` exactly when
  `ε ≤ √(2/eπ)`, and `y₀ = kκ/2`, so `y₀² = L/2`. Then `erfc(y₀) ≤ e^{−y₀²}/(y₀√π) =: B` (`one_sub_erf_le`)
  and `B² = e^{−L}/(πL/2) = ε²/L ≤ ε²`. For `|x| ≥ κ/2`, `erf` is monotone and odd.
* `eq73`: the triangle inequality with Lemma 10 at `x − δ`.
* `corollary6`: `ε₁ = ε/2` and `n` from `APPROXERF.Corollary5` at `ε/2` (R9); the degree bound
  `√((k² + log(2/ε)) log(2/ε)) ≤ 9 (1/κ) log(1/ε)` for `κ ≤ 4`, `ε ≤ 1/2` (`sign_degree_le`).

The results that need `APPROXERF`'s proofs take its `ErfShape` and `Corollary5` as hypotheses here;
`Main` discharges them.
-/

namespace QCertBench.APPROXSIGN

open Polynomial QCertBench.APPROXERF QCertBench.QSPCHAR

noncomputable section

/-! ### Lemma 10 -/

/-- `L = log(2/(πε²)) ≥ 1` on Lemma 10's range. -/
theorem one_le_log_of_le_bound {ε : ℝ} (hε : 0 < ε) (hεb : ε ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi))) :
    1 ≤ Real.log (2 / (Real.pi * ε ^ 2)) := by
  have hsq : ε ^ 2 ≤ 2 / (Real.exp 1 * Real.pi) :=
    (Real.le_sqrt hε.le (by positivity)).1 hεb
  have he : Real.exp 1 ≤ 2 / (Real.pi * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hsq
    nlinarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 / (Real.pi * ε ^ 2)) := Real.log_le_log (Real.exp_pos 1) he

theorem kSgn_pos {κ ε : ℝ} (hκ : 0 < κ) (hL : 0 < Real.log (2 / (Real.pi * ε ^ 2))) :
    0 < kSgn κ ε := by
  unfold kSgn
  have := Real.sqrt_pos.2 hL
  positivity

/-- **The key estimate of Lemma 10:** for `y ≥ κ/2`, `1 − erf(ky) ≤ ε`. -/
theorem one_sub_erf_kSgn_le {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hεb : ε ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi))) {y : ℝ} (hy : κ / 2 ≤ y) :
    1 - erf (kSgn κ ε * y) ≤ ε := by
  set L := Real.log (2 / (Real.pi * ε ^ 2)) with hLdef
  have hL1 : 1 ≤ L := one_le_log_of_le_bound hε hεb
  have hk : 0 < kSgn κ ε := kSgn_pos hκ (by linarith)
  set y₀ := kSgn κ ε * (κ / 2) with hy₀def
  have hy₀ : 0 < y₀ := by positivity
  -- `y₀² = L/2`
  have hy₀sq : y₀ ^ 2 = L / 2 := by
    rw [hy₀def, kSgn, ← hLdef]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
    field_simp
    rw [h2, hL]
  -- `e^{−2y₀²} = e^{−L} = πε²/2`
  have hexpL : Real.exp (-L) = Real.pi * ε ^ 2 / 2 := by
    rw [Real.exp_neg, hLdef, Real.exp_log (by positivity)]
    field_simp
  set B := Real.exp (-y₀ ^ 2) / (y₀ * Real.sqrt Real.pi) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB2 : B ^ 2 ≤ ε ^ 2 := by
    have hs : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have he2 : Real.exp (-y₀ ^ 2) ^ 2 = Real.exp (-L) := by
      rw [← Real.exp_nat_mul, hy₀sq]; congr 1; push_cast; ring
    have : B ^ 2 = ε ^ 2 / L := by
      rw [hBdef, div_pow, he2, mul_pow, hy₀sq, hs, hexpL]
      field_simp
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ε]
  have hBε : B ≤ ε := by
    by_contra h
    have h' := not_le.mp h
    nlinarith
  have hmono : erf y₀ ≤ erf (kSgn κ ε * y) :=
    erf_mono (by rw [hy₀def]; exact mul_le_mul_of_nonneg_left hy hk.le)
  have hB := one_sub_erf_le hy₀
  linarith

/-- **`LC17a` Lemma 10.** -/
theorem lemma10 : Lemma10 := by
  intro κ ε hκ hε hεb
  refine ⟨fun x => abs_erf_le_one _, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [abs_zero] at hx; linarith
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg] at *
    have h := one_sub_erf_kSgn_le hκ hε hεb hx
    have hodd : erf (kSgn κ ε * x) = -erf (kSgn κ ε * -x) := by
      rw [mul_neg, erf_odd, neg_neg]
    rw [hodd, abs_le]
    constructor
    · linarith [erf_le_one (kSgn κ ε * -x)]
    · linarith [neg_one_le_erf (kSgn κ ε * -x)]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos] at *
    have h := one_sub_erf_kSgn_le hκ hε hεb hx
    rw [abs_le]
    constructor
    · linarith
    · linarith [erf_le_one (kSgn κ ε * x)]

/-! ### Corollary 6 -/

/-- `natDegree (x ↦ (x − δ)/2) ≤ 1`. -/
theorem natDegree_half_sub_le (δ : ℝ) :
    (Polynomial.C (1 / 2 : ℝ) * (X - Polynomial.C δ)).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)

/-- **`LC17a` Corollary 6, the degree of `p_{sgn}`** (from `APPROXERF.ErfShape`). -/
theorem sgnShape (hS : ErfShape) : SgnShape := by
  intro κ δ ε₁ n hn
  unfold pSgn pErfShift
  exact (natDegree_comp_le_of_le_one (natDegree_half_sub_le δ)).trans (hS _ _ hn).2

/-- **`LC17a` (73), the first inequality.** -/
theorem eq73 : Eq73 := by
  intro κ δ ε₁ n B hκ hδ hε₁ hε₁b _ hB x hx
  have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hx with hx | hx
    · exact ⟨hx.1, by linarith [hx.2, hδ.2]⟩
    · exact ⟨by linarith [hx.1, hδ.1], hx.2⟩
  have hfar : κ / 2 ≤ |x - δ| := by
    rcases hx with hx | hx
    · rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
    · rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h1 := hB x hx1
  have h2 := (lemma10 κ ε₁ hκ hε₁ hε₁b).2 (x - δ) hfar
  calc |(pSgn κ δ ε₁ n).eval x - Real.sign (x - δ)|
      ≤ |(pSgn κ δ ε₁ n).eval x - erf (kSgn κ ε₁ * (x - δ))| +
          |erf (kSgn κ ε₁ * (x - δ)) - Real.sign (x - δ)| := abs_sub_le _ _ _
    _ ≤ B + ε₁ := add_le_add h1 h2

/-- `log(1/(ε/2)) ≤ 2 log(1/ε)` for `0 < ε ≤ 1/2`. -/
theorem log_two_div_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Real.log (1 / (ε / 2)) ≤ 2 * Real.log (1 / ε) := by
  have hp : Real.log ((1 / ε) ^ 2) = 2 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
  rw [← hp]
  apply Real.log_le_log (by positivity)
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem log_two_div_nonneg {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : 0 ≤ Real.log (1 / (ε / 2)) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The degree of Corollary 6:** for `0 < κ ≤ 4`, `0 < ε ≤ 1/2` and `k = kSgn κ (ε/2)`,
`√((k² + log(2/ε)) log(2/ε)) ≤ 9 (1/κ) log(1/ε)`. -/
theorem sign_degree_le {κ ε : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Real.sqrt ((kSgn κ (ε / 2) ^ 2 + Real.log (1 / (ε / 2))) * Real.log (1 / (ε / 2))) ≤
      9 * (1 / κ * Real.log (1 / ε)) := by
  set ℓ := Real.log (1 / ε) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (one_lt_one_div hε (by linarith))
  set L := Real.log (2 / (Real.pi * (ε / 2) ^ 2)) with hLdef
  have hL0 : 0 ≤ L := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2]
  have hL4 : L ≤ 4 * ℓ := by
    have hp : Real.log ((1 / ε) ^ 4) = 4 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
    rw [hℓ, ← hp]
    apply Real.log_le_log (by positivity)
    rw [show ((1 : ℝ) / ε) ^ 4 = 1 / ε ^ 4 by rw [div_pow, one_pow],
      show Real.pi * (ε / 2) ^ 2 = Real.pi * ε ^ 2 / 4 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hε2' : ε ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [Real.pi_gt_three, mul_nonneg (sq_nonneg ε) (by linarith : (0 : ℝ) ≤ 1 / 4 - ε ^ 2),
      mul_nonneg (sq_nonneg ε) (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ Real.pi - 3)]
  set u := 1 / κ with hu
  have hu4 : 1 / 4 ≤ u := by rw [hu, div_le_div_iff₀ (by norm_num) hκ]; linarith
  have hk2 : kSgn κ (ε / 2) ^ 2 = 2 * u ^ 2 * L := by
    rw [kSgn, ← hLdef, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hL0, hu]
    ring
  set l₂ := Real.log (1 / (ε / 2)) with hl₂
  have hl₂0 : 0 ≤ l₂ := log_two_div_nonneg hε hε2
  have hl₂2 : l₂ ≤ 2 * ℓ := log_two_div_le hε hε2
  have hsum : kSgn κ (ε / 2) ^ 2 + l₂ ≤ 40 * u ^ 2 * ℓ := by
    rw [hk2]
    have hu2 : 1 / 16 ≤ u ^ 2 := by nlinarith
    nlinarith
  have hprod : (kSgn κ (ε / 2) ^ 2 + l₂) * l₂ ≤ (9 * (u * ℓ)) ^ 2 := by
    have h0 : 0 ≤ kSgn κ (ε / 2) ^ 2 + l₂ := by positivity
    calc (kSgn κ (ε / 2) ^ 2 + l₂) * l₂ ≤ (40 * u ^ 2 * ℓ) * (2 * ℓ) :=
          mul_le_mul hsum hl₂2 hl₂0 (by positivity)
      _ ≤ (9 * (u * ℓ)) ^ 2 := by nlinarith [sq_nonneg (u * ℓ)]
  calc Real.sqrt ((kSgn κ (ε / 2) ^ 2 + l₂) * l₂) ≤ Real.sqrt ((9 * (u * ℓ)) ^ 2) :=
        Real.sqrt_le_sqrt hprod
    _ = 9 * (u * ℓ) := Real.sqrt_sq (by positivity)

/-- `ε/2 ≤ √(2/eπ)` for `ε ≤ 1/2`. -/
theorem half_le_bound {ε : ℝ} (hε2 : ε ≤ 1 / 2) : ε / 2 ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi)) := by
  have he := Real.exp_one_lt_d9
  have hp := Real.pi_lt_d2
  have hpos : 0 < Real.exp 1 * Real.pi := by positivity
  have hprod : Real.exp 1 * Real.pi < 2.7182818286 * 3.15 :=
    mul_lt_mul'' he hp (Real.exp_pos 1).le Real.pi_pos.le
  have h : (1 / 4 : ℝ) ^ 2 ≤ 2 / (Real.exp 1 * Real.pi) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h14 : (1 / 4 : ℝ) ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi)) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 h
  linarith

/-- **`LC17a` Corollary 6** (from `APPROXERF.Corollary5`). -/
theorem corollary6 (h5 : APPROXERF.Corollary5) : Corollary6 := by
  obtain ⟨C₅, hC₅⟩ := h5
  refine ⟨max C₅ 0 * 9, ?_⟩
  intro κ δ ε hκ hκ4 hδ hε hε2
  have hε₁b : ε / 2 ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi)) := half_le_bound hε2
  have hk : 0 < kSgn κ (ε / 2) :=
    kSgn_pos hκ (by linarith [one_le_log_of_le_bound (by positivity : (0 : ℝ) < ε / 2) hε₁b])
  obtain ⟨n, hn, hnC, hdeg, -, hshift⟩ :=
    hC₅ (kSgn κ (ε / 2)) δ (ε / 2) hk hδ (by positivity) (by linarith)
  refine ⟨n, ε / 2, hn, ?_, by positivity, le_rfl, hdeg, hshift, fun x hx => ?_⟩
  · have hs := sign_degree_le hκ hκ4 hε hε2
    have hs0 : 0 ≤ Real.sqrt ((kSgn κ (ε / 2) ^ 2 + Real.log (1 / (ε / 2))) * Real.log (1 / (ε / 2))) :=
      Real.sqrt_nonneg _
    calc (n : ℝ) ≤ C₅ * Real.sqrt ((kSgn κ (ε / 2) ^ 2 + Real.log (1 / (ε / 2))) *
          Real.log (1 / (ε / 2))) := hnC
      _ ≤ max C₅ 0 * Real.sqrt ((kSgn κ (ε / 2) ^ 2 + Real.log (1 / (ε / 2))) *
          Real.log (1 / (ε / 2))) := mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ max C₅ 0 * (9 * (1 / κ * Real.log (1 / ε))) :=
          mul_le_mul_of_nonneg_left hs (le_max_right _ _)
      _ = max C₅ 0 * 9 * (1 / κ * Real.log (1 / ε)) := by ring
  · have := eq73 κ δ (ε / 2) n (ε / 2) hκ hδ (by positivity) hε₁b hn hshift x hx
    linarith

end

end QCertBench.APPROXSIGN
