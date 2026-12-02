import QCertBench.FOURIERLOW.Trig
import QCertBench.FOURIERLOW.Arcsin
import QCertBench.FOURIERLOW.Rep

/-!
# FOURIERLOW: the main theorem

`AGGW17` (arXiv:1705.01843v4) Lemma 37, by the source's proof, pp. 48–50: `f̃₁` is the polynomial; `f̃₂` truncates
its expansion in `sin(πx/2)` at `⌊L⌋`, `L = ln(4‖a‖₁/ε)/δ²`; `f̃₃` replaces each `sin^ℓ(πx/2)` by its truncation
to the frequencies `|2m − ℓ| ≤ 2M'`, the printed range of (18). The errors are `ε/4`, `ε/4`, `ε/2`.
-/

namespace QCertBench.FOURIERLOW

open Finset Real

noncomputable section

/-- The weight of a polynomial is not negative. -/
theorem weight_nonneg (K : ℕ) (a : ℕ → ℂ) : 0 ≤ weight K a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The first case of the proof, `‖a‖₁ < ε/2`: `c = 0` works, for the printed `M` as for any other. -/
theorem small_case {δ ε : ℝ} (hδ : 0 < δ) (K : ℕ) (a : ℕ → ℂ) (f : ℝ → ℂ)
    (hf : ∀ x ∈ Set.Icc (-1 + δ) (1 - δ), ‖f x - polySum K a x‖ ≤ ε / 4)
    (hA : weight K a < ε / 2) (M : ℕ) :
    ∃ c : ℤ → ℂ,
      (∀ x ∈ Set.Icc (-1 + δ) (1 - δ), ‖f x - fourierSum M c x‖ ≤ ε) ∧
      coeffWeight M c ≤ weight K a := by
  refine ⟨fun _ => 0, fun x hx => ?_, ?_⟩
  · have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hp : ‖polySum K a x‖ ≤ weight K a := by
      unfold polySum weight
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg x) hx1)
    have hz : fourierSum M (fun _ => 0) x = 0 := by simp [fourierSum]
    rw [hz, sub_zero]
    have ht : ‖f x‖ ≤ ‖f x - polySum K a x‖ + ‖polySum K a x‖ := by
      simpa using norm_add_le (f x - polySum K a x) (polySum K a x)
    have := hf x hx
    have hε : 0 < ε := by linarith [weight_nonneg K a]
    linarith
  · simpa [coeffWeight] using weight_nonneg K a

/-- `f̃₃`, Eq. (18), with its range written by the frequency. -/
def approx (K : ℕ) (a : ℕ → ℂ) (N M' : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range (K + 1), a k *
    ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * sinTrunc ℓ M' (π * x / 2)

/-- **`‖c‖₁ ≤ ‖a‖₁`**, as the last lines of the proof: for fixed `k` the inner sums have weight `≤ 1`. -/
theorem rep_approx (K : ℕ) (a : ℕ → ℂ) (N M' : ℕ) :
    Rep (2 * M') (weight K a) (approx K a N M') := by
  have hinner : ∀ k, Rep (2 * M') 1 (fun x : ℝ =>
      ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * sinTrunc ℓ M' (π * x / 2)) := by
    intro k
    have h := rep_sum (M := 2 * M') (range (N + 1)) (fun ℓ => ‖((bPow k ℓ : ℝ) : ℂ)‖ * 1)
      (fun ℓ (x : ℝ) => ((bPow k ℓ : ℝ) : ℂ) * sinTrunc ℓ M' (π * x / 2))
      (fun ℓ _ => (rep_sinTrunc ℓ M').const_mul _)
    refine h.mono ?_
    simp only [mul_one, Complex.norm_real, Real.norm_of_nonneg (bPow_nonneg _ _)]
    exact bPow_sum_le k (N + 1)
  have h := rep_sum (M := 2 * M') (range (K + 1)) (fun k => ‖a k‖ * 1)
    (fun k (x : ℝ) => a k *
      ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * sinTrunc ℓ M' (π * x / 2))
    (fun k _ => (hinner k).const_mul _)
  exact h.mono (by simp [weight])

/-- The error for one power `x^k`: the tail of the series, plus the truncation of each `sin^ℓ`. -/
theorem norm_pow_sub_inner_le {k N M' : ℕ} {x r τ η : ℝ} (hx : |x| ≤ 1)
    (hy : |sin (π * x / 2)| ≤ r) (hr : r < 1) (hτ : r ^ (N + 1) ≤ τ) (hη0 : 0 ≤ η)
    (hη : ∀ ℓ ≤ N, tailMass ℓ M' ≤ η) :
    ‖(x : ℂ) ^ k - ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * sinTrunc ℓ M' (π * x / 2)‖ ≤ τ + η := by
  set y := sin (π * x / 2) with hyd
  have hpi := Real.pi_pos
  have harc : 2 / π * arcsin y = x := by
    have hx' := abs_le.mp hx
    rw [hyd, Real.arcsin_sin (by nlinarith [hx'.1]) (by nlinarith [hx'.2])]
    field_simp
  have htail := tail_le k (N + 1) hy hr
  rw [harc] at htail
  have h1 : ‖(x : ℂ) ^ k - ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * (y : ℂ) ^ ℓ‖ ≤ τ := by
    have : (x : ℂ) ^ k - ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * (y : ℂ) ^ ℓ
        = ((x ^ k - ∑ ℓ ∈ range (N + 1), bPow k ℓ * y ^ ℓ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact htail.trans hτ
  have h2 : ‖∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * (y : ℂ) ^ ℓ
      - ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * sinTrunc ℓ M' (π * x / 2)‖ ≤ η := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ ℓ ∈ range (N + 1), (((bPow k ℓ : ℝ) : ℂ) * (y : ℂ) ^ ℓ
            - ((bPow k ℓ : ℝ) : ℂ) * sinTrunc ℓ M' (π * x / 2))‖
        ≤ ∑ ℓ ∈ range (N + 1), bPow k ℓ * η := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (bPow_nonneg k ℓ)]
          refine mul_le_mul_of_nonneg_left ?_ (bPow_nonneg k ℓ)
          exact (norm_sin_pow_sub_trunc_le ℓ M' (π * x / 2)).trans
            (hη ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))
      _ = (∑ ℓ ∈ range (N + 1), bPow k ℓ) * η := by rw [Finset.sum_mul]
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right (bPow_sum_le k (N + 1)) hη0
      _ = η := one_mul η
  have ht := norm_add_le ((x : ℂ) ^ k - ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * (y : ℂ) ^ ℓ)
    (∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * (y : ℂ) ^ ℓ
      - ∑ ℓ ∈ range (N + 1), ((bPow k ℓ : ℝ) : ℂ) * sinTrunc ℓ M' (π * x / 2))
  rw [sub_add_sub_cancel] at ht
  linarith

/-- The error of `f̃₃` against the polynomial. -/
theorem norm_polySum_sub_approx_le {K N M' : ℕ} {a : ℕ → ℂ} {x r τ η : ℝ} (hx : |x| ≤ 1)
    (hy : |sin (π * x / 2)| ≤ r) (hr : r < 1) (hτ : r ^ (N + 1) ≤ τ) (hη0 : 0 ≤ η)
    (hη : ∀ ℓ ≤ N, tailMass ℓ M' ≤ η) :
    ‖polySum K a x - approx K a N M' x‖ ≤ weight K a * (τ + η) := by
  unfold polySum approx weight
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_sub_inner_le hx hy hr hτ hη0 hη) (norm_nonneg _)

/-- The numbers of the second case, `‖a‖₁ ≥ ε/2`, with `Λ = ln(4‖a‖₁/ε)` and `D = 4‖a‖₁/ε`:
`M = 2M'`, `M' = ⌈Λ/δ⌉`, and `L = Λ/δ²`. -/
theorem large_case_numbers {A ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hA : ε / 2 ≤ A) :
    ∃ (M' N : ℕ) (D : ℝ), degree A ε δ = 2 * M' ∧ D = 4 * A / ε ∧ 0 < D ∧
      (1 - δ ^ 2) ^ (N + 1) ≤ 1 / D ∧ ∀ ℓ ≤ N, tailMass ℓ M' ≤ 2 / D := by
  set D : ℝ := 4 * A / ε with hD
  have hA0 : 0 < A := by linarith
  have hD2 : 2 ≤ D := by
    rw [hD, le_div_iff₀ hε]
    linarith
  have hD0 : 0 < D := by linarith
  set Λ : ℝ := Real.log D with hΛ
  have hΛ0 : 0 < Λ := Real.log_pos (by linarith)
  have hexpΛ : Real.exp (-Λ) = 1 / D := by
    rw [Real.exp_neg, hΛ, Real.exp_log hD0, one_div]
  set q : ℤ := ⌈Λ * (1 / δ)⌉ with hq
  have hq1 : 1 ≤ q := by
    have : 0 < Λ * (1 / δ) := by positivity
    have := Int.ceil_pos.mpr this
    omega
  set M' : ℕ := q.toNat with hM'
  have hM'q : (M' : ℤ) = q := Int.toNat_of_nonneg (by omega)
  have hM'le : Λ / δ ≤ (M' : ℝ) := by
    have h1 : Λ * (1 / δ) ≤ (q : ℝ) := Int.le_ceil _
    have h2 : ((M' : ℤ) : ℝ) = (q : ℝ) := by rw [hM'q]
    rw [Int.cast_natCast] at h2
    rw [h2, div_eq_mul_one_div]
    exact h1
  set L : ℝ := Λ / δ ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set N : ℕ := ⌊L⌋₊ with hN
  refine ⟨M', N, D, ?_, rfl, hD0, ?_, ?_⟩
  · have hq0 : (0 : ℤ) ≤ 2 * q := by omega
    have hd : degreeInt A ε δ = 2 * q := by
      show max (2 * q) 0 = 2 * q
      exact max_eq_left hq0
    have : ((degree A ε δ : ℕ) : ℤ) = ((2 * M' : ℕ) : ℤ) := by
      unfold degree
      rw [hd, Int.toNat_of_nonneg hq0]
      push_cast
      rw [hM'q]
    exact_mod_cast this
  · have hr0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
    have hr : 1 - δ ^ 2 ≤ Real.exp (-(δ ^ 2)) := Real.one_sub_le_exp_neg _
    have hLN : L ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one L).le
    calc (1 - δ ^ 2) ^ (N + 1) ≤ Real.exp (-(δ ^ 2)) ^ (N + 1) := pow_le_pow_left₀ hr0 hr _
      _ = Real.exp (-(((N : ℝ) + 1) * δ ^ 2)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp (-Λ) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          have hδ2 : 0 < δ ^ 2 := by positivity
          calc Λ = L * δ ^ 2 := by
                rw [hL]
                field_simp
            _ ≤ ((N : ℝ) + 1) * δ ^ 2 := mul_le_mul_of_nonneg_right hLN hδ2.le
      _ = 1 / D := hexpΛ
  · intro ℓ hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ0
    · rw [tailMass_zero]
      positivity
    · have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
      have hℓL : (ℓ : ℝ) ≤ L :=
        (Nat.cast_le.mpr hℓ).trans (Nat.floor_le hL0)
      have hsq : Λ * (ℓ : ℝ) ≤ 2 * (M' : ℝ) ^ 2 := by
        have h1 : Λ * (ℓ : ℝ) ≤ Λ * L := mul_le_mul_of_nonneg_left hℓL hΛ0.le
        have h2 : Λ * L = (Λ / δ) ^ 2 := by
          rw [hL]
          field_simp
        have h3 : (Λ / δ) ^ 2 ≤ (M' : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hM'le 2
        have h4 : (0 : ℝ) ≤ (M' : ℝ) ^ 2 := by positivity
        linarith
      have hexp : Real.exp (-(2 * (M' : ℝ) ^ 2 / ℓ)) ≤ 1 / D := by
        rw [← hexpΛ]
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        rw [le_div_iff₀ hℓ']
        exact hsq
      have := tailMass_le M' hℓ0
      calc tailMass ℓ M' ≤ 2 * Real.exp (-(2 * (M' : ℝ) ^ 2 / ℓ)) := this
        _ ≤ 2 * (1 / D) := by linarith
        _ = 2 / D := by ring

/-- **`AGGW17` (arXiv:1705.01843v4) Lemma 37, `GSLW` (arXiv:1806.01838v1) Lemma 65,** without the running
time (issue FOURIERLOW-1). -/
theorem statement : Statement := by
  rintro δ ε ⟨hδ0, hδ1⟩ ⟨hε0, _⟩ K a f hf
  by_cases hA : weight K a < ε / 2
  · exact small_case hδ0 K a f hf hA _
  · have hA' : ε / 2 ≤ weight K a := not_lt.mp hA
    obtain ⟨M', N, D, hdeg, hD, hD0, hτ, hη⟩ := large_case_numbers hδ0 hδ1 hε0 hA'
    rw [hdeg]
    obtain ⟨c, hc, hw⟩ := rep_approx K a N M'
    refine ⟨c, fun x hx => ?_, hw⟩
    rw [← hc]
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hr1 : 1 - δ ^ 2 < 1 := by nlinarith
    have herr := norm_polySum_sub_approx_le (K := K) (a := a) hx1 (abs_sin_le hδ0.le hδ1.le hx) hr1 hτ
      (by positivity : 0 ≤ 2 / D) hη
    have hval : weight K a * (1 / D + 2 / D) = 3 * ε / 4 := by
      have hA0 : weight K a ≠ 0 := by linarith
      rw [hD]
      field_simp
      ring
    rw [hval] at herr
    have ht := norm_add_le (f x - polySum K a x) (polySum K a x - approx K a N M' x)
    rw [sub_add_sub_cancel] at ht
    have := hf x hx
    linarith

end

end QCertBench.FOURIERLOW
