import QCertBench.SMOOTHHAM.Lemma39
import QCertBench.FOURIERLOW.Main

/-!
# SMOOTHHAM: the Fourier approximation of `f` (AGGW17 pp. 52–53)

* **Rescale and truncate** (`trunc_bound`): with `q = r/(r + δ) = 1 − δ′`, for `|y| ≤ q`,
  `|f(x₀ + (r + δ)y) − ∑_{ℓ<k} a_ℓ (r + δ)^ℓ y^ℓ| ≤ q^k B`, and `q^{L+1} ≤ e^{−δ′L} ≤ ε/8` for
  `L = ⌈(1/δ′) log(8/ε)⌉` (`pow_q_le`).
* **Lemma 37** (item FOURIERLOW) applied to `g/B`, `g(y) = f(x₀ + (r + δ)y)`, with the truncated coefficients
  `b_ℓ/B` and precision `ε/2`: AGGW17 applies it to `g` with precision `ε′ = εB/2`, which may exceed Lemma 37's
  range `(0, 1)` (issue SMOOTHHAM-1); scaling by `B` gives the same degree `M` and `‖Bc̃‖₁ ≤ ‖b′‖₁ ≤ B`.
* **Change of variables**: `c_m = B c̃_m e^{−imγx₀}`, `γ = π/(2(r + δ))`, so
  `∑_m c_m e^{imγx} = B ∑_m c̃_m e^{iπm y/2}` at `y = (x − x₀)/(r + δ)` (`fourier_exists`).
-/

namespace QCertBench.SMOOTHHAM

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- `γ = π/(2(r + δ))` (AGGW17 p. 53). -/
def gam (r δ : ℝ) : ℝ :=
  Real.pi / (2 * (r + δ))

/-! ## The truncation -/

lemma trunc_bound {f : ℝ → ℝ} {coef : ℕ → ℝ} {x₀ r δ B : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hser : ∀ x ∈ Set.Icc (-r) r, HasSum (fun ℓ => coef ℓ * x ^ ℓ) (f (x₀ + x)))
    (hsum : Summable (fun ℓ => (r + δ) ^ ℓ * |coef ℓ|)) (htsum : ∑' ℓ, (r + δ) ^ ℓ * |coef ℓ| ≤ B)
    (k : ℕ) {y : ℝ} (hy : |y| ≤ r / (r + δ)) :
    |f (x₀ + (r + δ) * y) - ∑ ℓ ∈ Finset.range k, coef ℓ * (r + δ) ^ ℓ * y ^ ℓ| ≤
      (r / (r + δ)) ^ k * B := by
  have hrδ : 0 < r + δ := by linarith
  set q := r / (r + δ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hrδ).2 (by linarith)
  set x := (r + δ) * y with hx
  have hxr : x ∈ Set.Icc (-r) r := by
    have : |x| ≤ r := by
      rw [hx, abs_mul, abs_of_pos hrδ]
      calc (r + δ) * |y| ≤ (r + δ) * q := mul_le_mul_of_nonneg_left hy hrδ.le
        _ = r := by rw [hq]; field_simp
    exact abs_le.1 this
  have hs := hser x hxr
  have hterm : ∀ ℓ, coef ℓ * x ^ ℓ = coef ℓ * (r + δ) ^ ℓ * y ^ ℓ := fun ℓ => by
    rw [hx, mul_pow]; ring
  have habs : ∀ ℓ, |coef ℓ * x ^ ℓ| ≤ q ^ ℓ * ((r + δ) ^ ℓ * |coef ℓ|) := fun ℓ => by
    rw [hterm, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hrδ]
    have : |y| ^ ℓ ≤ q ^ ℓ := pow_le_pow_left₀ (abs_nonneg _) hy ℓ
    have h0 : 0 ≤ |coef ℓ| * (r + δ) ^ ℓ := by positivity
    calc |coef ℓ| * (r + δ) ^ ℓ * |y| ^ ℓ ≤ |coef ℓ| * (r + δ) ^ ℓ * q ^ ℓ :=
          mul_le_mul_of_nonneg_left this h0
      _ = q ^ ℓ * ((r + δ) ^ ℓ * |coef ℓ|) := by ring
  have hle : ∀ ℓ, q ^ ℓ * ((r + δ) ^ ℓ * |coef ℓ|) ≤ (r + δ) ^ ℓ * |coef ℓ| := fun ℓ =>
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq0 hq1)
  have hsabs : Summable (fun ℓ => |coef ℓ * x ^ ℓ|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ℓ => (habs ℓ).trans (hle ℓ)) hsum
  have hsk := (summable_nat_add_iff k).2 hsabs
  have hsk' : Summable (fun ℓ => (r + δ) ^ (ℓ + k) * |coef (ℓ + k)|) := (summable_nat_add_iff k).2 hsum
  have htail : f (x₀ + x) - ∑ ℓ ∈ Finset.range k, coef ℓ * x ^ ℓ = ∑' ℓ, coef (ℓ + k) * x ^ (ℓ + k) := by
    rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add k]
    ring
  have hsum_eq : ∑ ℓ ∈ Finset.range k, coef ℓ * (r + δ) ^ ℓ * y ^ ℓ =
      ∑ ℓ ∈ Finset.range k, coef ℓ * x ^ ℓ :=
    Finset.sum_congr rfl fun ℓ _ => (hterm ℓ).symm
  rw [hsum_eq, htail]
  have h1 : |∑' ℓ, coef (ℓ + k) * x ^ (ℓ + k)| ≤ ∑' ℓ, |coef (ℓ + k) * x ^ (ℓ + k)| := by
    have := norm_tsum_le_tsum_norm (f := fun ℓ => coef (ℓ + k) * x ^ (ℓ + k)) (by simpa using hsk)
    simpa using this
  have h2 : ∑' ℓ, |coef (ℓ + k) * x ^ (ℓ + k)| ≤
      ∑' ℓ, q ^ k * ((r + δ) ^ (ℓ + k) * |coef (ℓ + k)|) := by
    refine Summable.tsum_le_tsum (fun ℓ => ?_) hsk (hsk'.mul_left _)
    refine (habs (ℓ + k)).trans ?_
    have : q ^ (ℓ + k) ≤ q ^ k := pow_le_pow_of_le_one hq0 hq1 (by omega)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3 : ∑' ℓ, (r + δ) ^ (ℓ + k) * |coef (ℓ + k)| ≤ B := by
    have := hsum.sum_add_tsum_nat_add k
    have h0 : 0 ≤ ∑ ℓ ∈ Finset.range k, (r + δ) ^ ℓ * |coef ℓ| :=
      Finset.sum_nonneg fun ℓ _ => by positivity
    linarith
  rw [tsum_mul_left] at h2
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ q ^ k * B := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `(1 − δ′)^{L+1} ≤ ε/8` for `L ≥ (1/δ′) log(8/ε)`. -/
lemma pow_q_le {δ' ε : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) (hε : 0 < ε) (L : ℕ)
    (hL : Real.log (8 / ε) / δ' ≤ L) : (1 - δ') ^ (L + 1) ≤ ε / 8 := by
  have h1 : 1 - δ' ≤ Real.exp (-δ') := by linarith [Real.add_one_le_exp (-δ')]
  have h2 : (1 - δ') ^ (L + 1) ≤ Real.exp (-δ') ^ (L + 1) := pow_le_pow_left₀ (by linarith) h1 _
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp (((L + 1 : ℕ) : ℝ) * -δ') ≤ Real.exp (-Real.log (8 / ε)) := by
    apply Real.exp_le_exp.2
    have : Real.log (8 / ε) ≤ L * δ' := (div_le_iff₀ hδ').1 hL
    push_cast
    nlinarith
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h3
  linarith

/-! ## Lemma 37's degree -/

lemma degree_le {A ε δ : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    (FOURIERLOW.degree A ε δ : ℝ) ≤ 2 * (Real.log (4 / ε) / δ) + 2 := by
  have h4 : (1 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
  have hl0 : 0 ≤ Real.log (4 / ε) := Real.log_nonneg h4
  have hl : Real.log (4 * A / ε) ≤ Real.log (4 / ε) := by
    rcases hA0.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_div, Real.log_zero]
      exact hl0
    · exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hz0 : 0 ≤ FOURIERLOW.degreeInt A ε δ := le_max_right _ _
  have hcast : (FOURIERLOW.degree A ε δ : ℝ) = (FOURIERLOW.degreeInt A ε δ : ℝ) := by
    rw [FOURIERLOW.degree, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]
  rw [hcast, FOURIERLOW.degreeInt, Int.cast_max]
  refine max_le ?_ ?_
  · have hc := Int.ceil_lt_add_one (Real.log (4 * A / ε) * (1 / δ))
    have : Real.log (4 * A / ε) * (1 / δ) ≤ Real.log (4 / ε) / δ := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hl hδ.le
    push_cast
    linarith
  · push_cast
    have : 0 ≤ Real.log (4 / ε) / δ := div_nonneg hl0 hδ.le
    linarith

/-! ## The Fourier coefficients -/

theorem fourier_exists {f : ℝ → ℝ} {coef : ℕ → ℝ} {x₀ r δ B ε : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hδr : δ ≤ r) (hB : 0 < B) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hser : ∀ x ∈ Set.Icc (-r) r, HasSum (fun ℓ => coef ℓ * x ^ ℓ) (f (x₀ + x)))
    (hsum : Summable (fun ℓ => (r + δ) ^ ℓ * |coef ℓ|)) (htsum : ∑' ℓ, (r + δ) ^ ℓ * |coef ℓ| ≤ B) :
    ∃ (M : ℕ) (c : ℤ → ℂ), (M : ℝ) ≤ 20 * (r / δ * Real.log (1 / ε)) ∧
      (∀ m ∉ Finset.Icc (-(M : ℤ)) M, c m = 0) ∧
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖c m‖ ≤ B ∧
      ∀ x : ℝ, |x - x₀| ≤ r →
        ‖∑ m ∈ Finset.Icc (-(M : ℤ)) M,
            c m * Complex.exp (Complex.I * (((m : ℝ) * gam r δ : ℝ) : ℂ) * (x : ℂ)) - (f x : ℂ)‖ ≤
          B * ε / 2 := by
  have hrδ : 0 < r + δ := by linarith
  have hrδ' : (r + δ : ℂ) ≠ 0 := by exact_mod_cast hrδ.ne'
  set δ' := δ / (r + δ) with hδ'def
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := by rw [hδ'def, div_le_iff₀ hrδ]; linarith
  have hq : r / (r + δ) = 1 - δ' := by rw [hδ'def]; field_simp; ring
  set L := ⌈Real.log (8 / ε) / δ'⌉₊ with hLdef
  have hL : Real.log (8 / ε) / δ' ≤ L := Nat.le_ceil _
  -- the truncation, for Lemma 37 applied to `g/B`
  have htr : ∀ y ∈ Set.Icc (-1 + δ') (1 - δ'),
      ‖(fun y : ℝ => ((f (x₀ + (r + δ) * y) / B : ℝ) : ℂ)) y -
        FOURIERLOW.polySum L (fun ℓ => ((coef ℓ * (r + δ) ^ ℓ / B : ℝ) : ℂ)) y‖ ≤ ε / 2 / 4 := by
    intro y hy
    have hy' : |y| ≤ r / (r + δ) := by rw [hq]; exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩
    have h1 := trunc_bound hr hδ hser hsum htsum (L + 1) hy'
    have h2 := pow_q_le hδ'0 (by linarith) hε L hL
    rw [hq] at h1
    have hpoly : FOURIERLOW.polySum L (fun ℓ => ((coef ℓ * (r + δ) ^ ℓ / B : ℝ) : ℂ)) y =
        (((∑ ℓ ∈ Finset.range (L + 1), coef ℓ * (r + δ) ^ ℓ * y ^ ℓ) / B : ℝ) : ℂ) := by
      rw [FOURIERLOW.polySum]
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hpoly, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos hB, div_le_iff₀ hB]
    calc _ ≤ (1 - δ') ^ (L + 1) * B := h1
      _ ≤ ε / 8 * B := mul_le_mul_of_nonneg_right h2 hB.le
      _ = ε / 2 / 4 * B := by ring
  obtain ⟨ct, hct, hctw⟩ := FOURIERLOW.statement δ' (ε / 2) ⟨hδ'0, by linarith⟩
    ⟨by positivity, by linarith⟩ L (fun ℓ => ((coef ℓ * (r + δ) ^ ℓ / B : ℝ) : ℂ))
    (fun y => ((f (x₀ + (r + δ) * y) / B : ℝ) : ℂ)) htr
  set A := FOURIERLOW.weight L (fun ℓ => ((coef ℓ * (r + δ) ^ ℓ / B : ℝ) : ℂ)) with hAdef
  set M := FOURIERLOW.degree A (ε / 2) δ' with hMdef
  -- `‖b′/B‖₁ ≤ 1`
  have hA1 : A ≤ 1 := by
    have h1 : A = (∑ ℓ ∈ Finset.range (L + 1), (r + δ) ^ ℓ * |coef ℓ|) / B := by
      rw [hAdef, FOURIERLOW.weight, Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hrδ, abs_of_pos hB]
      ring
    have h2 := hsum.sum_le_tsum (Finset.range (L + 1)) (fun ℓ _ => by positivity)
    rw [h1, div_le_one hB]
    linarith
  have hA0 : 0 ≤ A := FOURIERLOW.weight_nonneg _ _
  -- the coefficients
  refine ⟨M, fun m => if m ∈ Finset.Icc (-(M : ℤ)) M then
      (B : ℂ) * ct m * Complex.exp (-(Complex.I * (((m : ℝ) * gam r δ : ℝ) : ℂ) * (x₀ : ℂ))) else 0,
    ?_, ?_, ?_, ?_⟩
  · -- `M = O((r/δ) log(1/ε))`
    have hdeg := degree_le hA0 hA1 (by positivity : 0 < ε / 2) (by linarith) hδ'0
    have h8 : 4 / (ε / 2) = 8 / ε := by field_simp; ring
    rw [h8] at hdeg
    have hlε : Real.log 2 ≤ Real.log (1 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl8 : Real.log (8 / ε) ≤ 4 * Real.log (1 / ε) := by
      have : Real.log (8 / ε) = 3 * Real.log 2 + Real.log (1 / ε) := by
        rw [show (8 : ℝ) / ε = 2 ^ 3 * (1 / ε) by field_simp; norm_num, Real.log_mul (by norm_num)
          (by positivity), Real.log_pow]
        push_cast
        ring
      linarith
    have hrd : 1 ≤ r / δ := by rw [le_div_iff₀ hδ]; linarith
    have hinv : 1 / δ' ≤ 2 * (r / δ) := by
      rw [hδ'def, one_div_div, div_le_iff₀ hδ]
      field_simp
      linarith
    have hX : (1 : ℝ) / 2 ≤ r / δ * Real.log (1 / ε) := by nlinarith
    have hlpos : 0 ≤ Real.log (8 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have h1 : Real.log (8 / ε) / δ' ≤ 4 * Real.log (1 / ε) * (2 * (r / δ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hl8 hinv (by positivity) (by linarith)
    have : (M : ℝ) ≤ 2 * (4 * Real.log (1 / ε) * (2 * (r / δ))) + 2 := by
      rw [hMdef]
      linarith
    nlinarith
  · intro m hm
    exact ite_eq_right hm
  · -- `‖c‖₁ = B ‖c̃‖₁ ≤ B`
    have h1 : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
        ‖(if m ∈ Finset.Icc (-(M : ℤ)) M then (B : ℂ) * ct m *
          Complex.exp (-(Complex.I * (((m : ℝ) * gam r δ : ℝ) : ℂ) * (x₀ : ℂ))) else 0)‖ = B * ‖ct m‖ := by
      intro m hm
      rw [ite_eq_left hm, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le, Complex.norm_exp]
      simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖ct m‖ ≤ 1 := hctw.trans hA1
    nlinarith
  · -- the approximation on `[x₀ − r, x₀ + r]`
    intro x hx
    beta_reduce
    set y := (x - x₀) / (r + δ) with hy
    have hyI : y ∈ Set.Icc (-1 + δ') (1 - δ') := by
      have : |y| ≤ 1 - δ' := by
        rw [hy, abs_div, abs_of_pos hrδ, div_le_iff₀ hrδ, ← hq]
        field_simp
        linarith
      exact abs_le.1 this |>.imp (by intro h; linarith) id
    have happ := hct y hyI
    have hfx : f (x₀ + (r + δ) * y) = f x := by
      congr 1
      rw [hy]
      field_simp
      ring
    have hsum' : ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        (if m ∈ Finset.Icc (-(M : ℤ)) M then (B : ℂ) * ct m *
          Complex.exp (-(Complex.I * (((m : ℝ) * gam r δ : ℝ) : ℂ) * (x₀ : ℂ))) else 0) *
          Complex.exp (Complex.I * (((m : ℝ) * gam r δ : ℝ) : ℂ) * (x : ℂ)) =
        (B : ℂ) * FOURIERLOW.fourierSum M ct y := by
      rw [FOURIERLOW.fourierSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [ite_eq_left hm, mul_assoc, mul_assoc, ← Complex.exp_add]
      congr 2
      rw [hy, gam]
      push_cast
      field_simp
      ring_nf
    rw [hsum']
    rw [hfx] at happ
    have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB.ne'
    have hB' : (f x : ℂ) = (B : ℂ) * ((f x / B : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [hB', ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le, norm_sub_rev]
    calc B * ‖((f x / B : ℝ) : ℂ) - FOURIERLOW.fourierSum M ct y‖ ≤ B * (ε / 2) :=
          mul_le_mul_of_nonneg_left happ hB.le
      _ = B * ε / 2 := by ring

end

end QCertBench.SMOOTHHAM
