import QCertBench.APPROXTAYLOR.Window
import QCertBench.FOURIERLOW.Main

/-!
# APPROXTAYLOR: Corollary 66 inside `[−1, 1]`

The construction of `GSLW`'s proof of Corollary 66, when `[x₀ − r − δ, x₀ + r + δ] ⊆ [−1, 1]` and
`ε < B`:
* `fourier_step`: rescale by `L(x) = (x − x₀)/(r + δ)`, truncate the series of `g = f ∘ L⁻¹` where the tail is
  below `ε/12` on `[−1 + δ', 1 − δ']`, `δ' = δ/(2(r + δ))`, and apply Lemma 65 (`FOURIERLOW.statement`) with
  precision `ε/3`: `f̃(x) = g̃(L(x))` is within `ε/3` of `f` on `[x₀ − r − δ/2, x₀ + r + δ/2]`, `‖c̃‖₁ ≤ B`;
* `poly_step`: replace each `e^{iπm x/(2(r+δ))}` by the bounded polynomial of `exists_expPoly` with
  precision `ε/(12B)` per cosine and sine, so `P̃` is within `ε/3` of `f̃` and bounded by `B` on `[−1, 1]`;
* `core66`: multiply by the window with precision `ε/(3B)`.
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial

noncomputable section

/-- `f̃(x) = ∑_{m=−M}^M c̃_m e^{iπm(x − x₀)/(2ρ)}` of Corollary 66's proof (`ρ = r + δ`). -/
def fTilde (M : ℕ) (c : ℤ → ℂ) (ρ x₀ x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
    c m * Complex.exp (((Real.pi * m / (2 * ρ) * x - Real.pi * m / (2 * ρ) * x₀ : ℝ) : ℂ) * Complex.I)

/-- Lemma 65's `M`, bounded through a bound `B` on the weight. -/
theorem degree_le_of_weight_le {A B ε δ : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hε : 0 < ε) (hδ : 0 < δ)
    (h4 : ε ≤ 4 * B) :
    (FOURIERLOW.degree A ε δ : ℝ) ≤ 2 * (Real.log (4 * B / ε) * (1 / δ)) + 2 := by
  have hZ : 0 ≤ Real.log (4 * B / ε) * (1 / δ) :=
    mul_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)) (by positivity)
  have hz : Real.log (4 * A / ε) * (1 / δ) ≤ Real.log (4 * B / ε) * (1 / δ) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases hA.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_div, Real.log_zero]
      exact Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    · exact Real.log_le_log (by positivity) (by gcongr)
  have hint : (FOURIERLOW.degreeInt A ε δ : ℝ) ≤ 2 * (Real.log (4 * B / ε) * (1 / δ)) + 2 := by
    unfold FOURIERLOW.degreeInt
    push_cast
    apply max_le
    · have := Int.ceil_lt_add_one (Real.log (4 * A / ε) * (1 / δ))
      linarith
    · linarith
  have hnn : 0 ≤ FOURIERLOW.degreeInt A ε δ := le_max_right _ _
  have hcast : ((FOURIERLOW.degree A ε δ : ℕ) : ℝ) = (FOURIERLOW.degreeInt A ε δ : ℝ) := by
    unfold FOURIERLOW.degree
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hcast]
  exact hint

/-- The Fourier step of Corollary 66's proof. -/
theorem fourier_step {x₀ r δ B ε : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) {f : ℝ → ℂ} {a : ℕ → ℂ}
    (hT : LocalTaylor x₀ (r + δ) B f a) (hε : 0 < ε) (hεB : ε < B) (hε1 : ε < 1) :
    ∃ (M : ℕ) (c : ℤ → ℂ), FOURIERLOW.coeffWeight M c ≤ B ∧
      (M : ℝ) ≤ 2 * (Real.log (12 * B / ε) * (2 * (r + δ) / δ)) + 2 ∧
      ∀ x ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f x - fTilde M c (r + δ) x₀ x‖ ≤ ε / 3 := by
  have hB : 0 < B := hε.trans hεB
  have hBne : B ≠ 0 := hB.ne'
  have hρ : 0 < r + δ := by linarith
  have hρne : r + δ ≠ 0 := hρ.ne'
  set δ' := δ / (2 * (r + δ)) with hδ'def
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < 1 := by rw [hδ'def, div_lt_one (by positivity)]; linarith
  set b : ℕ → ℂ := fun ℓ => a ℓ * ((r + δ : ℝ) : ℂ) ^ ℓ with hbdef
  have hbn : ∀ ℓ, ‖b ℓ‖ = ‖a ℓ‖ * (r + δ) ^ ℓ := by
    intro ℓ
    simp only [hbdef]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hbs : Summable (fun ℓ => ‖b ℓ‖) := by simp_rw [hbn]; exact hT.1
  have hbB : ∑' ℓ, ‖b ℓ‖ ≤ B := by simp_rw [hbn]; exact hT.2.1
  set g : ℝ → ℂ := fun y => f (x₀ + (r + δ) * y) with hgdef
  have hg : ∀ y : ℝ, |y| ≤ 1 → g y = ∑' ℓ, b ℓ * (y : ℂ) ^ ℓ := by
    intro y hy
    have hy' := abs_le.mp hy
    have hmem : (r + δ) * y ∈ Set.Icc (-(r + δ)) (r + δ) := ⟨by nlinarith, by nlinarith⟩
    simp only [hgdef]
    rw [hT.2.2 _ hmem]
    refine tsum_congr fun ℓ => ?_
    simp only [hbdef]
    push_cast
    rw [mul_pow]
    ring
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (12 * B) by positivity)
    (show 1 - δ' < 1 by linarith)
  have hpow : (1 - δ') ^ (K + 1) ≤ ε / (12 * B) :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ K)).trans hK.le
  have htail : ∀ y ∈ Set.Icc (-1 + δ') (1 - δ'), ‖g y - FOURIERLOW.polySum K b y‖ ≤ ε / 3 / 4 := by
    intro y hy
    have hy1 : |y| ≤ 1 - δ' := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    rw [hg y (hy1.trans (by linarith))]
    have h := norm_tail_le hbs hy1 (by linarith) K
    have h2 : (1 - δ') ^ (K + 1) * ∑' ℓ, ‖b ℓ‖ ≤ ε / (12 * B) * B :=
      mul_le_mul hpow hbB (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
    have h3 : ε / (12 * B) * B = ε / 3 / 4 := by field_simp; ring
    exact h.trans (h2.trans h3.le)
  obtain ⟨c, hc, hw⟩ :=
    FOURIERLOW.statement δ' (ε / 3) ⟨hδ'0, hδ'1⟩ ⟨by positivity, by linarith⟩ K b g htail
  have hW : FOURIERLOW.weight K b ≤ B :=
    (Summable.sum_le_tsum _ (fun _ _ => norm_nonneg _) hbs).trans hbB
  refine ⟨FOURIERLOW.degree (FOURIERLOW.weight K b) (ε / 3) δ', c, hw.trans hW, ?_, ?_⟩
  · have h := degree_le_of_weight_le (FOURIERLOW.weight_nonneg K b) hW (by positivity : 0 < ε / 3)
      hδ'0 (by linarith : ε / 3 ≤ 4 * B)
    have e1 : 4 * B / (ε / 3) = 12 * B / ε := by field_simp; ring
    have e2 : 1 / δ' = 2 * (r + δ) / δ := by rw [hδ'def]; field_simp
    rw [e1, e2] at h
    exact h
  · intro x hx
    set y := (x - x₀) / (r + δ) with hydef
    have hy : y ∈ Set.Icc (-1 + δ') (1 - δ') := by
      have h1 : (-1 + δ') * (r + δ) = -(r + δ / 2) := by rw [hδ'def]; field_simp; ring
      have h2 : (1 - δ') * (r + δ) = r + δ / 2 := by rw [hδ'def]; field_simp; ring
      constructor
      · rw [hydef, le_div_iff₀ hρ, h1]
        linarith [hx.1]
      · rw [hydef, div_le_iff₀ hρ, h2]
        linarith [hx.2]
    have hxy : x₀ + (r + δ) * y = x := by
      rw [hydef]
      field_simp; ring
    have hgy : g y = f x := by simp only [hgdef, hxy]
    have hρc : ((r + δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρne
    have hfs : FOURIERLOW.fourierSum (FOURIERLOW.degree (FOURIERLOW.weight K b) (ε / 3) δ') c y =
        fTilde (FOURIERLOW.degree (FOURIERLOW.weight K b) (ε / 3) δ') c (r + δ) x₀ x := by
      unfold FOURIERLOW.fourierSum fTilde
      refine Finset.sum_congr rfl fun m _ => ?_
      refine congrArg (c m * ·) (congrArg Complex.exp ?_)
      rw [hydef]
      push_cast
      field_simp
    rw [← hgy, ← hfs]
    exact hc y hy

/-- The polynomial step of Corollary 66's proof: `P̃ = ∑_m c̃_m e^{−iπm x₀/(2ρ)} E_m`. -/
theorem poly_step {B ε ρ x₀ : ℝ} (hB : 0 < B) (hε : 0 < ε) (hεB : ε < B) (hρ : 0 < ρ) (M : ℕ)
    (c : ℤ → ℂ) (hc : FOURIERLOW.coeffWeight M c ≤ B) :
    ∃ Pt : ℂ[X], (Pt.natDegree : ℝ) ≤ 9 * M / ρ + Real.log (48 * B / (5 * ε)) + 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Pt.eval (x : ℂ)‖ ≤ B ∧
        ‖fTilde M c ρ x₀ x - Pt.eval (x : ℂ)‖ ≤ ε / 3 := by
  have hBne : B ≠ 0 := hB.ne'
  have hεne : ε ≠ 0 := hε.ne'
  set ε₂ := ε / (12 * B) with hε₂def
  have hε₂ : 0 < ε₂ := by positivity
  have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 := Real.exp_pos 1
  have hε₂' : ε₂ < 1 / Real.exp 1 := by
    have h1 : ε₂ < 1 / 12 := by rw [hε₂def, div_lt_iff₀ (by positivity)]; linarith
    have h2 : (1 : ℝ) / 12 < 1 / Real.exp 1 := by
      rw [div_lt_div_iff₀ (by norm_num) he0]
      linarith
    linarith
  set t : ℤ → ℝ := fun m => Real.pi * m / (2 * ρ) with htdef
  have hE : ∀ m : ℤ, ∃ E : ℂ[X],
      (E.natDegree : ℝ) ≤ Real.exp 1 * (Real.exp 1 * |t m| / 2) + Real.log (1 / (5 / 4 * ε₂)) + 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖E.eval (x : ℂ)‖ ≤ 1 ∧
        ‖Complex.exp (((t m * x : ℝ) : ℂ) * Complex.I) - E.eval (x : ℂ)‖ ≤ 4 * ε₂ :=
    fun m => exists_expPoly (t m) ε₂ hε₂ hε₂'
  choose E hEdeg hEbd using hE
  set φ : ℤ → ℂ := fun m => Complex.exp (((-(t m * x₀)) : ℝ) * Complex.I) with hφdef
  have hφ : ∀ m, ‖φ m‖ = 1 := fun m => Complex.norm_exp_ofReal_mul_I _
  set S := Finset.Icc (-(M : ℤ)) M with hSdef
  refine ⟨∑ m ∈ S, C (c m * φ m) * E m, ?_, fun x hx => ?_⟩
  · set D := 9 * M / ρ + Real.log (48 * B / (5 * ε)) + 1 with hDdef
    have hlog : Real.log (1 / (5 / 4 * ε₂)) = Real.log (48 * B / (5 * ε)) := by
      congr 1
      rw [hε₂def]
      field_simp
      ring
    have hL : 0 ≤ Real.log (48 * B / (5 * ε)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hD0 : 0 ≤ D := by
      have : 0 ≤ 9 * (M : ℝ) / ρ := by positivity
      linarith
    have hmem : ∀ m ∈ S, (E m).natDegree ≤ ⌊D⌋₊ := by
      intro m hm
      apply Nat.le_floor
      refine (hEdeg m).trans ?_
      rw [hlog]
      have hm' : |(m : ℝ)| ≤ M := by
        have := Finset.mem_Icc.mp hm
        rw [abs_le]
        constructor
        · have h := this.1
          have : ((-(M : ℤ) : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
          push_cast at this
          exact this
        · exact_mod_cast this.2
      have ht : |t m| ≤ 4 * M / (2 * ρ) := by
        simp only [htdef]
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * ρ)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul Real.pi_le_four hm' (abs_nonneg _) (by norm_num)
      have hee : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith
      have h1 : Real.exp 1 * (Real.exp 1 * |t m| / 2) ≤ 9 * M / ρ := by
        calc Real.exp 1 * (Real.exp 1 * |t m| / 2) = (Real.exp 1 * Real.exp 1) * |t m| / 2 := by ring
          _ ≤ 9 * (4 * M / (2 * ρ)) / 2 := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              exact mul_le_mul hee ht (abs_nonneg _) (by norm_num)
          _ = 9 * M / ρ := by field_simp; ring
      linarith
    have hdeg : (∑ m ∈ S, C (c m * φ m) * E m).natDegree ≤ ⌊D⌋₊ :=
      natDegree_sum_le_of_forall_le S _ fun m hm => (natDegree_C_mul_le _ _).trans (hmem m hm)
    calc ((∑ m ∈ S, C (c m * φ m) * E m).natDegree : ℝ) ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast hdeg
      _ ≤ D := Nat.floor_le hD0
  · have hev : (∑ m ∈ S, C (c m * φ m) * E m).eval (x : ℂ) =
        ∑ m ∈ S, c m * φ m * (E m).eval (x : ℂ) := by
      rw [eval_finsetSum]
      simp only [eval_mul, eval_C]
    have hft : fTilde M c ρ x₀ x =
        ∑ m ∈ S, c m * φ m * Complex.exp (((t m * x : ℝ) : ℂ) * Complex.I) := by
      unfold fTilde
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hφdef, htdef]
      rw [mul_assoc, ← Complex.exp_add]
      refine congrArg (c m * ·) (congrArg Complex.exp ?_)
      push_cast
      ring
    rw [hev]
    constructor
    · calc ‖∑ m ∈ S, c m * φ m * (E m).eval (x : ℂ)‖ ≤ ∑ m ∈ S, ‖c m‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul, norm_mul, hφ, mul_one]
            exact mul_le_of_le_one_right (norm_nonneg _) (hEbd m x hx).1
        _ ≤ B := hc
    · rw [hft, ← Finset.sum_sub_distrib]
      calc ‖∑ m ∈ S, (c m * φ m * Complex.exp (((t m * x : ℝ) : ℂ) * Complex.I) -
              c m * φ m * (E m).eval (x : ℂ))‖
          ≤ ∑ m ∈ S, ‖c m‖ * (4 * ε₂) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [← mul_sub, norm_mul, norm_mul, hφ, mul_one]
            exact mul_le_mul_of_nonneg_left (hEbd m x hx).2 (norm_nonneg _)
        _ = FOURIERLOW.coeffWeight M c * (4 * ε₂) := by rw [← Finset.sum_mul]; rfl
        _ ≤ B * (4 * ε₂) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = ε / 3 := by rw [hε₂def]; field_simp; ring

/-- `log(k B/ε) ≤ (k − 1) + log(B/ε)` for `k > 0`. -/
theorem log_mul_le {k B ε : ℝ} (hk : 0 < k) (hB : 0 < B) (hε : 0 < ε) :
    Real.log (k * B / ε) ≤ (k - 1) + Real.log (B / ε) := by
  rw [mul_div_assoc, Real.log_mul hk.ne' (div_pos hB hε).ne']
  have := Real.log_le_sub_one_of_pos hk
  linarith

/-- **Corollary 66 inside `[−1, 1]`**, for `ε < B`, with (62) on `[x₀ − r, x₀ + r] ⊆ [−1, 1]`. -/
theorem core66 {K : ℝ} (h29 : Window29 K) {x₀ r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hlo : -1 ≤ x₀ - r - δ) (hhi : x₀ + r + δ ≤ 1) {f : ℝ → ℂ} {a : ℕ → ℂ} {B : ℝ}
    (hT : LocalTaylor x₀ (r + δ) B f a) {ε : ℝ} (hε : 0 < ε) (hεB : ε < B) (hε1 : ε < 1) :
    ∃ P : ℂ[X], (P.natDegree : ℝ) ≤ (461 + 24 * max K 0) * (1 / δ * max 1 (Real.log (B / ε))) ∧
      (∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), ‖f x - P.eval (x : ℂ)‖ ≤ ε) ∧
      (∀ M : ℝ, (∀ y ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f y‖ ≤ M) →
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ ε + M) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2),
        ‖P.eval (x : ℂ)‖ ≤ ε := by
  have hB : 0 < B := hε.trans hεB
  have hρ : 0 < r + δ := by linarith
  obtain ⟨M, c, hcw, hM, hfour⟩ := fourier_step hδ hδr hT hε hεB hε1
  obtain ⟨Pt, hPtdeg, hPt⟩ := poly_step (x₀ := x₀) hB hε hεB hρ M c hcw
  have hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set η := ε / (3 * B) with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 2 := by rw [hηdef, div_lt_iff₀ (by positivity)]; linarith
  have hBη : B * η = ε / 3 := by rw [hηdef]; field_simp
  obtain ⟨W, hWdeg, hWbd, hWin, hWout⟩ :=
    exists_shifted_window h29 hx₀ hδ hδr (by linarith) hη0 hη1
  have hev : ∀ x : ℝ, (Pt * W.map Complex.ofRealHom).eval (x : ℂ) =
      Pt.eval (x : ℂ) * ((W.eval x : ℝ) : ℂ) := by
    intro x
    rw [eval_mul, eval_map_ofReal]
  refine ⟨Pt * W.map Complex.ofRealHom, ?_, ?_, ?_, ?_⟩
  · -- the degree
    set L := Real.log (B / ε) with hLdef
    set A := max 1 L with hAdef
    have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    have hA1 : 1 ≤ A := le_max_left _ _
    have hLA : L ≤ A := le_max_right _ _
    have hδ1 : δ ≤ 1 := by linarith
    set K' := max K 0 with hK'def
    have hK' : 0 ≤ K' := le_max_right _ _
    have h12 := log_mul_le (by norm_num : (0 : ℝ) < 12) hB hε
    have h48 : Real.log (48 * B / (5 * ε)) ≤ (48 / 5 - 1) + L := by
      have := log_mul_le (by norm_num : (0 : ℝ) < 48 / 5) hB hε
      have e : 48 / 5 * B / ε = 48 * B / (5 * ε) := by field_simp
      rw [e] at this
      exact this
    have h3 : Real.log (1 / η) ≤ (3 - 1) + L := by
      have := log_mul_le (by norm_num : (0 : ℝ) < 3) hB hε
      have e : 1 / η = 3 * B / ε := by rw [hηdef]; field_simp
      rw [e]
      exact this
    have hlog12 : 0 ≤ Real.log (12 * B / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    -- `9M/(r+δ) ≤ (36 log(12B/ε) + 18)/δ`
    have hMδ : (M : ℝ) * δ ≤ 4 * Real.log (12 * B / ε) * (r + δ) + 2 * δ := by
      have h := mul_le_mul_of_nonneg_right hM hδ.le
      have e : (2 * (Real.log (12 * B / ε) * (2 * (r + δ) / δ)) + 2) * δ =
          4 * Real.log (12 * B / ε) * (r + δ) + 2 * δ := by field_simp; ring
      linarith
    have h9 : 9 * (M : ℝ) / (r + δ) ≤ (36 * Real.log (12 * B / ε) + 18) / δ := by
      rw [div_le_div_iff₀ hρ hδ]
      nlinarith
    have hdegP : ((Pt * W.map Complex.ofRealHom).natDegree : ℝ) ≤ Pt.natDegree + W.natDegree := by
      have h := (natDegree_mul_le (p := Pt) (q := W.map Complex.ofRealHom)).trans
        (Nat.add_le_add_left (natDegree_map_le (f := Complex.ofRealHom) (p := W)) _)
      exact_mod_cast h
    have hW8 : (W.natDegree : ℝ) ≤ K' * (8 * (2 + L)) / δ := by
      refine hWdeg.trans ?_
      have e : K' * (Real.log (1 / η) / (δ / 8)) = K' * (8 * Real.log (1 / η)) / δ := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ hδ.le
      apply mul_le_mul_of_nonneg_left _ hK'
      linarith
    have hsmall : Real.log (48 * B / (5 * ε)) + 1 ≤ (Real.log (48 * B / (5 * ε)) + 1) / δ := by
      have h0 : 0 ≤ Real.log (48 * B / (5 * ε)) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 48 * B / (5 * ε) by
          rw [le_div_iff₀ (by positivity)]; linarith)
        linarith
      exact le_div_self h0 hδ hδ1
    have hnum : 36 * Real.log (12 * B / ε) + 18 + (Real.log (48 * B / (5 * ε)) + 1) +
        K' * (8 * (2 + L)) ≤ (461 + 24 * K') * A := by
      have e1 : 36 * Real.log (12 * B / ε) ≤ 36 * (11 + A) := by linarith
      have e2 : K' * (8 * (2 + L)) ≤ K' * (24 * A) := by
        apply mul_le_mul_of_nonneg_left _ hK'
        linarith
      nlinarith
    calc ((Pt * W.map Complex.ofRealHom).natDegree : ℝ) ≤ Pt.natDegree + W.natDegree := hdegP
      _ ≤ (36 * Real.log (12 * B / ε) + 18) / δ + (Real.log (48 * B / (5 * ε)) + 1) / δ +
            K' * (8 * (2 + L)) / δ := by linarith
      _ = (36 * Real.log (12 * B / ε) + 18 + (Real.log (48 * B / (5 * ε)) + 1) +
            K' * (8 * (2 + L))) / δ := by ring
      _ ≤ (461 + 24 * K') * A / δ := div_le_div_of_nonneg_right hnum hδ.le
      _ = (461 + 24 * K') * (1 / δ * A) := by ring
  · -- (62)
    intro x hx
    have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxw : x ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hev]
    have h1 := hfour x hxw
    obtain ⟨hPtB, h2⟩ := hPt x hx1
    have hw := hWin x hx
    have e : f x - Pt.eval (x : ℂ) * ((W.eval x : ℝ) : ℂ) =
        (f x - fTilde M c (r + δ) x₀ x) + (fTilde M c (r + δ) x₀ x - Pt.eval (x : ℂ)) +
          Pt.eval (x : ℂ) * ((1 - W.eval x : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    have h3 : ‖Pt.eval (x : ℂ) * ((1 - W.eval x : ℝ) : ℂ)‖ ≤ ε / 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      calc ‖Pt.eval (x : ℂ)‖ * |W.eval x - 1| ≤ B * η :=
            mul_le_mul hPtB hw (abs_nonneg _) hB.le
        _ = ε / 3 := hBη
    calc ‖(f x - fTilde M c (r + δ) x₀ x) + (fTilde M c (r + δ) x₀ x - Pt.eval (x : ℂ)) +
            Pt.eval (x : ℂ) * ((1 - W.eval x : ℝ) : ℂ)‖
        ≤ ‖f x - fTilde M c (r + δ) x₀ x‖ + ‖fTilde M c (r + δ) x₀ x - Pt.eval (x : ℂ)‖ +
            ‖Pt.eval (x : ℂ) * ((1 - W.eval x : ℝ) : ℂ)‖ := norm_add₃_le
      _ ≤ ε := by linarith
  · -- (63)
    intro Mf hMf x hx
    rw [hev, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hPtB, h2⟩ := hPt x hx
    have hw1 := hWbd x hx
    have hM0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf x₀ ⟨by linarith, by linarith⟩)
    by_cases hxw : x ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2)
    · have h1 := hfour x hxw
      have hf := hMf x hxw
      have hPx : ‖Pt.eval (x : ℂ)‖ ≤ Mf + 2 * ε / 3 := by
        have := norm_sub_le_norm_sub_add_norm_sub (Pt.eval (x : ℂ)) (fTilde M c (r + δ) x₀ x) (f x)
        have h0 := norm_sub_le_norm_sub_add_norm_sub (Pt.eval (x : ℂ)) (f x) 0
        rw [sub_zero, sub_zero] at h0
        rw [norm_sub_rev] at this
        have h4 : ‖Pt.eval (x : ℂ) - f x‖ ≤ 2 * ε / 3 := by
          rw [norm_sub_rev (Pt.eval (x : ℂ)) (f x)]
          have := norm_sub_le_norm_sub_add_norm_sub (f x) (fTilde M c (r + δ) x₀ x) (Pt.eval (x : ℂ))
          linarith
        linarith
      calc ‖Pt.eval (x : ℂ)‖ * |W.eval x| ≤ (Mf + 2 * ε / 3) * 1 :=
            mul_le_mul hPx hw1 (abs_nonneg _) (by linarith)
        _ ≤ ε + Mf := by linarith
    · have hw := hWout x ⟨hx, hxw⟩
      calc ‖Pt.eval (x : ℂ)‖ * |W.eval x| ≤ B * η := mul_le_mul hPtB hw (abs_nonneg _) hB.le
        _ ≤ ε + Mf := by linarith
  · -- (64)
    intro x hx
    rw [hev, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hPtB, -⟩ := hPt x hx.1
    have hw := hWout x hx
    calc ‖Pt.eval (x : ℂ)‖ * |W.eval x| ≤ B * η := mul_le_mul hPtB hw (abs_nonneg _) hB.le
      _ ≤ ε := by linarith

end

end QCertBench.APPROXTAYLOR
