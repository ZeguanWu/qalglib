import QCertBench.APPROXTAYLOR.Main

/-!
# APPROXTAYLOR: sanity checks (not part of the proof)

The hypotheses of Corollary 66 hold for a constant and for a polynomial, at `x₀ = 0`, `r + δ = 1`, `B = 1`,
`ε = 1/2` and `ε = 1/4`, and at the ends of the printed ranges (`x₀ = ±1`, `r = δ = 2`). The hypotheses of
Theorem 68 hold for `GSLW` Corollary 69's configuration (`J = 2`, `x = (−1, 1)`, `r_j = 1 − δ₀`,
`δ_j = δ₀/2` at `δ₀ = 1/2`) and for an example with `J = 3`. The conclusions exclude every constant
polynomial for `f = 1`.

Added with the proof (2026-11-03): instances of the main theorem, Corollary 66 for `f(x) = x²` at
`x₀ = 0`, `r = δ = 1/2`, `B = 1`, `ε = 1/2`, and Theorem 68 for Corollary 69's configuration with `f = 1`,
`ε = 1/4`.

Added after the review (2026-11-03, Astra's N4; not reviewed by Astra): `theorem68_series_zero`, the series
hypotheses of Theorem 68 for `f = 0` and zero coefficients, for every configuration and every `B ≥ 0`, so
the analytic hypotheses never restrict the admissible geometry (as `localTaylor_zero` does for Corollary 66).

Printed claims: the uniform-constant reading of Corollary 66's printed degree `O((1/δ) log(B/ε))` is false
(`printed_corollary66_false`, APPROXTAYLOR-9); Theorem 68's printed non-adjacent condition
`r_j + r_j < x_j − x_j` cannot hold (APPROXTAYLOR-3). The configurations of APPROXTAYLOR-5 (an interval
inside its neighbour) and APPROXTAYLOR-6 (the centres' midpoint as the switching point) are written out.
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial Pointwise

noncomputable section

/-! ### Series with one term -/

/-- The coefficients of the monomial `x^n`: `a_n = 1`, every other `a_ℓ = 0`. -/
def mono (n : ℕ) : ℕ → ℂ := fun ℓ => if ℓ = n then 1 else 0

theorem tsum_mono_mul (n : ℕ) (g : ℕ → ℂ) : ∑' ℓ, mono n ℓ * g ℓ = g n := by
  rw [tsum_eq_single n]
  · simp [mono]
  · intro b hb
    simp [mono, hb]

theorem tsum_norm_mono (n : ℕ) (ρ : ℝ) : ∑' ℓ, ‖mono n ℓ‖ * ρ ^ ℓ = ρ ^ n := by
  rw [tsum_eq_single n]
  · simp [mono]
  · intro b hb
    simp [mono, hb]

theorem summable_norm_mono (n : ℕ) (ρ : ℝ) : Summable (fun ℓ => ‖mono n ℓ‖ * ρ ^ ℓ) := by
  apply summable_of_ne_finset_zero (s := {n})
  intro b hb
  simp only [Finset.mem_singleton] at hb
  simp [mono, hb]

/-- `f(x) = x^n` has the local Taylor series `mono n` at `0`, of weight `ρ^n`. -/
theorem localTaylor_mono (n : ℕ) (ρ : ℝ) :
    LocalTaylor 0 ρ (ρ ^ n) (fun x => (x : ℂ) ^ n) (mono n) := by
  refine ⟨summable_norm_mono n ρ, (tsum_norm_mono n ρ).le, ?_⟩
  intro x _
  rw [show (∑' ℓ, mono n ℓ * (x : ℂ) ^ ℓ) = (x : ℂ) ^ n from tsum_mono_mul n _]
  simp

/-- `f = 1` has the local Taylor series `mono 0` at every point, of weight `1`. -/
theorem localTaylor_const (x₀ ρ : ℝ) : LocalTaylor x₀ ρ 1 (fun _ => 1) (mono 0) := by
  refine ⟨summable_norm_mono 0 ρ, by rw [tsum_norm_mono]; simp, ?_⟩
  intro x _
  rw [show (∑' ℓ, mono 0 ℓ * (x : ℂ) ^ ℓ) = (x : ℂ) ^ 0 from tsum_mono_mul 0 _]
  simp

/-- `f = 0` has the zero series, of weight `0 ≤ B`. -/
theorem localTaylor_zero (x₀ ρ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    LocalTaylor x₀ ρ B (fun _ => 0) (fun _ => 0) := by
  refine ⟨by simp, by simpa using hB, ?_⟩
  intro x _
  simp

/-! ### Corollary 66: the hypotheses can hold -/

/-- Corollary 66's hypotheses with `f(x) = x²`, `x₀ = 0`, `r = δ = 1/2` (so `r + δ = 1`), `B = 1`,
`ε = 1/2`, the top of the range `(0, 1/(2B)]`. -/
theorem corollary66_hyps_poly :
    (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 ∧
      (1 / 2 : ℝ) ∈ Set.Ioc 0 (1 / 2 : ℝ) ∧ (0 : ℝ) < 1 ∧
      LocalTaylor 0 (1 / 2 + 1 / 2) 1 (fun x => (x : ℂ) ^ 2) (mono 2) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / (2 * 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  have h := localTaylor_mono 2 1
  rw [one_pow] at h
  convert h using 2
  norm_num

/-- Corollary 66's hypotheses with `f = 1`, `x₀ = 0`, `r = δ = 1/2`, `B = 1`, `ε = 1/4`. -/
theorem corollary66_hyps_const :
    (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 ∧
      (1 / 2 : ℝ) ∈ Set.Ioc 0 (1 / 2 : ℝ) ∧ (0 : ℝ) < 1 ∧
      LocalTaylor 0 (1 / 2 + 1 / 2) 1 (fun _ => 1) (mono 0) ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / (2 * 1) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, localTaylor_const 0 _, by norm_num,
    by norm_num⟩

/-- The ends of the printed ranges: `x₀ = ±1`, `r = δ = 2`, with `f = 1`, `B = 1`, `ε = 1/2`. -/
theorem corollary66_hyps_ends (x₀ : ℝ) (hx : x₀ = 1 ∨ x₀ = -1) :
    x₀ ∈ Set.Icc (-1 : ℝ) 1 ∧ (2 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 ∧ (2 : ℝ) ∈ Set.Ioc 0 (2 : ℝ) ∧
      LocalTaylor x₀ (2 + 2) 1 (fun _ => 1) (mono 0) ∧ (1 / 2 : ℝ) ≤ 1 / (2 * 1) := by
  refine ⟨?_, by norm_num, by norm_num, localTaylor_const x₀ _, by norm_num⟩
  rcases hx with rfl | rfl <;> norm_num

/-- For `f = 1`, `x₀ = 0`, `r = δ = 1/2`, `ε = 1/4`, no constant satisfies (62) at `x = 0` and (64) at
`x = 1`. -/
theorem corollary66_constants_excluded (c : ℂ) :
    ¬ ((∀ x ∈ Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2), ‖(1 : ℂ) - c‖ ≤ 1 / 4) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc ((0 : ℝ) - 1 / 2 - 1 / 2 / 2) (0 + 1 / 2 + 1 / 2 / 2),
        ‖c‖ ≤ 1 / 4) := by
  rintro ⟨h1, h2⟩
  have a := h1 0 (by norm_num)
  have b := h2 1 (by norm_num [Set.mem_sdiff])
  have h := norm_add_le ((1 : ℂ) - c) c
  rw [sub_add_cancel, norm_one] at h
  linarith

/-! ### Corollary 66: the printed degree -/

/-- Corollary 66 with the printed degree `O((1/δ) log(B/ε))` as a uniform constant, in place of the
statement's `O((1/δ) max(1, log(B/ε)))`. -/
def PrintedCorollary66 : Prop :=
  ∃ C : ℝ, ∀ x₀ r δ : ℝ, x₀ ∈ Set.Icc (-1 : ℝ) 1 → r ∈ Set.Ioc (0 : ℝ) 2 → δ ∈ Set.Ioc 0 r →
    ∀ (f : ℝ → ℂ) (a : ℕ → ℂ) (B : ℝ), 0 < B → LocalTaylor x₀ (r + δ) B f a →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * B) →
      ∃ P : ℂ[X], (P.natDegree : ℝ) ≤ C * (1 / δ * Real.log (B / ε)) ∧
        (∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), ‖f x - P.eval (x : ℂ)‖ ≤ ε) ∧
        (∀ M : ℝ, (∀ y ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f y‖ ≤ M) →
          ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ ε + M) ∧
        (∀ y ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f y‖ ≤ B) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2),
          ‖P.eval (x : ℂ)‖ ≤ ε

/-- **The printed degree is false with a uniform constant** (APPROXTAYLOR-9). For `C > 0`: at `B = 1/4`,
`ε = 2 = 1/(2B)` and `f = 0`, `log(B/ε) = log(1/8) < 0`, so the degree would be negative. For `C ≤ 0`: at
`f = 1`, `B = 1`, `ε = 1/4` the degree would be `0`, and no constant meets (62) and (64). -/
theorem printed_corollary66_false : ¬ PrintedCorollary66 := by
  rintro ⟨C, hC⟩
  rcases le_or_gt C 0 with hC0 | hC0
  · obtain ⟨P, hdeg, h62, -, -, h64⟩ := hC 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (fun _ => 1) (mono 0) 1 one_pos (localTaylor_const 0 _) (1 / 4) (by norm_num)
      (by norm_num)
    have hlog : 0 ≤ Real.log (1 / (1 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
    have hle : (P.natDegree : ℝ) ≤ 0 :=
      hdeg.trans (mul_nonpos_of_nonpos_of_nonneg hC0 (mul_nonneg (by norm_num) hlog))
    have hP : P.natDegree = 0 := by
      exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP] at h62 h64
    apply corollary66_constants_excluded (P.coeff 0)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simpa using h62 x hx
    · simpa using h64 x hx
  · obtain ⟨P, hdeg, -⟩ := hC 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => 0) (fun _ => 0) (1 / 4) (by norm_num) (localTaylor_zero 0 _ (by norm_num)) 2
      (by norm_num) (by norm_num)
    have hlog : Real.log ((1 / 4 : ℝ) / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hneg : C * (1 / (1 / 2 : ℝ) * Real.log ((1 / 4 : ℝ) / 2)) < 0 :=
      mul_neg_of_pos_of_neg hC0 (mul_neg_of_pos_of_neg (by norm_num) hlog)
    have := Nat.cast_nonneg (α := ℝ) P.natDegree
    linarith

/-- For `B/ε ≥ e` the statement's degree bound is the printed one. -/
theorem max_log_eq_of_exp_le {t : ℝ} (ht : Real.exp 1 ≤ t) : max 1 (Real.log t) = Real.log t := by
  apply max_eq_right
  have h := Real.log_le_log (Real.exp_pos 1) ht
  rwa [Real.log_exp] at h

/-- For `B/ε ≥ 2` the statement's bound gives the printed form with the constant `C / log 2`. -/
theorem max_log_le_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    max 1 (Real.log t) ≤ Real.log t / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  rw [le_div_iff₀ h2]
  rcases le_total 1 (Real.log t) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    linarith

/-! ### Theorem 68: the model of `I + [−w, w]` -/

/-- `unionIcc J x r w` is the Minkowski sum `I + [−w, w]` of `I = unionIcc J x r 0`, for `w ≥ 0` and
nonnegative radii. -/
theorem unionIcc_eq_add (J : ℕ) (x r : ℕ → ℝ) (hr : ∀ j < J, 0 ≤ r j) {w : ℝ} (hw : 0 ≤ w) :
    unionIcc J x r w = unionIcc J x r 0 + Set.Icc (-w) w := by
  ext y
  simp only [unionIcc, Set.mem_ofPred_eq, Set.mem_add, Set.mem_Icc, sub_zero, add_zero]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have hrj := hr j hj
    by_cases hlo : y < x j - r j
    · exact ⟨x j - r j, ⟨j, hj, by linarith, by linarith⟩, y - (x j - r j),
        ⟨by linarith, by linarith⟩, by ring⟩
    by_cases hhi : x j + r j < y
    · exact ⟨x j + r j, ⟨j, hj, by linarith, by linarith⟩, y - (x j + r j),
        ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨y, ⟨j, hj, by linarith, by linarith⟩, 0, ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨u, ⟨j, hj, h1, h2⟩, v, ⟨h3, h4⟩, rfl⟩
    exact ⟨j, hj, by linarith, by linarith⟩

/-! ### Theorem 68: the hypotheses can hold -/

/-- `GSLW` Corollary 69's configuration at `δ₀ = 1/2`: centres `−1, 1`. -/
def x69 : ℕ → ℝ := fun j => if j = 0 then -1 else 1

/-- Radii `1 − δ₀ = 1/2`. -/
def r69 : ℕ → ℝ := fun _ => 1 / 2

/-- `δ_j = δ₀/2 = 1/4`. -/
def d69 : ℕ → ℝ := fun _ => 1 / 4

theorem isLeast69 :
    IsLeast (d69 '' Set.Iio 2 ∪ (fun j => |gapAt x69 r69 j|) '' {j | j + 1 < 2}) (1 / 4) := by
  refine ⟨Or.inl ⟨0, by norm_num, rfl⟩, ?_⟩
  rintro y (⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩)
  · simp [d69]
  · have : j = 0 := by simp only [Set.mem_ofPred_eq] at hj; omega
    subst this
    norm_num [gapAt, x69, r69]

/-- Theorem 68's hypotheses for Corollary 69's configuration with `f = 1`, `B = 1`, `ε = 1/4`, the top of
the range `(0, 1/(2BJ)]`; `δ = 1/4`. -/
theorem theorem68_hyps_hold :
    1 ≤ 2 ∧
      (∀ j < 2, x69 j ∈ Set.Icc (-1 : ℝ) 1 ∧ r69 j ∈ Set.Ioc (0 : ℝ) 2 ∧
        d69 j ∈ Set.Ioc (0 : ℝ) 1 ∧ d69 j ≤ r69 j) ∧
      (∀ j, j + 1 < 2 → x69 j ≤ x69 (j + 1)) ∧
      (∀ i j, i + 2 ≤ j → j < 2 → r69 i + r69 j < x69 j - x69 i) ∧
      IsLeast (d69 '' Set.Iio 2 ∪ (fun j => |gapAt x69 r69 j|) '' {j | j + 1 < 2}) (1 / 4) ∧
      (0 : ℝ) < 1 / 4 ∧
      (∀ j, j + 1 < 2 → x69 j - r69 j ≤ x69 (j + 1) - r69 (j + 1) ∧
        x69 j + r69 j ≤ x69 (j + 1) + r69 (j + 1)) ∧
      (∀ j < 2, Summable (fun k : ℕ => ‖mono 0 k‖ * (r69 j + d69 j) ^ k) ∧
        ∑' k : ℕ, ‖mono 0 k‖ * (r69 j + d69 j) ^ k ≤ 1 ∧
        ∀ y ∈ Set.Icc (x69 j - r69 j - d69 j / 2) (x69 j + r69 j + d69 j / 2) ∩
            unionIcc 2 x69 r69 (1 / 4 / 2),
          (fun _ => (1 : ℂ)) y = ∑' k : ℕ, mono 0 k * ((y - x69 j : ℝ) : ℂ) ^ k) ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / (2 * 1 * ((2 : ℕ) : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_, ?_, isLeast69, by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · intro j hj
    interval_cases j <;> norm_num [x69, r69, d69]
  · intro j hj
    have : j = 0 := by omega
    subst this
    norm_num [x69]
  · intro i j h1 h2
    exfalso
    omega
  · intro j hj
    have : j = 0 := by omega
    subst this
    norm_num [x69, r69]
  · intro j _
    refine ⟨summable_norm_mono 0 _, by rw [tsum_norm_mono]; simp, ?_⟩
    intro y _
    rw [tsum_mono_mul 0 (fun k => ((y - x69 j : ℝ) : ℂ) ^ k)]
    simp

/-- For Corollary 69's configuration with `f = 1` and `ε = 1/4`, no constant satisfies Theorem 68's first
bound at `y = −1 ∈ I` and its third at `y = 0 ∉ I + [−δ/2, δ/2]`. -/
theorem theorem68_constants_excluded (c : ℂ) :
    ¬ ((∀ y ∈ unionIcc 2 x69 r69 0, ‖(1 : ℂ) - c‖ ≤ 1 / 4) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1 \ unionIcc 2 x69 r69 (1 / 4 / 2), ‖c‖ ≤ 1 / 4) := by
  rintro ⟨h1, h2⟩
  have a := h1 (-1) ⟨0, by norm_num, by norm_num [x69, r69]⟩
  have b := h2 0 ⟨by norm_num, by
    rintro ⟨j, hj, hlo, hhi⟩
    interval_cases j
    · norm_num [x69, r69] at hhi
    · norm_num [x69, r69] at hlo⟩
  have h := norm_add_le ((1 : ℂ) - c) c
  rw [sub_add_cancel, norm_one] at h
  linarith

/-- A configuration with `J = 3`: centres `−3/5, 0, 3/5`, radii `1/5`, `δ_j = 1/10`; gaps `1/5`,
`δ = 1/10`. -/
theorem theorem68_three_intervals :
    let x : ℕ → ℝ := fun j => (j : ℝ) * (3 / 5) - 3 / 5
    let r : ℕ → ℝ := fun _ => 1 / 5
    let d : ℕ → ℝ := fun _ => 1 / 10
    (∀ j < 3, x j ∈ Set.Icc (-1 : ℝ) 1 ∧ r j ∈ Set.Ioc (0 : ℝ) 2 ∧ d j ∈ Set.Ioc (0 : ℝ) 1 ∧
        d j ≤ r j) ∧
      (∀ j, j + 1 < 3 → x j ≤ x (j + 1)) ∧
      (∀ i j, i + 2 ≤ j → j < 3 → r i + r j < x j - x i) ∧
      IsLeast (d '' Set.Iio 3 ∪ (fun j => |gapAt x r j|) '' {j | j + 1 < 3}) (1 / 10) ∧
      (∀ j, j + 1 < 3 → x j - r j ≤ x (j + 1) - r (j + 1) ∧ x j + r j ≤ x (j + 1) + r (j + 1)) := by
  intro x r d
  refine ⟨?_, ?_, ?_, ⟨Or.inl ⟨0, by norm_num, rfl⟩, ?_⟩, ?_⟩
  · intro j hj
    interval_cases j <;> norm_num [x, r, d]
  · intro j _
    simp only [x]
    push_cast
    linarith
  · intro i j h1 h2
    have hi : i = 0 := by omega
    have hj : j = 2 := by omega
    subst hi hj
    norm_num [x, r]
  · rintro y (⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩)
    · simp [d]
    · simp only [gapAt, x, r]
      push_cast
      ring_nf
      norm_num
  · intro j _
    simp only [x, r]
    push_cast
    constructor <;> linarith

/-! ### Theorem 68: printed conditions and the proof's construction -/

/-- **APPROXTAYLOR-3.** The printed non-adjacent condition `r_j + r_j < x_j − x_j` fails for every
positive `r_j`, so as printed the hypotheses cannot hold once `J ≥ 3`. -/
theorem printed_nonadjacent_impossible (x r : ℕ → ℝ) (j : ℕ) (hr : 0 < r j) :
    ¬ (r j + r j < x j - x j) := by
  intro h
  rw [sub_self] at h
  linarith

/-- **APPROXTAYLOR-5.** An interval inside its neighbour: `x = (0, 1/5)`, `r = (1/10, 1)`,
`δ_j = (1/10, 1)`. The printed hypotheses hold with `δ = 1/10`, the added one fails, and the point
`−1/2 ∈ I₂` lies left of both possible switching points (`(x₁ + x₂)/2 − δ/2` and
`(x₁ + r₁ + x₂ − r₂)/2 − δ/2`) and outside `I₁ + [−δ/2, δ/2]`. There the proof's `f_{[1,2]}` is close to
`f₁`, which is at most `ε` in absolute value, while `f(−1/2)` need not be. -/
theorem nested_configuration :
    let x : ℕ → ℝ := fun j => if j = 0 then 0 else 1 / 5
    let r : ℕ → ℝ := fun j => if j = 0 then 1 / 10 else 1
    let d : ℕ → ℝ := fun j => if j = 0 then 1 / 10 else 1
    (∀ j < 2, x j ∈ Set.Icc (-1 : ℝ) 1 ∧ r j ∈ Set.Ioc (0 : ℝ) 2 ∧ d j ∈ Set.Ioc (0 : ℝ) 1 ∧
        d j ≤ r j) ∧
      (∀ j, j + 1 < 2 → x j ≤ x (j + 1)) ∧
      IsLeast (d '' Set.Iio 2 ∪ (fun j => |gapAt x r j|) '' {j | j + 1 < 2}) (1 / 10) ∧
      ¬ (x 0 - r 0 ≤ x 1 - r 1) ∧
      (-1 / 2 : ℝ) ∈ Set.Icc (x 1 - r 1) (x 1 + r 1) ∧
      (-1 / 2 : ℝ) < (x 0 + x 1) / 2 - 1 / 10 / 2 ∧
      (-1 / 2 : ℝ) < (x 0 + r 0 + x 1 - r 1) / 2 - 1 / 10 / 2 ∧
      (-1 / 2 : ℝ) ∉ Set.Icc (x 0 - r 0 - 1 / 10 / 2) (x 0 + r 0 + 1 / 10 / 2) := by
  intro x r d
  refine ⟨?_, ?_, ⟨Or.inl ⟨0, by norm_num, rfl⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j <;> norm_num [x, r, d]
  · intro j hj
    have : j = 0 := by omega
    subst this
    norm_num [x]
  · rintro y (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · simp only [Set.mem_Iio] at hj
      interval_cases j <;> norm_num [d]
    · have : j = 0 := by simp only [Set.mem_ofPred_eq] at hj; omega
      subst this
      norm_num [gapAt, x, r, abs_of_neg]
  all_goals norm_num [x, r]

/-- **APPROXTAYLOR-6.** Switching at the centres' midpoint fails even with the added hypothesis:
`x = (−1/2, 1/2)`, `r = (1, 1/10)`, `δ_j = 1/10`, `δ = 1/10`. The point `1/5 ∈ I₁` lies right of
`(x₁ + x₂)/2 + δ/2`, where the sign polynomial is near `+1`, and outside `I₂ + [−δ/2, δ/2]`, where `f₂` is at
most `ε`. The midpoint of the overlap, `(x₁ + r₁ + x₂ − r₂)/2 = 9/20`, has its zone
`[9/20 − δ/2, 9/20 + δ/2]` inside `I₁ ∩ I₂`. -/
theorem centre_midpoint_configuration :
    let x : ℕ → ℝ := fun j => if j = 0 then -1 / 2 else 1 / 2
    let r : ℕ → ℝ := fun j => if j = 0 then 1 else 1 / 10
    let d : ℕ → ℝ := fun _ => 1 / 10
    (∀ j < 2, x j ∈ Set.Icc (-1 : ℝ) 1 ∧ r j ∈ Set.Ioc (0 : ℝ) 2 ∧ d j ∈ Set.Ioc (0 : ℝ) 1 ∧
        d j ≤ r j) ∧
      IsLeast (d '' Set.Iio 2 ∪ (fun j => |gapAt x r j|) '' {j | j + 1 < 2}) (1 / 10) ∧
      (x 0 - r 0 ≤ x 1 - r 1 ∧ x 0 + r 0 ≤ x 1 + r 1) ∧
      (1 / 5 : ℝ) ∈ Set.Icc (x 0 - r 0) (x 0 + r 0) ∧
      (x 0 + x 1) / 2 + 1 / 10 / 2 < (1 / 5 : ℝ) ∧
      (1 / 5 : ℝ) ∉ Set.Icc (x 1 - r 1 - 1 / 10 / 2) (x 1 + r 1 + 1 / 10 / 2) ∧
      Set.Icc ((x 0 + r 0 + x 1 - r 1) / 2 - 1 / 10 / 2) ((x 0 + r 0 + x 1 - r 1) / 2 + 1 / 10 / 2) ⊆
        Set.Icc (x 0 - r 0) (x 0 + r 0) ∩ Set.Icc (x 1 - r 1) (x 1 + r 1) := by
  intro x r d
  refine ⟨?_, ⟨Or.inl ⟨0, by norm_num, rfl⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j <;> norm_num [x, r, d]
  · rintro y (⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩)
    · simp [d]
    · have : j = 0 := by simp only [Set.mem_ofPred_eq] at hj; omega
      subst this
      norm_num [gapAt, x, r, abs_of_neg]
  · norm_num [x, r]
  · norm_num [x, r]
  · norm_num [x]
  · norm_num [x, r]
  · intro y hy
    simp only [Set.mem_Icc, Set.mem_inter_iff] at hy ⊢
    norm_num [x, r] at hy ⊢
    constructor <;> constructor <;> linarith [hy.1, hy.2]


/-- For every configuration and every `B ≥ 0`, `f = 0` with zero coefficients satisfies Theorem 68's
series hypotheses (added after the review, Astra's N4). -/
theorem theorem68_series_zero (J : ℕ) (x r d : ℕ → ℝ) (δ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ j < J, Summable (fun k : ℕ => ‖(0 : ℂ)‖ * (r j + d j) ^ k) ∧
      ∑' k : ℕ, ‖(0 : ℂ)‖ * (r j + d j) ^ k ≤ B ∧
      ∀ y ∈ Set.Icc (x j - r j - d j / 2) (x j + r j + d j / 2) ∩ unionIcc J x r (δ / 2),
        (0 : ℂ) = ∑' k : ℕ, (0 : ℂ) * ((y - x j : ℝ) : ℂ) ^ k := by
  intro j _
  exact ⟨by simp, by simpa using hB, fun y _ => by simp⟩

/-! ### Instances of the main theorem -/

/-- Corollary 66 for `f(x) = x²`, `x₀ = 0`, `r = δ = 1/2`, `B = 1`, `ε = 1/2`: a polynomial within `1/2` of
`x²` on `[−1/2, 1/2]`, bounded by `1/2` on `[−1, 1] ∖ [−3/4, 3/4]`, of degree `O(1)`. -/
theorem corollary66_at_square :
    ∃ C : ℝ, ∃ P : ℂ[X],
      (P.natDegree : ℝ) ≤ C * (1 / (1 / 2) * max 1 (Real.log (1 / (1 / 2)))) ∧
      (∀ x ∈ Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2), ‖(x : ℂ) ^ 2 - P.eval (x : ℂ)‖ ≤ 1 / 2) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc ((0 : ℝ) - 1 / 2 - 1 / 2 / 2) (0 + 1 / 2 + 1 / 2 / 2),
        ‖P.eval (x : ℂ)‖ ≤ 1 / 2 := by
  obtain ⟨C, hC⟩ := statement.corollary66
  obtain ⟨P, hdeg, h62, -, -, h64⟩ := hC 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) _ _
    1 one_pos corollary66_hyps_poly.2.2.2.2.1 (1 / 2) (by norm_num) (by norm_num)
  exact ⟨C, P, hdeg, h62, h64⟩

/-- Theorem 68 for Corollary 69's configuration (`J = 2`, `x = (−1, 1)`, `r_j = 1/2`, `δ_j = δ = 1/4`) with
`f = 1`, `B = 1`, `ε = 1/4`. -/
theorem theorem68_at_corollary69 :
    ∃ C : ℝ, ∃ P : ℂ[X],
      (P.natDegree : ℝ) ≤ C * (((2 : ℕ) : ℝ) / (1 / 4) * max 1 (Real.log (1 * ((2 : ℕ) : ℝ) / (1 / 4)))) ∧
      (∀ y ∈ unionIcc 2 x69 r69 0, ‖(1 : ℂ) - P.eval (y : ℂ)‖ ≤ 1 / 4) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1 \ unionIcc 2 x69 r69 (1 / 4 / 2), ‖P.eval (y : ℂ)‖ ≤ 1 / 4 := by
  obtain ⟨C, hC⟩ := statement.theorem68
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := theorem68_hyps_hold
  obtain ⟨P, hdeg, hI, -, hout⟩ := hC 2 x69 r69 d69 (1 / 4) h1 h2 h3 h4 h5 h6 h7 (fun _ => 1)
    (fun _ => mono 0) 1 one_pos h8 (1 / 4) h9 h10
  exact ⟨C, P, hdeg, hI, hout⟩

end

end QCertBench.APPROXTAYLOR
