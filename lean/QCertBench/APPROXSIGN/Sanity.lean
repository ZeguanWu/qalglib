import QCertBench.APPROXSIGN.Statement
import QCertBench.APPROXSIGN.Parity
import QCertBench.APPROXSIGN.Main
import QCertBench.APPROXERF.Sanity
import QCertBench.QSPCHAR.Sanity

/-!
# APPROXSIGN: sanity checks (not part of the proof)

The hypotheses can hold together on every stated range, and the `O` bounds are positive on the whole range,
so they do not force degree `0`. The error clauses exclude trivial outputs. Explicit instances: the sign
polynomial centred at `0` is odd and the rectangle polynomial is even (for every parameter); the degree base
`log(1/ε)/δ` at `(δ, ε) = (1/2, 1/4)` is `4 log 2`; at the end of Lemma 10's range `k = √2/κ`; at `t = 0`
Lemma 29's inner piece is empty, the constant `ε'/2` satisfies (40), and the construction is that constant.

Printed claims refuted or shown to fail (`ITEM.md`, "Source issues found"):
* Corollary 6 over all `κ > 0` with a uniform `O` (R7): `corollary6_all_kappa_false`.
* Corollary 7 as printed, through `rect(±1/2) = 1/2` (APPROXSIGN-4): `corollary7_printed_false`; and its shift
  `+(w + κ)/2` gives exactly `−pRect` when `p_{erf}` is odd (APPROXSIGN-3): `pRectPrinted_eq_neg`.
* `GSLW` Lemma 29's printed construction: negative at `x = −t` for `t ≤ −δ'/2` (APPROXSIGN-5,
  `lemma29_printed_negative_t`, `lemma29_printed_negative_instance`); and on the outer pieces the pointwise
  bounds it rests on allow values above `ε'` (APPROXSIGN-6, `lemma29_printed_outer_excess`, a scalar
  calculation, not a polynomial counterexample).
-/

namespace QCertBench.APPROXSIGN

open Polynomial QCertBench.APPROXERF QCertBench.QSPCHAR

noncomputable section

/-! ### The ranges -/

/-- `ε = 1/4` is in Lemma 10's range `(0, √(2/eπ)]` (`eπ < 32`). -/
theorem quarter_le_lemma10_bound : (1 / 4 : ℝ) ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi)) := by
  have he := Real.exp_one_lt_d9
  have hp := Real.pi_lt_d2
  have hpos : 0 < Real.exp 1 * Real.pi := by positivity
  have hprod : Real.exp 1 * Real.pi < 2.7182818286 * 3.15 :=
    mul_lt_mul'' he hp (Real.exp_pos 1).le Real.pi_pos.le
  have h : (1 / 4 : ℝ) ^ 2 ≤ 2 / (Real.exp 1 * Real.pi) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 h

/-- The hypotheses of every claim hold together, at the ends of the stated ranges. -/
theorem hyps_hold :
    -- Lemma 10, Eq73: `κ > 0`, `ε ∈ (0, √(2/eπ)]`, `δ ∈ [−1, 1]`, odd `n`
    ((0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi)) ∧
      (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ Odd 1) ∧
    -- Corollary 6 at `κ = 4`, `δ = −1`, `ε = 1/2`
    ((0 : ℝ) < 4 ∧ (4 : ℝ) ≤ 4 ∧ (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2) ∧
    -- Corollary 7 at `κ = 2`, `w = 0 = 2 − κ`, and at `κ = 1/2`, `w = 3/2 = 2 − κ`
    ((0 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 ∧ (0 : ℝ) ∈ Set.Icc 0 (2 - 2) ∧
      (0 : ℝ) < 1 / 2 ∧ (3 / 2 : ℝ) ∈ Set.Icc 0 (2 - 1 / 2) ∧ Even 0) ∧
    -- Lemma 25 at `δ = 3`, `ε = 1/4`; Lemma 29 at `δ' = ε' = 1/4`, `t = ±1`
    ((0 : ℝ) < 3 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) := by
  refine ⟨⟨by norm_num, by norm_num, quarter_le_lemma10_bound, by norm_num, odd_one⟩,
    by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩, by norm_num⟩

/-- The base `(1/κ) log(1/ε)` of Corollaries 6–7 is positive on the whole range. -/
theorem sign_base_pos {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε1 : ε < 1) :
    0 < 1 / κ * Real.log (1 / ε) :=
  mul_pos (by positivity) (Real.log_pos (one_lt_one_div hε hε1))

/-- The base `log(1/ε)/δ` of Lemmas 25 and 29 is positive on the whole range. -/
theorem gslw_base_pos {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1) :
    0 < Real.log (1 / ε) / δ :=
  div_pos (Real.log_pos (one_lt_one_div hε hε1)) hδ

/-- **One explicit degree base:** at `(δ, ε) = (1/2, 1/4)`, `log(1/ε)/δ = 4 log 2 ≈ 2.77`; the degree of
Lemma 25 is then at most `4C log 2`. -/
theorem degree_base_value : Real.log (1 / (1 / 4 : ℝ)) / (1 / 2) = 4 * Real.log 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num, h4]; ring

/-- At the end of Lemma 10's range, `ε = √(2/eπ)`, the printed `k` is `√2/κ` (`log e = 1`). -/
theorem kSgn_at_bound (κ : ℝ) :
    kSgn κ (Real.sqrt (2 / (Real.exp 1 * Real.pi))) = Real.sqrt 2 / κ := by
  unfold kSgn
  rw [Real.sq_sqrt (by positivity)]
  have : 2 / (Real.pi * (2 / (Real.exp 1 * Real.pi))) = Real.exp 1 := by
    field_simp
  rw [this, Real.log_exp, Real.sqrt_one, mul_one]

/-! ### Parity on explicit instances -/

/-- **Odd instance:** `p_{sgn,κ,0,1}` (centre `δ = 0`, degree `1`) is the odd polynomial
`(2k e^{−2k²}/√π) I_0(2k²) x` (corrected 2026-11-03 after Astra's review, note 2:
the factor `2` was missing). -/
theorem pSgn_center_one_odd (κ ε₁ : ℝ) : IsOddPoly (pSgn κ 0 ε₁ 1) := by
  unfold pSgn pErfShift
  rw [pErf_one, show (Polynomial.C (1 / 2 : ℝ) * (X - Polynomial.C 0)) = Polynomial.C (1 / 2) * X by
    simp]
  exact isOddPoly_comp_C_mul_X (isOddPoly_C_mul_X _) _

/-- **Even instance:** `pRect_even` (`Parity`): `p_{rect,w,κ,n}` is even for every `κ, w, ε₁, n` (the
parity half of `RectShape`), here at `n = 0`. -/
theorem pRect_zero_even (κ w ε₁ : ℝ) : IsEvenPoly (pRect κ w ε₁ 0) := pRect_even κ w ε₁ 0

/-- The sign polynomial's region in Corollary 7 is `[−1, −w/2 − κ] ∪ [−w/2, 1]`. -/
theorem rect_sign_region (κ w : ℝ) :
    -(w + κ) / 2 - κ / 2 = -(w / 2) - κ ∧ -(w + κ) / 2 + κ / 2 = -(w / 2) := by
  constructor <;> ring

/-! ### The error clauses exclude trivial outputs -/

/-- Lemma 25: the zero polynomial is excluded (at `x = δ ≤ 2`, `|0 − 1| = 1 > ε`). -/
theorem lemma25_zero_excluded {δ ε : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hε : ε < 1) :
    ¬ ∀ x ∈ Set.Icc (-2 : ℝ) 2 \ Set.Ioo (-δ) δ, |(0 : ℝ[X]).eval x - Real.sign x| ≤ ε := by
  intro h
  have := h δ ⟨⟨by linarith, hδ2⟩, fun hx => lt_irrefl _ hx.2⟩
  rw [eval_zero, Real.sign_of_pos hδ] at this
  norm_num at this
  linarith

/-- Corollary 6: the zero polynomial is excluded (at `x = δ + κ/2 ≤ 1`). -/
theorem corollary6_zero_excluded {κ δ ε : ℝ} (hκ : 0 < κ) (hδ : δ + κ / 2 ≤ 1) (hε : ε < 1) :
    ¬ ∀ x ∈ Set.Icc (-1 : ℝ) (δ - κ / 2) ∪ Set.Icc (δ + κ / 2) 1,
      |(0 : ℝ[X]).eval x - Real.sign (x - δ)| ≤ ε := by
  intro h
  have := h (δ + κ / 2) (Or.inr ⟨le_rfl, hδ⟩)
  rw [eval_zero, show δ + κ / 2 - δ = κ / 2 by ring, Real.sign_of_pos (by positivity)] at this
  norm_num at this
  linarith

/-- Corollary 7: the constants are excluded (at `w = 1`, `κ = 1/2`: `p(0) ≈ 1` and `p(1) ≈ 0`). -/
theorem corollary7_constants_excluded (c ε : ℝ) (hε : ε < 1 / 2) :
    ¬ ((∀ x : ℝ, |x| ∈ Set.Icc 0 (1 / 2) → |(Polynomial.C c).eval x - 1| ≤ ε) ∧
      ∀ x : ℝ, |x| ∈ Set.Icc (1 / 2 + 1 / 2) 1 → |(Polynomial.C c).eval x| ≤ ε) := by
  rintro ⟨h1, h2⟩
  have a := h1 0 (by norm_num)
  have b := h2 1 (by norm_num)
  simp only [eval_C] at a b
  have := abs_sub_abs_le_abs_sub 1 c
  rw [abs_sub_comm] at a
  norm_num at this
  linarith

/-- Lemma 29: the constants are excluded (at `t = 1/2`, `δ' = 1/4`: inner point `0`, outer point `1`). -/
theorem lemma29_constants_excluded (c ε' : ℝ) (hε : ε' < 1 / 2) :
    ¬ ((∀ x ∈ Set.Icc (-1 : ℝ) (-(1 / 2) - 1 / 4) ∪ Set.Icc (1 / 2 + 1 / 4) 1,
        (Polynomial.C c).eval x ∈ Set.Icc 0 ε') ∧
      ∀ x ∈ Set.Icc (-(1 / 2) + 1 / 4 : ℝ) (1 / 2 - 1 / 4), (Polynomial.C c).eval x ∈ Set.Icc (1 - ε') 1) := by
  rintro ⟨h1, h2⟩
  have a := h1 1 (Or.inr ⟨by norm_num, le_rfl⟩)
  have b := h2 0 ⟨by norm_num, by norm_num⟩
  simp only [eval_C, Set.mem_Icc] at a b
  linarith [a.2, b.1]

/-! ### Lemma 29 at `t = 0` -/

/-- **`t = 0`:** the inner piece `[δ', −δ']` is empty, and the constant `ε'/2` (even, degree `0`) is
bounded by `1` and lies in `[0, ε']` on the outer pieces `[−1, −δ'] ∪ [δ', 1]`. -/
theorem lemma29_t_zero {δ' ε' : ℝ} (hδ : 0 < δ') (hε : 0 < ε') (hε1 : ε' < 1 / 2) :
    Set.Icc (-0 + δ') (0 - δ') = ∅ ∧
    IsEvenPoly (Polynomial.C (ε' / 2)) ∧ (Polynomial.C (ε' / 2)).natDegree = 0 ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(Polynomial.C (ε' / 2)).eval x| ≤ 1) ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) (-0 - δ') ∪ Set.Icc (0 + δ') 1,
      (Polynomial.C (ε' / 2)).eval x ∈ Set.Icc 0 ε' := by
  refine ⟨Set.Icc_eq_empty (by linarith), fun m hm => ?_, natDegree_C _, fun x _ => ?_, fun x _ => ?_⟩
  · rw [coeff_C]
    split_ifs with h0
    · exact absurd (h0 ▸ hm) Nat.not_odd_zero
    · rfl
  · rw [eval_C, abs_of_pos (by positivity)]; linarith
  · rw [eval_C]; exact ⟨by positivity, by linarith⟩

/-- At `t = 0` the construction `(1 − ε'/2)(P(x + t) + P(−x + t))/2 + ε'/2` with an odd `P` is the
constant `ε'/2`. -/
theorem lemma29_construction_t_zero {P : ℝ[X]} (hP : IsOddPoly P) (ε' x : ℝ) :
    (1 - ε' / 2) * ((P.eval (x + 0) + P.eval (-x + 0)) / 2) + ε' / 2 = ε' / 2 := by
  rw [add_zero, add_zero, hP.eval_neg]
  ring

/-! ### Printed claims -/

/-- `LC17a` Corollary 6 as printed, for every `κ > 0`, with the uniform `O` of R6. -/
def Corollary6AllKappa : Prop :=
  ∃ C : ℝ, ∀ κ δ ε : ℝ, 0 < κ → δ ∈ Set.Icc (-1 : ℝ) 1 → 0 < ε → ε ≤ 1 / 2 →
    ∃ (n : ℕ) (ε₁ : ℝ), Odd n ∧ (n : ℝ) ≤ C * (1 / κ * Real.log (1 / ε)) ∧
      0 < ε₁ ∧ ε₁ ≤ ε / 2 ∧
      (pSgn κ δ ε₁ n).natDegree ≤ n ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pSgn κ δ ε₁ n).eval x - erf (kSgn κ ε₁ * (x - δ))| ≤ ε / 2) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) (δ - κ / 2) ∪ Set.Icc (δ + κ / 2) 1,
        |(pSgn κ δ ε₁ n).eval x - Real.sign (x - δ)| ≤ ε

/-- **R7:** over all `κ > 0` the uniform `O` fails: an odd `n` is at least `1`, while
`C (1/κ) log 2 < 1` for `κ = 2(|C| + 1)`. -/
theorem corollary6_all_kappa_false : ¬ Corollary6AllKappa := by
  rintro ⟨C, hC⟩
  have hκpos : (0 : ℝ) < 2 * (|C| + 1) := by positivity
  obtain ⟨n, ε₁, hodd, hn, -⟩ :=
    hC (2 * (|C| + 1)) 0 (1 / 2) hκpos ⟨by norm_num, by norm_num⟩ (by norm_num) le_rfl
  have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hodd.pos
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at hn
  have hinv : 0 < 1 / (2 * (|C| + 1)) := by positivity
  have h2 : C * (1 / (2 * (|C| + 1)) * Real.log 2) ≤ |C| * (1 / (2 * (|C| + 1))) := by
    calc C * (1 / (2 * (|C| + 1)) * Real.log 2)
        ≤ |C| * (1 / (2 * (|C| + 1)) * Real.log 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (1 / (2 * (|C| + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
          nlinarith
  have h3 : |C| * (1 / (2 * (|C| + 1))) < 1 := by
    rw [mul_one_div, div_lt_one hκpos]
    linarith [abs_nonneg C]
  linarith

/-- `rect` of `LC17a` (59): `1` for `|x| < 1/2`, `0` for `|x| > 1/2`, and `1/2` at `|x| = 1/2`. -/
def rectLC (x : ℝ) : ℝ :=
  if |x| < 1 / 2 then 1 else if 1 / 2 < |x| then 0 else 1 / 2

/-- The printed `p_{rect,w,κ,n}` of Corollary 7, with the shift `+(w + κ)/2`. -/
def pRectPrinted (κ w ε₁ : ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) *
    (pSgn κ ((w + κ) / 2) ε₁ (n + 1) + (pSgn κ ((w + κ) / 2) ε₁ (n + 1)).comp (-X))

/-- `LC17a` Corollary 7 as printed (the error bound `ε_{rect,w,κ,n} ≤ ε` of (74)), with R6 and R8. -/
def Corollary7Printed : Prop :=
  ∃ C : ℝ, ∀ κ w ε : ℝ, 0 < κ → κ ≤ 2 → w ∈ Set.Icc 0 (2 - κ) → 0 < ε → ε ≤ 1 / 2 →
    ∃ (n : ℕ) (ε₁ : ℝ), Even n ∧ (n : ℝ) ≤ C * (1 / κ * Real.log (1 / ε)) ∧
      ∀ x : ℝ, |x| ∈ Set.Icc 0 (w / 2) ∪ Set.Icc (w / 2 + κ) 1 →
        |(pRectPrinted κ w ε₁ n).eval x - rectLC (x / w)| ≤ ε

/-- **APPROXSIGN-4:** for `w > 0` and `ε < 1/4`, no polynomial is within `ε` of `rect(x/w)` on
`|x| ∈ [0, w/2]`: it would be within `ε` of `1` on `(0, w/2)`, so of `1` at `w/2` by continuity, and of
`rect(1/2) = 1/2` there. -/
theorem rect_boundary_false {p : ℝ[X]} {w ε : ℝ} (hw : 0 < w) (hε : ε < 1 / 4)
    (h : ∀ x : ℝ, |x| ∈ Set.Icc 0 (w / 2) → |p.eval x - rectLC (x / w)| ≤ ε) : False := by
  have hin : ∀ x ∈ Set.Ioo (0 : ℝ) (w / 2), |p.eval x - 1| ≤ ε := by
    intro x hx
    have hrect : rectLC (x / w) = 1 := by
      unfold rectLC
      have hlt : |x / w| < 1 / 2 := by
        rw [abs_of_pos (div_pos hx.1 hw), div_lt_iff₀ hw]
        linarith [hx.2]
      simp only [hlt, ↓reduceIte]
    have := h x ⟨abs_nonneg x, by rw [abs_of_pos hx.1]; exact hx.2.le⟩
    rwa [hrect] at this
  have hb : |p.eval (w / 2) - 1 / 2| ≤ ε := by
    have habs : |w / 2 / w| = 1 / 2 := by
      rw [abs_of_pos (by positivity)]
      field_simp
    have hrect : rectLC (w / 2 / w) = 1 / 2 := by
      unfold rectLC
      simp [habs]
    have := h (w / 2) ⟨abs_nonneg _, by rw [abs_of_pos (by positivity)]⟩
    rwa [hrect] at this
  have hlim : |p.eval (w / 2) - 1| ≤ ε := by
    have hc : Continuous (fun x => |p.eval x - 1|) := by fun_prop
    have ht : Filter.Tendsto (fun x => |p.eval x - 1|) (nhdsWithin (w / 2) (Set.Iio (w / 2)))
        (nhds |p.eval (w / 2) - 1|) :=
      (hc.tendsto _).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < w / 2 by positivity)] with x hx
    exact hin x hx
  have h3 := abs_sub_le (1 : ℝ) (p.eval (w / 2)) (1 / 2)
  have h4 : |(1 : ℝ) - p.eval (w / 2)| = |p.eval (w / 2) - 1| := abs_sub_comm _ _
  norm_num at h3
  linarith

/-- **APPROXSIGN-4: Corollary 7 as printed is false** (at `κ = 1`, `w = 1/2`, `ε = 1/8`), whatever the
polynomial: the max in (74) includes `|x| = w/2`, where `rect(x/w) = 1/2`. -/
theorem corollary7_printed_false : ¬ Corollary7Printed := by
  rintro ⟨C, hC⟩
  obtain ⟨n, ε₁, -, -, h⟩ :=
    hC 1 (1 / 2) (1 / 8) one_pos (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  exact rect_boundary_false (p := pRectPrinted 1 (1 / 2) ε₁ n) (by norm_num) (by norm_num)
    fun x hx => h x (Or.inl hx)

/-- **APPROXSIGN-3: the printed shift gives `−rect`.** If `p_{erf}` is odd (`APPROXERF.ErfShape`), the
printed `p_{rect,w,κ,n}` (shift `+(w + κ)/2`) is exactly `−pRect κ w ε₁ n` (shift `−(w + κ)/2`): it is near
`−1` on `|x| ≤ w/2` where `rect = 1`. -/
theorem pRectPrinted_eq_neg (hodd : ∀ (K : ℝ) (m : ℕ), Odd m → IsOddPoly (pErf K m))
    (κ w ε₁ : ℝ) {n : ℕ} (hn : Even n) : pRectPrinted κ w ε₁ n = -pRect κ w ε₁ n := by
  have hF := hodd (2 * kSgn κ ε₁) (n + 1) hn.add_one
  apply Polynomial.funext
  intro x
  simp only [pRectPrinted, pRect, pSgn, pErfShift, eval_mul, eval_C, eval_add, eval_comp, eval_neg,
    eval_X, eval_sub]
  have e1 : 1 / 2 * (x - (w + κ) / 2) = -(1 / 2 * (-x - -(w + κ) / 2)) := by ring
  have e2 : 1 / 2 * (-x - (w + κ) / 2) = -(1 / 2 * (x - -(w + κ) / 2)) := by ring
  rw [e1, e2, hF.eval_neg, hF.eval_neg]
  ring

/-- The printed construction of `GSLW` Lemma 29's proof: `(1 − ε')(P(x + t) + P(−x + t))/2 + ε'`. -/
def printedP' (P : ℝ[X]) (ε' t x : ℝ) : ℝ :=
  (1 - ε') * ((P.eval (x + t) + P.eval (-x + t)) / 2) + ε'

/-- **APPROXSIGN-5:** for `t ≤ −δ'/2` and `ε' < 2/7`, the printed construction from any odd `P` that
`ε'/2`-approximates `sign` on `[−2, 2] \ (−δ', δ')` (Lemma 25) is negative at `x = −t`, a point of the outer
piece `[t + δ', 1]` where (40) requires `P'(x) ∈ [0, ε']`. -/
theorem lemma29_printed_negative_t {P : ℝ[X]} {δ' ε' t : ℝ} (hP : IsOddPoly P)
    (hsgn : ∀ x ∈ Set.Icc (-2 : ℝ) 2 \ Set.Ioo (-δ') δ', |P.eval x - Real.sign x| ≤ ε' / 2)
    (hδ : 0 < δ') (hε : 0 < ε') (hε27 : ε' < 2 / 7) (ht : -1 ≤ t) (ht' : t ≤ -δ' / 2) :
    -t ∈ Set.Icc (t + δ') 1 ∧ printedP' P ε' t (-t) < 0 := by
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  unfold printedP'
  have h0 : P.eval 0 = 0 := by
    have := hP.eval_neg 0
    rw [neg_zero] at this
    linarith
  have h2t : P.eval (2 * t) ≤ -1 + ε' / 2 := by
    have hmem : 2 * t ∈ Set.Icc (-2 : ℝ) 2 \ Set.Ioo (-δ') δ' :=
      ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩
    have := hsgn _ hmem
    rw [Real.sign_of_neg (by linarith)] at this
    have := (abs_le.1 this).2
    linarith
  rw [show -t + t = 0 by ring, show - -t + t = 2 * t by ring, h0]
  have hm := mul_le_mul_of_nonneg_left h2t (show (0 : ℝ) ≤ 1 - ε' by linarith)
  nlinarith [sq_nonneg ε']

/-- **APPROXSIGN-6:** on the outer pieces Lemma 25 at `ε'/2` allows `P(x + t) = 1` and
`P(−x + t) = −1 + ε'/2`; the printed construction then gives `ε' + (1 − ε')ε'/4 > ε'`. This is a scalar
calculation with values the pointwise bounds allow: it shows that the printed bound argument does not give
`P' ≤ ε'`; it does not construct a polynomial attaining these values (Astra's review, note 3). -/
theorem lemma29_printed_outer_excess {ε' : ℝ} (hε : 0 < ε') (hε1 : ε' < 1) :
    ε' < (1 - ε') * ((1 + (-1 + ε' / 2)) / 2) + ε' := by
  nlinarith

/-! ### Instances of the main theorem (added after the proof) -/

/-- **APPROXSIGN-3, unconditionally:** the printed `p_{rect,w,κ,n}` is exactly `−pRect` (with
`APPROXERF.ErfShape`, now proved). -/
theorem pRectPrinted_eq_neg' (κ w ε₁ : ℝ) {n : ℕ} (hn : Even n) :
    pRectPrinted κ w ε₁ n = -pRect κ w ε₁ n :=
  pRectPrinted_eq_neg (fun K m hm => (APPROXERF.statement.erfShape K m hm).1) κ w ε₁ hn

/-- **APPROXSIGN-3, an instance:** at `κ = 1`, `w = 1/2`, `ε = 1/4`, Corollary 7 (corrected) gives `n, ε₁`
with `pRect(0) ≥ 3/4`; the printed polynomial is then `≤ −3/4` at `x = 0`, where `rect(0) = 1`. -/
theorem corollary7_printed_shift_instance :
    ∃ (n : ℕ) (ε₁ : ℝ), Even n ∧ 3 / 4 ≤ (pRect 1 (1 / 2) ε₁ n).eval 0 ∧
      (pRectPrinted 1 (1 / 2) ε₁ n).eval 0 ≤ -(3 / 4) := by
  obtain ⟨C, hC⟩ := statement.corollary7
  obtain ⟨n, ε₁, hn, -, -, -, -, -, -, hin, -⟩ :=
    hC 1 (1 / 2) (1 / 4) one_pos (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have h0 := hin 0 (by norm_num)
  have h1 : 3 / 4 ≤ (pRect 1 (1 / 2) ε₁ n).eval 0 := by linarith [(abs_le.1 h0).1]
  refine ⟨n, ε₁, hn, h1, ?_⟩
  rw [pRectPrinted_eq_neg' 1 (1 / 2) ε₁ hn, eval_neg]
  linarith

/-- **APPROXSIGN-5, an instance:** Lemma 25 at `δ' = 1/4`, `ε'/2 = 1/8` gives an odd `P`; with `t = −1/2`
and `ε' = 1/4`, `GSLW`'s printed construction is negative at `x = 1/2 ∈ [t + δ', 1]`. -/
theorem lemma29_printed_negative_instance :
    ∃ P : ℝ[X], IsOddPoly P ∧ printedP' P (1 / 4) (-(1 / 2)) (1 / 2) < 0 := by
  obtain ⟨C, hC⟩ := statement.lemma25
  obtain ⟨P, hodd, -, -, hsgn⟩ := hC (1 / 4) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, hodd, ?_⟩
  have h := (lemma29_printed_negative_t (δ' := 1 / 4) (ε' := 1 / 4) (t := -(1 / 2)) hodd
    (by intro x hx; have := hsgn x hx; norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  simpa using h

/-- **Lemma 25, an instance:** at `δ = 1/2`, `ε = 1/4` there is an odd `P` with `|P| ≤ 1` on `[−2, 2]`,
`P(1) ≥ 3/4` and `P(−1) ≤ −3/4`. -/
theorem lemma25_instance :
    ∃ P : ℝ[X], IsOddPoly P ∧ (∀ x ∈ Set.Icc (-2 : ℝ) 2, |P.eval x| ≤ 1) ∧
      3 / 4 ≤ P.eval 1 ∧ P.eval (-1) ≤ -(3 / 4) := by
  obtain ⟨C, hC⟩ := statement.lemma25
  obtain ⟨P, hodd, -, hb, hsgn⟩ := hC (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have h1 := hsgn 1 ⟨⟨by norm_num, by norm_num⟩, fun h => by norm_num at h⟩
  have h2 := hsgn (-1) ⟨⟨by norm_num, by norm_num⟩, fun h => by norm_num at h⟩
  rw [Real.sign_of_pos one_pos] at h1
  rw [Real.sign_of_neg (by norm_num)] at h2
  exact ⟨P, hodd, hb, by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h2).2]⟩

/-- **Lemma 29, an instance:** at `δ' = ε' = 1/4`, `t = 1/2` there is an even `P'` with `P'(0) ≥ 3/4` (inner
piece `[−1/4, 1/4]`) and `P'(1) ≤ 1/4` (outer piece `[3/4, 1]`). -/
theorem lemma29_instance :
    ∃ P : ℝ[X], IsEvenPoly P ∧ 3 / 4 ≤ P.eval 0 ∧ P.eval 1 ≤ 1 / 4 := by
  obtain ⟨C, hC⟩ := statement.lemma29
  obtain ⟨P, hev, -, -, hout, hin⟩ :=
    hC (1 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩
  have h0 := hin 0 ⟨by norm_num, by norm_num⟩
  have h1 := hout 1 (Or.inr ⟨by norm_num, le_rfl⟩)
  exact ⟨P, hev, by linarith [h0.1], h1.2⟩

end

end QCertBench.APPROXSIGN
