import QCertBench.APPROXERF.Statement
import QCertBench.JACOBIANGER.Bessel
import QCertBench.APPROXEXP.Taylor

/-!
# APPROXERF: the modified Bessel functions `I_j(β)`

The series of `besselI` converges for every real `β`, with `|I_j(β)| ≤ (|β|/2)^j / j! · e^{(β/2)²}`, so
`∑_j |I_j(β)|` converges; `I_j(β) ≥ 0` for `β ≥ 0` and `> 0` for `β > 0`; and `I_j(β) = (−i)^j J_j(iβ)` with
Mathlib's `Complex.besselJ` (`BesselIJ`), from `JACOBIANGER.besselJ_hasSum`.
-/

namespace QCertBench.APPROXERF

open Polynomial
open scoped Nat

noncomputable section

/-- The `m`-th term of the series of `I_j(β)`. -/
def besselTerm (j : ℕ) (β : ℝ) (m : ℕ) : ℝ :=
  (β / 2) ^ (j + 2 * m) / ((m ! : ℝ) * ((j + m) ! : ℝ))

theorem besselI_eq_tsum (j : ℕ) (β : ℝ) : besselI j β = ∑' m, besselTerm j β m := rfl

/-- `m! (j+m)! ≥ j! m!`. -/
theorem factorial_le (j m : ℕ) : ((j ! : ℝ) * (m ! : ℝ)) ≤ (m ! : ℝ) * ((j + m) ! : ℝ) := by
  have h1 : j ! * m ! ≤ (j + m)! := Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add j m)
  have h2 : 1 ≤ m ! := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
  have : j ! * m ! ≤ m ! * (j + m)! := h1.trans (Nat.le_mul_of_pos_left _ h2)
  exact_mod_cast this

theorem abs_besselTerm_le (j : ℕ) (β : ℝ) (m : ℕ) :
    |besselTerm j β m| ≤ (|β| / 2) ^ j / (j ! : ℝ) * (((β / 2) ^ 2) ^ m / (m ! : ℝ)) := by
  have hpos : (0 : ℝ) < (j ! : ℝ) * (m ! : ℝ) := by positivity
  have hnum : |(β / 2) ^ (j + 2 * m)| = (|β| / 2) ^ j * ((β / 2) ^ 2) ^ m := by
    rw [abs_pow, pow_add, pow_mul, sq_abs, abs_div, abs_two]
  rw [besselTerm, abs_div, hnum,
    abs_of_pos (by positivity : (0 : ℝ) < (m ! : ℝ) * ((j + m) ! : ℝ))]
  calc (|β| / 2) ^ j * ((β / 2) ^ 2) ^ m / ((m ! : ℝ) * ((j + m) ! : ℝ))
      ≤ (|β| / 2) ^ j * ((β / 2) ^ 2) ^ m / ((j ! : ℝ) * (m ! : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hpos (factorial_le j m)
    _ = (|β| / 2) ^ j / (j ! : ℝ) * (((β / 2) ^ 2) ^ m / (m ! : ℝ)) := by
        field_simp

theorem summable_besselTerm (j : ℕ) (β : ℝ) : Summable (besselTerm j β) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial ((β / 2) ^ 2)).mul_left _)
    fun m => by rw [Real.norm_eq_abs]; exact abs_besselTerm_le j β m

theorem besselI_hasSum (j : ℕ) (β : ℝ) : HasSum (besselTerm j β) (besselI j β) :=
  (summable_besselTerm j β).hasSum

/-- `|I_j(β)| ≤ (|β|/2)^j / j! · e^{(β/2)²}`. -/
theorem abs_besselI_le (j : ℕ) (β : ℝ) :
    |besselI j β| ≤ (|β| / 2) ^ j / (j ! : ℝ) * Real.exp ((β / 2) ^ 2) := by
  have hb : HasSum (fun m => (|β| / 2) ^ j / (j ! : ℝ) * (((β / 2) ^ 2) ^ m / (m ! : ℝ)))
      ((|β| / 2) ^ j / (j ! : ℝ) * Real.exp ((β / 2) ^ 2)) :=
    (APPROXEXP.hasSum_exp ((β / 2) ^ 2)).mul_left _
  have h := besselI_hasSum j β
  refine abs_le.2 ⟨?_, ?_⟩
  · have := hasSum_le (fun m => (abs_le.1 (abs_besselTerm_le j β m)).1) hb.neg h
    linarith
  · exact hasSum_le (fun m => (abs_le.1 (abs_besselTerm_le j β m)).2) h hb

/-- `∑_j |I_j(β)|` converges. -/
theorem summable_abs_besselI (β : ℝ) : Summable fun j => |besselI j β| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_besselI_le · β)
    ((Real.summable_pow_div_factorial (|β| / 2)).mul_right _)

theorem summable_besselI (β : ℝ) : Summable fun j => besselI j β :=
  (summable_abs_besselI β).of_abs

theorem besselTerm_nonneg (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : 0 ≤ besselTerm j β m := by
  unfold besselTerm
  positivity

/-- **The remark after `LC17a` (63):** `I_j(β) ≥ 0` for `β ≥ 0`. -/
theorem besselI_nonneg (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ besselI j β :=
  tsum_nonneg (besselTerm_nonneg j hβ)

theorem besselI_pos (j : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < besselI j β :=
  (summable_besselTerm j β).tsum_pos (besselTerm_nonneg j hβ.le) 0 (by unfold besselTerm; positivity)

theorem besselINonneg_proof : BesselINonneg := fun j _ hβ => besselI_nonneg j hβ

/-- **`I_j(β) = (−i)^j J_j(iβ)`**, termwise from the series of `Complex.besselJ`. -/
theorem besselIJ : BesselIJ := by
  intro j β
  have hJ := (JACOBIANGER.besselJ_hasSum j (Complex.I * (β : ℂ))).mul_left ((-Complex.I) ^ j)
  have hI : HasSum (fun m => ((besselTerm j β m : ℝ) : ℂ)) ((besselI j β : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasSum (besselI_hasSum j β))
  refine hI.unique ?_
  convert hJ using 1
  funext m
  have h1 : (-Complex.I) ^ j * Complex.I ^ j = 1 := by
    rw [← mul_pow]
    simp
  have h2 : (Complex.I * (β : ℂ) / 2) ^ (j + 2 * m) =
      Complex.I ^ j * (-1) ^ m * ((β : ℂ) / 2) ^ (j + 2 * m) := by
    rw [mul_div_assoc, mul_pow, pow_add Complex.I, pow_mul, Complex.I_sq]
  have h3 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_pow]
    simp
  rw [h2]
  have h4 : (-Complex.I) ^ j * ((-1) ^ m * (Complex.I ^ j * (-1) ^ m * ((β : ℂ) / 2) ^ (j + 2 * m)) /
      ((m ! : ℂ) * ((j + m) ! : ℂ))) = ((-Complex.I) ^ j * Complex.I ^ j) * ((-1) ^ m * (-1) ^ m) *
      (((β : ℂ) / 2) ^ (j + 2 * m) / ((m ! : ℂ) * ((j + m) ! : ℂ))) := by ring
  rw [h4, h1, h3, one_mul, one_mul]
  simp only [besselTerm]
  push_cast
  ring

end

end QCertBench.APPROXERF
