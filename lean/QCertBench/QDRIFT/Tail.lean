import QCertBench.QDRIFT.Statement
import QCertBench.DIAMOND.Main

/-!
# QDRIFT: the tails (claim `TailBound`, (B11), and the tail of a series in trace norm)

* (B11): `∑_{n≥2} xⁿ/n! ≤ (x²/2)eˣ` for `x ≥ 0`, termwise from `(n + 2)! ≥ 2 n!`. The source cites it
  to Lemma F.2 of its Ref. [25]; the proof uses it, so it is proved here.
* `traceNorm_tail_le`: if `‖T(Z)‖₁ ≤ b‖Z‖₁` for all `Z`, `s ≥ 0` and `∑_n sⁿTⁿ(M)/n! = W`, then
  `‖W − M − sT(M)‖₁ ≤ (∑_{n≥2} (sb)ⁿ/n!) ‖M‖₁`. This is the source's "triangle inequality and
  submultiplicativity" step of App. B, done on each partial sum and passed to the limit by the
  continuity of the trace norm (DIAMOND's `continuous_traceNorm`).
-/

namespace QCertBench.QDRIFT

open Matrix QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.DIAMOND

noncomputable section

/-- The tail `∑_{n≥2} xⁿ/n!`. -/
abbrev tail (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n + 2) / (n + 2).factorial

lemma summable_tail (x : ℝ) : Summable fun n : ℕ => x ^ (n + 2) / (n + 2).factorial :=
  (summable_nat_add_iff 2).2 (Real.summable_pow_div_factorial x)

lemma tail_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tail x :=
  tsum_nonneg fun n => by positivity

lemma tail_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : tail x ≤ tail y :=
  (summable_tail x).tsum_le_tsum (fun n => by gcongr) (summable_tail y)

/-- **The claim `TailBound`** ((B11)). -/
theorem tailBound : TailBound := by
  intro x hx
  refine ⟨summable_tail x, ?_⟩
  have hterm : ∀ n : ℕ, x ^ (n + 2) / (n + 2).factorial ≤ x ^ 2 / 2 * (x ^ n / n.factorial) := by
    intro n
    have hf : 2 * n.factorial ≤ (n + 2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have hf' : (2 : ℝ) * n.factorial ≤ (n + 2).factorial := by exact_mod_cast hf
    have e : x ^ 2 / 2 * (x ^ n / n.factorial) = x ^ (n + 2) / (2 * n.factorial) := by
      rw [pow_add]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf'
  have hexp : ∑' n : ℕ, x ^ n / n.factorial = Real.exp x := by
    rw [congrFun Real.exp_eq_exp_ℝ x]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq
  calc ∑' n : ℕ, x ^ (n + 2) / (n + 2).factorial
      ≤ ∑' n : ℕ, x ^ 2 / 2 * (x ^ n / n.factorial) :=
        (summable_tail x).tsum_le_tsum hterm ((Real.summable_pow_div_factorial x).mul_left _)
    _ = x ^ 2 / 2 * Real.exp x := by rw [tsum_mul_left, hexp]

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

lemma traceNorm_pow_le (T : Matrix Y Y ℂ →ₗ[ℂ] Matrix Y Y ℂ) {b : ℝ}
    (hT : ∀ Z, traceNorm (T Z) ≤ b * traceNorm Z) (hb : 0 ≤ b) :
    ∀ (n : ℕ) (Z : Matrix Y Y ℂ), traceNorm ((T ^ n) Z) ≤ b ^ n * traceNorm Z
  | 0, Z => by simp
  | n + 1, Z => by
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    exact (hT _).trans (mul_le_mul_of_nonneg_left (traceNorm_pow_le T hT hb n Z) hb)

/-- **The tail in trace norm**: if `‖T(Z)‖₁ ≤ b‖Z‖₁` and `∑_n sⁿTⁿ(M)/n! = W`, then
`‖W − M − sT(M)‖₁ ≤ (∑_{n≥2} (sb)ⁿ/n!) ‖M‖₁`. -/
lemma traceNorm_tail_le (T : Matrix Y Y ℂ →ₗ[ℂ] Matrix Y Y ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hT : ∀ Z, traceNorm (T Z) ≤ b * traceNorm Z) {s : ℝ} (hs : 0 ≤ s) (M W : Matrix Y Y ℂ)
    (hW : HasSum (fun n : ℕ => ((s ^ n / n.factorial : ℝ) : ℂ) • (T ^ n) M) W) :
    traceNorm (W - M - (s : ℂ) • T M) ≤ tail (s * b) * traceNorm M := by
  set f : ℕ → Matrix Y Y ℂ := fun n => ((s ^ n / n.factorial : ℝ) : ℂ) • (T ^ n) M
  have h2 := (hasSum_nat_add_iff' 2).2 hW
  have e2 : ∑ i ∈ Finset.range 2, f i = M + (s : ℂ) • T M := by
    simp [f, Finset.sum_range_succ]
  rw [e2, ← sub_sub] at h2
  have hbound : ∀ m : ℕ, traceNorm (∑ i ∈ Finset.range m, f (i + 2)) ≤ tail (s * b) * traceNorm M := by
    intro m
    have hM := traceNorm_nonneg M
    calc traceNorm (∑ i ∈ Finset.range m, f (i + 2))
        ≤ ∑ i ∈ Finset.range m, traceNorm (f (i + 2)) := traceNorm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range m, (s * b) ^ (i + 2) / (i + 2).factorial * traceNorm M := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [f]
          rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
          calc s ^ (i + 2) / (i + 2).factorial * traceNorm ((T ^ (i + 2)) M)
              ≤ s ^ (i + 2) / (i + 2).factorial * (b ^ (i + 2) * traceNorm M) :=
                mul_le_mul_of_nonneg_left (traceNorm_pow_le T hT hb _ M) (by positivity)
            _ = s ^ (i + 2) * b ^ (i + 2) / (i + 2).factorial * traceNorm M := by ring
      _ = (∑ i ∈ Finset.range m, (s * b) ^ (i + 2) / (i + 2).factorial) * traceNorm M := by
          rw [Finset.sum_mul]
      _ ≤ tail (s * b) * traceNorm M := by
          refine mul_le_mul_of_nonneg_right ?_ hM
          exact (summable_tail (s * b)).sum_le_tsum _ fun i _ => by positivity
  exact (isClosed_le continuous_traceNorm continuous_const).mem_of_tendsto h2.tendsto_sum_nat
    (Filter.Eventually.of_forall hbound)

end

end QCertBench.QDRIFT
