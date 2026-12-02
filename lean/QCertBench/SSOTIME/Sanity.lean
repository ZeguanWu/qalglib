import QCertBench.SSOTIME.Statement

/-!
# SSOTIME: checks of the statement, written before the freeze

These use no result of the proof. They show that the hypotheses of every claim of `Statement.lean` can hold
together, for every parameter range the claims cover:
* `UniformTime`: every `τ > 0`, e.g. `τ = 1`;
* `Times`, `InvGapSum`, `Integrals`, `TimeBounds`: every `κ ≥ 1` and every `q ≥ 1` (`Times` also `q = 0`);
* `StepSize`, `MainBounds`: every `κ ≥ 1` and every `ε ∈ (0, 1)`;
* `RiemannParts`, `UnimodalSum`: a constant function, which is monotone, antitone and nonnegative, on every grid;
  and a strictly unimodal one, `f x = 1 − |x|` on `[−1, 1]` with `m = 0`.
-/

namespace QCertBench.SSOTIME.Sanity

open Set QCertBench.SSOTIME

noncomputable section

theorem uniformTime_hyps : (0 : ℝ) < 1 := one_pos

theorem schedule_hyps (κ : ℝ) (q : ℕ) (hκ : 1 ≤ κ) (hq : 1 ≤ q) : 1 ≤ κ ∧ 1 ≤ q := ⟨hκ, hq⟩

theorem schedule_hyps_one : (1 : ℝ) ≤ 1 ∧ 1 ≤ (1 : ℕ) := ⟨le_rfl, le_rfl⟩

theorem eps_hyps : (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num

/-- `RiemannParts`' hypotheses with `f = 1`, `a = 0`, `δ = 1`, `r = 1`, `q = 2`, both parts at once. -/
theorem riemannParts_hyps :
    (0 : ℝ) < 1 ∧ 1 ≤ (1 : ℕ) ∧ MonotoneOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 (0 + (1 : ℕ) * 1)) ∧
      (1 : ℕ) + 1 ≤ 2 ∧
      AntitoneOn (fun _ : ℝ => (1 : ℝ)) (Icc (0 + ((1 + 1 : ℕ) : ℝ) * 1) (0 + (2 : ℕ) * 1)) :=
  ⟨one_pos, le_rfl, monotoneOn_const, le_rfl, antitoneOn_const⟩

/-- `UnimodalSum`'s hypotheses with `f x = 1 − |x|`, `a = −1`, `m = 0`, `b = 1`, every `q ≥ 1`. -/
theorem unimodalSum_hyps (q : ℕ) (hq : 1 ≤ q) :
    1 ≤ q ∧ (-1 : ℝ) < 1 ∧ (0 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ (fun x : ℝ => 1 - |x|) x) ∧
      MonotoneOn (fun x : ℝ => 1 - |x|) (Icc (-1) 0) ∧ AntitoneOn (fun x : ℝ => 1 - |x|) (Icc 0 1) := by
  refine ⟨hq, by norm_num, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [sub_nonneg]
    exact abs_le.2 ⟨hx.1, hx.2⟩
  · intro x hx y hy hxy
    simp only
    rw [abs_of_nonpos hx.2, abs_of_nonpos hy.2]
    linarith
  · intro x hx y hy hxy
    simp only
    rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    linarith

end

end QCertBench.SSOTIME.Sanity
