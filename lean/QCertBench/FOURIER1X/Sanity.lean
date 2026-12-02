import QCertBench.FOURIER1X.Statement

/-!
# FOURIER1X: sanity checks

Not part of the proof. They show that the hypotheses of every claim can hold (`κ = 1`, `ε = 1/4`; `x = 1`; `ω = 0`,
`Δ_z = 1`), that on the whole range `log(κ/ε) > log 2 > 0` (so the orders `Θ(·)` are about positive quantities),
that `D_κ` is nonempty and avoids `0`, and that the closeness conclusion is not trivial: the zero function (`h` with
`J = 0`) is not `ε`-close to `1/x` at `x = 1`.
-/

namespace QCertBench.FOURIER1X.Sanity

open QCertBench.APPROXINV QCertBench.FOURIER1X

/-- The hypotheses `κ ≥ 1`, `0 < ε < 1/2` hold at `κ = 1`, `ε = 1/4`. -/
theorem range_nonempty : (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 := by
  norm_num

/-- On the range, `log(κ/ε) > log 2 > 0`. -/
theorem log_gt {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Real.log 2 < Real.log (κ / ε) ∧ 0 < Real.log 2 := by
  refine ⟨Real.log_lt_log (by norm_num) ?_, Real.log_pos (by norm_num)⟩
  rw [lt_div_iff₀ hε]
  linarith

/-- `1 ∈ D_κ` for `κ ≥ 1`. -/
theorem one_mem_domainD {κ : ℝ} (hκ : 1 ≤ κ) : (1 : ℝ) ∈ domainD κ := by
  right
  refine ⟨?_, le_refl _⟩
  rw [div_le_one (by linarith)]
  exact hκ

/-- Every point of `D_κ` is nonzero for `κ ≥ 1`. -/
theorem ne_zero_of_mem_domainD {κ x : ℝ} (hκ : 1 ≤ κ) (hx : x ∈ domainD κ) : x ≠ 0 := by
  have h0 : 0 < 1 / κ := by positivity
  rcases hx with hx | hx
  · have := hx.2
    intro h
    rw [h] at this
    linarith
  · have := hx.1
    intro h
    rw [h] at this
    linarith

/-- `h` with no `y`-terms is the zero function. -/
theorem hFun_J_zero (K : ℕ) (Δy Δz x : ℝ) : hFun 0 K Δy Δz x = 0 := by
  simp [hFun]

/-- The closeness conclusion is not trivial: `0` is not `1/4`-close to `1/x` at `x = 1`. -/
theorem zero_not_close : ¬ ‖(0 : ℂ) - (((1 : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ 1 / 4 := by
  norm_num

/-- The hypotheses of `Lemma13` hold at `ω = 0`, `Δ_z = 1`, and those of `IntegralRep`'s second part at `x = 1`. -/
theorem lemma13_integralRep_hypotheses : (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 := by
  norm_num

end QCertBench.FOURIER1X.Sanity
