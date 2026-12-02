import QCertBench.AAEXACT.Statement
import QCertBench.AA.Basic

/-!
# AAEXACT: the hypotheses can hold, and the source's examples (sanity checks)

Written and checked before the statement was frozen (AGENTS.md §3 step 2.3). It uses only the
statement's definitions and accepted lemmas of items `CIRCUIT` and `AA`.

* `hyps_hold`: for every `0 < a ≤ 1` there are a unitary `𝒜` and a `χ` with initial success
  probability `a` (one qubit, `𝒜 = R_y(2 arcsin √a)`, `χ(x) = x₀`). So the hypotheses of `Method1`,
  `Modified`, `Theorem4` and (for `0 < a < 1`) `Eq11Certain` and `Method2` can hold together, for
  every value the source covers; `certainAfter_hyps` does the same for `CertainAfter`.
* `success_not_trivial`: with no good label, the success probability of every state is `0`.
* The angles at `a = 1/4` (`m̃ = 1`, an integer: one iteration, `θ̄ = θ_a`, `ℬ|0⟩ = |1⟩`), at the
  block's example `m̃ = 1.5` (`a = sin²(π/8)`: `m̄ = 2`, `⌊m̃⌋ = 1`), at `a = 1/2` (`θ_a = π/4`,
  `m̃ = 1/2`, where `tan(2θ_a)` is undefined; Eqs. (11) and (12) hold at `ϕ = φ = π/2`), at
  `a = 3/4` (the printed sentence "the left hand side … is equal to some real number smaller than
  `tan(2θ_a)`" is false, issue AAEXACT-1) and at `a = 1` (`m̄ = 0`, `ℬ|0⟩ = |1⟩`).
-/

namespace QCertBench.AAEXACT.Sanity

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA QCertBench.PHASEREFL QCertBench.AAEXACT
  Matrix Real

noncomputable section

/-! ## The hypotheses can hold together -/

/-- One qubit: `𝒜 = R_y(t)`. -/
def exA (t : ℝ) : Op 1 :=
  (Gate.Ry t).mat

/-- One qubit: the label `1` is good. -/
def exChi : Qubits 1 → Fin 2 :=
  fun x => x 0

lemma zero_eq_vec : (0 : Qubits 1) = ![0] := by
  funext i
  fin_cases i
  rfl

theorem exA_unitary (t : ℝ) : exA t ∈ unitaryGroup (Qubits 1) ℂ :=
  (gate_mat_mem_unitaryGroup_and_adjoint (Gate.Ry t)).1

theorem goodProb_exA (t : ℝ) : goodProb exChi (act (exA t) (ket 0)) = Real.sin (t / 2) ^ 2 := by
  have hf : Finset.univ.filter (fun x : Qubits 1 => exChi x = 1) = {![1]} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, fun x hx => ?_⟩
    have h : x 0 = 1 := (Finset.mem_filter.1 hx).2
    rw [qubits1_eq x, h]
  have hv : (ryMat t 0 0 • ket ![0] + ryMat t 1 0 • ket ![1] : State 1) ![1] =
      (Real.sin (t / 2) : ℂ) := by
    simp [ryMat, ket_apply, vec1_zero_ne_one.symm]
  rw [goodProb_eq_sum, hf, Finset.sum_singleton, zero_eq_vec, exA, Gate.mat, act_op1_ket, hv,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For every `0 < a ≤ 1` the hypotheses hold: a unitary `𝒜` and a `χ` with initial success
probability `a`. -/
theorem hyps_hold (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) :
    ∃ (U : Op 1) (χ : Qubits 1 → Fin 2), U ∈ unitaryGroup (Qubits 1) ℂ ∧
      goodProb χ (act U (ket 0)) = a := by
  refine ⟨exA (2 * Real.arcsin (Real.sqrt a)), exChi, exA_unitary _, ?_⟩
  rw [goodProb_exA, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr h1),
    Real.sq_sqrt h0.le]

/-- `CertainAfter`'s hypothesis holds for every `m̄`. -/
theorem certainAfter_hyps (m : ℕ) :
    ∃ (U : Op 1) (χ : Qubits 1 → Fin 2), U ∈ unitaryGroup (Qubits 1) ℂ ∧
      goodProb χ (act U (ket 0)) = Real.sin (Real.pi / (4 * (m : ℝ) + 2)) ^ 2 := by
  have hpos : 0 < Real.pi / (4 * (m : ℝ) + 2) := by positivity
  have hle : Real.pi / (4 * (m : ℝ) + 2) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine hyps_hold _ (pow_pos (Real.sin_pos_of_pos_of_lt_pi hpos ?_) 2) (Real.sin_sq_le_one _)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The success condition is not trivial: with no good label, every state fails. -/
theorem success_not_trivial {n : ℕ} (φ : State (1 + n)) :
    goodProb (chiSys (fun _ : Qubits n => (0 : Fin 2))) φ = 0 := by
  rw [goodProb_eq_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  simp [chiSys] at hx

/-! ## The angles at a few values of `a` -/

/-- `θ_a` at `a = sin²x`, `0 ≤ x ≤ π/2`, is `x`. -/
theorem thetaA_sin_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 2) :
    thetaA (Real.sin x ^ 2) = x := by
  rw [thetaA, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])),
    Real.arcsin_sin (by linarith [Real.pi_pos]) h1]

lemma quarter_eq : (1 / 4 : ℝ) = Real.sin (Real.pi / 6) ^ 2 := by
  rw [Real.sin_pi_div_six]
  norm_num

lemma half_eq : (1 / 2 : ℝ) = Real.sin (Real.pi / 4) ^ 2 := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma threeQuarters_eq : (3 / 4 : ℝ) = Real.sin (Real.pi / 3) ^ 2 := by
  rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma one_eq : (1 : ℝ) = Real.sin (Real.pi / 2) ^ 2 := by
  rw [Real.sin_pi_div_two]
  norm_num

lemma not_int_of_two_mul {x : ℝ} {j : ℤ} (hx : 2 * x = 2 * j + 1) : ∀ k : ℤ, x ≠ k := by
  intro k hk
  rw [hk] at hx
  have : (2 * k : ℤ) = 2 * j + 1 := by exact_mod_cast hx
  omega

/-- `R_y(π)|0⟩ = |1⟩`. -/
theorem ry_pi_ket_zero : act (Gate.Ry Real.pi).mat (ket ![0]) = ket ![1] := by
  rw [Gate.mat, act_op1_ket]
  simp [ryMat]

/-- **`a = 1/4`**: `θ_a = π/6`, `m̃ = 1` is an integer, `m̄ = 1`, `θ̄_a = θ_a`, `ā = a`, and `ℬ` is
`R_y(π)`, which takes `|0⟩` to `|1⟩` (Method 1 is plain amplitude amplification). -/
theorem example_quarter :
    thetaA (1 / 4) = Real.pi / 6 ∧ mTilde (1 / 4) = 1 ∧ mBar (1 / 4) = 1 ∧
      thetaBar (1 / 4) = thetaA (1 / 4) ∧ aBar (1 / 4) = 1 / 4 ∧ rotAngle (1 / 4) = Real.pi := by
  have hθ : thetaA (1 / 4) = Real.pi / 6 := by
    rw [quarter_eq, thetaA_sin_sq (by positivity) (by linarith [Real.pi_pos])]
  have hm : mTilde (1 / 4) = 1 := by
    rw [mTilde, hθ]
    field_simp
    ring
  have hb : mBar (1 / 4) = 1 := by
    rw [mBar, hm]
    simp
  have htb : thetaBar (1 / 4) = Real.pi / 6 := by
    rw [thetaBar, hb]
    norm_num
  have ha : aBar (1 / 4) = 1 / 4 := by
    rw [aBar, htb, ← quarter_eq]
  refine ⟨hθ, hm, hb, htb.trans hθ.symm, ha, ?_⟩
  rw [rotAngle, ha, div_self (by norm_num), Real.sqrt_one, Real.arcsin_one]
  ring

/-- **The block's example `m̃ = 1.5`**: at `a = sin²(π/8)`, `θ_a = π/8`, `m̃ = 3/2` (not an
integer), Method 1 takes `m̄ = 2` iterations with `θ̄_a = π/10`, and Method 2 takes `⌊m̃⌋ = 1`
ordinary iteration before its last one. -/
theorem example_three_halves :
    let a := Real.sin (Real.pi / 8) ^ 2
    thetaA a = Real.pi / 8 ∧ mTilde a = 3 / 2 ∧ (∀ k : ℤ, mTilde a ≠ k) ∧ mBar a = 2 ∧
      mFloor a = 1 ∧ thetaBar a = Real.pi / 10 := by
  intro a
  have hθ : thetaA a = Real.pi / 8 := thetaA_sin_sq (by positivity) (by linarith [Real.pi_pos])
  have hm : mTilde a = 3 / 2 := by
    rw [mTilde, hθ]
    field_simp
    ring
  have hb : mBar a = 2 := by
    rw [mBar, hm, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨hθ, hm, not_int_of_two_mul (j := 1) (by rw [hm]; norm_num), hb, ?_, ?_⟩
  · rw [mFloor, hm, Nat.floor_eq_iff (by norm_num)]
    norm_num
  · rw [thetaBar, hb]
    norm_num

/-- `cot(π/4) = 1`. -/
lemma cot_pi_div_four : Real.cot (Real.pi / 4) = 1 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity)]

/-- **`a = 1/2`**: `θ_a = π/4`, so `tan(2θ_a)` is undefined in BHMT's sentence; `m̃ = 1/2` (not an
integer), `m̄ = 1`, `ā = 1/4`, `⌊m̃⌋ = 0`, and Eqs. (11) and (12) hold at `ϕ = φ = π/2`. -/
theorem example_half :
    thetaA (1 / 2) = Real.pi / 4 ∧ mTilde (1 / 2) = 1 / 2 ∧ (∀ k : ℤ, mTilde (1 / 2) ≠ k) ∧
      mBar (1 / 2) = 1 ∧ aBar (1 / 2) = 1 / 4 ∧ mFloor (1 / 2) = 0 ∧
      Eq11 (1 / 2) (Real.pi / 2) (Real.pi / 2) ∧ Eq12 (1 / 2) (Real.pi / 2) (Real.pi / 2) := by
  have hθ : thetaA (1 / 2) = Real.pi / 4 := by
    rw [half_eq, thetaA_sin_sq (by positivity) (by linarith [Real.pi_pos])]
  have hm : mTilde (1 / 2) = 1 / 2 := by
    rw [mTilde, hθ]
    field_simp
    ring
  have hb : mBar (1 / 2) = 1 := by
    rw [mBar, hm, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hf : mFloor (1 / 2) = 0 := by
    rw [mFloor, hm, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hL : angleL (1 / 2) = Real.pi / 4 := by
    rw [angleL, hf, hθ]
    simp
  have hI : expI (Real.pi / 2) = Complex.I := by
    rw [expI, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith
  have hsq' : 1 / Real.sqrt (1 - 1 / 2) = Real.sqrt 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsq]
    field_simp
    nlinarith
  refine ⟨hθ, hm, not_int_of_two_mul (j := 0) (by rw [hm]; norm_num), hb, ?_, hf, ?_, ?_⟩
  · have h6 : Real.pi / (4 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
    rw [aBar, thetaBar, hb, h6, ← quarter_eq]
  · rw [Eq11, hL, hI, hsq, hsq', Real.sin_pi_div_four, Real.cos_pi_div_four]
    push_cast
    apply Complex.ext <;> simp <;> nlinarith
  · rw [Eq12, rhs12, hL, hθ, cot_pi_div_four, hI, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
      cot_pi_div_four]
    simp

/-- **`a = 3/4`**: `θ_a = π/3`, `m̃ = 1/4` (not an integer), `⌊m̃⌋ = 0`; the left side of Eq. (12),
`cot(π/3)`, is positive, while `tan(2θ_a) = tan(2π/3) < 0`. So BHMT's sentence "the left hand side
of this equation is equal to some real number smaller than `tan(2θ_a)`" is false here (issue
AAEXACT-1), and no nonzero complex number has norm at most `tan(2θ_a)`. -/
theorem example_three_quarters :
    thetaA (3 / 4) = Real.pi / 3 ∧ mTilde (3 / 4) = 1 / 4 ∧ (∀ k : ℤ, mTilde (3 / 4) ≠ k) ∧
      mFloor (3 / 4) = 0 ∧ 0 < Real.cot (angleL (3 / 4)) ∧ Real.tan (2 * thetaA (3 / 4)) < 0 ∧
      ¬ Real.cot (angleL (3 / 4)) < Real.tan (2 * thetaA (3 / 4)) := by
  have hθ : thetaA (3 / 4) = Real.pi / 3 := by
    rw [threeQuarters_eq, thetaA_sin_sq (by positivity) (by linarith [Real.pi_pos])]
  have hm : mTilde (3 / 4) = 1 / 4 := by
    rw [mTilde, hθ]
    field_simp
    ring
  have hf : mFloor (3 / 4) = 0 := by
    rw [mFloor, hm, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hL : angleL (3 / 4) = Real.pi / 3 := by
    rw [angleL, hf, hθ]
    simp
  have hcot : 0 < Real.cot (angleL (3 / 4)) := by
    rw [hL, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    positivity
  have htan : Real.tan (2 * thetaA (3 / 4)) < 0 := by
    rw [hθ, Real.tan_eq_sin_div_cos]
    have hs : 0 < Real.sin (2 * (Real.pi / 3)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hc : Real.cos (2 * (Real.pi / 3)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    exact div_neg_of_pos_of_neg hs hc
  refine ⟨hθ, hm, ?_, hf, hcot, htan, fun h => by linarith⟩
  intro k hk
  have h4 : (4 * k : ℝ) = 1 := by rw [← hk, hm]; norm_num
  have : (4 * k : ℤ) = 1 := by exact_mod_cast h4
  omega

/-- **`a = 1`**: `θ_a = π/2`, `m̃ = 0`, `m̄ = 0`, `ā = 1`, and `ℬ = R_y(π)` takes `|0⟩` to `|1⟩`:
Method 1 is `𝒜` and `ℬ` with no iteration. -/
theorem example_one :
    thetaA 1 = Real.pi / 2 ∧ mTilde 1 = 0 ∧ mBar 1 = 0 ∧ aBar 1 = 1 ∧ rotAngle 1 = Real.pi := by
  have hθ : thetaA 1 = Real.pi / 2 := by
    rw [thetaA, Real.sqrt_one, Real.arcsin_one]
  have hm : mTilde 1 = 0 := by
    rw [mTilde, hθ]
    field_simp
    ring
  have hb : mBar 1 = 0 := by
    rw [mBar, hm]
    simp
  have ha : aBar 1 = 1 := by
    rw [aBar, thetaBar, hb]
    norm_num
  refine ⟨hθ, hm, hb, ha, ?_⟩
  rw [rotAngle, ha, div_one, Real.sqrt_one, Real.arcsin_one]
  ring

end

end QCertBench.AAEXACT.Sanity
