import QCertBench.QPE.Main

/-!
# QPE: sanity checks (not part of the proof)

AGENTS.md §3 step 2.3: the hypotheses of the statement can hold together, for every parameter
range the source covers, and the definitions are the objects the source means.
* `Setup` holds for every `m`, every `q` and every phase `0 ≤ φ < 1`, with a unit eigenvector;
* for every `m` some phase in `[0, 1)` is no fraction of `2^m` (the hypothesis of `Tail`);
* `circDist` is the distance to the nearest integer;
* the program makes `m` device calls and its other gates grow like `m²`, not more;
* reading R3: on the printed reading of "the best `m`-bit approximation" (a value in `[0, 1)`), the
  `4/π²` claim of CEMM §5 is false: for `m = 1` and `φ = 9/10` the best value in `[0, 1)` is `1/2`,
  which is observed with probability `(3 - √5)/8 < 4/π²`.
-/

namespace QCertBench.QPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix

noncomputable section

/-! ## The hypotheses can hold together -/

/-- For every `m`, `q` and `0 ≤ φ < 1`: `U = e^{2πiφ} I` is unitary, `|0⟩` is a unit eigenvector
with eigenvalue `e^{2πiφ}`, and the devices `controlled (U^{2^j})` exist. -/
theorem setup_exists (m q : ℕ) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) :
    ∃ (U : Op q) (W : Fin m → Op (1 + q)) (ψ : State q), Setup m q U W ψ φ ∧ ‖ψ‖ = 1 := by
  set c := Complex.exp (2 * Real.pi * Complex.I * φ) with hc
  have hcc : c * star c = 1 := by
    rw [hc, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * φ + 2 * Real.pi * -Complex.I * φ = 0 by ring,
      Complex.exp_zero]
  refine ⟨c • 1, fun j => controlled ((c • (1 : Op q)) ^ 2 ^ (j : ℕ)), ket 0,
    ⟨?_, fun j => rfl, ?_, h0, h1⟩, norm_ket 0⟩
  · rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one, hcc, one_smul]
  · rw [act_smul, act_one]
    rfl

/-- For every `m`, the phase `1/2^{m+1}` lies in `[0, 1)` and is no fraction `a/2^m`. -/
theorem nonFraction_exists (m : ℕ) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ < 1 ∧ ∀ a : ℕ, φ ≠ a / 2 ^ m := by
  have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
  refine ⟨1 / 2 ^ (m + 1), by positivity, ?_, fun a h => ?_⟩
  · rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m)
  · rw [pow_succ, div_eq_div_iff (by positivity) h2m.ne'] at h
    have h' : (2 ^ m : ℝ) = a * (2 ^ m * 2) := by linarith
    have h'' : (1 : ℝ) = 2 * a := by
      have := h2m.ne'
      field_simp at h'
      linarith
    have : (1 : ℕ) = 2 * a := by exact_mod_cast h''
    omega

/-! ## The error -/

/-- `circDist r` is at most the distance from `r` to any integer. -/
example (r : ℝ) (z : ℤ) : circDist r ≤ |r - z| :=
  round_le r z

/-- `circDist r ≤ 1/2`. -/
example (r : ℝ) : circDist r ≤ 1 / 2 :=
  abs_sub_round r

/-- `circDist` is a distance on the circle `ℝ/ℤ`: it does not change under integer shifts. -/
example (r : ℝ) (z : ℤ) : circDist (r + z) = circDist r := by
  rw [circDist, circDist, round_add_intCast]
  push_cast
  ring_nf

/-- `circDist r = 0` exactly when `r` is an integer. -/
example (r : ℝ) : circDist r = 0 ↔ ∃ z : ℤ, r = z := by
  rw [circDist, abs_eq_zero, sub_eq_zero]
  constructor
  · exact fun h => ⟨round r, h⟩
  · rintro ⟨z, rfl⟩
    rw [round_intCast]

/-! ## The cost is not trivial -/

/-- The program calls the devices `m` times (the statement's `Cost` counts this from the same
program), so the success claims are not met by an empty program. -/
example (m q : ℕ) : (qpeProgram m q).queries = m :=
  (cost.1 m q).1

/-! ## Reading R3: the printed "best `m`-bit approximation" fails at the wrap-around -/

lemma one_add_ex (v : ℝ) : 1 + ex v = -(ex (v + 1 / 2) - 1) := by
  rw [ex_add]
  have : ex (1 / 2) = -1 := by
    unfold ex
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_mul_I
  rw [this]
  ring

/-- `cos (2π/5) = (√5 - 1)/4`. -/
lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- For `m = 1` and `φ = 9/10`, the outcome `1` (the estimate `1/2`) is nearer to `φ` than the
outcome `0` (the estimate `0`) on the line, so it is the best `1`-bit value of `φ` in `[0, 1)`; yet
it is observed with probability `(3 - √5)/8 < 4/π²`. Read on the circle (`BestEstimate`), the
best estimate is `a = 2`, the outcome `0`. -/
theorem printed_best_estimate_fails (q : ℕ) (U : Op q) (W : Fin 1 → Op (1 + q)) (ψ : State q)
    (hS : Setup 1 q U W ψ (9 / 10)) (hψ : ‖ψ‖ = 1) :
    |(9 / 10 : ℝ) - toNat (![1] : Qubits 1) / 2 ^ 1| < |(9 / 10 : ℝ) - toNat (![0] : Qubits 1) / 2 ^ 1| ∧
    outcomeProb 1 q W ψ ![1] = (3 - Real.sqrt 5) / 8 ∧
    outcomeProb 1 q W ψ ![1] < 4 / Real.pi ^ 2 := by
  have h1 : toNat (![1] : Qubits 1) = 1 := by decide
  have h0 : toNat (![0] : Qubits 1) = 0 := by decide
  have hprob : outcomeProb 1 q W ψ ![1] = (3 - Real.sqrt 5) / 8 := by
    rw [outcomeProb_eq hS, hψ, one_pow, mul_one, h1, amp_eq_geo]
    have hgeo : geo 1 ((9 / 10 : ℝ) - ((1 : ℕ) : ℝ) / 2 ^ 1) = (1 + ex (2 / 5)) / 2 := by
      unfold geo
      rw [show (9 / 10 : ℝ) - ((1 : ℕ) : ℝ) / 2 ^ 1 = 2 / 5 by norm_num]
      simp [Finset.sum_range_succ]
      ring
    rw [hgeo, one_add_ex, norm_div, norm_neg, norm_ex_sub_one, Complex.norm_two]
    rw [show Real.pi * (2 / 5 + 1 / 2) = 2 * Real.pi / 5 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, cos_two_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ (Real.sqrt 5 - 1) / 4 := by
      have : (1 : ℝ) ≤ Real.sqrt 5 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [abs_of_nonneg hpos]
    nlinarith [h5]
  refine ⟨by rw [h1, h0]; norm_num [abs_of_pos], hprob, ?_⟩
  rw [hprob]
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end

end QCertBench.QPE
