import QCertBench.AATIGHT.Statement
import QCertBench.AA.Rotation
import QCertBench.AA.Sanity

/-!
# AATIGHT: sanity checks of the statement

* **The hypotheses can hold together**, for every number of rounds `k`, and with the printed
  condition tight: `α_k = sin(π/(2(2k + 1)))` has `0 < α_k ≤ 1` and
  `π/(4 arcsin α_k) − 1/2 = k` exactly, so `k` rounds are allowed and `k + 1` are not
  (`realForm_hyps`, `cond_eq`, `next_fails`). `α_k ≤ π/(2(2k + 1))` is small for large `k`
  (`alphaK_le`). On item `AA`'s one-qubit example (`𝒜 = R_y(2θ)`, `χ` true on `|1⟩`) the
  hypotheses of `Lemma9`, `Lemma20`, `Corollary21` and `Amb12Lemma1` hold with `ε = α_k²`
  (`lemma9_hyps`, `lemma20_hyps`, `derived_hyps`).
* **`k = 0`**: every `α > 0` allows it (`zero_allowed`); the program is `𝒜` alone, so the
  state, its success probability and its amplitude are those of `𝒜` exactly (`run_zero`,
  `iter_zero`), and Corollary 21's ratio is exactly `1` (`ratio_zero`).
* **At the boundary** `(2k + 1) arcsin α_k = π/2` the amplitude after `k` rounds is `1`
  (`sin_boundary`), and on the program the success probability is `1` for `k ≥ 1`
  (`boundary_program`); the bound of Lemma 9 is not trivial there (`9/16` at `k = 1`,
  `bound_boundary_one`).
* **Corollary 21 needs its condition**: at `α = 1/2`, `k = 2` it fails (`cor21_needs_hyp`).
* **AATIGHT-1**: the step `∀ x ∈ [0, π²/12], 1/√(1 − x) ≤ 1 + (5/3)x` printed in CGJ's proof of
  Corollary 21 is false at `x = π²/12` (`cgj_step_false`).
-/

namespace QCertBench.AATIGHT.Sanity

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix

noncomputable section

/-! ## The boundary angles -/

/-- `θ_k = π/(2(2k + 1))`: `k` rounds take it exactly to `π/2`. -/
def thetaK (k : ℕ) : ℝ :=
  Real.pi / (2 * (2 * k + 1))

/-- `α_k = sin θ_k`, the largest amplitude for which `k` rounds are allowed: on `[0, 1]`,
`(2k + 1) arcsin α ≤ π/2` is `α ≤ α_k`. -/
def alphaK (k : ℕ) : ℝ :=
  Real.sin (thetaK k)

theorem thetaK_pos (k : ℕ) : 0 < thetaK k := by
  unfold thetaK
  positivity

theorem thetaK_le (k : ℕ) : thetaK k ≤ Real.pi / 2 := by
  unfold thetaK
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) k)]

theorem arcsin_alphaK (k : ℕ) : Real.arcsin (alphaK k) = thetaK k :=
  Real.arcsin_sin (by linarith [thetaK_pos k, Real.pi_pos]) (thetaK_le k)

theorem alphaK_pos (k : ℕ) : 0 < alphaK k :=
  Real.sin_pos_of_pos_of_lt_pi (thetaK_pos k) (by linarith [thetaK_le k, Real.pi_pos])

theorem alphaK_le_one (k : ℕ) : alphaK k ≤ 1 :=
  Real.sin_le_one _

/-- `α_k` is small for large `k`. -/
theorem alphaK_le (k : ℕ) : alphaK k ≤ thetaK k :=
  Real.sin_le (thetaK_pos k).le

theorem tight' (k : ℕ) : (2 * (k : ℝ) + 1) * thetaK k = Real.pi / 2 := by
  unfold thetaK
  have h : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The condition is tight: `(2k + 1) arcsin α_k = π/2`. -/
theorem tight (k : ℕ) : (2 * (k : ℝ) + 1) * Real.arcsin (alphaK k) = Real.pi / 2 := by
  rw [arcsin_alphaK, tight']

/-- The printed bound on the number of rounds is exactly `k` at `α_k`. -/
theorem cond_eq (k : ℕ) : Real.pi / (4 * Real.arcsin (alphaK k)) - 1 / 2 = k := by
  rw [arcsin_alphaK]
  unfold thetaK
  have h : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- `k + 1` rounds are not allowed at `α_k`. -/
theorem next_fails (k : ℕ) :
    ¬ (((k + 1 : ℕ) : ℝ) ≤ Real.pi / (4 * Real.arcsin (alphaK k)) - 1 / 2) := by
  rw [cond_eq, not_le]
  push_cast
  linarith

/-- The hypotheses of `RealForm`, for every `k`, with the condition tight. -/
theorem realForm_hyps (k : ℕ) :
    0 < alphaK k ∧ alphaK k ≤ 1 ∧
      (k : ℝ) ≤ Real.pi / (4 * Real.arcsin (alphaK k)) - 1 / 2 ∧
      (2 * (k : ℝ) + 1) * Real.arcsin (alphaK k) ≤ Real.pi / 2 :=
  ⟨alphaK_pos k, alphaK_le_one k, (cond_eq k).ge, (tight k).le⟩

/-- At the boundary the amplitude after `k` rounds is `1`. -/
theorem sin_boundary (k : ℕ) :
    Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (alphaK k)) = 1 := by
  rw [tight, Real.sin_pi_div_two]

/-! ## `k = 0` -/

/-- Every `α > 0` allows `k = 0`. -/
theorem zero_allowed (α : ℝ) (h0 : 0 < α) :
    ((0 : ℕ) : ℝ) ≤ Real.pi / (4 * Real.arcsin α) - 1 / 2 := by
  have hA : 0 < Real.arcsin α := Real.arcsin_pos.mpr h0
  have hA2 : Real.arcsin α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two α
  rw [Nat.cast_zero, sub_nonneg, le_div_iff₀ (by positivity)]
  linarith

/-- With `m = 0` the program is `𝒜` alone. -/
theorem run_zero {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) :
    (aaProgram n 0).run (boxes U χ) (ket 0) = act U (ket 0) := by
  rw [run_aaProgram hU, pow_zero, one_apply_eq_self]

/-- After `0` rounds the amplitude is `α` itself. -/
theorem iter_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) :
    ‖ROT2.good K ((ROT2.iter K ψ ^ 0) ψ)‖ = ‖ROT2.good K ψ‖ := by
  rw [pow_zero, one_apply_eq_self]

/-- At `k = 0` Corollary 21's ratio is exactly `1`. -/
theorem ratio_zero (α : ℝ) (h0 : 0 < α) : (2 * ((0 : ℕ) : ℝ) + 1) / (α / α) = 1 := by
  rw [div_self h0.ne']
  norm_num

/-! ## The program: item `AA`'s one-qubit example -/

/-- `‖P_K 𝒜|0⟩‖ = sin θ` for item `AA`'s example `𝒜 = R_y(2θ)`, when `sin θ ≥ 0`. -/
theorem norm_good_ex (θ : ℝ) (h0 : 0 ≤ Real.sin θ) :
    ‖ROT2.good (goodSub QCertBench.AA.Sanity.exχ)
        (act (QCertBench.AA.Sanity.exU θ) (ket 0))‖ = Real.sin θ := by
  have h := QCertBench.AA.Sanity.goodProb_exU θ
  rw [goodProb_eq_succProb, ROT2.succProb] at h
  exact (sq_eq_sq₀ (norm_nonneg _) h0).1 h

/-- The hypotheses of `Lemma9`, for every `k`, with `ε = α_k²` and `m = k`. -/
theorem lemma9_hyps (k : ℕ) :
    0 < alphaK k ^ 2 ∧
      (k : ℝ) ≤ Real.pi / (4 * Real.arcsin (Real.sqrt (alphaK k ^ 2))) - 1 / 2 ∧
      QCertBench.AA.Sanity.exU (thetaK k) ∈ unitaryGroup (Qubits 1) ℂ ∧
      goodProb QCertBench.AA.Sanity.exχ (act (QCertBench.AA.Sanity.exU (thetaK k)) (ket 0)) =
        alphaK k ^ 2 := by
  refine ⟨pow_pos (alphaK_pos k) 2, ?_, QCertBench.AA.Sanity.exU_unitary _,
    QCertBench.AA.Sanity.goodProb_exU _⟩
  rw [Real.sqrt_sq (alphaK_pos k).le]
  exact (cond_eq k).ge

/-- The hypotheses of `Lemma20` and `Corollary21`, for every `k`, with `E` the one-qubit space,
`K` the good subspace and `ψ = 𝒜|0⟩`. -/
theorem lemma20_hyps (k : ℕ) :
    ‖act (QCertBench.AA.Sanity.exU (thetaK k)) (ket 0)‖ = 1 ∧
      ‖ROT2.good (goodSub QCertBench.AA.Sanity.exχ)
          (act (QCertBench.AA.Sanity.exU (thetaK k)) (ket 0))‖ = alphaK k ∧
      0 < alphaK k ∧ (k : ℝ) ≤ Real.pi / (4 * Real.arcsin (alphaK k)) - 1 / 2 ∧
      (2 * (k : ℝ) + 1) * Real.arcsin (alphaK k) ≤ Real.pi / 2 :=
  ⟨norm_act_ket_zero (QCertBench.AA.Sanity.exU_unitary _), norm_good_ex _ (alphaK_pos k).le,
    alphaK_pos k, (cond_eq k).ge, (tight k).le⟩

/-- The hypotheses of `Amb12Lemma1`, for every `k`, with `ε = α_k²` and both `δ = ε` and
`δ = 0 < ε` (`𝒜 = R_y(0)`). -/
theorem derived_hyps (k : ℕ) :
    0 < alphaK k ^ 2 ∧ alphaK k ^ 2 ≤ 1 ∧
      (k : ℝ) ≤ Real.pi / (4 * Real.arcsin (Real.sqrt (alphaK k ^ 2))) - 1 / 2 ∧
      goodProb QCertBench.AA.Sanity.exχ (act (QCertBench.AA.Sanity.exU (thetaK k)) (ket 0)) ≤
        alphaK k ^ 2 ∧
      goodProb QCertBench.AA.Sanity.exχ (act (QCertBench.AA.Sanity.exU 0) (ket 0)) = 0 ∧
      QCertBench.AA.Sanity.exU 0 ∈ unitaryGroup (Qubits 1) ℂ := by
  obtain ⟨h0, h1, _, h3⟩ := lemma9_hyps k
  refine ⟨h0, ?_, h1, h3.le, ?_, QCertBench.AA.Sanity.exU_unitary _⟩
  · have := alphaK_le_one k
    have := alphaK_pos k
    nlinarith
  · rw [QCertBench.AA.Sanity.goodProb_exU, Real.sin_zero]
    norm_num

/-- `θ_k ≤ π/6` for `k ≥ 1`. -/
theorem thetaK_le_sixth (k : ℕ) (hk : 1 ≤ k) : thetaK k ≤ Real.pi / 6 := by
  unfold thetaK
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

/-- On the program, `k ≥ 1` rounds at the boundary amplitude `α_k` succeed with probability `1`
(item `AA`'s `MeasureAfter`). -/
theorem boundary_program (k : ℕ) (hk : 1 ≤ k) :
    goodProb QCertBench.AA.Sanity.exχ
        ((aaProgram 1 k).run (boxes (QCertBench.AA.Sanity.exU (thetaK k))
          QCertBench.AA.Sanity.exχ) (ket 0)) = 1 := by
  have hp := QCertBench.AA.Sanity.goodProb_exU (thetaK k)
  have hs0 : 0 < Real.sin (thetaK k) := alphaK_pos k
  have hs1 : Real.sin (thetaK k) < 1 := by
    have h1 := Real.sin_le (thetaK_pos k).le
    have h2 := thetaK_le_sixth k hk
    have h3 := Real.pi_lt_d2
    norm_num at h3
    linarith
  have hlt : Real.sin (thetaK k) ^ 2 < 1 := by nlinarith
  have h := measureAfter_proof 1 (QCertBench.AA.Sanity.exU (thetaK k)) QCertBench.AA.Sanity.exχ
    (QCertBench.AA.Sanity.exU_unitary _) (by rw [hp]; positivity) (by rw [hp]; exact hlt)
    (thetaK k) hp.symm (thetaK_pos k).le (thetaK_le k) k
  rw [h, tight', Real.sin_pi_div_two, one_pow]

/-- At `k = 1` the boundary amplitude is `1/2` and the bound of Lemma 9 is `9/16`. -/
theorem bound_boundary_one :
    alphaK 1 = 1 / 2 ∧
      (1 - (2 * ((1 : ℕ) : ℝ) + 1) ^ 2 / 3 * alphaK 1 ^ 2) * (2 * ((1 : ℕ) : ℝ) + 1) ^ 2 *
          alphaK 1 ^ 2 = 9 / 16 := by
  have h : alphaK 1 = 1 / 2 := by
    rw [alphaK, thetaK, show Real.pi / (2 * (2 * ((1 : ℕ) : ℝ) + 1)) = Real.pi / 6 by norm_num,
      Real.sin_pi_div_six]
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

/-! ## Corollary 21 needs its condition -/

theorem arcsin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]

/-- At `α = 1/2` and `k = 2`, `(2k + 1) arcsin α = 5π/6 > π/2`, the amplitude after two rounds is
`sin(5π/6) = 1/2`, and Corollary 21's inequality `5 ≤ 11/8` fails. -/
theorem cor21_needs_hyp :
    Real.pi / 2 < (2 * ((2 : ℕ) : ℝ) + 1) * Real.arcsin (1 / 2) ∧
      ¬ ((2 * ((2 : ℕ) : ℝ) + 1) /
            (Real.sin ((2 * ((2 : ℕ) : ℝ) + 1) * Real.arcsin (1 / 2)) / (1 / 2)) ≤
          1 + 3 / 2 * Real.sin ((2 * ((2 : ℕ) : ℝ) + 1) * Real.arcsin (1 / 2)) ^ 2) := by
  have h5 : (2 * ((2 : ℕ) : ℝ) + 1) * Real.arcsin (1 / 2) = Real.pi - Real.pi / 6 := by
    rw [arcsin_half]
    push_cast
    ring
  rw [h5, Real.sin_pi_sub, Real.sin_pi_div_six]
  refine ⟨by linarith [Real.pi_pos], ?_⟩
  norm_num

/-! ## AATIGHT-1: a false step in CGJ's proof of Corollary 21 -/

/-- CGJ's proof of Corollary 21 uses `∀ x ∈ [0, π²/12], 1/√(1 − x) ≤ 1 + (5/3)x`. It is false at
`x = π²/12 ≈ 0.82247`: there `(1 + (5/3)x)²(1 − x) < 1`. (It holds exactly for
`x ≤ (√85 − 1)/10 ≈ 0.82195`.) -/
theorem cgj_step_false :
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi ^ 2 / 12), 1 / Real.sqrt (1 - x) ≤ 1 + 5 / 3 * x := by
  intro h
  have hp1 : (6283 : ℝ) / 2000 < Real.pi := by
    have h' := Real.pi_gt_d4
    norm_num at h'
    linarith
  have hp2 : Real.pi < (63 : ℝ) / 20 := by
    have h' := Real.pi_lt_d2
    norm_num at h'
    linarith
  have hxl : (8224 : ℝ) / 10000 < Real.pi ^ 2 / 12 := by nlinarith
  have hxu : Real.pi ^ 2 / 12 < (83 : ℝ) / 100 := by nlinarith
  have hx := h (Real.pi ^ 2 / 12) ⟨by positivity, le_rfl⟩
  set x := Real.pi ^ 2 / 12 with hxdef
  have hpos : 0 < 1 - x := by linarith
  have hsq : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hpos
  have hss : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hpos.le
  rw [div_le_iff₀ hsq] at hx
  have h1 : 1 ≤ ((1 + 5 / 3 * x) * Real.sqrt (1 - x)) ^ 2 := by nlinarith
  rw [mul_pow, hss] at h1
  have h2 : 0 ≤ x * (21 - 5 * x - 25 * x ^ 2) := by nlinarith
  have h3 : 0 ≤ 21 - 5 * x - 25 * x ^ 2 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_pos (show (0 : ℝ) < x by linarith) (neg_pos.mpr hneg)]
  nlinarith [mul_pos (show (0 : ℝ) < x - 8224 / 10000 by linarith)
    (show (0 : ℝ) < x + 8224 / 10000 by linarith)]

end

end QCertBench.AATIGHT.Sanity
