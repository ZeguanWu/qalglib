import QCertBench.EIGFILTER.Statement
import QCertBench.ADIABATIC.SanityDefs
import QCertBench.ADIABATIC.Band
import QCertBench.BLOCKENC.Main

/-!
# EIGFILTER: checks of the statement, written before the freeze

These use no result of the proof. They show that the definitions are the printed ones and that the
hypotheses of every claim of `Statement.lean` can hold together:
* `Rpoly_zero`, `Rpoly_one_eval`: `R_0 = 1` and `R_1(x; Δ) = 1 − 2x²/(1 + Δ²)`, the cases `ℓ = 0, 1`;
  `Rpoly_eq`: `R_ℓ = Q_ℓ/Q_ℓ(0)`, Appendix E's form of §3's definition;
* `Delta12`: `Δ = 1/√12` meets the hypotheses of Lemma 2 (i)–(iii) and `Shape`, and the source's step
  `2Δ² ≤ 1/6 < 3 − 2√2` (`two_sq_Delta12_le`), so Lemma 13 applies at `δ = 2Δ²`;
* `lemma2i_hyps`, `lemma12_hyps`, `lemma13_hyps`: feasible `p`, `x ∉ 𝒟_Δ`, and `δ` at both ends;
* `zdiag`, the `2 × 2` matrix `diag(1, −1)` on one qubit: `filterBound_hyps` and `theorem3_hyps` hold for
  it, with `α = 1`, `λ = 1`, `Δ = 2` (and `Δ = 1`), `m = 0`, `U_H = H` (GSLW Definition 44);
* `theorem3_target_nontrivial`: then `P_λ ≠ 0`, and no unitary whose block is `0` is a
  `(1, m + 2, 1/2)`-encoding of `P_λ`: the conclusion of Theorem 3 does not accept every circuit.
-/

namespace QCertBench.EIGFILTER.Sanity

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.EIGFILTER
open QCertBench.ADIABATIC (realSpectrum bandProjection)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### `ℓ = 0` and `ℓ = 1` -/

theorem Rpoly_zero (Δ : ℝ) : Rpoly 0 Δ = 1 := by
  simp [Rpoly, Qpoly]

theorem Qpoly_eval_zero (ℓ : ℕ) (Δ : ℝ) :
    (Qpoly ℓ Δ).eval 0 = (Chebyshev.T ℝ ℓ).eval (-1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2)) := by
  rw [Qpoly, eval_comp]
  congr 1
  simp only [argPoly, eval_add, eval_neg, eval_one, eval_mul, eval_C, eval_sub, eval_pow, eval_X]
  ring

/-- Appendix E's form: `R_ℓ = Q_ℓ/Q_ℓ(0)`. -/
theorem Rpoly_eq (ℓ : ℕ) (Δ : ℝ) : Rpoly ℓ Δ = C ((Qpoly ℓ Δ).eval 0)⁻¹ * Qpoly ℓ Δ := by
  rw [Qpoly_eval_zero, Rpoly]

theorem Rpoly_one_eval {Δ : ℝ} (hΔ : Δ ^ 2 < 1) (x : ℝ) :
    (Rpoly 1 Δ).eval x = 1 - 2 * x ^ 2 / (1 + Δ ^ 2) := by
  have h1 : 1 - Δ ^ 2 ≠ 0 := by linarith
  have h2 : 1 + Δ ^ 2 ≠ 0 := by positivity
  have h3 : -1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2) ≠ 0 := by
    rw [show -1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2) = -(1 + Δ ^ 2) / (1 - Δ ^ 2) by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.2 h2) h1
  have h4 : -1 - Δ ^ 2 ≠ 0 := (by nlinarith [sq_nonneg Δ] : -1 - Δ ^ 2 < 0).ne
  simp only [Rpoly, Qpoly, Nat.cast_one, Chebyshev.T_one, eval_X, X_comp, eval_mul, eval_C, argPoly,
    eval_add, eval_neg, eval_one, eval_sub, eval_pow]
  field_simp
  have hu : (-1 - Δ ^ 2)⁻¹ * (-1 - Δ ^ 2) = 1 := inv_mul_cancel₀ h4
  linear_combination (-(2 * x ^ 2 - 1 - Δ ^ 2)) * hu

/-! ### `Δ = 1/√12` -/

theorem Delta12_pos : 0 < 1 / √(12 : ℝ) := by positivity

theorem Delta12_lt_one : 1 / √(12 : ℝ) < 1 := by
  rw [div_lt_one (by positivity)]
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem Delta12_sq : (1 / √(12 : ℝ)) ^ 2 = 1 / 12 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The hypotheses of `Shape`, Lemma 2 (i), (ii), (iii) and Lemma 12 at `Δ = 1/√12`. -/
theorem Delta12 :
    (0 < 1 / √(12 : ℝ) ∧ 1 / √(12 : ℝ) < 1) ∧ (0 < 1 / √(12 : ℝ) ∧ 1 / √(12 : ℝ) ≤ 1 / √12) :=
  ⟨⟨Delta12_pos, Delta12_lt_one⟩, ⟨Delta12_pos, le_rfl⟩⟩

theorem sqrt_two_lt : √(2 : ℝ) < 17 / 12 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The source's step in the proof of (ii): `2Δ² ≤ 1/6 < 3 − 2√2` at `Δ = 1/√12`. -/
theorem two_sq_Delta12_le : 2 * (1 / √(12 : ℝ)) ^ 2 ≤ 1 / 6 ∧ (1 / 6 : ℝ) < 3 - 2 * √2 := by
  refine ⟨by rw [Delta12_sq]; norm_num, ?_⟩
  linarith [sqrt_two_lt]

/-- Lemma 2 (i): `p = 1` is feasible, with the bound `M = 1`. -/
theorem lemma2i_hyps (ℓ : ℕ) (Δ : ℝ) :
    (1 : ℝ[X]).natDegree ≤ 2 * ℓ ∧ (1 : ℝ[X]).eval 0 = 1 ∧
      ∀ x ∈ setD Δ, |(1 : ℝ[X]).eval x| ≤ 1 := by
  refine ⟨by simp, by simp, fun x _ => by simp⟩

/-- Lemma 12: `p = 1` is bounded by `1` on `𝒟_Δ`, and `0 ∉ 𝒟_Δ` for `Δ > 0`. -/
theorem lemma12_hyps (ℓ : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (1 : ℝ[X]).natDegree ≤ 2 * ℓ ∧ (∀ x ∈ setD Δ, |(1 : ℝ[X]).eval x| ≤ 1) ∧ (0 : ℝ) ∉ setD Δ := by
  refine ⟨by simp, fun x _ => by simp, ?_⟩
  rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith

/-- Lemma 13 at both ends of its range. -/
theorem lemma13_hyps : (0 : ℝ) ≤ 3 - 2 * √2 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 3 - 2 * √2 := by
  refine ⟨?_, le_rfl, ?_⟩ <;> linarith [sqrt_two_lt]

/-! ### A `2 × 2` matrix -/

/-- `±1` on the one-qubit labels: `+1` on `|0⟩`, `−1` on `|1⟩`. -/
def zsign (x : Qubits 1) : ℝ :=
  if x 0 = 0 then 1 else -1

/-- `H = diag(1, −1)` on one qubit (Pauli `Z`). -/
def zdiag : Op 1 :=
  Matrix.diagonal fun x => (zsign x : ℂ)

theorem zsign_sq (x : Qubits 1) : zsign x * zsign x = 1 := by
  unfold zsign
  split_ifs <;> norm_num

theorem abs_zsign (x : Qubits 1) : |zsign x| = 1 := by
  unfold zsign
  split_ifs <;> norm_num

theorem zdiag_isHermitian : zdiag.IsHermitian := by
  rw [zdiag, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp

theorem zdiag_unitary : zdiag ∈ unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, zdiag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, zsign_sq, Complex.ofReal_one]

theorem zdiag_norm : ‖zdiag‖ ≤ 1 := by
  rw [zdiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_zsign]

theorem zsign_zero : zsign (fun _ => 0) = 1 := by simp [zsign]

theorem zsign_one : zsign (fun _ => 1) = -1 := by simp [zsign]

theorem realSpectrum_zdiag : realSpectrum zdiag = {1, -1} := by
  rw [zdiag, ADIABATIC.realSpectrum_diagonal]
  ext μ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    unfold zsign
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨fun _ => 0, zsign_zero⟩
    · exact ⟨fun _ => 1, zsign_one⟩

/-- `λ = 1` is an eigenvalue of `diag(1, −1)`, separated from the rest of the spectrum by `Δ = 2`. -/
theorem zdiag_gap : (1 : ℝ) ∈ realSpectrum zdiag ∧
    ∀ μ ∈ realSpectrum zdiag, μ ≠ 1 → (2 : ℝ) ≤ |μ - 1| := by
  rw [realSpectrum_zdiag]
  refine ⟨Or.inl rfl, ?_⟩
  rintro μ (rfl | h) hne
  · exact absurd rfl hne
  · rw [Set.mem_singleton_iff] at h
    subst h
    norm_num

/-- **The filter bound's hypotheses** hold for `diag(1, −1)`, `α = 1`, `λ = 1`, `Δ = 2`,
`Δ̃ = 1/√12 ≤ Δ/(2α) = 1`. -/
theorem filterBound_hyps :
    zdiag.IsHermitian ∧ (0 : ℝ) < 1 ∧ ‖zdiag‖ ≤ 1 ∧ (1 : ℝ) ∈ realSpectrum zdiag ∧
      (∀ μ ∈ realSpectrum zdiag, μ ≠ 1 → (2 : ℝ) ≤ |μ - 1|) ∧
      0 < 1 / √(12 : ℝ) ∧ 1 / √(12 : ℝ) ≤ 2 / (2 * 1) ∧ 1 / √(12 : ℝ) ≤ 1 / √12 := by
  refine ⟨zdiag_isHermitian, one_pos, zdiag_norm, zdiag_gap.1, zdiag_gap.2, Delta12_pos, ?_, le_rfl⟩
  rw [show (2 : ℝ) / (2 * 1) = 1 by norm_num]
  exact Delta12_lt_one.le

/-- **Theorem 3's hypotheses** hold together: `m = 0`, `s = 1`, `U_H = H = diag(1, −1)` as a
`(1, 0, 0)`-block-encoding of itself (GSLW Definition 44, item `BLOCKENC`), `α = 1`, `λ = 1`, `Δ = 2`
(also `Δ = 1`), and `ε = 1/2`. -/
theorem theorem3_hyps :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      zdiag.IsHermitian ∧ IsBlockEncoding 1 0 0 zdiag (trivialEnc zdiag) ∧
      (1 : ℝ) ∈ realSpectrum zdiag ∧ (∀ μ ∈ realSpectrum zdiag, μ ≠ 1 → (2 : ℝ) ≤ |μ - 1|) ∧
      (∀ μ ∈ realSpectrum zdiag, μ ≠ 1 → (1 : ℝ) ≤ |μ - 1|) := by
  refine ⟨one_pos, two_pos, by norm_num, le_rfl, zdiag_isHermitian,
    BLOCKENC.statement.2 1 zdiag zdiag_unitary, zdiag_gap.1, zdiag_gap.2, ?_⟩
  intro μ hμ hne
  linarith [zdiag_gap.2 μ hμ hne]

/-- `|0⟩` is in the `1`-eigenspace of `diag(1, −1)`. -/
theorem ket0_mem : (ket (fun _ => 0) : State 1) ∈ RIESZ.spectralSubspace zdiag (Set.Icc 1 1) := by
  refine Submodule.mem_iSup_of_mem (1 : ℝ) (Submodule.mem_iSup_of_mem (Set.left_mem_Icc.2 le_rfl) ?_)
  rw [RIESZ.mem_eigenspace_iff_mulVec]
  funext x
  by_cases hx : x = fun _ => 0
  · subst hx
    simp [zdiag, ket, Matrix.mulVec_diagonal, zsign_zero]
  · simp [zdiag, ket, Matrix.mulVec_diagonal, hx]

/-- `P_λ` fixes `|0⟩`, so `‖P_λ‖ ≥ 1`. -/
theorem one_le_norm_eigProj : 1 ≤ ‖eigProj zdiag 1‖ := by
  have hfix := ADIABATIC.bandProjection_apply_of_mem ket0_mem
  have hle := ADIABATIC.norm_op_apply_le (bandProjection zdiag 1 1) (ket (fun _ => 0) : State 1)
  rw [hfix] at hle
  have hn : ‖(ket (fun _ => 0) : State 1)‖ = 1 := by simp [ket]
  rw [hn, mul_one] at hle
  exact hle

/-- **The conclusion of Theorem 3 is not trivial**: for the example, no operator whose block is `0` is a
`(1, 1 + (1 + 0), 1/2)`-block-encoding of `P_λ`. -/
theorem theorem3_target_nontrivial (V : Op (1 + (1 + 0) + 1)) (hV : block V = 0) :
    ¬ IsBlockEncoding 1 (1 + (1 + 0)) (1 / 2) (eigProj zdiag 1) V := by
  rintro ⟨-, -, -, h⟩
  rw [hV, smul_zero, sub_zero] at h
  linarith [one_le_norm_eigProj]

end

end QCertBench.EIGFILTER.Sanity
