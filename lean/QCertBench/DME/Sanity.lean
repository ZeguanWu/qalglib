import QCertBench.DME.Statement
import QCertBench.DIAMOND.TraceNorm
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# DME: sanity checks

1. **The hypotheses can hold together**, for every parameter range the source covers: on every
   nonempty finite `A` and `B` there are states `ρ` on `A` and `σ` on `A × B` (`isDensity_single`,
   `isDensity_kronecker`), for every real `t` (positive or negative) and every `δ > 0`; and for any
   constant `C`, `n = ⌈Ct²/δ⌉` copies meet the threshold `Ct²/δ ≤ n` of `Theorem1`
   (`threshold_ceil`).
2. **The protocol uses its `n` copies one step at a time**: with no copies it is the identity
   (`lmr_zero`).
3. **The target is not met by doing nothing** (`target_far`): for `ρ = |0⟩⟨0|` on a qubit,
   `σ = |+⟩⟨+|` (with `B` one-dimensional) and `t = π`, `e^{−iρπ} = Z`, so the ideal output is
   `|−⟩⟨−|`, and `½‖(e^{−iρπ} ⊗ 𝟙)σ(e^{iρπ} ⊗ 𝟙) − σ‖₁ ≥ ½`. So `(7)` with `δ < ½` asks the protocol
   to move `σ`.
-/

namespace QCertBench.DME

open Matrix Complex QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DIAMOND QCertBench.DENSITY
  QCertBench.QDRIFT
open scoped Kronecker ComplexOrder

noncomputable section

/-- The pure state `|a⟩⟨a|` on any finite type is a state. -/
theorem isDensity_single {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    IsDensity (diagonal (Pi.single a (1 : ℂ))) := by
  refine ⟨?_, ?_⟩
  · refine posSemidef_diagonal_iff.2 fun i => ?_
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  · rw [trace_diagonal]
    simp

/-- A product of states is a state on `A × B`. -/
theorem isDensity_kronecker {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hρ : IsDensity ρ) (hτ : IsDensity τ) :
    IsDensity (ρ ⊗ₖ τ) :=
  ⟨hρ.1.kronecker hτ.1, by rw [trace_kronecker, hρ.2, hτ.2, one_mul]⟩

/-- The hypotheses of every claim hold together: states on every nonempty `A` and `A × B`. -/
theorem hypotheses {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] :
    ∃ (ρ : Matrix A A ℂ) (σ : Matrix (A × B) (A × B) ℂ), IsDensity ρ ∧ IsDensity σ :=
  ⟨_, _, isDensity_single (Classical.arbitrary A),
    isDensity_kronecker (isDensity_single (Classical.arbitrary A))
      (isDensity_single (Classical.arbitrary B))⟩

/-- For any constant `C`, `n = ⌈Ct²/δ⌉` meets the threshold of `Theorem1`. -/
theorem threshold_ceil (C t δ : ℝ) : C * t ^ 2 / δ ≤ (⌈C * t ^ 2 / δ⌉₊ : ℕ) :=
  Nat.le_ceil _

/-- With no copies the protocol is the identity. -/
theorem lmr_zero {A : Type} [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ) (t : ℝ) :
    lmr ρ t 0 = LinearMap.id :=
  rfl

/-- `ρ = |0⟩⟨0|` on a qubit. -/
def ket0 : Matrix (Fin 2) (Fin 2) ℂ := diagonal (Pi.single 0 1)

/-- `σ = |+⟩⟨+|` on a qubit, with a one-dimensional `B`. -/
def plusU : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ := Matrix.of fun _ _ => (1 / 2 : ℂ)

theorem isDensity_ket0 : IsDensity ket0 := isDensity_single 0

theorem isDensity_plusU : IsDensity plusU := by
  have h : plusU = vecMulVec (fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ))
      (star fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
    ext p q
    simp only [plusU, of_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    norm_num
  refine ⟨?_, ?_⟩
  · rw [h]
    exact posSemidef_vecMulVec_self_star _
  · simp [plusU, trace]

/-- `e^{−iρπ} = Z` for `ρ = |0⟩⟨0|`. -/
theorem expI_ket0 : expI ket0 (-Real.pi) = diagonal ![-1, 1] := by
  have h : (I * ((-Real.pi : ℝ) : ℂ)) • ket0 =
      diagonal fun i => (I * ((-Real.pi : ℝ) : ℂ)) * (Pi.single 0 1 : Fin 2 → ℂ) i := by
    rw [ket0, ← diagonal_smul]
    rfl
  rw [expI, h, exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  fin_cases i
  · show NormedSpace.exp (I * ((-Real.pi : ℝ) : ℂ) * (Pi.single 0 1 : Fin 2 → ℂ) 0) = (-1 : ℂ)
    rw [Pi.single_eq_same, mul_one, ← Complex.exp_eq_exp_ℂ,
      show I * ((-Real.pi : ℝ) : ℂ) = -(Real.pi * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  · show NormedSpace.exp (I * ((-Real.pi : ℝ) : ℂ) * (Pi.single 0 1 : Fin 2 → ℂ) 1) = (1 : ℂ)
    simp

/-- `e^{iρπ} = Z` for `ρ = |0⟩⟨0|`. -/
theorem expI_ket0' : expI ket0 Real.pi = diagonal ![-1, 1] := by
  have h : (I * ((Real.pi : ℝ) : ℂ)) • ket0 =
      diagonal fun i => (I * ((Real.pi : ℝ) : ℂ)) * (Pi.single 0 1 : Fin 2 → ℂ) i := by
    rw [ket0, ← diagonal_smul]
    rfl
  rw [expI, h, exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  fin_cases i
  · show NormedSpace.exp (I * ((Real.pi : ℝ) : ℂ) * (Pi.single 0 1 : Fin 2 → ℂ) 0) = (-1 : ℂ)
    rw [Pi.single_eq_same, mul_one, ← Complex.exp_eq_exp_ℂ,
      show I * ((Real.pi : ℝ) : ℂ) = Real.pi * I by ring, Complex.exp_pi_mul_I]
  · show NormedSpace.exp (I * ((Real.pi : ℝ) : ℂ) * (Pi.single 0 1 : Fin 2 → ℂ) 1) = (1 : ℂ)
    simp

/-- **The target is not met by doing nothing**: the ideal output for `ρ = |0⟩⟨0|`, `σ = |+⟩⟨+|`,
`t = π` is at trace distance at least `½` from `σ`. -/
theorem target_far :
    1 / 2 ≤ traceDist ((expI ket0 (-Real.pi) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * plusU *
      (expI ket0 Real.pi ⊗ₖ (1 : Matrix Unit Unit ℂ))) plusU := by
  rw [expI_ket0, expI_ket0', traceDist]
  have h := norm_apply_le_traceNorm
    ((diagonal ![(-1 : ℂ), 1] ⊗ₖ (1 : Matrix Unit Unit ℂ)) * plusU *
      (diagonal ![(-1 : ℂ), 1] ⊗ₖ (1 : Matrix Unit Unit ℂ)) - plusU) (0, ()) (1, ())
  have he : ((diagonal ![(-1 : ℂ), 1] ⊗ₖ (1 : Matrix Unit Unit ℂ)) * plusU *
      (diagonal ![(-1 : ℂ), 1] ⊗ₖ (1 : Matrix Unit Unit ℂ)) - plusU) (0, ()) (1, ()) = -1 := by
    simp [plusU, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      diagonal_apply]
    norm_num
  rw [he, norm_neg, norm_one] at h
  linarith

end

end QCertBench.DME
