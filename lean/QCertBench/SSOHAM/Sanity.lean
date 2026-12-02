import QCertBench.SSOHAM.Statement
import QCertBench.LTQLSP.Sanity

/-!
# SSOHAM: checks of the statement, written before the freeze

These use no result of the proof. They show that the hypotheses of every claim of `Statement.lean` can hold
together, for every parameter range the claims cover:
* for every `n`, every `κ ≥ 1` and every `s ∈ [0, 1]`, `A = 1` satisfies both promises (`IsQLSPMatrix κ` and
  `IsPDQLSPMatrix κ`) with the unit vector `b = |0…0⟩`: `one_isPD`, `aFacts_hyps`, `generalFamily_hyps`,
  `posFamily_hyps`;
* an indefinite `A`: `κ = 1` and `A = Z = diag(1, −1)` (item `EIGFILTER`'s `zdiag`), with `b = |0⟩`:
  `indefinite_hyps`;
* for every `κ ≥ 1` and every `ε ∈ (0, 1)` the hypotheses of `Schedule` and `Grid`: `grid_hyps`.
-/

namespace QCertBench.SSOHAM.Sanity

open Matrix Set QCertBench.CIRCUIT
open QCertBench.SSOHAM
open QCertBench.LTQLSP (IsPDQLSPMatrix)
open QCertBench.QLSP (IsQLSPMatrix)
open QCertBench.EIGFILTER.Sanity (zdiag)

noncomputable section

theorem spectrum_one (n : ℕ) : spectrum ℝ (1 : Op n) = {1} :=
  spectrum.one_eq

/-- `A = 1` has every eigenvalue in `[1/κ, 1]` for every `κ ≥ 1`. -/
theorem one_isPD {n : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) : IsPDQLSPMatrix κ (1 : Op n) := by
  have hs : spectrum ℝ (1 : Op n) ⊆ Icc κ⁻¹ 1 := by
    rw [spectrum_one]
    intro μ hμ
    rw [mem_singleton_iff] at hμ
    subst hμ
    exact ⟨inv_le_one_of_one_le₀ hκ, le_rfl⟩
  exact ⟨⟨hκ, isHermitian_one, hs.trans fun μ hμ => Or.inr hμ⟩, hs⟩

/-- **`AFacts`' hypotheses** for every `n`, `κ ≥ 1`, `s ∈ [0, 1]`, with `A = 1`. -/
theorem aFacts_hyps {n : ℕ} {κ s : ℝ} (hκ : 1 ≤ κ) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsQLSPMatrix κ (1 : Op n) ∧ s ∈ Icc (0 : ℝ) 1 :=
  ⟨(one_isPD hκ).1, hs⟩

/-- **`GeneralFamily`'s hypotheses** for every `n` and `κ ≥ 1`, with `A = 1` and `b = |0…0⟩`. -/
theorem generalFamily_hyps {n : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) :
    IsQLSPMatrix κ (1 : Op n) ∧ ‖ket (0 : Qubits n)‖ = 1 :=
  ⟨(one_isPD hκ).1, norm_ket _⟩

/-- **`PosFamily`'s hypotheses** for every `n` and `κ ≥ 1`, with `A = 1` and `b = |0…0⟩`. -/
theorem posFamily_hyps {n : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) :
    IsPDQLSPMatrix κ (1 : Op n) ∧ ‖ket (0 : Qubits n)‖ = 1 :=
  ⟨one_isPD hκ, norm_ket _⟩

/-- **An indefinite `A`**: `κ = 1`, `A = Z`, `b = |0⟩` satisfy the hypotheses of `AFacts` and `GeneralFamily`. -/
theorem indefinite_hyps : IsQLSPMatrix 1 zdiag ∧ ‖ket (0 : Qubits 1)‖ = 1 :=
  LTQLSP.Sanity.h1Spectral_hyps

/-- **`Schedule`'s and `Grid`'s hypotheses** for every `κ ≥ 1` and `ε ∈ (0, 1)`. -/
theorem grid_hyps {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : ε ∈ Ioo (0 : ℝ) 1) : 1 ≤ κ ∧ 0 < ε :=
  ⟨hκ, hε.1⟩

end

end QCertBench.SSOHAM.Sanity
