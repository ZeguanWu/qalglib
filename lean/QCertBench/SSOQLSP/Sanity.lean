import QCertBench.SSOQLSP.Statement
import QCertBench.SSOHAM.Sanity

/-!
# SSOQLSP: checks of the statement, written before the freeze

These use no result of the proof. They show that the hypotheses of every claim of `Statement.lean` can hold together,
for every parameter range the claims cover:
* `ProgramFacts`: for every register size `N`, a one-step program (`H_1 = 0`, `τ_1 = 1`, start `|0…0⟩`), and a
  program of any length `q` with the same data: `programFacts_hyps`;
* `Steps` and the four algorithm claims: for every `n`, every `κ ≥ 1` and every `ε ∈ (0, 1)`, `A = 1` satisfies both
  promises (the QLSP promise and the `A > 0` promise) with the unit vector `b = |0…0⟩`: `algorithm_hyps`;
* an indefinite `A` for the general claims: `κ = 1`, `A = Z = diag(1, −1)`, `b = |0⟩`: `indefinite_hyps`;
* the order of choice (AGENTS.md §4): the schedule of every algorithm (`q` and the time bounds `τ_j`) is the same for
  all `A` and `b`, so it depends only on `κ` and `ε`: `schedule_only`.
-/

namespace QCertBench.SSOQLSP.Sanity

open Matrix QCertBench.CIRCUIT
open QCertBench.SSOQLSP
open QCertBench.LTQLSP (IsPDQLSPMatrix)
open QCertBench.QLSP (IsQLSPMatrix)
open QCertBench.EIGFILTER.Sanity (zdiag)

noncomputable section

/-- A program of any length `q` on `N` qubits: every Hamiltonian `0`, every time bound `1`, start `|0…0⟩`. -/
def zeroProg (N q : ℕ) : RMProg N :=
  ⟨q, fun _ => 0, fun _ => 1, ket 0⟩

/-- **`ProgramFacts`' hypotheses** for every `N` and every length `q` (`q = 1` is a one-step program). -/
theorem programFacts_hyps (N q : ℕ) :
    (∀ j ∈ Finset.Icc 1 (zeroProg N q).q,
      ((zeroProg N q).ham j).IsHermitian ∧ 0 < (zeroProg N q).tmax j) ∧
    ‖(zeroProg N q).init‖ = 1 :=
  ⟨fun _ _ => ⟨isHermitian_zero, one_pos⟩, norm_ket _⟩

/-- **The hypotheses of `Steps` and of the four algorithm claims** for every `n`, `κ ≥ 1` and `ε ∈ (0, 1)`, with
`A = 1` (both promises) and `b = |0…0⟩`. -/
theorem algorithm_hyps {n : ℕ} {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ κ ∧ IsQLSPMatrix κ (1 : Op n) ∧ IsPDQLSPMatrix κ (1 : Op n) ∧ ‖ket (0 : Qubits n)‖ = 1 ∧
      0 < ε ∧ ε < 1 :=
  ⟨hκ, (SSOHAM.Sanity.one_isPD hκ).1, SSOHAM.Sanity.one_isPD hκ, norm_ket _, hε.1, hε.2⟩

/-- **An indefinite `A`** for `Steps`, `Algorithm1` and `Algorithm2`: `κ = 1`, `A = Z`, `b = |0⟩`. -/
theorem indefinite_hyps : IsQLSPMatrix 1 zdiag ∧ ‖ket (0 : Qubits 1)‖ = 1 :=
  SSOHAM.Sanity.indefinite_hyps

/-- **The order of choice**: the number of steps and the time bounds of every algorithm do not depend on `A` and `b`
(they are functions of `κ` and `ε` only); `A` and `b` enter only through the Hamiltonians and the start. -/
theorem schedule_only {n : ℕ} (κ ε : ℝ) (A A' : Op n) (b b' : State n) :
    (alg1 κ ε A b).q = (alg1 κ ε A' b').q ∧ (alg1 κ ε A b).tmax = (alg1 κ ε A' b').tmax ∧
    (alg2 κ ε A b).q = (alg2 κ ε A' b').q ∧ (alg2 κ ε A b).tmax = (alg2 κ ε A' b').tmax ∧
    (alg1pos κ ε A b).q = (alg1pos κ ε A' b').q ∧ (alg1pos κ ε A b).tmax = (alg1pos κ ε A' b').tmax ∧
    (alg2pos κ ε A b).q = (alg2pos κ ε A' b').q ∧ (alg2pos κ ε A b).tmax = (alg2pos κ ε A' b').tmax :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end QCertBench.SSOQLSP.Sanity
