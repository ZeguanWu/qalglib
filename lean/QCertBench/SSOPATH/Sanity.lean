import QCertBench.SSOPATH.Statement
import QCertBench.SSOHAM.Sanity

/-!
# SSOPATH: checks of the statement, written before the freeze

These use no result of the proof. They show that the hypotheses of both claims of `Statement.lean` can hold
together, for every parameter range the claims cover (item `SSOHAM`'s checks, reused):
* for every `n` and every `κ ≥ 1`, `A = 1` with `b = |0…0⟩` satisfies the hypotheses of `GeneralPath` and of
  `PosPath`: `generalPath_hyps`, `posPath_hyps`;
* an indefinite `A`: `κ = 1`, `A = Z = diag(1, −1)`, `b = |0⟩` satisfies those of `GeneralPath`:
  `indefinite_hyps`;
* the definitions are what they say on a simple case: the paths of the statement are SSOHAM's `xs` and `xpos`
  (`path_eq_xs`, `path_eq_xpos`), and `G` of the general family is `Z ⊗ 1 − X ⊗ A` with `−G` the `s`-coefficient
  of `A(s)` (`Amat_eq_sub`), `G` of the `A > 0` family is `−(A − 1)` (`Af_eq_sub`).
-/

namespace QCertBench.SSOPATH.Sanity

open Matrix Set QCertBench.CIRCUIT QCertBench.SSOHAM QCertBench.SSOPATH
open QCertBench.DENSITY (kron)
open QCertBench.LTQLSP (Af IsPDQLSPMatrix)
open QCertBench.QLSP (IsQLSPMatrix solState)

noncomputable section

/-- **`GeneralPath`'s hypotheses** for every `n` and `κ ≥ 1`, with `A = 1` and `b = |0…0⟩`. -/
theorem generalPath_hyps {n : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) :
    IsQLSPMatrix κ (1 : Op n) ∧ ‖ket (0 : Qubits n)‖ = 1 :=
  SSOHAM.Sanity.generalFamily_hyps hκ

/-- **`PosPath`'s hypotheses** for every `n` and `κ ≥ 1`, with `A = 1` and `b = |0…0⟩`. -/
theorem posPath_hyps {n : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) :
    IsPDQLSPMatrix κ (1 : Op n) ∧ ‖ket (0 : Qubits n)‖ = 1 :=
  SSOHAM.Sanity.posFamily_hyps hκ

/-- **An indefinite `A`**: `κ = 1`, `A = Z`, `b = |0⟩` satisfy the hypotheses of `GeneralPath`. -/
theorem indefinite_hyps : IsQLSPMatrix 1 EIGFILTER.Sanity.zdiag ∧ ‖ket (0 : Qubits 1)‖ = 1 :=
  SSOHAM.Sanity.indefinite_hyps

/-- The path of `GeneralPath` is SSOHAM's `|x(s)⟩` (Eq. (4)). -/
theorem path_eq_xs {n : ℕ} (A : Op n) (b : State n) (s : ℝ) : solState (Amat A s) (bbar b) = xs A b s :=
  rfl

/-- The path of `PosPath` is SSOHAM's `|x(s)⟩` for `A > 0` (p. 2, Eq. (36)). -/
theorem path_eq_xpos {n : ℕ} (A : Op n) (b : State n) (s : ℝ) : solState (Af A s) b = xpos A b s :=
  rfl

/-- `A(s) = Z ⊗ 1 + s(−G)` with `G = Z ⊗ 1 − X ⊗ A`: `−G` is the `s`-coefficient of `A(s)`. -/
theorem Amat_eq_sub {n : ℕ} (A : Op n) (s : ℝ) :
    Amat A s = kron (op1 PAULI.pauliZMat) (1 : Op n) + (s : ℂ) • -Gmat A := by
  rw [Amat, Gmat, neg_sub, smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

/-- `A(s) = 1 + s(−G)` with `G = 1 − A` for the `A > 0` family. -/
theorem Af_eq_sub {n : ℕ} (A : Op n) (s : ℝ) : Af A s = 1 + (s : ℂ) • -Gpos A := by
  rw [Af, Gpos, neg_sub, smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

end

end QCertBench.SSOPATH.Sanity
