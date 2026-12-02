import QCertBench.AQFT.Defs

/-!
# AQFT: the block's operator-norm error and cost (the item's derivation, not counted)

Item `AQFT` (`items/AQFT/ITEM.md`), library block `aqft`. The block states, beyond what
`QCertBench.AQFT.Statement` takes from Coppersmith and Barenco et al.:

> Each deleted gate satisfies `‖I − CP_d‖ = |e^{iπ/2^d} − 1| ≤ π/2^d`. Summing over deleted gates
> gives `‖F̃ − F‖ ≤ π ∑_{d=m}^{n-1} (n − d) 2^{-d} ≤ 2πn2^{-m}`, so `m = O(log(n/ε))` yields error
> `ε` with `O(n log(n/ε))` gates.

No source proves these sentences (AGENTS.md rule 5; issue AQFT-1 in `ITEM.md`):
* R. de Wolf, arXiv:1907.09415v6 (`dW`), §4.5 last paragraph (p. 33): "Intuitively, the overall
  error caused by these omissions will be small (Exercise 4 asks you to make this precise)"; Ch. 4
  Exercise 4 (a)–(f) (p. 35) asks for the distances, with hints for (e) and (f) only (p. 203).
* R. Cleve, J. Watrous, arXiv:quant-ph/0006004v1 (`CW`), §1 (p. 2): Coppersmith "showed that such
  approximations can be computed by circuits of size `O(n log(n/ε))`", read as unitaries "whose
  distance from the QFT (in the operator norm induced by Euclidean distance) is bounded by `ε`".
  Coppersmith's own bound is entrywise (`Statement.Entrywise`); CW give no proof.

So this file states them, and `QCertBench.AQFT.Main` proves them (`derived : Derived`) as the
item's derivation from item HYBRID's accepted LL Eq. (1.68), not as a source theorem. They are not
part of `Statement`. The norm is Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`), item HYBRID's;
it is de Wolf's `max_{‖v‖=1} ‖Av‖` (Exercise 4) and CW's "operator norm induced by Euclidean
distance".
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **Block `aqft`, sentence 2; dW Ex. 4 (a)–(c).** Each gate that the approximate circuit deletes
from item QFT's circuit is a controlled phase `CP_d` between qubits at distance `d ≥ m`, and as an
`n`-qubit operator `‖I − CP_d‖ = |e^{iπ/2^d} − 1| ≤ π/2^d`. -/
def PerGate : Prop :=
  ∀ n m : ℕ, ∀ i ∈ qftCircuit n, keep m i = false →
    ∃ d : ℕ, m ≤ d ∧ 1 ≤ d ∧ d < n ∧
      ctrlPhaseAngle i.gate = some (Real.pi / 2 ^ d) ∧
      ‖(1 : Op n) - i.eval (fun _ g => g.mat)‖ =
        ‖Complex.exp (((Real.pi / 2 ^ d : ℝ) : ℂ) * Complex.I) - 1‖ ∧
      ‖Complex.exp (((Real.pi / 2 ^ d : ℝ) : ℂ) * Complex.I) - 1‖ ≤ Real.pi / 2 ^ d

/-- **Block `aqft`, sentence 3; library family target "also with an arbitrary reference system".**
`‖F̃ − F‖ ≤ π ∑_{d=m}^{n-1} (n − d) 2^{-d} ≤ 2πn2^{-m}`, for the approximate circuit against
`F_{2^n}`; the same bound holds when both circuits run on the wires `f` of any larger register
(the other wires being a reference system). -/
def TotalError : Prop :=
  ∀ n m : ℕ,
    ‖Circuit.eval (fun _ g => g.mat) (aqftCircuit n m) - qftOp n‖ ≤
        Real.pi * ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d ∧
      Real.pi * ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d ≤ 2 * Real.pi * n / 2 ^ m ∧
      ∀ (N : ℕ) (f : Fin n ↪ Fin N),
        ‖Circuit.eval (fun _ g => g.mat) ((aqftCircuit n m).mapWires f) -
            Circuit.eval (fun _ g => g.mat) ((qftCircuit n).mapWires f)‖ ≤
          Real.pi * ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d

/-- **Block `aqft`, sentence 3 ("so"); CW §1; dW §4.5.** With an explicit constant `C`, chosen
first: for every `n ≥ 1` and every `0 < ε ≤ 1` some cutoff `m ≤ C log₂(2n/ε)` gives an
approximate circuit within operator-norm distance `ε` of `F_{2^n}` with at most
`C n log₂(2n/ε)` gates. -/
def Cost : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ m : ℕ, (m : ℝ) ≤ C * Real.logb 2 (2 * n / ε) ∧
      ‖Circuit.eval (fun _ g => g.mat) (aqftCircuit n m) - qftOp n‖ ≤ ε ∧
      (Circuit.size (aqftCircuit n m) : ℝ) ≤ C * n * Real.logb 2 (2 * n / ε)

/-- The block's sentences that no source proves, as the item's derivation (not counted). -/
def Derived : Prop :=
  PerGate ∧ TotalError ∧ Cost

end

end QCertBench.AQFT
