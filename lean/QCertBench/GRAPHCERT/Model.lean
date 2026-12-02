import QCertBench.GRAPHBASIS.Main
import QCertBench.DENSITY.Model

/-!
# GRAPHCERT: certifying a graph state by random stabilizer tests (model)

Item `GRAPHCERT` (`items/GRAPHCERT/ITEM.md`), library block `graphcert` (family GRAPHSTATE, optional).
This file only defines; `QCertBench.GRAPHCERT.Statement` states the claims. Both files are frozen.

## Source

D. Markham, A. Krause, arXiv:1801.05057**v1** (library source `MK18`): the protocol, Eqs. (1)–(9)
(pp. 1–2), and the Appendix, Eqs. (18)–(19) (p. 6).

## Model (each point is a reading choice in `ITEM.md`)

* **One system** is CIRCUIT's register of `n` qubits (`Qubits n`, operators `Op n`). The graph
  state is GRAPHSTATE's `|G⟩` on the wires `e : V ≃ Fin n` (`gState`), `P_G = |G⟩⟨G|` is DENSITY's
  `ketbra` (`gProj`), and the stabilizer `𝒮` is GRAPHSTATE's `graphStabilizer G e`, a finite
  subgroup of PAULI's `U(2ⁿ)` with `|𝒮| = 2^{|V|}`, here as a `Finset` (`stabFin`).
* **The `M` systems** form the register `Reg n M = Fin M → Qubits n` (one label per copy); the
  source's state `ρ` is any matrix on it (a density operator where the claims say so). `piTensor A`
  is `⊗ᵢ Aᵢ`, one operator per copy.
* **A key** `k = {r, t}` is a kept copy `r : Fin M` and a stabilizer `t i ∈ 𝒮` for every `i ≠ r`;
  the uniform choice of keys is the average over all `M · |𝒮|^{M−1}` keys.
* **The accepting test** of Eq. (4): `M^{r,t}_accept = ⊗_{i≠r} (S_{t_i} + I)/2 ⊗ I_r`
  (`acceptOp`); `(S + I)/2` is the projector onto the `+1` eigenspace of `S` (CIRCUIT's two-outcome
  projective measurement), and the tests on different copies commute.
* **The output** for key `k` (`outKey`) is the state of copy `r` and the classical flag, with the
  flag as a qubit (`|ACC⟩ = |0⟩`, `|REJ⟩ = |1⟩`): `ρ^k = Tr_{r^c}(Mρ) ⊗ |ACC⟩⟨ACC| +
  Tr_{r^c}((I − M)ρ) ⊗ |REJ⟩⟨REJ|` with `M = M^{r,t}_accept`, the accept branch unnormalized
  (Eq. (6)'s `Tr_{r^c}(M ρ)` without its normalization; issue GS-10). `Tr_{r^c}` is `keepTrace r`.
  `ρ_out = (1/|K|) ∑_k ρ^k` (`outAvg`, Eq. (3)); `P_fail = (I − |G⟩⟨G|) ⊗ |ACC⟩⟨ACC|` (`pFail`).
* `Q` (Eq. (8), second line) is `qOp`.
-/

namespace QCertBench.GRAPHCERT

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY
open scoped Kronecker

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {n M : ℕ}

/-! ## The `M` systems -/

/-- The register of `M` systems of `n` qubits: one `n`-qubit label per copy. -/
abbrev Reg (n M : ℕ) : Type := Fin M → Qubits n

/-- Operators on the `M` systems. -/
abbrev ROp (n M : ℕ) : Type := Matrix (Reg n M) (Reg n M) ℂ

/-- `⊗ᵢ Aᵢ`: one operator per copy; entry `(x, y)` is `∏ᵢ (Aᵢ)_{xᵢ yᵢ}`. -/
def piTensor (A : Fin M → Op n) : ROp n M :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- The label of all `M` copies made of the label `a` of copy `r` and the labels `z` of the
others. -/
def insertAt (r : Fin M) (a : Qubits n) (z : {i // i ≠ r} → Qubits n) : Reg n M :=
  fun i => if h : i = r then a else z ⟨i, h⟩

/-- `Tr_{r^c}`: the partial trace over every copy but `r`. -/
def keepTrace (r : Fin M) (X : ROp n M) : Op n :=
  Matrix.of fun a b => ∑ z : {i // i ≠ r} → Qubits n, X (insertAt r a z) (insertAt r b z)

/-! ## The graph state -/

/-- `|G⟩` on the wires `e`. -/
def gState (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) : State n :=
  relabel e (graphState G)

/-- `P_G = |G⟩⟨G|`. -/
def gProj (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) : Op n :=
  ketbra (gState G e)

/-- The stabilizer `𝒮` of `|G⟩` on the wires `e`, as a finite set (GRAPHSTATE's
`graphStabilizer`, finite with `2^{|V|}` elements). -/
def stabFin (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) : Finset (UOp n) :=
  (graphStabilizer_finite e (graphStabilizer_card G e)).toFinset

/-! ## The protocol -/

/-- Eq. (4): `M^{r,t}_accept = ⊗_{i≠r} (S_{t_i} + I)/2 ⊗ I_r`. -/
def acceptOp (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (r : Fin M)
    (t : {i // i ≠ r} → stabFin G e) : ROp n M :=
  piTensor fun i => if h : i = r then 1 else (1 / 2 : ℂ) • (((t ⟨i, h⟩ : UOp n) : Op n) + 1)

/-- `|ACC⟩⟨ACC|` on the flag qubit (`|ACC⟩ = |0⟩`). -/
def accProj : Op 1 := ketbra (EuclideanSpace.single (fun _ => 0) 1)

/-- `|REJ⟩⟨REJ|` on the flag qubit (`|REJ⟩ = |1⟩`). -/
def rejProj : Op 1 := ketbra (EuclideanSpace.single (fun _ => 1) 1)

/-- The output `ρ^k` of copy `r` and the flag for the key `k = {r, t}`:
`Tr_{r^c}(Mρ) ⊗ |ACC⟩⟨ACC| + Tr_{r^c}((I − M)ρ) ⊗ |REJ⟩⟨REJ|`, `M = M^{r,t}_accept`. -/
def outKey (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (ρ : ROp n M) (r : Fin M)
    (t : {i // i ≠ r} → stabFin G e) : Matrix (Qubits n × Qubits 1) (Qubits n × Qubits 1) ℂ :=
  keepTrace r (acceptOp G e r t * ρ) ⊗ₖ accProj + keepTrace r ((1 - acceptOp G e r t) * ρ) ⊗ₖ rejProj

/-- Eq. (3): `ρ_out = (1/|K|) ∑_k ρ^k`, over the `|K| = M · |𝒮|^{M−1}` keys. -/
def outAvg (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (ρ : ROp n M) :
    Matrix (Qubits n × Qubits 1) (Qubits n × Qubits 1) ℂ :=
  ((M : ℂ) * ((stabFin G e).card : ℂ) ^ (M - 1))⁻¹ •
    ∑ r : Fin M, ∑ t : {i // i ≠ r} → stabFin G e, outKey G e ρ r t

/-- `P_fail = (I − |G⟩⟨G|) ⊗ |ACC⟩⟨ACC|`. -/
def pFail (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    Matrix (Qubits n × Qubits 1) (Qubits n × Qubits 1) ℂ :=
  (1 - gProj G e) ⊗ₖ accProj

/-- Eq. (8), second line: `Q = ∑_r ⊗_{i≠r} (I + |G⟩⟨G|)/2 ⊗ (I_r − |G⟩⟨G|)`. -/
def qOp (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (M : ℕ) : ROp n M :=
  ∑ r : Fin M, piTensor fun i => if i = r then 1 - gProj G e else (1 / 2 : ℂ) • (1 + gProj G e)

/-- The appendix's product eigenvectors, as projectors: for `b : Fin M → Bool`, copy `i` is
projected onto `|G⟩` if `b i = false` and onto its orthogonal complement (`|G'⟩`) if
`b i = true`. -/
def eigProj (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (b : Fin M → Bool) :
    ROp n M :=
  piTensor fun i => if b i then 1 - gProj G e else gProj G e

/-- The appendix's eigenvalue `k/2^{k−1}` for `k` copies of `|G'⟩` (and `0` for `k = 0`). -/
def eigVal (k : ℕ) : ℝ :=
  (k : ℝ) / 2 ^ (k - 1)

end

end QCertBench.GRAPHCERT
