import QCertBench.VREG.Model
import QCertBench.LOCC.Defs

/-!
# UNIVRESOURCE: universal resources for MBQC and type II monotones (definitions)

Item `UNIVRESOURCE` (`items/UNIVRESOURCE/ITEM.md`), library block `univresource` (shared model of family MBRES).
This file only defines; `QCertBench.UNIVRESOURCE.Statement` states the item's claims. Every definition below is part
of the frozen statement.

## Sources

M. Van den Nest, W. Dür, A. Miyake, H. J. Briegel, *Fundamentals of universality in one-way quantum computation*,
arXiv:quant-ph/0702116v2 (`VDMB07`): §3.2, Eq. (2), Eq. (3) and Definition 1 (pp. 12–13); §5.1, Eqs. (8)–(9),
property (P1), Theorem 1 and Corollary 2 (pp. 19–20). Checked on rendered pages (2026-11-13). The block also lists
VMDB06 (p. 2) and VDVB07 (§II B, Eq. (9), p. 4), which state the same notions with other conventions (issue MBR-1).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Deterministic LOCC among single-qubit parties** (`Protocol`, `LOCCTransforms`; issue MBR-1: none of the sources
  defines LOCC). The register is VREG's `𝓗_V` (`VState V`) and every site `a : V` is a party. These are the
  conventions of item LOCC's bipartite model (`QCertBench.LOCC.Protocol`), with sites as the parties: a protocol is a
  finite tree; at each node one party measures its qubit with operators `M_j` satisfying `Σ_j M_j†M_j = I` (LOCC's
  `IsMeasurement`), acting as `M_j^a` (VREG's `onSite`), and there is one subtree per outcome; every party knows every
  earlier outcome; a local unitary is a one-outcome measurement. The protocol transforms `|ψ⟩` into `|φ⟩` when the
  unnormalized state at the end of every branch is a scalar multiple of `|φ⟩`. LOCC's bipartite `Protocol` is the
  two-party coarse-graining of this model: grouping the sites into `S` and `V ∖ S` (`bisplit`) maps every protocol
  here to one of LOCC's (the claim `Bridge`), so this is not a second LOCC model.
* **`|ψ⟩ ≥_LOCC |φ⟩`** (Eq. (3), `GeLOCC`): for an `N`-qubit `|ψ⟩` and an `n`-qubit `|φ⟩`, some injection
  `e : Fin n ↪ Fin N` (the output set `A = e(Fin n)`, qubit `i` of `|φ⟩` on qubit `e i`; the source leaves the order
  of `A` open) such that `|ψ⟩` can be transformed into `|φ⟩_A|0⟩_Ā` (`pad e φ`).
* **States and resources.** An `n`-qubit state is a unit vector of CIRCUIT's `State n` (`= VState (Fin n)`). A resource
  `Ψ = {|ψ_1⟩, |ψ_2⟩, …}` (Eq. (2)) is an indexed family `Ψ : ι → Σ N, State N`; that its members are states on at
  least one qubit is a hypothesis of the claims. Qubit numbers `n` are positive ("for every `n`", "all natural numbers
  `n`").
* **Functionals.** `E : ∀ n, State n → ℝ`, a real number for every vector (only its values on states matter); the
  suprema `E*` (Eq. (8), `supAll`) and `E(Ψ)` (Eq. (9), `supOn`) are taken in `EReal`, so `E* = ∞` is allowed.
-/

namespace QCertBench.UNIVRESOURCE

open Matrix QCertBench.CIRCUIT QCertBench.VREG

universe u

noncomputable section

/-! ## Deterministic LOCC among single-qubit parties (issue MBR-1) -/

/-- **A deterministic LOCC protocol on `𝓗_V`, every site a party** (item LOCC's conventions with the sites of `V` as
the parties; LOCC's bipartite `Protocol` is its two-party coarse-graining, `Bridge`): a finite tree.
`meas a k M next`: the party `a` measures its qubit with the operators `M j` (`j < k`) and the protocol continues
with `next j`; `done` ends the protocol. Every party knows every earlier outcome. -/
inductive Protocol (V : Type u) : Type u
  | done : Protocol V
  | meas (a : V) (k : ℕ) (M : Fin k → Matrix (Fin 2) (Fin 2) ℂ) (next : Fin k → Protocol V) : Protocol V

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Every measurement of the protocol satisfies the completeness relation `Σ_j M_j†M_j = I` (LOCC's
`IsMeasurement`). -/
def Protocol.Valid : Protocol V → Prop
  | .done => True
  | .meas _ _ M next => LOCC.IsMeasurement M ∧ ∀ j, (next j).Valid

/-- Started at the (unnormalized) vector `ψ`, every branch of the protocol ends at a scalar multiple of `φ`: the
branch of outcomes `j₁, j₂, …` applies `M_{j₁}^{a₁}` (VREG's `onSite`), then the next operator, and so on. -/
def Protocol.Ends : Protocol V → VState V → VState V → Prop
  | .done, ψ, φ => ∃ c : ℂ, ψ = c • φ
  | .meas a _ M next, ψ, φ => ∀ j, (next j).Ends (vact (onSite a (M j)) ψ) φ

/-- **`|ψ⟩` can be transformed into `|φ⟩` by LOCC with unit probability**, the sites being the parties: some valid
protocol ends in `|φ⟩` (up to a global phase) on every branch of positive probability. -/
def LOCCTransforms (ψ φ : VState V) : Prop :=
  ∃ P : Protocol V, P.Valid ∧ P.Ends ψ φ

/-- **The two-party coarse-graining of `𝓗_V`**: the coefficients of `|ψ⟩` in the product basis of
`𝓗_S ⊗ 𝓗_{V∖S}` (the sites of `S` for Alice, the others for Bob), the form of item LOCC's bipartite states. The label
`x` on `V` is `x_S` on `S` and `x_{V∖S}` on the rest (VREG's `splitEquiv S`). -/
def bisplit (S : Finset V) (ψ : VState V) : VQubits {a // a ∈ S} × VQubits {a // a ∉ S} → ℂ :=
  fun p => ψ fun a => if h : a ∈ S then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩

end

/-! ## `≥_LOCC` and universal resources (VDMB07 Eq. (3), Definition 1) -/

noncomputable section

/-- **`|φ⟩_A|0⟩_Ā`** on `N` qubits, for an `n`-qubit `|φ⟩` and `A = e(Fin n)`: qubit `i` of `|φ⟩` on qubit `e i`, the
other qubits in `|0⟩`. -/
def pad {n N : ℕ} (e : Fin n ↪ Fin N) (φ : State n) : State N :=
  WithLp.toLp 2 fun x => if ∀ j, (∀ i, e i ≠ j) → x j = 0 then φ (x ∘ e) else 0

/-- **`|ψ⟩ ≥_LOCC |φ⟩`** (VDMB07 Eq. (3)): for an `N`-qubit `|ψ⟩` and an `n`-qubit `|φ⟩`, there is a set `A` of `n`
qubits (`e : Fin n ↪ Fin N`) such that `|ψ⟩ → |φ⟩_A|0⟩_Ā` is possible by LOCC with unit probability. -/
def GeLOCC {N n : ℕ} (ψ : State N) (φ : State n) : Prop :=
  ∃ e : Fin n ↪ Fin N, LOCCTransforms (V := Fin N) ψ (pad e φ)

/-- **A universal resource** (VDMB07 Definition 1): for every `n` and every `n`-qubit state `|φ⟩` there is a resource
state `|ψ_i⟩ ∈ Ψ` with `|ψ_i⟩ ≥_LOCC |φ⟩`. -/
def IsUniversal {ι : Type*} (Ψ : ι → Σ N : ℕ, State N) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ φ : State n, ‖φ‖ = 1 → ∃ i, GeLOCC (Ψ i).2 φ

/-! ## Type II monotones (VDMB07 §5.1) -/

/-- **`E*`** (VDMB07 Eq. (8)): the supremum of `E` over all `n`-qubit states, for all `n`, in `EReal` (`E* = ∞` is
allowed). -/
def supAll (E : ∀ n : ℕ, State n → ℝ) : EReal :=
  ⨆ n : ℕ, ⨆ (_ : 1 ≤ n), ⨆ φ : {φ : State n // ‖φ‖ = 1}, ((E n φ.1 : ℝ) : EReal)

/-- **`E(Ψ)`** (VDMB07 Eq. (9)): the supremum of `E` over the states of the resource `Ψ`, in `EReal`. -/
def supOn (E : ∀ n : ℕ, State n → ℝ) {ι : Type*} (Ψ : ι → Σ N : ℕ, State N) : EReal :=
  ⨆ i, ((E (Ψ i).1 (Ψ i).2 : ℝ) : EReal)

/-- **A type II entanglement monotone** (VDMB07 property (P1)): `E(|ψ⟩) ≥ E(|φ⟩)` whenever `|ψ⟩ ≥_LOCC |φ⟩`, for every
`N`-qubit state `|ψ⟩` and `n`-qubit state `|φ⟩` (`N ≥ n` follows from `≥_LOCC`). -/
def IsTypeII (E : ∀ n : ℕ, State n → ℝ) : Prop :=
  ∀ (N n : ℕ) (ψ : State N) (φ : State n), 1 ≤ n → ‖ψ‖ = 1 → ‖φ‖ = 1 → GeLOCC ψ φ → E n φ ≤ E N ψ

end

end QCertBench.UNIVRESOURCE
