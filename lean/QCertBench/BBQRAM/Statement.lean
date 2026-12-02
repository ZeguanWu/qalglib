import QCertBench.BBQRAM.Model

/-!
# BBQRAM: the statement

Item `BBQRAM` (`items/BBQRAM/ITEM.md`), library block `bbqram`. Source: Giovannetti, Lloyd, Maccone,
*Quantum random access memory*, arXiv:0708.1879v2 (`GLM08`): Eq. (1), pp. 1–3. The model and its
reading choices are in `QCertBench.BBQRAM.Model`.

The letter has no theorem. Its mathematical content is a construction with what it does, and the
counts that follow from it. These are the claims below:
* `EncodingU`, `Unitary`: `U` is p. 3's encoding transformation, and every program is unitary;
* `QramMap`: Eq. (1), on every basis state and on every superposition of addresses;
* `Steps`, `Routing`: the run of p. 2–3 on each branch, step by step, and where the switches route
  each signal;
* `RoutedState`: p. 3's state after the address qubits went in;
* `ActiveSwitches`: "Only `log N` trits have been involved in the memory call" (p. 3), exactly `n`;
* `Entangle`: "for a query with a superposition of `r` memory cells, it is necessary to entangle
  only `O(r log N)` qutrits" (p. 3), as: no qutrit off the `r` routes ever leaves `|wait⟩`;
* `Conventional`: the conventional qRAM of p. 2 also gives Eq. (1), its state is p. 2's, and it
  activates all `N - 1` switches;
* `QueryInterface`: the call is the query model's data oracle (the library's edge to `query`).

Not claimed (rule 5 or scope; `ITEM.md`): the fidelity and noise statements (`O(1 − ε log N)`,
the factor `2^{-k}`, the error-rate threshold `2^{-n}`), the `O(log² N)` two-body interactions,
energy and running time, `d`-dimensional arrays (`O(N^{1/d})`), the "write" operation, a quantum
memory array, the classical bucket brigade's reset by the bus, and the optical implementation.
-/

namespace QCertBench.BBQRAM

open QCertBench.CIRCUIT (Qubits toNat State act)

/-! ## The claims -/

/-- **The encoding transformation** (p. 3). `U|q⟩|wait⟩ = |f⟩|left⟩` for `q = 0` and `|f⟩|right⟩` for
`q = 1`, and `U` is an involution of the labels, so its matrix is unitary with `U† = U`, and
`U†|f⟩|left⟩ = |0⟩|wait⟩`, `U†|f⟩|right⟩ = |1⟩|wait⟩` as printed. -/
def EncodingU : Prop :=
  ∀ f : Fin 2,
    uLocal f (0, Trit.wait) = (f, Trit.left) ∧ uLocal f (1, Trit.wait) = (f, Trit.right) ∧
    uLocal f (f, Trit.left) = (0, Trit.wait) ∧ uLocal f (f, Trit.right) = (1, Trit.wait) ∧
    Function.Involutive (uLocal f)

/-- **Every program is unitary**, each step included (one-step lists). -/
def Unitary : Prop :=
  ∀ (n w : ℕ) (f : Fin 2) (D : ℕ → Qubits w) (P : List Step),
    progOp (n := n) f D P ∈ Matrix.unitaryGroup (Config n w) ℂ

/-- **Eq. (1)** (p. 1): `∑_j ψ_j |j⟩_a ↦ ∑_j ψ_j |j⟩_a |D_j⟩_d`, with the data register starting in
`|0⟩` (p. 3: "a bus photon (initially in the state `|0⟩`)") and every switch waiting before and
after (p. 3: the graph "is restored to its initial state of all qutrits in the `|wait⟩` state").
The first part is the same on every basis state with any data `x`: `|j⟩|x⟩ ↦ |j⟩|x ⊕ D_j⟩`. The
cell of the address `a` is `j = toNat a`. -/
def QramMap : Prop :=
  ∀ (n w : ℕ) (f : Fin 2) (D : ℕ → Qubits w),
    (∀ (a : Qubits n) (x : Qubits w),
      cact (progOp f D (bbProgram n)) (cket ⟨a, allWait, x⟩) =
        cket ⟨a, allWait, x + D (toNat a)⟩) ∧
    ∀ ψ : Qubits n → ℂ,
      cact (progOp f D (bbProgram n)) (∑ a, ψ a • cket ⟨a, allWait, 0⟩) =
        ∑ a, ψ a • cket ⟨a, allWait, D (toNat a)⟩

/-- **The run on each branch** (pp. 2–3), for the address `a` and data `x`. Before `load k` the
address register holds `|f⟩` on its first `k` wires and the route of `a` is set down to level `k`;
`load k` stores bit `a k` at level `k`. The bus adds `D_{toNat a}` to the data. `unload k` undoes
`load k`. The first state is `⟨a, allWait, x⟩`. -/
def Steps : Prop :=
  ∀ (n w : ℕ) (f : Fin 2) (D : ℕ → Qubits w) (a : Qubits n) (x : Qubits w),
    (∀ k < n, (Step.load k).fn f D (⟨absorbed a f k, carvedUpTo a k, x⟩ : Config n w) =
        ⟨absorbed a f (k + 1), carvedUpTo a (k + 1), x⟩) ∧
    Step.bus.fn f D (⟨absorbed a f n, carvedUpTo a n, x⟩ : Config n w) =
        ⟨absorbed a f n, carvedUpTo a n, x + D (toNat a)⟩ ∧
    (∀ k < n, (Step.unload k).fn f D (⟨absorbed a f (k + 1), carvedUpTo a (k + 1), x⟩ : Config n w) =
        ⟨absorbed a f k, carvedUpTo a k, x⟩) ∧
    absorbed a f 0 = a ∧ carvedUpTo a 0 = allWait ∧ absorbed a f n = fun _ => f

/-- **Routing** (p. 2: "Depending on the value of the first node, it will be deviated left or right
and will meet one of the two nodes on the second level of the graph (both of which are in a `wait`
state)"). When the route of `a` is set down to level `m`, a signal from the root follows the route
of `a` through every level `k ≤ m`, and, for `m < n`, it stops at level `m`: the waiting node there
is the first one it meets, which is where `load m` applies `U`. For `m = n` it reaches the cell of
`a` (`prefixOf a n _ = a`). -/
def Routing : Prop :=
  ∀ (n : ℕ) (a : Qubits n) (m : ℕ) (hm : m ≤ n),
    (∀ (k : ℕ) (hk : k ≤ m), route (carvedUpTo a m) k = some (prefixOf a k (hk.trans hm))) ∧
    (m < n → route (carvedUpTo a m) (m + 1) = none) ∧
    prefixOf a n le_rfl = a

/-- **The routed state** (p. 3: "the state of the device is of the type
`∑_j ψ_j |j₀⟩_{t₀}|j₁⟩_{t₁(j₀)} ⋯ |j_{n-1}⟩_{t_{n-1}(j_{n-2})} ⊗_{ℓ_j} |wait⟩_{t_{ℓ_j}}`"): after the
`n` loads, the address qubits are all `|f⟩`, the route of each address is set along it, and every
other qutrit waits. -/
def RoutedState : Prop :=
  ∀ (n w : ℕ) (f : Fin 2) (D : ℕ → Qubits w) (x : Qubits w) (ψ : Qubits n → ℂ),
    cact (progOp f D ((List.range n).map Step.load)) (∑ a, ψ a • cket ⟨a, allWait, x⟩) =
      ∑ a, ψ a • cket ⟨fun _ => f, carvedUpTo a n, x⟩

/-- **Active switches** (p. 3: "Only `log N` trits have been involved in the memory call"; "in each
branch of the superposition only `log N` qutrits are not in the passive `|wait⟩` state"). On every
branch, the qutrits that ever leave `wait` are those on the route of the address, `n = log₂ N` of
them. -/
def ActiveSwitches : Prop :=
  ∀ (n w : ℕ) (f : Fin 2) (D : ℕ → Qubits w) (a : Qubits n) (x : Qubits w),
    active f D (bbProgram n) (⟨a, allWait, x⟩ : Config n w) = Finset.univ.image (pathNode a) ∧
    (Finset.univ.image (pathNode a)).card = n

/-- **Superpositions of `r` cells** (p. 3: "for a query with a superposition of `r` memory cells, it
is necessary to entangle only `O(r log N)` qutrits"). Start from any state whose addresses lie in a
set `S` of `r` addresses, with every switch waiting. At every time of the call, every basis label
with a nonzero amplitude has all its non-waiting qutrits on the routes of `S`, a set of at most
`r n` nodes; every other qutrit is `|wait⟩` in every branch. -/
def Entangle : Prop :=
  ∀ (n w : ℕ) (f : Fin 2) (D : ℕ → Qubits w) (S : Finset (Qubits n)) (φ : Space n w),
    (∀ c, φ c ≠ 0 → c.tree = allWait ∧ c.addr ∈ S) →
    (∀ (m : ℕ) (c : Config n w), cact (progOp f D ((bbProgram n).take m)) φ c ≠ 0 →
      nonWait c.tree ⊆ S.biUnion fun a => Finset.univ.image (pathNode a)) ∧
    (S.biUnion fun a => Finset.univ.image (pathNode a)).card ≤ S.card * n

/-- **The conventional qRAM** (p. 2). It is also a qRAM (Eq. (1) on every basis state); after the
address bits have set their levels, the state is p. 2's
`∑_j ψ_j |j₀ ⋯ j_{n-1}⟩_a ⊗ |j₀⟩_{s₀}|j₁⟩_{s₁}^{⊗2} ⋯ |j_{n-1}⟩_{s_{n-1}}^{⊗2^{n-1}}`; and on every
branch every one of the `N - 1` switches is active ("the address qubits are in general entangled
with `O(N)` switches"; abstract: "instead of the `N` used in conventional … designs"). -/
def Conventional : Prop :=
  ∀ (n w : ℕ) (f : Fin 2) (D : ℕ → Qubits w),
    (∀ (a : Qubits n) (x : Qubits w),
      cact (progOp f D (fanProgram n)) (cket ⟨a, allWait, x⟩) =
        cket ⟨a, allWait, x + D (toNat a)⟩) ∧
    (∀ (x : Qubits w) (ψ : Qubits n → ℂ),
      cact (progOp f D ((List.range n).map Step.fan)) (∑ a, ψ a • cket ⟨a, allWait, x⟩) =
        ∑ a, ψ a • cket ⟨a, fanned a, x⟩) ∧
    (∀ (a : Qubits n) (x : Qubits w),
      active f D (fanProgram n) (⟨a, allWait, x⟩ : Config n w) = Finset.univ) ∧
    Fintype.card (Node n) = 2 ^ n - 1

/-- **The call is a query** (the library's edge `bbqram → query`: "A qRAM call is a query to
classical … memory in superposition"). With every switch waiting, the bucket-brigade call acts on
the address and data registers as item QROM's `wordOracle D` (`|j⟩|x⟩ ↦ |j⟩|x ⊕ D_j⟩`, the query
model's `bitOracle` for `w = 1`), and `embedWait` keeps norms. -/
def QueryInterface : Prop :=
  ∀ (n w : ℕ) (f : Fin 2) (D : ℕ → Qubits w) (φ : State (n + w)),
    ‖embedWait φ‖ = ‖φ‖ ∧
    cact (progOp f D (bbProgram n)) (embedWait φ) = embedWait (act (QROM.wordOracle D) φ)

/-- The statement of item `BBQRAM`. -/
def Statement : Prop :=
  EncodingU ∧ Unitary ∧ QramMap ∧ Steps ∧ Routing ∧ RoutedState ∧ ActiveSwitches ∧ Entangle ∧
    Conventional ∧ QueryInterface

end QCertBench.BBQRAM
