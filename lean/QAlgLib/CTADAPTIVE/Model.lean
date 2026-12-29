import QAlgLib.CTMODEL.Statement
import QAlgLib.DIAMOND.Model
import QAlgLib.PAULI.Model

/-!
# CTADAPTIVE: adaptive Clifford+T circuits, Clifford circuits with Pauli postselection (definitions)

Item `CTADAPTIVE` (`items/CTADAPTIVE/ITEM.md`), library block `ctadaptive` (wave 12), family `USYN`:
the model of the family's lower bound and its first reduction. This file only defines;
`QAlgLib.CTADAPTIVE.Statement` states the claims. Items `GKWCOUNT` and `GKWLOWER` build on this
file, so every definition below is part of the frozen statement.

## Source (formulas checked on rendered pages on 2026-12-08)

D. Gosset, R. Kothari, K. Wu, *Quantum state preparation with optimal T-count*, arXiv:2411.04790v3
(registry key `arxiv:2411.04790`, library label `GKW24`), §4.

* **Adaptive Clifford+T circuits** (p. 20): "a quantum computation `𝒜` with an `n`-qubit input
  register as well as an `a`-qubit ancilla register that is initialized in the all-zero state. The
  computation proceeds via a sequence of Clifford gates, T gates, and single-qubit measurements in
  the computational basis. These operations may act on any of the `n + a` qubits. Moreover, each
  Clifford or T gate may be classically controlled on the outcomes of measurements that have occurred
  previously." Footnote 27: "For maximum generality, we do not assume that the number of single-qubit
  measurements is bounded."
* **Branches** (pp. 20–21): `r ∈ {0,1}*` is the string of outcomes in order, `K_r` "describes the
  corresponding sequence of T gates, Clifford gates, and single-qubit projectors `|r_i⟩⟨r_i|`", and
  `𝒯_r` is "the number of T gates used by the circuit, conditioned on measurement outcome `r`".
  Eqs. (49)–(53).
* **`I ⊗ 𝒜`** (p. 21): "the first register can have any number of qubits `n' ≥ 0` and the second
  register is `n` qubits (in particular, `𝒜'` is just `𝒜` applied to the second register)".
* **Error** (pp. 21–22): Eqs. (55), (57), (58).
* **Pauli postselection** (p. 23), Definition 4.4, Eqs. (59)–(60); Definition 4.9 (p. 26).

## Model (each point is a reading choice listed in `items/CTADAPTIVE/ITEM.md`)

* **Registers, states, gates on wires** are item `CIRCUIT`'s; the gates of an adaptive circuit are
  item `CTMODEL`'s letters `H`, `S`, `T`, `CNOT` on any wires, in finite programs `Program (n + a)`.
  The input is on the first `n` wires, the ancillas are on the last `a`.
* **Unbounded and adaptive.** An adaptive circuit is a function of the outcomes seen so far: which
  finite program to run next, and then which qubit to measure, or to stop. Nothing bounds the number
  of measurements, so there can be infinitely many branches and infinite runs.
* **One word per branch.** `branch r` lists the gates and projectors of the branch `r`, and both
  `K_r` (`kraus`) and `𝒯_r` (`branchT`) are computed from this one list. The branches are read off the
  instructions of the circuit: `r` is a branch if the circuit stops after exactly the outcomes `r`,
  also when these outcomes have probability zero on every input. A string `r` that is not a branch
  has `K_r = 0` and `𝒯_r = 0`, so every sum and supremum runs over all of `{0,1}*`, as printed.
* **A channel.** The source calls `𝒜` a quantum channel and `p_r(ρ)` "a distribution" (p. 23). With
  unbounded circuits this is a condition: the computation ends with probability one on every input
  (`Halts`). Every claim assumes it.
* **Expected T-counts** lie in `[0, ∞]`, since the sums (52), (53) may diverge.
* **The diamond norm** is item `DIAMOND`'s `‖Φ‖_⋄ = max_{‖X‖₁ ≤ 1} ‖(Φ ⊗ id)(X)‖₁`, with no factor
  `½`, and (58) is read as printed.
* **Clifford circuits with Pauli postselection** are lists of steps, each an element of item
  `PAULI`'s Clifford group on the whole register (so with any global phase) or a postselection onto
  the `+1` eigenspace of a Hermitian Pauli operator `± P'`. The source defines the postselected state
  "arbitrarily if `(I + P)|φ⟩` becomes zero"; here it is then the zero vector. The steps after it keep
  it zero, so a run that ends in a unit vector never met this case.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.DIAMOND
open QAlgLib.PAULI (PauliIndex pauliString UOp cliffordGroup)
open scoped ENNReal

noncomputable section

variable {n a N t : ℕ}

/-! ## Adaptive Clifford+T circuits -/

/-- **An adaptive Clifford+T circuit** (GKW24 p. 20) with `n` input qubits and `a` ancillas. After
the measurement outcomes `r` (first outcome first) it runs the Clifford+T program `gates r`; then
`next r = some q` measures qubit `q` in the computational basis, and `next r = none` ends the
computation. -/
structure AdaptiveCircuit (n a : ℕ) where
  /-- The gates run after the outcomes seen so far. -/
  gates : List (Fin 2) → Program (n + a)
  /-- The qubit measured after these gates, or `none` to stop. -/
  next : List (Fin 2) → Option (Fin (n + a))

/-- One step of a branch: a Clifford+T gate, or the projector of a measurement outcome. -/
inductive Step (N : ℕ) : Type
  /-- A gate of the program. -/
  | gate (g : Instr CTGate N) : Step N
  /-- Qubit `q` was measured with outcome `b`: the projector `|b⟩⟨b|` on qubit `q`. -/
  | meas (q : Fin N) (b : Fin 2) : Step N

/-- The operator of a step. -/
def Step.op : Step N → Op N
  | .gate g => g.eval ctMat
  | .meas q b => embed (AA.wire q) (proj ![b])

/-- The step is a `T` gate. -/
def Step.isT : Step N → Bool
  | .gate g => CTMODEL.isT g.gate
  | .meas _ _ => false

/-- The operator of a sequence of steps, `S_k ⋯ S_1`: the first step acts first. -/
def stepsOp : List (Step N) → Op N
  | [] => 1
  | s :: w => stepsOp w * s.op

/-- The number of `T` gates in a sequence of steps. -/
def stepsT (w : List (Step N)) : ℕ :=
  w.countP Step.isT

namespace AdaptiveCircuit

/-- What is left of the circuit once its first measurement has given `b`. -/
def after (𝒜 : AdaptiveCircuit n a) (b : Fin 2) : AdaptiveCircuit n a where
  gates r := 𝒜.gates (b :: r)
  next r := 𝒜.next (b :: r)

/-- **The branch `r`**: the gates and the projectors `|r_i⟩⟨r_i|` of the run with outcomes `r`, in
time order. It is `none` if the circuit does not stop after exactly the outcomes `r`. Only the
instructions decide this, not the probability of `r`. -/
def branch : AdaptiveCircuit n a → List (Fin 2) → Option (List (Step (n + a)))
  | 𝒜, [] =>
    match 𝒜.next [] with
    | none => some ((𝒜.gates []).map .gate)
    | some _ => none
  | 𝒜, b :: r =>
    match 𝒜.next [] with
    | none => none
    | some q => (branch (𝒜.after b) r).map fun w => (𝒜.gates []).map .gate ++ .meas q b :: w

/-- **The Kraus operator `K_r`** (p. 20), the operator of the branch `r`; `0` if `r` is not one. -/
def kraus (𝒜 : AdaptiveCircuit n a) (r : List (Fin 2)) : Op (n + a) :=
  (𝒜.branch r).elim 0 stepsOp

/-- **`𝒯_r`** (p. 21), the number of `T` gates of the branch `r`; `0` if `r` is not one. -/
def branchT (𝒜 : AdaptiveCircuit n a) (r : List (Fin 2)) : ℕ :=
  (𝒜.branch r).elim 0 stepsT

/-- **`p_r(ρ) = Tr(K_r† K_r (ρ ⊗ |0^a⟩⟨0^a|))`** (p. 21), the probability of the branch `r`. -/
def prob (𝒜 : AdaptiveCircuit n a) (r : List (Fin 2)) (ρ : Op n) : ℝ :=
  (trace ((𝒜.kraus r)ᴴ * 𝒜.kraus r * kron ρ (proj (0 : Qubits a)))).re

/-- **Eq. (50)**: `σ_r(ρ) = K_r (ρ ⊗ |0^a⟩⟨0^a|) K_r† / p_r(ρ)`, the state after the branch `r`. -/
def state (𝒜 : AdaptiveCircuit n a) (r : List (Fin 2)) (ρ : Op n) : Op (n + a) :=
  ((𝒜.prob r ρ : ℂ))⁻¹ • (𝒜.kraus r * kron ρ (proj (0 : Qubits a)) * (𝒜.kraus r)ᴴ)

/-- **`p_r(ρ)` is a distribution** (p. 23): on every input state the computation ends with
probability one. -/
def Halts (𝒜 : AdaptiveCircuit n a) : Prop :=
  ∀ ρ : Op n, IsDensity ρ → HasSum (fun r => 𝒜.prob r ρ) 1

/-- **The channel of `𝒜`**, Eq. (49): `𝒜(ρ) = ∑_r K_r (ρ ⊗ |0^a⟩⟨0^a|) K_r†`. The sum over `r` is
taken on the matrix units `|u⟩⟨v|` and extended linearly, so that the map is linear by definition;
claim `Eq49` shows that the printed formula holds. -/
def map (𝒜 : AdaptiveCircuit n a) : Op n →ₗ[ℂ] Op (n + a) where
  toFun M := ∑ u, ∑ v, M u v •
    ∑' r, 𝒜.kraus r * kron (Matrix.single u v 1) (proj (0 : Qubits a)) * (𝒜.kraus r)ᴴ
  map_add' M M' := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The expected number of `T` gates used on input `ρ`, `∑_r p_r(ρ) 𝒯_r`. -/
def expT (𝒜 : AdaptiveCircuit n a) (ρ : Op n) : ℝ≥0∞ :=
  ∑' r, ENNReal.ofReal (𝒜.prob r ρ) * 𝒜.branchT r

/-- **Eq. (51)**: `𝒯_max(𝒜) = sup_{r ∈ {0,1}*} 𝒯_r`. Branches of probability zero count, as in the
printed formula. -/
def Tmax (𝒜 : AdaptiveCircuit n a) : ℝ≥0∞ :=
  ⨆ r, (𝒜.branchT r : ℝ≥0∞)

/-- **Eq. (52)**: `𝒯⁰(𝒜) = ∑_r p_r(|0^n⟩⟨0^n|) 𝒯_r`. -/
def T0 (𝒜 : AdaptiveCircuit n a) : ℝ≥0∞ :=
  𝒜.expT (proj 0)

/-- **Eq. (53)**: `𝒯(𝒜) = sup_ρ ∑_r p_r(ρ) 𝒯_r`, "where `ρ` is any `n`-qubit mixed state". -/
def Tworst (𝒜 : AdaptiveCircuit n a) : ℝ≥0∞ :=
  ⨆ (ρ : Op n) (_ : IsDensity ρ), 𝒜.expT ρ

/-- The wires of `𝒜` inside `I ⊗ 𝒜`: wire `i` becomes wire `k + i`. -/
def shift (k n a : ℕ) : Fin (n + a) ↪ Fin (k + n + a) :=
  (Fin.natAddEmb k).trans (finCongr (Nat.add_assoc k n a).symm).toEmbedding

/-- **`I ⊗ 𝒜`** (p. 21): `𝒜` applied to the second register, after a first register of `k`
qubits. -/
def idTensor (k : ℕ) (𝒜 : AdaptiveCircuit n a) : AdaptiveCircuit (k + n) a where
  gates r := (𝒜.gates r).mapWires (shift k n a)
  next r := (𝒜.next r).map (shift k n a)

/-- **Eq. (55)**: `𝒜` prepares `|ψ⟩` to within error `ε` in trace distance,
`½ ‖𝒜(|0^n⟩⟨0^n|) − |ψ⟩⟨ψ| ⊗ |0^a⟩⟨0^a|‖₁ ≤ ε`. -/
def Prepares (𝒜 : AdaptiveCircuit n a) (ψ : State n) (ε : ℝ) : Prop :=
  traceDist (𝒜.map (proj 0)) (kron (ketbra ψ) (proj 0)) ≤ ε

end AdaptiveCircuit

/-- **Eq. (57)**: `𝒰(ρ) = U ρ U† ⊗ |0^a⟩⟨0^a|`. -/
def unitaryMap (U : Op n) (a : ℕ) : Op n →ₗ[ℂ] Op (n + a) where
  toFun ρ := kron (U * ρ * Uᴴ) (proj (0 : Qubits a))
  map_add' ρ ρ' := by
    ext x y
    simp only [kron, reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.mul_add,
      Matrix.add_apply, add_mul]
  map_smul' c ρ := by
    ext x y
    simp only [kron, reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]

/-- **Eq. (58)**: `𝒜` implements `U` to within error `ε` in the diamond distance,
`‖𝒜 − 𝒰‖_⋄ ≤ ε`. -/
def AdaptiveCircuit.Implements (𝒜 : AdaptiveCircuit n a) (U : Op n) (ε : ℝ) : Prop :=
  diamondNorm (𝒜.map - unitaryMap U a) ≤ ε

/-! ## Clifford circuits with Pauli postselection -/

/-- **A Hermitian Pauli operator** (p. 23): `P = i^b P'` with `b ∈ {0, 2}` and
`P' ∈ {I, X, Y, Z}^{⊗N}`, that is `P = ± P'`. -/
structure HermPauli (N : ℕ) where
  /-- `0` for `P'`, `1` for `−P'`. -/
  sign : Fin 2
  /-- The Pauli matrices of `P'`, one per wire. -/
  string : PauliIndex N

/-- The operator `± P'`. -/
def HermPauli.op (P : HermPauli N) : Op N :=
  (-1 : ℂ) ^ (P.sign : ℕ) • pauliString P.string

/-- **Pauli postselection** (p. 23): `(I + P)|φ⟩ / ‖(I + P)|φ⟩‖`, "defined arbitrarily if
`(I + P)|φ⟩` becomes zero"; here it is then `0`. -/
def postselect (P : HermPauli N) (φ : State N) : State N :=
  ((‖act (1 + P.op) φ‖ : ℂ))⁻¹ • act (1 + P.op) φ

/-- One step of Definition 4.4: a Clifford unitary, or a Pauli postselection. -/
inductive PostStep (N : ℕ) : Type
  /-- A Clifford unitary on the register. -/
  | cliff (C : cliffordGroup N) : PostStep N
  /-- The postselection of the Hermitian Pauli operator `P`. -/
  | post (P : HermPauli N) : PostStep N

/-- The action of a step on a state. -/
def PostStep.run : PostStep N → State N → State N
  | .cliff C, φ => act ((C : UOp N) : Op N) φ
  | .post P, φ => postselect P φ

/-- The step is a postselection. -/
def PostStep.isPost : PostStep N → Bool
  | .cliff _ => false
  | .post _ => true

/-- **A Clifford circuit with Pauli postselection** (Definition 4.4), "a sequence of Clifford gates
and Pauli postselections applied to the input state", first step first. -/
abbrev PostCircuit (N : ℕ) : Type := List (PostStep N)

/-- `𝒞(|φ⟩)`. -/
def PostCircuit.run : PostCircuit N → State N → State N
  | [], φ => φ
  | s :: 𝒞, φ => PostCircuit.run 𝒞 (s.run φ)

/-- The number `m` of Pauli postselections of `𝒞`. -/
def PostCircuit.numPost (𝒞 : PostCircuit N) : ℕ :=
  List.countP PostStep.isPost 𝒞

/-- **`|T⟩^{⊗t}`** with the magic state `|T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2` (p. 23): the amplitude at `x`
is `∏_j ⟨x_j|T⟩`, with `ω = e^{iπ/4}`. -/
def magic (t : ℕ) : State t :=
  WithLp.toLp 2 fun x => ∏ j, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ω ^ (x j : ℕ)

/-- **Eq. (59)**: `|φ_out⟩|0^{t+a}⟩ = 𝒞(|φ_in⟩|T⟩^{⊗t}|0^a⟩)`, for a circuit `𝒞` on `n` input
qubits, `t` magic states and `a` ancillas, in this order. -/
def PostCircuit.Maps (𝒞 : PostCircuit (n + t + a)) (φin φout : State n) : Prop :=
  𝒞.run (tensor (tensor φin (magic t)) (ket 0)) = tensor (tensor φout (ket 0)) (ket 0)

/-- **The product `C_{m+1} M_m C_m ⋯ M_1 C_1`** of Eq. (60); `C 0` is `C_1` and `M 0` is `M_1`. -/
def altProd : (m : ℕ) → (Fin (m + 1) → Op N) → (Fin m → Op N) → Op N
  | 0, C, _ => C 0
  | m + 1, C, M =>
    C (Fin.last (m + 1)) * M (Fin.last m) * altProd m (fun j => C j.castSucc) fun j => M j.castSucc

/-! ## The Choi state -/

/-- **Definition 4.9**: the maximally entangled state `|ι⟩ = 2^{-n/2} ∑_x |x⟩|x⟩`. -/
def iota (n : ℕ) : State (n + n) :=
  ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ • ∑ x : Qubits n, tensor (ket x) (ket x)

/-- **Definition 4.9**, Eq. (71): the Choi state `|ι_U⟩ = 2^{-n/2} ∑_x |x⟩ ⊗ U|x⟩`. -/
def choiState (U : Op n) : State (n + n) :=
  ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ • ∑ x : Qubits n, tensor (ket x) (act U (ket x))

/-! ## The number of magic states -/

/-- `t` is the integer part of `x ∈ [0, ∞]`: `t ≤ x < t + 1`. No `t` is the integer part of `∞`. -/
def IsFloor (t : ℕ) (x : ℝ≥0∞) : Prop :=
  (t : ℝ≥0∞) ≤ x ∧ x < t + 1

end

end QAlgLib.CTADAPTIVE
