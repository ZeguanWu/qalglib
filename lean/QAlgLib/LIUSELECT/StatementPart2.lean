import QAlgLib.LIUSELECT.Statement
import QAlgLib.HALMOSDIL.Statement
import QAlgLib.BLOCKENC.Model

/-!
# LIUSELECT, part 2: Lemma 7's construction and Lemma 9 (statement)

Liu26 = Diyi Liu, Shuchen Zhu, Wibe Albert de Jong, Di Fang, David Williams-Young, Chao Yang,
*T-efficient unitary synthesis via block-sparse Hamiltonian simulation*, arXiv:2610.18589v1:
Lemma 7's construction with Fig. 6 (p. 8) and its proof, Eqs. (C1)–(C2) (pp. 16–17); Lemma 9
with Eq. (15) (p. 10) and its proof (pp. 18–19). Lemma 7's cost, Eq. (14) with Lemma 2, and
Corollary 1 are part 3.

**Model.** `N = 2^n` with `n = β + τ`: `D = 2^β` block labels (register `B`, the first `β` wires
of the data) and `b = 2^τ` positions within a block (register `T`). `blk K I J` is the `b × b`
block of `K` in block row `I` and block column `J`. The query `U_K` acts on, in this order, the
slot register `S` (`σ` qubits, `m = 2^σ` slots), the flag `F` (one qubit), `B` and `T`; the
encoding ancillas `S, F` come first, as item BLOCKENC's `IsBlockEncoding` puts them.

* `SlotList K row`: slot `u` of block column `J` records the row `I` of a nonzero block
  (`row u J = some I`) or is padding (`none`), and every nonzero block of column `J` is recorded
  in exactly one slot (p. 8: "List the row indices of each column's nonzero blocks in `m` slots,
  adding dummy slots for zero blocks where needed").
* `addrMap row`: the address map `q` of p. 8, on addresses `(u, J)` (slot, column):
  `q(u, J) = (u', I)` when slot `u` of column `J` records row `I ≠ J`, with `u'` the slot of
  column `I` that records row `J`; padding and diagonal-block addresses are fixed.
* `dilTab K g row`: the unitary `V_{J,u}` that `SELECT` applies at address `(u, J)` (p. 16): the
  Halmos dilation (item HALMOSDIL's `halOp`, the flag on the first wire) of `A_{J,u} = K_{IJ}/g`,
  and of `A_{J,u} = 0` at padding, where it is `X_F ⊗ I_T` (item HALMOSDIL's `Padding`).
* `layerS`, `permSB q`, `selectOp V`: the Hadamard layer `F_S = H^{⊗ log₂ m}` on `S`; the
  permutation `Π` of the basis states of `S, B` by `q` (the identity on `F, T`); and
  `SELECT = ∑_{u,J} |u⟩⟨u|_S ⊗ |J⟩⟨J|_B ⊗ V_{J,u}` on `F, T`.
* `uK V q = F_S Π SELECT F_S`, Eq. (C1).
* `ExactOp C U`: the program `C`, on the query's qubits, `w` work qubits and the catalyst of
  part 1, maps `φ ⊗ |0^w⟩ ⊗ |Ψ⟩` to `Uφ ⊗ |0^w⟩ ⊗ |Ψ⟩` for every `φ`: exact given the catalyst,
  which comes back unchanged, and the work qubits come back to `|0^w⟩`, jointly with the output.
* `CostExactOp c bnd B U`: such a program with at most `c · bnd` T gates and at most `c · bnd`
  ancillas (the work qubits and the `B + 1` catalyst qubits), as part 1's `CostExact`.
* `bound14 σ β τ B`: Eq. (14) at `Λ = B`, `b√(DmB) + b²B + √(Dm log(2Dm))`, with the natural
  logarithm as printed.

**Claims.**
* `Lemma7C`: Lemma 7's construction and (C2). For a nonzero Hermitian `K` with `g > 0`, all
  blocks of norm at most `g` and at most `m = 2^σ` nonzero blocks in every block column, a slot
  listing exists; for every slot listing, `q ∘ q = id` (so `Π⁻¹ = Π`), every `V_{J,u}` is unitary,
  and `F_S Π SELECT F_S` is an exact `(mg, log₂ m + 1, 0)`-block encoding of `K`.
* `Lemma9`: one constant `c`, chosen first. For all `β, τ` there is a rule `K̃ = Kt K g B`,
  determined by `K`, `g` and `B`, such that for every Hermitian `K` with `g > 0` (**added**: Lemma 9
  does not say it; it excludes only `g = 0`, which forces `K = 0`, and item BLOCKENC's block
  encodings need the factor `mg > 0`), blocks of norm at most `g` and at most `m₀` (a real number)
  nonzero blocks in every block column, `m = 2^σ` the least power of two with `m ≥ m₀ + 1`, and
  `B ≥ log₂(2b) + 2 = τ + 3`: `K̃` is Hermitian,
  `‖K̃ − K‖ ≤ 16π m g b 2^{−B}` (Eq. (15)), and there is an exact `(mg, log₂ m + 1, 0)`-block
  encoding `U` of `K̃` such that `U`, `U†` and the singly controlled versions of both are
  implemented exactly given the catalyst with at most `c · bound14` T gates and ancillas each.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Blocks -/

/-- **The `(I, J)` block** of `K` on `β + τ` qubits: the `b × b` matrix (`b = 2^τ`) in block row
`I` and block column `J`, the block label being the first `β` wires (most significant). -/
def blk {β τ : ℕ} (K : Op (β + τ)) (I J : Qubits β) : Op τ :=
  Matrix.of fun x y => K (Fin.append I x) (Fin.append J y)

/-- The number of nonzero blocks in block column `J`. -/
def colCount {β τ : ℕ} (K : Op (β + τ)) (J : Qubits β) : ℕ :=
  (Finset.univ.filter fun I => blk K I J ≠ 0).card

/-! ## The registers `S, F, B, T` of a query -/

section Registers

variable {σ β τ : ℕ}

/-- The slot register `S`: the first `σ` wires. -/
def sReg (z : Qubits ((σ + 1) + (β + τ))) : Qubits σ :=
  fun i => z (Fin.castAdd (β + τ) (Fin.castAdd 1 i))

/-- The flag `F`: wire `σ`. -/
def fReg (z : Qubits ((σ + 1) + (β + τ))) : Fin 2 :=
  z (Fin.castAdd (β + τ) (Fin.natAdd σ 0))

/-- The block label `B`: the next `β` wires. -/
def bReg (z : Qubits ((σ + 1) + (β + τ))) : Qubits β :=
  fun i => z (Fin.natAdd (σ + 1) (Fin.castAdd τ i))

/-- The position within a block `T`: the last `τ` wires. -/
def tReg (z : Qubits ((σ + 1) + (β + τ))) : Qubits τ :=
  fun i => z (Fin.natAdd (σ + 1) (Fin.natAdd β i))

/-- The registers `F, T` together, the flag first, as `halOp` orders them. -/
def ftReg (z : Qubits ((σ + 1) + (β + τ))) : Qubits (1 + τ) :=
  Fin.append (fun _ : Fin 1 => fReg z) (tReg z)

end Registers

/-! ## The construction of Lemma 7 -/

/-- **`H^{⊗σ}`**: the entry at `u, u'` is `2^{−σ/2} (−1)^{u·u'}`. -/
def hadLayer (σ : ℕ) : Op σ :=
  Matrix.of fun u u' => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ σ * (-1) ^ (∑ i, (u i : ℕ) * (u' i : ℕ))

/-- **`F_S`**: the Hadamard layer on the slot register, the identity on `F, B, T`. -/
def layerS (σ β τ : ℕ) : Op ((σ + 1) + (β + τ)) :=
  Matrix.of fun z z' =>
    if fReg z = fReg z' ∧ bReg z = bReg z' ∧ tReg z = tReg z' then hadLayer σ (sReg z) (sReg z')
    else 0

/-- **`Π`**: the basis states of `S, B` permuted by `q`, the identity on `F, T`: `Π|u⟩_S|J⟩_B =
|q(u, J)⟩`. -/
def permSB {σ β : ℕ} (τ : ℕ) (q : Qubits σ × Qubits β → Qubits σ × Qubits β) :
    Op ((σ + 1) + (β + τ)) :=
  Matrix.of fun z z' =>
    if q (sReg z', bReg z') = (sReg z, bReg z) ∧ fReg z = fReg z' ∧ tReg z = tReg z' then 1
    else 0

/-- **`SELECT`**: at the address `(u, J)` of `S, B`, the unitary `V u J` on `F, T`. -/
def selectOp {σ β τ : ℕ} (V : Qubits σ → Qubits β → Op (1 + τ)) : Op ((σ + 1) + (β + τ)) :=
  Matrix.of fun z z' =>
    if sReg z = sReg z' ∧ bReg z = bReg z' then V (sReg z) (bReg z) (ftReg z) (ftReg z') else 0

/-- **Eq. (C1)**: `U_K = F_S Π SELECT F_S` (the rightmost factor acts first). -/
def uK {σ β τ : ℕ} (V : Qubits σ → Qubits β → Op (1 + τ))
    (q : Qubits σ × Qubits β → Qubits σ × Qubits β) : Op ((σ + 1) + (β + τ)) :=
  layerS σ β τ * permSB τ q * selectOp V * layerS σ β τ

/-- **A slot listing** (p. 8): slot `u` of block column `J` records the row `I` of a nonzero
block (`row u J = some I`) or is padding (`none`); every nonzero block of column `J` is recorded
in exactly one slot. -/
def SlotList {σ β τ : ℕ} (K : Op (β + τ)) (row : Qubits σ → Qubits β → Option (Qubits β)) :
    Prop :=
  (∀ u J I, row u J = some I → blk K I J ≠ 0) ∧ (∀ I J, blk K I J ≠ 0 → ∃! u, row u J = some I)

/-- The slot of column `I` that records row `J` (when there is one). -/
def partner {σ β : ℕ} (row : Qubits σ → Qubits β → Option (Qubits β)) (I J : Qubits β) :
    Qubits σ :=
  haveI := Classical.propDecidable (∃ u, row u I = some J)
  if h : ∃ u, row u I = some J then Classical.choose h else 0

/-- **The address map `q`** (p. 8): `q(u, J) = (u', I)` when slot `u` of column `J` records row
`I ≠ J`, with `u'` the slot of column `I` recording row `J`; padding and diagonal-block addresses
are fixed. -/
def addrMap {σ β : ℕ} (row : Qubits σ → Qubits β → Option (Qubits β))
    (p : Qubits σ × Qubits β) : Qubits σ × Qubits β :=
  match row p.1 p.2 with
  | none => p
  | some I => if I = p.2 then p else (partner row I p.2, I)

/-- **The unitaries of `SELECT`** (p. 16): at address `(u, J)` the Halmos dilation of
`A_{J,u} = K_{IJ}/g` when slot `u` of column `J` records row `I`, and of `A_{J,u} = 0` at padding. -/
def dilTab {σ β τ : ℕ} (K : Op (β + τ)) (g : ℝ) (row : Qubits σ → Qubits β → Option (Qubits β))
    (u : Qubits σ) (J : Qubits β) : Op (1 + τ) :=
  HALMOSDIL.halOp ((g : ℂ)⁻¹ • match row u J with
    | none => (0 : Op τ)
    | some I => blk K I J)

/-- **Liu26 Lemma 7, the construction, and Eq. (C2)**: for a nonzero Hermitian `K` with `g > 0`,
all blocks of norm at most `g` and at most `m = 2^σ` nonzero blocks in every block column, a slot
listing exists; and for every slot listing, `q ∘ q = id`, every `V_{J,u}` is unitary, and
`U_K = F_S Π SELECT F_S` is an exact `(mg, log₂ m + 1, 0)`-block encoding of `K`. -/
def Lemma7C : Prop :=
  ∀ (σ β τ : ℕ) (K : Op (β + τ)) (g : ℝ), K ≠ 0 → Kᴴ = K → 0 < g →
    (∀ I J, ‖blk K I J‖ ≤ g) → (∀ J, colCount K J ≤ 2 ^ σ) →
    (∃ row : Qubits σ → Qubits β → Option (Qubits β), SlotList K row) ∧
    ∀ row : Qubits σ → Qubits β → Option (Qubits β), SlotList K row →
      (∀ p, addrMap row (addrMap row p) = p) ∧
      (∀ u J, dilTab K g row u J ∈ unitaryGroup (Qubits (1 + τ)) ℂ) ∧
      BLOCKENC.IsBlockEncoding (2 ^ σ * g) (σ + 1) 0 K (uK (dilTab K g row) (addrMap row))

/-! ## Lemma 9 -/

/-- **Exact given the catalyst** (Liu26 p. 10: "implemented exactly, given `|Ψ⟩`"; p. 19: "They
return the catalyst unchanged and all additional ancilla qubits to `|0⟩`"): the program `C` on the
`n` qubits of a query, `w` work qubits and the `B + 1` catalyst qubits maps `φ ⊗ |0^w⟩ ⊗ |Ψ⟩` to
`Uφ ⊗ |0^w⟩ ⊗ |Ψ⟩` for every `φ`. -/
def ExactOp {n w B : ℕ} (C : Program ((n + w) + (B + 1))) (U : Op n) : Prop :=
  ∀ φ : State n,
    act (progOp C) (tensor (tensor φ (ket (0 : Qubits w))) (catalyst B)) =
      tensor (tensor (act U φ) (ket (0 : Qubits w))) (catalyst B)

/-- **A Clifford+T circuit with at most `c · bnd` T gates and ancillas** (the `w` work qubits and
the `B + 1` catalyst qubits) that implements `U` exactly given the catalyst. -/
def CostExactOp (c bnd : ℝ) {n : ℕ} (B : ℕ) (U : Op n) : Prop :=
  ∃ (w : ℕ) (C : Program ((n + w) + (B + 1))),
    (tCount C : ℝ) ≤ c * bnd ∧ ((w + (B + 1) : ℕ) : ℝ) ≤ c * bnd ∧ ExactOp C U

/-- **Eq. (14) at `Λ = B`**: `b√(DmB) + b²B + √(Dm log(2Dm))`, with `b = 2^τ`, `D = 2^β`,
`m = 2^σ` and the natural logarithm. -/
def bound14 (σ β τ B : ℕ) : ℝ :=
  (2 : ℝ) ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * B) + ((2 : ℝ) ^ τ) ^ 2 * B +
    Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))

/-- **Liu26 Lemma 9** (Eq. (15)): there is a constant `c` such that for all `β, τ` there is a rule
`K̃ = Kt K g B`, determined by `K`, `g` and `B`, with the following property. For every Hermitian
`K` with `g > 0` (an added hypothesis, see the header), blocks of norm at most `g` and at most
`m₀` nonzero blocks in every block
column, with `m = 2^σ` the least power of two with `m ≥ m₀ + 1`, and with `B ≥ log₂(2b) + 2`:
`K̃` is Hermitian, `‖K̃ − K‖ ≤ 16π m g b 2^{−B}`, and some exact `(mg, log₂ m + 1, 0)`-block
encoding `U` of `K̃` has `U`, `U†` and the singly controlled versions of both implemented exactly
given the catalyst with at most `c · bound14` T gates and ancillas each. -/
def Lemma9 : Prop :=
  ∃ c : ℝ, ∀ β τ : ℕ, ∃ Kt : Op (β + τ) → ℝ → ℕ → Op (β + τ),
    ∀ (K : Op (β + τ)) (g m₀ : ℝ) (σ B : ℕ), Kᴴ = K → 0 < g → (∀ I J, ‖blk K I J‖ ≤ g) →
      (∀ J, (colCount K J : ℝ) ≤ m₀) → m₀ + 1 ≤ (2 : ℝ) ^ σ →
      (∀ σ' < σ, (2 : ℝ) ^ σ' < m₀ + 1) → τ + 3 ≤ B →
      (Kt K g B)ᴴ = Kt K g B ∧
      ‖Kt K g B - K‖ ≤ 16 * Real.pi * 2 ^ σ * g * 2 ^ τ / 2 ^ B ∧
      ∃ U : Op ((σ + 1) + (β + τ)),
        BLOCKENC.IsBlockEncoding (2 ^ σ * g) (σ + 1) 0 (Kt K g B) U ∧
        CostExactOp c (bound14 σ β τ B) B U ∧ CostExactOp c (bound14 σ β τ B) B Uᴴ ∧
        CostExactOp c (bound14 σ β τ B) B (controlled U) ∧
        CostExactOp c (bound14 σ β τ B) B (controlled Uᴴ)

/-- **The statement of part 2 of item `LIUSELECT`**: Lemma 7's construction and Lemma 9. -/
def StatementPart2 : Prop :=
  Lemma7C ∧ Lemma9

end

end QAlgLib.LIUSELECT
