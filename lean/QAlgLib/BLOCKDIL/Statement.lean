import QAlgLib.BLOCKFLAT.Statement
import QAlgLib.CTMODEL.Statement
import QAlgLib.DENSITY.Model
import QAlgLib.FLAGGED.SingleQubitCliffordT
import QAlgLib.HALMOSDIL.Statement

/-!
# BLOCKDIL: block encoding of a block-flattened unitary (statement)

Item `BLOCKDIL` (`items/BLOCKDIL/ITEM.md`), library block `blockdil` (wave 12), family `USYN`, an
input of Yuan–Zhang–Zi Theorem I.1 (block `yzzusyn`). This file defines and states; it proves
nothing. Every definition below is part of the frozen statement.

## Source (read on rendered pages on 2026-12-08, restated here in our words)

P. Yuan, S. Zhang and W. Zi, arXiv:2608.17846v2 (registry key `arxiv:2608.17846`, library label
`YZZ26`), §IV, pp. 5–6, with the setup of §III, p. 3.

* **Setup.** `1 ≤ k ≤ n`, `r = n − k`, `d = 2^n`, `b = 2^k`, `D = 2^r` (12). `V ∈ U(d)` is a
  block-flattened unitary that Lemma III.1 guarantees for some `U ∈ U(d)`: every block has
  `‖P_I V P_J†‖ ≤ g` (15). `V_{IJ} = P_I V P_J†` and `C_{IJ} = V_{IJ}/g` (42), a contraction, with
  the Julia–Halmos dilation `Hal(C_{IJ})` (43).
* **Registers** `X` (`r` qubits), `B` (`r`), `f` (one) and `Y` (`k`). `B` and `Y` carry the input;
  `X` and `f` start in `|0^r⟩` and `|0⟩`.
* **`SELECT = ∑_{I,J} |I⟩⟨I|_X ⊗ |J⟩⟨J|_B ⊗ Hal(C_{IJ})_{fY}`** (48), a uniformly controlled unitary
  with `2r` control and `k + 1` target qubits.
* **The unitary `W`** (steps 1–4 and Fig. 1): `H_D = H^{⊗r}` on `X`; `SELECT`; `H_D` on `B`;
  `SWAP(X, B)`.
* **The clean embedding** `J₀(|J⟩_B|y⟩_Y) = |0^r⟩_X|J⟩_B|0⟩_f|y⟩_Y` (49).
* **Lemma IV.1**, p. 5. With `ρ = Dg`: `J₀†WJ₀ = (1/D) ∑_{I,J} |I⟩⟨J|_B ⊗ (C_{IJ})_Y = V/ρ` (50).
* **The workspace**, p. 6. `ι` appends the all-zero state of the compiler's clean workspace, and
  `J = ιJ₀` (61).
* **Lemma IV.2**, p. 6. Assume `k < n`. For every `0 < δ < 1/2` there is a Clifford+T circuit `W̃`
  with `‖W̃ι − ιW‖ ≤ δ` (63), whose T-count and ancilla count are both
  `O(d √(k + log(1/δ)) + b²(k + log(1/δ)))` (64). Moreover `A = J†W̃J` has `‖A − ρ⁻¹V‖ ≤ δ` (65).
* **Conventions.** All logarithms are base two (p. 1). `‖·‖` is the operator norm (p. 2).

## Modeling choices (reading choices R1–R8 in `ITEM.md`)

* **Scope** (R1): `W` is unitary, Lemma IV.1 and Lemma IV.2. Not claimed: the line after (62),
  `(W ⊗ I_work)ι = ιW`, which is outside both lemmas; (67)–(69), that is `1/ρ ≤ 1` and `ρ ≤ d`,
  which belong to §V (block `yzzusyn`).
* **`V`** (R2) is any unitary all of whose blocks satisfy (15), `IsBlockFlat V`. These are exactly
  the matrices `V = H_d D₁ U D₂ H_d` that Lemma III.1 allows (`Sanity.lean`, `isBlockFlat_iff`).
  `P_I V P_J†` and `g` are item `BLOCKFLAT`'s `blockIJ` and `flatBound`, with `log₂` in `g`.
* **Parameters** (R3): `n = r + k` with `k ≥ 1`. Lemma IV.1 allows `r = 0`; Lemma IV.2 has `r ≥ 1`,
  its `k < n`.
* **Registers** (R4): item `CIRCUIT`'s. `W` acts on `(r + r) + (1 + k)` wires in the order `X`, `B`,
  `f`, `Y` of Fig. 1, and `V` on `r + k` wires in the order `B`, `Y`. The flag `f` is the first wire
  of item `HALMOSDIL`'s `halOp`. `A ⊗ B` is item `DENSITY`'s `kron`, with `A` on the first wires.
  `H_D` is item `COUNT`'s `walsh r`.
* **`W` is unitary** (R5), a claim of its own, `UnitaryW`. The source constructs "a unitary `W`"
  (p. 5) out of the dilations `Hal(C_{IJ})`, which it proves unitary (47).
* **Clifford+T circuits** (R6) are item `CTMODEL`'s programs. One program, on the wires of `W` and
  `m` work wires, has all the properties of Lemma IV.2. `ι` is item `EXACTUNIV`'s `J`,
  `|z⟩ ↦ |z⟩|0^m⟩`, so (63) is item `CTMODEL`'s `ImplementsWithin`.
* **The counts** (R7): `O(…)` is one constant `C`, chosen before `r`, `k`, `V` and `δ`. It bounds
  both the number of `T` letters and `m`. The qubits of `X` and `f` belong to `W`, so they are not
  in `m`.
* **Flagged input** (R8): Lemma IV.2 uses the source's Lemma II.2 (item `TANUCU`), which rests on
  single-qubit synthesis. By the owner's decision of 2026-12-07 that is the explicit hypothesis
  `FLAGGED.SingleQubitCliffordTApprox` (`items/FLAGGED_RESULTS.md`). Lemma IV.1 does not use it.

Auto-approved 2026-12-08 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.BLOCKDIL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {r k : ℕ}

/-! ## The block-flattened unitary and its normalized blocks -/

/-- **A block-flattened unitary** (YZZ26 p. 5): `V ∈ U(d)` with `d = 2^{r+k}`, all of whose blocks
satisfy `‖P_I V P_J†‖ ≤ g` (15). Here `g` is `flatBound (r + k) k`, that is
`min{1, 16 ln 2 · √(b/d) · log₂(2d)}` with `b = 2^k`. -/
def IsBlockFlat (V : Op (r + k)) : Prop :=
  V ∈ unitaryGroup (Qubits (r + k)) ℂ ∧
    ∀ I J : Qubits r, ‖BLOCKFLAT.blockIJ V I J‖ ≤ BLOCKFLAT.flatBound (r + k) k

/-- **YZZ26 Eq. (42)**: the normalized block `C_{IJ} = V_{IJ}/g`, with `V_{IJ} = P_I V P_J†`. -/
def normBlock (V : Op (r + k)) (I J : Qubits r) : Op k :=
  ((BLOCKFLAT.flatBound (r + k) k : ℝ) : ℂ)⁻¹ • BLOCKFLAT.blockIJ V I J

/-! ## The registers `X`, `B`, `f`, `Y` -/

/-- The basis label `|I⟩_X |J⟩_B |c⟩_f |y⟩_Y`. -/
def label (I J : Qubits r) (c : Qubits 1) (y : Qubits k) : Qubits (r + r + (1 + k)) :=
  Fin.append (Fin.append I J) (Fin.append c y)

/-- The wires of register `X`: the first `r` wires. -/
def regX (r k : ℕ) : Fin r ↪ Fin (r + r + (1 + k)) :=
  (Fin.castAddEmb r).trans (Fin.castAddEmb (1 + k))

/-- The wires of register `B`: the `r` wires after `X`. -/
def regB (r k : ℕ) : Fin r ↪ Fin (r + r + (1 + k)) :=
  (Fin.natAddEmb r).trans (Fin.castAddEmb (1 + k))

/-- The wires of the registers `X` and `B` together: the first `2r` wires. -/
def regXB (r k : ℕ) : Fin (r + r) ↪ Fin (r + r + (1 + k)) :=
  Fin.castAddEmb (1 + k)

/-! ## The unitary `W` (Fig. 1) -/

/-- **YZZ26 Eq. (48)**: `SELECT = ∑_{I,J} |I⟩⟨I|_X ⊗ |J⟩⟨J|_B ⊗ Hal(C_{IJ})_{fY}`. -/
def selectOp (C : Qubits r → Qubits r → Op k) : Op (r + r + (1 + k)) :=
  ∑ I : Qubits r, ∑ J : Qubits r,
    DENSITY.kron (DENSITY.kron (proj I) (proj J)) (HALMOSDIL.halOp (C I J))

/-- The swap of two `r`-qubit registers, `|I⟩|J⟩ ↦ |J⟩|I⟩`: entry `(z, w)` is `1` exactly when `z`
is `w` with its two halves exchanged. -/
def swapReg (r : ℕ) : Op (r + r) :=
  Matrix.of fun z w =>
    if z = Fin.append (fun i => w (Fin.natAdd r i)) (fun i => w (Fin.castAdd r i)) then 1 else 0

/-- **The unitary `W`** (YZZ26 p. 5, steps 1–4 and Fig. 1), from the rightmost factor: `H_D` on `X`;
`SELECT` with the blocks `C_{IJ}` of (42); `H_D` on `B`; `SWAP(X, B)`. -/
def dilW (V : Op (r + k)) : Op (r + r + (1 + k)) :=
  embed (regXB r k) (swapReg r) * embed (regB r k) (COUNT.walsh r) * selectOp (normBlock V) *
    embed (regX r k) (COUNT.walsh r)

/-! ## The block that `W` encodes -/

/-- **YZZ26 Eq. (49)**, the clean embedding `J₀(|J⟩_B|y⟩_Y) = |0^r⟩_X|J⟩_B|0⟩_f|y⟩_Y`. Column `x` is
the basis vector of that label, with `J` the first `r` wires of `x` and `y` the last `k`. -/
def cleanEmb (r k : ℕ) : Matrix (Qubits (r + r + (1 + k))) (Qubits (r + k)) ℂ :=
  Matrix.of fun z x =>
    if z = label 0 (fun i => x (Fin.castAdd k i)) 0 (fun j => x (Fin.natAdd r j)) then 1 else 0

/-- **YZZ26 Lemma IV.1**: `ρ = Dg`, with `D = 2^r`. -/
def rho (r k : ℕ) : ℝ :=
  2 ^ r * BLOCKFLAT.flatBound (r + k) k

/-- The middle term of **YZZ26 Eq. (50)**: `(1/D) ∑_{I,J} |I⟩⟨J|_B ⊗ (C_{IJ})_Y`. -/
def blockSum (C : Qubits r → Qubits r → Op k) : Op (r + k) :=
  ((2 : ℂ) ^ r)⁻¹ • ∑ I : Qubits r, ∑ J : Qubits r, DENSITY.kron (single I J 1) (C I J)

/-! ## The workspace -/

/-- **YZZ26 Eq. (61)**: `J = ιJ₀`, where `ι` appends `m` work qubits in the all-zero state. -/
def cleanEmbWork (r k m : ℕ) : Matrix (Qubits (r + r + (1 + k) + m)) (Qubits (r + k)) ℂ :=
  EXACTUNIV.J (r + r + (1 + k)) m * cleanEmb r k

/-- The expression inside the `O(·)` of **YZZ26 Eq. (64)**, with `d = 2^n` and `b = 2^k`:
`d √(k + log₂(1/δ)) + b²(k + log₂(1/δ))`. -/
def dilCost (n k : ℕ) (δ : ℝ) : ℝ :=
  2 ^ n * √(k + Real.logb 2 (1 / δ)) + (2 ^ k) ^ 2 * (k + Real.logb 2 (1 / δ))

/-! ## The claims -/

/-- **`W` is unitary** (YZZ26 p. 5, "Construct a unitary `W`"), for `n = r + k` with `k ≥ 1` and any
`r ≥ 0`, and every block-flattened unitary `V`. -/
def UnitaryW : Prop :=
  ∀ r k : ℕ, 1 ≤ k → ∀ V : Op (r + k), IsBlockFlat V →
    dilW V ∈ unitaryGroup (Qubits (r + r + (1 + k))) ℂ

/-- **YZZ26 Lemma IV.1**, for `n = r + k` with `k ≥ 1` and any `r ≥ 0`, and every block-flattened
unitary `V`: `J₀†WJ₀ = (1/D) ∑_{I,J} |I⟩⟨J|_B ⊗ (C_{IJ})_Y = V/ρ` (50). -/
def LemmaIV1 : Prop :=
  ∀ r k : ℕ, 1 ≤ k → ∀ V : Op (r + k), IsBlockFlat V →
    (cleanEmb r k)ᴴ * dilW V * cleanEmb r k = blockSum (normBlock V) ∧
      blockSum (normBlock V) = ((rho r k : ℝ) : ℂ)⁻¹ • V

/-- **YZZ26 Lemma IV.2.** There is an absolute constant `C` such that for `n = r + k` with
`r, k ≥ 1` (`1 ≤ k < n`), every block-flattened unitary `V` and every `0 < δ < 1/2` there are a
number `m` of work qubits and one Clifford+T program `W̃` on the wires of `W` and the work qubits
with
* `‖W̃ι − ιW‖ ≤ δ` (63);
* at most `C · (d √(k + log₂(1/δ)) + b²(k + log₂(1/δ)))` `T` gates, and `m` at most the same (64);
* `‖J†W̃J − ρ⁻¹V‖ ≤ δ`, with `J = ιJ₀` (65). -/
def LemmaIV2 : Prop :=
  ∃ C : ℝ, ∀ r k : ℕ, 1 ≤ r → 1 ≤ k → ∀ V : Op (r + k), IsBlockFlat V →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ (m : ℕ) (Wt : Program (r + r + (1 + k) + m)),
        ImplementsWithin (progOp Wt) (dilW V) δ ∧
          (tCount Wt : ℝ) ≤ C * dilCost (r + k) k δ ∧ (m : ℝ) ≤ C * dilCost (r + k) k δ ∧
          ‖(cleanEmbWork r k m)ᴴ * progOp Wt * cleanEmbWork r k m - ((rho r k : ℝ) : ℂ)⁻¹ • V‖ ≤ δ

/-- **The statement of item `BLOCKDIL`** (block `blockdil`): `W` is unitary, YZZ26 Lemma IV.1, and
YZZ26 Lemma IV.2 under the flagged hypothesis for single-qubit synthesis. -/
def Statement : Prop :=
  UnitaryW ∧ LemmaIV1 ∧ (FLAGGED.SingleQubitCliffordTApprox → LemmaIV2)

end

end QAlgLib.BLOCKDIL
