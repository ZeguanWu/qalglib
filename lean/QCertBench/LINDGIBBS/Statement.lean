import QCertBench.LINDGIBBS.Model

/-!
# LINDGIBBS: the statement (CKBG23 Lemma I.2 by Lemma III.1)

Frozen statement of item `LINDGIBBS` (`items/LINDGIBBS/ITEM.md`), library block `lindgibbs`. The
definitions are in `QCertBench.LINDGIBBS.Model`, also frozen.

**Source.** CKBG23 (arXiv:2303.18224v2), Lemma I.2 (p. 12), proved by Lemma III.1 (p. 25, (3.10),
proof p. 26) for the circuit (3.9) and Figure 4 (p. 24), with the operator Fourier transform of (A1)
(p. 36).

**What is claimed.** For every grid (`N ≥ 1`, `t₀ > 0`), every weight `f` with `∑|f(t̄)|² = 1`, every
`γ` with `0 ≤ γ ≤ 1`, every Hermitian `H`, every family of jump operators `A^a` and every `Prep_f`
and `V_jump` meeting their contracts:
* `BlockEncoding`: **(3.10)**, the circuit's `U` is a block-encoding (Definition I.2) of the Lindblad
  operators `√γ(ω̄) Â_f^a(ω̄)`, labelled by `(ω̄, a)`, with the `1/√N` of (A1) (LINDGIBBS-1: (1.16)
  prints `Â^a(ω̄)` without it, and then (1.17) is impossible for a unitary `U`);
* `Lindbladian`: these are the Lindblad operators of (3.1), so `U` block-encodes (3.1);
* `Unitary`: `U` is unitary;
* `Counts`: one use each of `Prep_f`, `V_jump`, `QFT_N` and `W`, two controlled evolutions of total
  time `2⌈(N−1)/2⌉t₀ ≤ N t₀` (`N / 2 = ⌈(N−1)/2⌉` in `ℕ`), and the register dimension
  `2 · N · |B| · |J| · |X|`;
* `QFTLink`: `QFT_N` is the inverse DFT, and for `N = 2^m` it is item QFT's `F_{2^m}†` with p. 23's
  signed binary labels, which are two's complement.

The setting of Theorem I.3 (conditions (1.10)–(1.12), the Gaussian `f`) is a special case: the
proof uses none of them.

**Not claimed.** "`Õ(σ_t)`" as such (the choice `N t₀ = O(σ_t √log(·))` of App. C serves the
excluded accuracy analysis); Theorem I.3 and Theorem I.2 (scope exclusions with cited
dependencies). See `ITEM.md`.
-/

namespace QCertBench.LINDGIBBS

open Matrix

noncomputable section

/-- The hypotheses of Lemma I.2's circuit: a grid with `t₀ > 0`, a normalized weight `f`,
`0 ≤ γ ≤ 1` (so that `W` is unitary), a Hermitian `H`, and `Prep_f`, `V_jump` meeting their
contracts. -/
def InSetting {N : ℕ} [NeZero N] {B J X : Type} [Fintype B] [DecidableEq B] [Zero B] [Fintype J]
    [DecidableEq J] [Zero J] [Fintype X] [DecidableEq X] (t₀ : ℝ) (f : Fin N → ℂ)
    (γ : Fin N → ℝ) (H : Matrix X X ℂ) (A : J → Matrix X X ℂ) (P : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix ((B × J) × X) ((B × J) × X) ℂ) : Prop :=
  0 < t₀ ∧ ∑ t, ‖f t‖ ^ 2 = 1 ∧ (∀ k, 0 ≤ γ k ∧ γ k ≤ 1) ∧ H.IsHermitian ∧ IsPrep f P ∧
    IsJumpEncoding A V

/-- **Lemma III.1, (3.10).** `(⟨0| ⊗ I_ω̄ ⊗ ⟨0^b| ⊗ I_a ⊗ I_sys) U (|0⟩ ⊗ |0̄⟩ ⊗ |0^c⟩ ⊗ I_sys) =
∑_{a, ω̄} √γ(ω̄) |ω̄⟩ ⊗ |a⟩ ⊗ Â_f^a(ω̄)`: in Definition I.2's form, `U` block-encodes the Lindblad
operators `L_{(ω̄, a)} = √γ(ω̄) Â_f^a(ω̄)`, with `Â_f` of (A1). -/
def BlockEncoding : Prop :=
  ∀ (N : ℕ) [NeZero N] (B J X : Type) [Fintype B] [DecidableEq B] [Zero B] [Fintype J]
    [DecidableEq J] [Zero J] [Fintype X] [DecidableEq X] (t₀ : ℝ) (f : Fin N → ℂ)
    (γ : Fin N → ℝ) (H : Matrix X X ℂ) (A : J → Matrix X X ℂ) (P : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix ((B × J) × X) ((B × J) × X) ℂ),
    InSetting t₀ f γ H A P V →
      IsLindEncoding (circuitU t₀ H γ P V)
        (fun l : Fin N × J => ((Real.sqrt (γ l.1) : ℝ) : ℂ) • oft N t₀ H f (A l.2) l.1)

/-- **(3.1) is the Lindbladian that `U` block-encodes** (Lemma III.1: "gives a block-encoding for our
Lindbladian"): for `γ ≥ 0`, (3.1) is Definition I.2's purely irreversible Lindbladian of the Lindblad
operators `√γ(ω̄) Â_f^a(ω̄)`. -/
def Lindbladian : Prop :=
  ∀ (N : ℕ) (J X : Type) [Fintype J] [Fintype X] [DecidableEq X] (t₀ : ℝ) (f : Fin N → ℂ)
    (γ : Fin N → ℝ) (H : Matrix X X ℂ) (A : J → Matrix X X ℂ),
    (∀ k, 0 ≤ γ k) → ∀ ρ : Matrix X X ℂ,
      lindblad31 N t₀ H f γ A ρ =
        lindblad (fun l : Fin N × J => ((Real.sqrt (γ l.1) : ℝ) : ℂ) • oft N t₀ H f (A l.2) l.1) ρ

/-- **Lemma I.2, "a unitary block-encoding".** The circuit's `U` is unitary. -/
def Unitary : Prop :=
  ∀ (N : ℕ) [NeZero N] (B J X : Type) [Fintype B] [DecidableEq B] [Zero B] [Fintype J]
    [DecidableEq J] [Zero J] [Fintype X] [DecidableEq X] (t₀ : ℝ) (f : Fin N → ℂ)
    (γ : Fin N → ℝ) (H : Matrix X X ℂ) (A : J → Matrix X X ℂ) (P : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix ((B × J) × X) ((B × J) × X) ℂ),
    InSetting t₀ f γ H A P V → circuitU t₀ H γ P V ∈ unitaryGroup (Reg N B J X) ℂ

/-- **Lemma I.2's counts**, from the circuit's own instruction list: one query each to `Prep_f`,
`V_jump`, `QFT_N` and `W`; two controlled evolutions (`e^{−it̄H}` and `e^{it̄H}`, one each) of total
time `2⌈(N−1)/2⌉t₀ ≤ N t₀`; and the register dimension `2 · N · |B| · |J| · |X|` (for `N = 2^m`,
`|B| = 2^b`, `|J| = 2^{c−b}`, `|X| = 2^n` this is `1 + m + c + n` qubits, Lemma I.2's
`n + 1 + ⌈log₂|A|⌉ + ⌈log₂ N⌉` when `b = 0` and `2^c` is the jump register). -/
def Counts : Prop :=
  ∀ (N : ℕ) [NeZero N] (t₀ : ℝ), 0 < t₀ →
    uses circuit .prep = 1 ∧ uses circuit .jump = 1 ∧ uses circuit .qft = 1 ∧
    uses circuit .filter = 1 ∧ uses circuit (.evolve false) = 1 ∧
    uses circuit (.evolve true) = 1 ∧ evolveCount circuit = 2 ∧
    simTime N t₀ circuit = 2 * ((N / 2 : ℕ) : ℝ) * t₀ ∧
    simTime N t₀ circuit ≤ N * t₀ ∧
    ∀ (B J X : Type) [Fintype B] [Fintype J] [Fintype X],
      Fintype.card (Reg N B J X) = 2 * N * Fintype.card B * Fintype.card J * Fintype.card X

/-- **The library edge `lindgibbs → qft`.** `QFT_N` (p. 24) is the inverse of item DFT's `F_N`; for
`N = 2^m` it is item QFT's `F_{2^m}†` with the frequency labels read as qubit labels through item
QFT's `labelEquiv`; and these labels carry p. 23's signed binary representation: for `m ≥ 1` the
first (most significant) qubit is the sign bit, `sgn = toNat x − 2^m x₀` (two's complement). -/
def QFTLink : Prop :=
  (∀ (N : ℕ) (t₀ : ℝ), t₀ ≠ 0 → qftN N t₀ = (DFT.dft N)ᴴ) ∧
  (∀ (m : ℕ) (t₀ : ℝ), t₀ ≠ 0 →
    qftN (2 ^ m) t₀ = ((QFT.qftOp m)ᴴ).submatrix (QFT.labelEquiv m).symm (QFT.labelEquiv m).symm) ∧
  (∀ (m : ℕ) (hm : 0 < m) (x : CIRCUIT.Qubits m),
    sgn (2 ^ m) (QFT.labelEquiv m x) = (CIRCUIT.toNat x : ℤ) - 2 ^ m * (x ⟨0, hm⟩ : ℤ))

/-- The item's statement: CKBG23 Lemma I.2 by Lemma III.1, with the counts and the QFT link. -/
def Statement : Prop :=
  BlockEncoding ∧ Lindbladian ∧ Unitary ∧ Counts ∧ QFTLink

end

end QCertBench.LINDGIBBS
