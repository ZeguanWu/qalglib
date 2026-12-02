import QCertBench.OAA.Statement
import QCertBench.TRACEDIST.Model

/-!
# ROAA: robust oblivious amplitude amplification (statement)

Item `ROAA` (`items/ROAA/ITEM.md`), library block `roaa`. This file defines and states; it proves
nothing. `QCertBench.ROAA.Main` states `statement : Statement`, which step 3 proves.

## Sources

D. W. Berry, A. M. Childs, R. Cleve, R. Kothari, R. D. Somma, *Simulating Hamiltonian dynamics with a
truncated Taylor series*, PRL 114, 090502, arXiv:1412.4687v1 (library source `BCCKS15`, registry key
`arxiv:1412.4687`), PDF pp. 2–3, checked against rendered pages on 2026-10-31:

* (11): `PW|0⟩|ψ⟩ = (1/s)|0⟩Ũ|ψ⟩`, with `P := |0⟩⟨0| ⊗ 𝟙`;
* before (12): the reflection is `R := 𝟙 − 2P`; "if `Ũ` is unitary and `A := −WRW†RW`, then"
  `A|0⟩|ψ⟩ = |0⟩Ũ|ψ⟩`   (12)  (for `s = 2`, as the sentence before it says);
* `PA|0⟩|ψ⟩ = (3PW − 4PWPW†PW)|0⟩|ψ⟩`   (13);
* "`PWP = (|0⟩⟨0| ⊗ Ũ)/s`"; "Thus, by (13), we obtain (for general `Ũ`)"
  `PA|0⟩|ψ⟩ = |0⟩((3/s)Ũ − (4/s³)ŨŨ†Ũ)|ψ⟩`   (14);
* "Provided that `|s − 2| = O(δ)` and `‖Ũ − U_r‖ = O(δ)`, … then `‖ŨŨ† − 𝟙‖ = O(δ)` and (14) implies"
  `‖PA|0⟩|ψ⟩ − |0⟩U_r|ψ⟩‖ = O(δ)`   (15);
* "In turn, this means that" `‖Tr_anc(PA|0⟩|ψ⟩) − U_r|ψ⟩⟨ψ|U_r†‖ = O(δ)`   (16);
* "Thus if we initialize the ancilla for each segment and discard it afterward, the error is `O(δ)`."

G. H. Low, N. Wiebe, *Hamiltonian simulation in the interaction picture*, arXiv:1805.00675v2, PDF p. 23,
Lemma 14 (citing BCCKS15, no proof): for unitary `V`, `U` and `‖U − Ũ‖ ∈ O(ε)`,
`(⟨0| ⊗ 𝟙)V(|0⟩ ⊗ 𝟙) = Ũ/2`, `W = −V(REF ⊗ 𝟙)V†(REF ⊗ 𝟙)V`, `REF = 𝟙 − 2|0⟩⟨0|`:
`‖(⟨0| ⊗ 𝟙)W(|0⟩ ⊗ 𝟙) − U‖ ∈ O(ε)`. Its `V` and `W` are `W` and `A` here, and its `ε` is `δ` here.

The library block states the same with a unitary `U` for `U_r`, and "the state after discarding the
ancilla is `O(δ)`-close in trace distance".

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers.** CIRCUIT's, ancilla on the first `a` wires, system on the last `n`; `P` is BLOCKENC's
  `zeroProj a n`; `(⟨0| ⊗ 𝟙)W(|0⟩ ⊗ 𝟙)` is BLOCKENC's `block W`.
* **`W` and `s`.** `W` is any unitary and `s > 0` any real with `block W = Ũ/s` (`Setup`). The source
  has `s = ∑β_j`, `β_j > 0`; its construction (8)–(9) is LCUEXACT's and is not assumed here. `Setup`
  is exactly BLOCKENC's `(s, a, 0)`-block-encoding (`SetupIff`).
* **The sign of `R`.** `reflP a n = 𝟙 − 2P` is this source's, the opposite of `OAA.reflR = 2Π − 𝟙`.
  `R` occurs twice in `A`, so the sign cancels: `A = S W` for OAA's `S = −WR'W†R'` (`OaaBridge`).
  Neither definition is changed.
* **`‖·‖`** on operators is the L2 operator norm of BLOCKENC. On vectors it is the Euclidean norm.
* **`O(δ)`** is an explicit bound: the constants `14`, `3`, `28` below hold for all `δ` (`Eq15`, `Eq16`,
  `Lemma14`), chosen before every other object. The sentence on `‖ŨŨ† − 𝟙‖` needs a range: it holds for
  `δ ≤ 1`, and its polynomial form for all `δ` (`UnitarityError`). `BigO` records the source's shape,
  with constants `c₁`, `c₂` in the hypotheses and `C` chosen after them and before everything else.
* **(16).** The printed `Tr_anc(PA|0⟩|ψ⟩)` takes the partial trace of a vector, which is read as
  `Tr_anc |φ⟩⟨φ|` for `φ = PA|0⟩|ψ⟩`. It is subnormalized and is not the state of the algorithm. The
  source's next sentence and its algorithm ("then `A` is implemented, and the ancilla is discarded")
  have `φ = A|0⟩|ψ⟩`. Both are stated in `Eq16`. The printed norm has no label; the block's trace
  distance `½‖·‖₁` is used, `TRACEDIST`'s `traceDist`, which is total on square matrices. The partial
  trace is DENSITY's `trA`.
* **No program, query or gate count.** The equations state none; the source's cost sentence for `A`
  belongs to `taylorsim`.
-/

namespace QCertBench.ROAA

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DENSITY QCertBench.TRACEDIST
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a n : ℕ}

/-- BCCKS15's ancilla reflection `R := 𝟙 − 2P`, the opposite sign of `OAA.reflR`. -/
def reflP (a n : ℕ) : Op (a + n) :=
  1 - (2 : ℂ) • zeroProj a n

/-- BCCKS15's `A := −WRW†RW`. It depends only on `W`. -/
def ampA (W : Op (a + n)) : Op (a + n) :=
  -(W * reflP a n * Wᴴ * reflP a n * W)

/-- The operator of BCCKS15 (14), `(3/s)Ũ − (4/s³)ŨŨ†Ũ`. -/
def polyM (s : ℝ) (Ut : Op n) : Op n :=
  ((3 / s : ℝ) : ℂ) • Ut - ((4 / s ^ 3 : ℝ) : ℂ) • (Ut * Utᴴ * Ut)

/-- **The hypotheses on `W`** (BCCKS15 (11) and "`PWP = (|0⟩⟨0| ⊗ Ũ)/s`"; the block): `W` is unitary,
`s > 0`, and `(⟨0| ⊗ 𝟙)W(|0⟩ ⊗ 𝟙) = Ũ/s`. `Ũ` is otherwise arbitrary. -/
def Setup (W : Op (a + n)) (Ut : Op n) (s : ℝ) : Prop :=
  W ∈ unitaryGroup (Qubits (a + n)) ℂ ∧ 0 < s ∧ block W = ((s : ℝ) : ℂ)⁻¹ • Ut

/-- `Setup` is BLOCKENC's `(s, a, 0)`-block-encoding of `Ũ` by `W`. -/
def SetupIff : Prop :=
  ∀ (a n : ℕ) (W : Op (a + n)) (Ut : Op n) (s : ℝ),
    Setup W Ut s ↔ IsBlockEncoding s a 0 Ut W

/-- **BCCKS15 (11) and "`PWP = (|0⟩⟨0| ⊗ Ũ)/s`".** -/
def Eq11 : Prop :=
  ∀ (a n : ℕ) (W : Op (a + n)) (Ut : Op n) (s : ℝ), Setup W Ut s →
    (∀ ψ : State n, act (zeroProj a n) (act W (tensor (ket 0) ψ)) =
      ((s : ℝ) : ℂ)⁻¹ • tensor (ket 0) (act Ut ψ)) ∧
    zeroProj a n * W * zeroProj a n = ((s : ℝ) : ℂ)⁻¹ • (zeroIn a n * Ut * (zeroIn a n)ᴴ)

/-- **BCCKS15 (13)**, for every unitary `W` and every vector `ψ`. -/
def Eq13 : Prop :=
  ∀ (a n : ℕ) (W : Op (a + n)), W ∈ unitaryGroup (Qubits (a + n)) ℂ → ∀ ψ : State n,
    act (zeroProj a n) (act (ampA W) (tensor (ket 0) ψ)) =
      act ((3 : ℂ) • (zeroProj a n * W) -
          (4 : ℂ) • (zeroProj a n * W * zeroProj a n * Wᴴ * zeroProj a n * W))
        (tensor (ket 0) ψ)

/-- **BCCKS15 (14)**, for every `Ũ`, every `s` as in `Setup` and every vector `ψ`; also as an identity
of operators, the form of LW18's Lemma 14. -/
def Eq14 : Prop :=
  ∀ (a n : ℕ) (W : Op (a + n)) (Ut : Op n) (s : ℝ), Setup W Ut s →
    (∀ ψ : State n, act (zeroProj a n) (act (ampA W) (tensor (ket 0) ψ)) =
      tensor (ket 0) (act (polyM s Ut) ψ)) ∧
    block (ampA W) = polyM s Ut

/-- **BCCKS15 (12)**: if `Ũ` is unitary and `s = 2`, then `A|0⟩|ψ⟩ = |0⟩Ũ|ψ⟩` for every state `ψ`. -/
def Eq12 : Prop :=
  ∀ (a n : ℕ) (W : Op (a + n)) (Ut : Op n), Setup W Ut 2 →
    Ut ∈ unitaryGroup (Qubits n) ℂ → ∀ ψ : State n, ‖ψ‖ = 1 →
      act (ampA W) (tensor (ket 0) ψ) = tensor (ket 0) (act Ut ψ)

/-- **The block's edge to `oaa`.** `R = −R'` for OAA's `R' = 2Π − 𝟙`, so `A = S W` for OAA's
`S = −WR'W†R'`. For unitary `Ũ` and `s = 2`, the hypotheses of BCCKS Lemma 3.6 hold with `V = Ũ` and
`θ = π/6` (`sin θ = ½`). -/
def OaaBridge : Prop :=
  ∀ a n : ℕ,
    reflP a n = -OAA.reflR a n ∧
    (∀ W : Op (a + n), ampA W = OAA.iterS W * W) ∧
    (∀ (W : Op (a + n)) (Ut : Op n), Setup W Ut 2 → Ut ∈ unitaryGroup (Qubits n) ℂ →
      OAA.Setup W Ut (Real.pi / 6))

/-- **"`‖ŨŨ† − 𝟙‖ = O(δ)`"** (BCCKS15, before (15)). For a unitary `U` and `‖Ũ − U‖ ≤ δ`:
`‖ŨŨ† − 𝟙‖ ≤ 2δ + δ²` for all `δ`, so `≤ 3δ` for `δ ≤ 1`. No linear bound holds for all `δ`
(`QCertBench.ROAA.Sanity`). -/
def UnitarityError : Prop :=
  ∀ (n : ℕ) (Ut U : Op n) (δ : ℝ), U ∈ unitaryGroup (Qubits n) ℂ → ‖Ut - U‖ ≤ δ →
    ‖Ut * Utᴴ - 1‖ ≤ 2 * δ + δ ^ 2 ∧ (δ ≤ 1 → ‖Ut * Utᴴ - 1‖ ≤ 3 * δ)

/-- **BCCKS15 (15)** with the constant `14`, for all `δ`: if `‖Ũ − U‖ ≤ δ` and `|s − 2| ≤ δ` then
`‖(3/s)Ũ − (4/s³)ŨŨ†Ũ − U‖ ≤ 14δ`; the same bound holds for the top-left block of `A` and, on every
state `ψ`, for (15) as printed. -/
def Eq15 : Prop :=
  ∀ (a n : ℕ) (W : Op (a + n)) (Ut U : Op n) (s δ : ℝ), Setup W Ut s →
    U ∈ unitaryGroup (Qubits n) ℂ → ‖Ut - U‖ ≤ δ → |s - 2| ≤ δ →
      ‖polyM s Ut - U‖ ≤ 14 * δ ∧ ‖block (ampA W) - U‖ ≤ 14 * δ ∧
      ∀ ψ : State n, ‖ψ‖ = 1 →
        ‖act (zeroProj a n) (act (ampA W) (tensor (ket 0) ψ)) - tensor (ket 0) (act U ψ)‖ ≤ 14 * δ

/-- **LW18 Lemma 14**, with the constant `3`, for all `δ`: the case `s = 2` of `Eq15`, which needs no
hypothesis on `s`. -/
def Lemma14 : Prop :=
  ∀ (a n : ℕ) (W : Op (a + n)) (Ut U : Op n) (δ : ℝ), Setup W Ut 2 →
    U ∈ unitaryGroup (Qubits n) ℂ → ‖Ut - U‖ ≤ δ → ‖block (ampA W) - U‖ ≤ 3 * δ

/-- **BCCKS15 (16)** in trace distance, for all `δ` and every state `ψ`:
* as printed, for the projected vector `φ = PA|0⟩|ψ⟩`: `D(Tr_anc|φ⟩⟨φ|, U|ψ⟩⟨ψ|U†) ≤ 14δ`;
* for the algorithm, which discards the ancilla without projecting: `Tr_anc A|0⟩|ψ⟩⟨ψ|⟨0|A†` is a
  density operator, at trace distance at most `28δ` from `U|ψ⟩⟨ψ|U†`. -/
def Eq16 : Prop :=
  ∀ (a n : ℕ) (W : Op (a + n)) (Ut U : Op n) (s δ : ℝ), Setup W Ut s →
    U ∈ unitaryGroup (Qubits n) ℂ → ‖Ut - U‖ ≤ δ → |s - 2| ≤ δ → ∀ ψ : State n, ‖ψ‖ = 1 →
      traceDist (trA (ketbra (act (zeroProj a n) (act (ampA W) (tensor (ket 0) ψ)))))
          (ketbra (act U ψ)) ≤ 14 * δ ∧
      IsDensity (trA (ketbra (act (ampA W) (tensor (ket 0) ψ)))) ∧
      traceDist (trA (ketbra (act (ampA W) (tensor (ket 0) ψ)))) (ketbra (act U ψ)) ≤ 28 * δ

/-- **The source's `O(δ)` shape.** For constants `c₁, c₂` in the hypotheses, one constant `C`, chosen
before the registers, `W`, `Ũ`, `U`, `s`, `δ` and `ψ`, bounds (15) and both forms of (16). -/
def BigO : Prop :=
  ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a n : ℕ) (W : Op (a + n)) (Ut U : Op n) (s δ : ℝ), 0 ≤ δ → Setup W Ut s →
      U ∈ unitaryGroup (Qubits n) ℂ → ‖Ut - U‖ ≤ c₁ * δ → |s - 2| ≤ c₂ * δ →
      ∀ ψ : State n, ‖ψ‖ = 1 →
        ‖act (zeroProj a n) (act (ampA W) (tensor (ket 0) ψ)) - tensor (ket 0) (act U ψ)‖ ≤ C * δ ∧
        traceDist (trA (ketbra (act (zeroProj a n) (act (ampA W) (tensor (ket 0) ψ)))))
          (ketbra (act U ψ)) ≤ C * δ ∧
        traceDist (trA (ketbra (act (ampA W) (tensor (ket 0) ψ)))) (ketbra (act U ψ)) ≤ C * δ

/-- The statement of item `ROAA`. -/
def Statement : Prop :=
  SetupIff ∧ Eq11 ∧ Eq12 ∧ Eq13 ∧ Eq14 ∧ OaaBridge ∧ UnitarityError ∧ Eq15 ∧ Lemma14 ∧ Eq16 ∧ BigO

end

end QCertBench.ROAA
