import QAlgLib.CTADAPTIVE.Model

/-!
# GKWPACK: many unitaries whose Choi states are pairwise far apart (statement)

Item `GKWPACK` (`items/GKWPACK/ITEM.md`), library block `gkwpack` (wave 12), family `USYN`. Source:
D. Gosset, R. Kothari, K. Wu, *Quantum state preparation with optimal T-count*, arXiv:2411.04790v3
(`GKW24`): Eqs. (66)–(68) (p. 25), Fact 4.14 with Eqs. (74)–(77) (p. 27), and Fact 4.16 with
Eqs. (78)–(80) and its proof (p. 28), which reuses the proof of Fact 4.15 (p. 27). This file defines
the normalized Hilbert–Schmidt norm and states the claims; it proves nothing.

The other objects are those of earlier items: the Choi state `choiState U` is item CTADAPTIVE's
(Definition 4.9, Eq. (71): `|ι_U⟩ = 2^{-n/2} ∑_x |x⟩ ⊗ U|x⟩`), the trace distance `traceDist ρ σ` is
item TRACEDIST's `½‖ρ − σ‖₁`, `ketbra φ` is `|φ⟩⟨φ|` (item DENSITY), an `n`-qubit operator is a
matrix `Op n` on item CIRCUIT's basis labels, `act A` is `A` acting on states (so `‖act A‖` is the
operator norm), and `NormedSpace.exp` is Mathlib's exponential.

## Claims

* `Eq_66_68`: the chain (66)–(68) for unit vectors `|φ⟩, |ψ⟩`.
* `Eq_75_77`: the identity (75)–(77), `‖|ι_U⟩ − e^{iθ}|ι_V⟩‖² = ‖U − e^{iθ}V‖²_HS`.
* `Fact_4_14`: Fact 4.14, Eq. (74).
* `ExpUnitary`: "Let `A` be a skew Hermitian matrix (i.e., `A + A† = 0`). Then `e^A` is a unitary."
* `Eq_78_80`: the chain (78)–(80), with the operator norms of `A` and `B` at most `1/2` in place of
  the printed `‖A‖_HS, ‖B‖_HS ≤ 1/2`.
* `Fact_4_16_restricted`: Fact 4.16 for `n ≥ 1` and `0 < ε ≤ min(ε₀, 2^{-n})` only.

## Where the statement differs from the printed claims (issue USYN-19)

* **The hypothesis of (80).** Page 28 assumes `‖A‖_HS, ‖B‖_HS ≤ 1/2`, and the line between (79)
  and (80) reads
  `≥ ‖A − B‖_HS − ∑_{k≥2} k · 2^{-(k-1)} · ‖A − B‖_HS / k!  (since ‖A‖_HS, ‖B‖_HS ≤ 1/2)`,
  that is, `‖∑_{ℓ=1}^k A^{k-ℓ}(A − B)B^{ℓ-1}‖_HS ≤ k · 2^{-(k-1)} · ‖A − B‖_HS`, through the bound
  `2^{-(k-1)} · ‖A − B‖_HS` on each term. With the normalized norm this line and (80) are false: for
  `n ≥ 6`, `A = iπ|0⟩⟨0|` and `B = −A` are skew-Hermitian with `‖A‖_HS = ‖B‖_HS = π/2^{n/2} ≤ 1/2`,
  and `e^A = e^B` while `A ≠ B` (`QAlgLib.GKWPACK.printed_eq80_fails` in `Sanity.lean`). The line
  holds when the operator norms of `A` and `B` are at most `1/2`, and then every printed step of
  (78)–(80) holds with the same constants `2 − √e` and `1/3`. `Eq_78_80` states this: the printed
  conclusion of (80) under a hypothesis that implies the printed one.
* **The range of Fact 4.16.** The last paragraph of the proof (p. 28) takes skew-Hermitian matrices
  "of norm `‖A_j‖_HS ≤ 1/2`" from "standard sphere packing in `ℓ₂` norm", which controls the
  Hilbert–Schmidt norm only. The corrected (80) needs operator norms at most `1/2`; a
  Hilbert–Schmidt ball inside the operator-norm ball of radius `1/2` has normalized radius at most
  `1/(2 · 2^{n/2})`, and with it the printed steps give `(1/ε)^{Θ(4^n)}` unitaries only for `ε` below
  about `2^{-n/2}`. `Fact_4_16_restricted` takes `ε ≤ min(ε₀, 2^{-n})`, a range that these steps
  support (they support `ε ≤ 2^{-αn}` for every `α > 1/2`; `α = 1` is the simplest). The paper does
  not print this version. Fact 4.16 itself is not refuted, but outside such a range it has no proof
  in the source, so the rest of the range is left out of the target (`AGENTS.md` §2 rule 5) and
  put to the owner (§9; `ITEM.md`, R2, which quotes the printed Fact 4.16 with the counterexample
  above).
* **No range is printed** in Fact 4.16. It is read for `n ≥ 1` (for `n = 0` every unitary is a
  phase, so all Choi states agree up to a phase) and for `ε ≤ ε₀`, an absolute constant chosen
  before `n` and `ε`.
* **`N = (1/ε)^{Θ(4^n)}`** is read with explicit constants chosen first:
  `(1/ε)^{c₁ 4^n} ≤ N ≤ (1/ε)^{c₂ 4^n}`.
* **The separation of the unitaries.** The proof of Fact 4.16 asks for unitaries `(√2 ε)`-far
  apart and then reuses the proof of Fact 4.15, which starts from unitaries `(10ε)`-far apart. The
  argument of p. 27 needs `10ε`; the proof here uses `10ε`, and `30ε` for the exponents. This
  changes no claim.

## Not stated

* Fact 4.15 (diagonal unitaries): the family's lower bound does not use it. Its proof's phase
  argument is used inside the proof of `Fact_4_16_restricted`.
* Fact 4.7, Propositions 4.6, 4.12, 4.13 and Theorems 4.1–4.3: other items (GKWLOWER).
-/

namespace QAlgLib.GKWPACK

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open scoped InnerProductSpace

noncomputable section

/-- **The normalized Hilbert–Schmidt norm** (p. 27): "if `A` is a `d × d` matrix we write
`‖A‖_HS = √(Tr(A†A)/d)`". Here `d` is the number of basis labels. The trace of `A†A` is real and
nonnegative; the definition takes its real part. -/
def hsNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt ((trace (Aᴴ * A)).re / Fintype.card ι)

/-- **Eqs. (66)–(68)** (p. 25, in the proof of Fact 4.7), for unit vectors `|φ⟩, |ψ⟩` in `ℂ^ι`,
any finite `ι`:
`½‖|φ⟩⟨φ| − |ψ⟩⟨ψ|‖₁ = √(1 − |⟨φ|ψ⟩|²) ≥ √(1 − |⟨φ|ψ⟩|) = (1/√2)√(2 − 2|⟨φ|ψ⟩|)` (66)
`= (1/√2)√(2 − 2 max_{θ∈[0,2π)} Re(e^{iθ}⟨φ|ψ⟩))` (67)
`= (1/√2) · min_{θ∈[0,2π)} ‖|φ⟩ − e^{iθ}|ψ⟩‖` (68).
(67) is stated as: the maximum exists and equals `|⟨φ|ψ⟩|`; (68) as: the minimum exists and equals
`√(2 − 2|⟨φ|ψ⟩|)`. `⟪φ, ψ⟫_ℂ` is `⟨φ|ψ⟩`, conjugate-linear in `φ`. -/
def Eq_66_68 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (φ ψ : EuclideanSpace ℂ ι), ‖φ‖ = 1 → ‖ψ‖ = 1 →
    traceDist (ketbra φ) (ketbra ψ) = √(1 - ‖⟪φ, ψ⟫_ℂ‖ ^ 2) ∧
    √(1 - ‖⟪φ, ψ⟫_ℂ‖) ≤ √(1 - ‖⟪φ, ψ⟫_ℂ‖ ^ 2) ∧
    √(1 - ‖⟪φ, ψ⟫_ℂ‖) = 1 / √2 * √(2 - 2 * ‖⟪φ, ψ⟫_ℂ‖) ∧
    IsGreatest ((fun θ : ℝ => (Complex.exp (θ * Complex.I) * ⟪φ, ψ⟫_ℂ).re) ''
      Set.Ico 0 (2 * Real.pi)) ‖⟪φ, ψ⟫_ℂ‖ ∧
    IsLeast ((fun θ : ℝ => ‖φ - Complex.exp (θ * Complex.I) • ψ‖) '' Set.Ico 0 (2 * Real.pi))
      (√(2 - 2 * ‖⟪φ, ψ⟫_ℂ‖))

/-- **Eqs. (75)–(77)** (p. 27, the proof of Fact 4.14): for `n`-qubit unitaries `U, V` and every
angle `θ`, `‖|ι_U⟩ − e^{iθ}|ι_V⟩‖² = ‖U − e^{iθ}V‖²_HS`. -/
def Eq_75_77 : Prop :=
  ∀ (n : ℕ) (U V : Op n), U ∈ unitaryGroup (Qubits n) ℂ → V ∈ unitaryGroup (Qubits n) ℂ →
    ∀ θ : ℝ, ‖choiState U - Complex.exp (θ * Complex.I) • choiState V‖ ^ 2 =
      hsNorm (U - Complex.exp (θ * Complex.I) • V) ^ 2

/-- **Fact 4.14**, Eq. (74) (p. 27): for `n`-qubit unitaries `U, V`,
`½‖|ι_U⟩⟨ι_U| − |ι_V⟩⟨ι_V|‖₁ ≥ (1/√2) · min_{θ∈[0,2π)} ‖U − e^{iθ} · V‖_HS`.
The minimum `m` exists, and the trace distance is at least `m/√2`. -/
def Fact_4_14 : Prop :=
  ∀ (n : ℕ) (U V : Op n), U ∈ unitaryGroup (Qubits n) ℂ → V ∈ unitaryGroup (Qubits n) ℂ →
    ∃ m : ℝ,
      IsLeast ((fun θ : ℝ => hsNorm (U - Complex.exp (θ * Complex.I) • V)) ''
        Set.Ico 0 (2 * Real.pi)) m ∧
      1 / √2 * m ≤ traceDist (ketbra (choiState U)) (ketbra (choiState V))

/-- p. 28: "Let `A` be a skew Hermitian matrix (i.e., `A + A† = 0`). Then `e^A` is a unitary." -/
def ExpUnitary : Prop :=
  ∀ (n : ℕ) (A : Op n), A + Aᴴ = 0 → NormedSpace.exp A ∈ unitaryGroup (Qubits n) ℂ

/-- **Eqs. (78)–(80)** (p. 28), with operator norms in the hypothesis (issue USYN-19). For
skew-Hermitian `n`-qubit `A, B` whose operator norms are at most `1/2`,
`‖e^A − e^B‖_HS ≥ (2 − √e)‖A − B‖_HS ≥ ‖A − B‖_HS/3`.
The printed hypothesis is `‖A‖_HS, ‖B‖_HS ≤ 1/2`, under which (80) is false (see the header). -/
def Eq_78_80 : Prop :=
  ∀ (n : ℕ) (A B : Op n), A + Aᴴ = 0 → B + Bᴴ = 0 → ‖act A‖ ≤ 1 / 2 → ‖act B‖ ≤ 1 / 2 →
    (2 - √(Real.exp 1)) * hsNorm (A - B) ≤ hsNorm (NormedSpace.exp A - NormedSpace.exp B) ∧
    hsNorm (A - B) / 3 ≤ (2 - √(Real.exp 1)) * hsNorm (A - B)

/-- **Fact 4.16** (p. 28), in a range that its printed proof supports once the line before (80) is
corrected (issue USYN-19). Printed:
"There are `N = (1/ε)^{Θ(4^n)}` `n`-qubit unitaries `U_1, …, U_N` such that the pairwise trace
distance between their Choi states is at least `ε`." Here: there are constants `c₁, c₂, ε₀ > 0`
such that for every `n ≥ 1` and every `ε` with `0 < ε ≤ ε₀` and `ε ≤ 2^{-n}` there are `N`
`n`-qubit unitaries, `(1/ε)^{c₁ 4^n} ≤ N ≤ (1/ε)^{c₂ 4^n}`, whose Choi states are pairwise at trace
distance at least `ε`. -/
def Fact_4_16_restricted : Prop :=
  ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε ≤ ((2 : ℝ) ^ n)⁻¹ →
      ∃ N : ℕ, (1 / ε) ^ (c₁ * 4 ^ n) ≤ (N : ℝ) ∧ (N : ℝ) ≤ (1 / ε) ^ (c₂ * 4 ^ n) ∧
        ∃ U : Fin N → Op n, (∀ j, U j ∈ unitaryGroup (Qubits n) ℂ) ∧
          ∀ j k, j ≠ k → ε ≤ traceDist (ketbra (choiState (U j))) (ketbra (choiState (U k)))

/-- The statement of item `GKWPACK`. -/
def Statement : Prop :=
  Eq_66_68 ∧ Eq_75_77 ∧ Fact_4_14 ∧ ExpUnitary ∧ Eq_78_80 ∧ Fact_4_16_restricted

end

end QAlgLib.GKWPACK
