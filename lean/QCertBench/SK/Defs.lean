import Mathlib

/-!
# SK: the Solovay–Kitaev theorem and algorithm (definitions)

Item `SK` (`items/SK/ITEM.md`), library block `sk`, which uses blocks `circuit` (a gate sequence),
`opnorm` (Mathlib's L2 operator norm on matrices), `matexp` (Mathlib's `NormedSpace.exp`) and
`hybrid`. This file only defines; `QCertBench.SK.Statement` states the item's claims. Every
definition below is part of the frozen statement.

## Source

C. M. Dawson, M. A. Nielsen, *The Solovay-Kitaev algorithm*, arXiv:quant-ph/0505030v2 (library
source `DN05`, registry key `arxiv:quant-ph/0505030`): Definition 1 (p. 2), §2 (p. 3), the
pseudocode of §3 and §5.1 (pp. 4–5, 10), Eqs. (1), (7) (pp. 6–7) and §5.1–5.2 (pp. 10–13).
Formulas checked against rendered PDF pages on 2026-11-09.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Qudit.** Gates on a `d`-dimensional qudit are `d × d` complex matrices indexed by `Fin d`
  (`Mat d`); `SU(d)` is Mathlib's `Matrix.specialUnitaryGroup`, unitary with determinant `1`.
  Every `d : ℕ` is allowed.
* **Distance.** `d(U, S) ≡ ‖U − S‖`, Mathlib's L2 operator norm (`opDist`; DN05 §2,
  "`d(U, S) ≡ ‖U − S‖ ≡ sup_{‖ψ‖=1} ‖(U − S)ψ‖`"). It is the only norm on `Matrix` in scope.
* **Sequences** (block `circuit`). A sequence of gates is a list `[g₁, …, g_m]` of matrices; it
  is a sequence *from `𝒢`* when every entry lies in the finite set `𝒢` (`IsSeq`). Following DN05
  §2 ("the 'sequence' `g₁, g₂, …` corresponds to the unitary formed by applying `g₁, g₂, …` in the
  reverse order"), its operator is the product `g₁ g₂ ⋯ g_m` (`seqOp`): `g_m` acts first. Its
  length is the list length, the number of gates. The inverse of a sequence is the reversed
  sequence of the inverse (adjoint) gates (`seqInv`; DN05 §2). CIRCUIT's `Circuit` model is for
  qubit registers (`d = 2ⁿ`) only, so it is not used here; `Sanity.lean` checks that for `d = 2`
  a sequence is a one-qubit CIRCUIT circuit with the same operator, gate count and inverse.
* **Instruction set** (`IsInstructionSet`, DN05 Definition 1): a finite set `𝒢` of gates in
  `SU(d)`, closed under `g ↦ g†`, and universal in the sense DN05 spells out ("This means that
  given any quantum gate `U ∈ SU(d)` and any accuracy `ϵ > 0` there exists a product
  `S ≡ g₁ ⋯ g_m` of gates from `𝒢` which is an `ϵ`-approximation to `U`").
* **The algorithm** (`solovayKitaev`) is DN05's pseudocode (§3; §5.1 for qudits), with its two
  subroutines as parameters:
  - "Basic Approximation to `U`": `lookup 𝒢 l₀ U`, a closest sequence (in `opDist`) among the
    sequences from `𝒢` of length at most `l₀` (DN05 §3: "enumerating and storing … instruction
    sequences from `𝒢` … up to some sufficiently large (but fixed) length `l₀`, and then
    providing a lookup routine which, given `U`, returns the closest sequence"). Ties are broken
    by a fixed choice.
  - `GC-Approx-Decompose` (DN05 §5.1): any routine with the property DN05 requires of it
    (`IsGCApproxDecompose`, with constants `c_gc′, c_gc″`): for `Δ ∈ SU(d)` it returns
    `V, W ∈ SU(d)` such that, whenever `d(I, Δ) < ϵ`, `d(VWV†W†, Δ) < c_gc′ ϵ^{3/2}` and
    `d(I, V), d(I, W) < c_gc″ √ϵ`. Membership of `V, W` in `SU(d)` is implicit in DN05 (the
    recursion approximates `V` and `W` by sequences from `𝒢`, which lie in `SU(d)`). The
    statement proves that such a routine exists (DN05 §5.2).
* **Constants and accuracy.** `epsSeq c ϵ₀ n` is `ϵ_n` of DN05 (1), `ϵ_n = c ϵ_{n−1}^{3/2}`;
  `depth c ϵ₀ ϵ` is the depth `n` of DN05 (7), with `⌈·⌉` as `Nat.ceil` (so `0` when its
  argument is `≤ 0`); `skExponent = ln 5 / ln(3/2)` is the exponent of (8). `cApprox c′ c″` is the
  constant of the recursion: DN05's `c_gc′ + c_approx` of (22), made rigorous as
  `c_gc′ + 8 c_gc″ + 4 c_gc″² + 13` (Lemma 1 (14) with `Δ = ϵ`, `δ = c_gc″ √ϵ` and `ϵ ≤ 1`;
  DN05 gives only `c_approx ≈ 8 c_gc″`).
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Gates on a `d`-dimensional qudit: `d × d` complex matrices. -/
abbrev Mat (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℂ

/-- `SU(d)`: unitary `d × d` matrices with determinant `1`. -/
abbrev SU (d : ℕ) : Submonoid (Mat d) := specialUnitaryGroup (Fin d) ℂ

variable {d : ℕ}

/-- DN05 §2: `d(U, S) ≡ ‖U − S‖`, in the L2 operator norm. -/
def opDist (U S : Mat d) : ℝ := ‖U - S‖

/-- The operator of the sequence `[g₁, …, g_m]`: `g₁ g₂ ⋯ g_m` (DN05 §2), `I` for the empty
sequence. -/
def seqOp (S : List (Mat d)) : Mat d := S.prod

/-- `S` is a sequence of gates from `𝒢`. -/
def IsSeq (𝒢 : Finset (Mat d)) (S : List (Mat d)) : Prop := ∀ g ∈ S, g ∈ 𝒢

/-- The inverse sequence: reverse the order and apply the inverse instructions `g†` (DN05 §2). -/
def seqInv (S : List (Mat d)) : List (Mat d) := (S.map conjTranspose).reverse

/-- The group commutator `VWV†W†`. -/
def groupComm (V W : Mat d) : Mat d := V * W * Vᴴ * Wᴴ

/-- **DN05 Definition 1.** An instruction set for a `d`-dimensional qudit: a finite set `𝒢` of
gates with (1) every `g ∈ 𝒢` in `SU(d)`; (2) `g† ∈ 𝒢` for every `g ∈ 𝒢`; (3) `𝒢` universal for
`SU(d)`: every `U ∈ SU(d)` has, for every `ϵ > 0`, a sequence from `𝒢` within `ϵ` of it. -/
def IsInstructionSet (𝒢 : Finset (Mat d)) : Prop :=
  (∀ g ∈ 𝒢, g ∈ SU d) ∧ (∀ g ∈ 𝒢, gᴴ ∈ 𝒢) ∧
    ∀ U ∈ SU d, ∀ ϵ : ℝ, 0 < ϵ → ∃ S, IsSeq 𝒢 S ∧ opDist U (seqOp S) < ϵ

/-- The basic approximation of DN05 §3 (the base case `n = 0`): a closest sequence to `U`, in
`opDist`, among the sequences from `𝒢` of length at most `l₀` (finitely many, and the empty
sequence is one of them). -/
def lookup (𝒢 : Finset (Mat d)) (l₀ : ℕ) (U : Mat d) : List (Mat d) :=
  (Set.exists_min_image {S : List 𝒢 | S.length ≤ l₀}
      (fun S => opDist U (seqOp (S.map Subtype.val)))
      (List.finite_length_le 𝒢 l₀) ⟨[], by simp⟩).choose.map Subtype.val

/-- **DN05 §5.1, `GC-Approx-Decompose`.** `gc` returns, for `Δ ∈ SU(d)`, a pair `(V, W)` in
`SU(d)` such that for every `ϵ > 0` with `d(I, Δ) < ϵ`: `d(VWV†W†, Δ) < c_gc′ ϵ^{3/2}` and
`d(I, V), d(I, W) < c_gc″ √ϵ`. -/
def IsGCApproxDecompose (c' c'' : ℝ) (gc : Mat d → Mat d × Mat d) : Prop :=
  ∀ Δ ∈ SU d, (gc Δ).1 ∈ SU d ∧ (gc Δ).2 ∈ SU d ∧
    ∀ ϵ : ℝ, 0 < ϵ → opDist 1 Δ < ϵ →
      opDist (groupComm (gc Δ).1 (gc Δ).2) Δ < c' * ϵ ^ (3 / 2 : ℝ) ∧
      opDist 1 (gc Δ).1 < c'' * Real.sqrt ϵ ∧ opDist 1 (gc Δ).2 < c'' * Real.sqrt ϵ

/-- **DN05's pseudocode** (§3; §5.1 for qudits), with the basic approximation `basic` and the
routine `gc` (`GC-Decompose` / `GC-Approx-Decompose`):

```
function Solovay-Kitaev(Gate U, depth n)
if (n == 0)
   Return Basic Approximation to U
else
   Set U_{n-1} = Solovay-Kitaev(U, n-1)
   Set V, W = GC-Approx-Decompose(U U_{n-1}†)
   Set V_{n-1} = Solovay-Kitaev(V, n-1)
   Set W_{n-1} = Solovay-Kitaev(W, n-1)
   Return U_n = V_{n-1} W_{n-1} V_{n-1}† W_{n-1}† U_{n-1};
```

The returned sequence is `V_{n-1}`, `W_{n-1}`, the inverses of `V_{n-1}` and `W_{n-1}`, and
`U_{n-1}`, concatenated, so its operator is `V_{n-1} W_{n-1} V_{n-1}† W_{n-1}† U_{n-1}`. -/
def solovayKitaev (basic : Mat d → List (Mat d)) (gc : Mat d → Mat d × Mat d) :
    ℕ → Mat d → List (Mat d)
  | 0, U => basic U
  | n + 1, U =>
    let Uprev := solovayKitaev basic gc n U
    let VW := gc (U * (seqOp Uprev)ᴴ)
    let Vprev := solovayKitaev basic gc n VW.1
    let Wprev := solovayKitaev basic gc n VW.2
    Vprev ++ Wprev ++ seqInv Vprev ++ seqInv Wprev ++ Uprev

/-- The constant of the recursion `ϵ_n = c ϵ_{n−1}^{3/2}` for a routine with constants
`c_gc′, c_gc″`: `c_gc′ + 8 c_gc″ + 4 c_gc″² + 13` (DN05 (22), `c_gc′ + c_approx`, with a rigorous
`c_approx` from Lemma 1 for `ϵ ≤ 1`). -/
def cApprox (c' c'' : ℝ) : ℝ := c' + 8 * c'' + 4 * c'' ^ 2 + 13

/-- **DN05 (1):** `ϵ_0` and `ϵ_n = c ϵ_{n−1}^{3/2}`. -/
def epsSeq (c ε₀ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | n + 1 => c * epsSeq c ε₀ n ^ (3 / 2 : ℝ)

/-- **DN05 (7):** the depth for accuracy `ϵ`,
`n = ⌈ ln[ ln(1/ϵc²) / ln(1/ϵ₀c²) ] / ln(3/2) ⌉`, with `c = c_approx`. -/
def depth (c ε₀ ε : ℝ) : ℕ :=
  ⌈Real.log (Real.log (1 / (ε * c ^ 2)) / Real.log (1 / (ε₀ * c ^ 2))) / Real.log (3 / 2)⌉₊

/-- **DN05 (8):** the exponent `ln 5 / ln(3/2) ≈ 3.97` of the sequence length. -/
def skExponent : ℝ := Real.log 5 / Real.log (3 / 2)

end

end QCertBench.SK
