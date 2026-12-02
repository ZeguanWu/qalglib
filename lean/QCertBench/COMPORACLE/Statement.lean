import QCertBench.COMPORACLE.Model
import QCertBench.DENSITY.Model

/-!
# COMPORACLE: Zhandry's compressed oracle (statement)

Item `COMPORACLE` (`items/COMPORACLE/ITEM.md`), library block `comporacle`, the target of family
`COMPORACLE`: K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, arXiv:2010.11658v4 (`CFHL20`), §4 with
Lemma 4.1, Corollary 4.2 (attributed to Zhandry), Lemma 4.3, inequality (8), and Theorem 5.29. The
definitions are in `QCertBench.COMPORACLE.Model`, whose header records the model and quotes the
source. This file states; it proves nothing. `QCertBench.COMPORACLE.Main` states
`statement : Statement`.

## What is stated

* The construction (§4.1, §4.3, §4.4): `CompUnitary`, `PurifiedStart`, `Purification`,
  `CompressedRun`, `FourierAction`, `SupportSize`.
* `Lemma43`: Lemma 4.3 with Figure 1's entry `γ_{⊥,r}` as the lemma's proof derives it (issue
  COMPORACLE-2), and `Ineq8`: inequality (8).
* `Lemma41`: Lemma 4.1. `Corollary42`: Corollary 4.2 (Zhandry).
* `Theorem529`: the collision bound with the source's constants, for `k ≥ 1` (§4.4: `k` is a positive
  integer), and `Theorem529BigO`: its `O(k²q³/M)` form, with the constant chosen first.

## Quantifier order

The constant `C` of `Theorem529BigO` comes first. Then the public data: the domain `X`, the range
`Y`, the parallelism `k`, the rest of the workspace `Z`, the output length `ℓ`; then the algorithm
`A`, its output map and the relation `R`. The random function `H` is averaged inside `probStd`, and an
`Algorithm` holds no oracle, so `A` cannot depend on `H`.

Not stated (reading choices in `ITEM.md`): §2 (the classical warm-up), Appendix A (efficiency), the
general forms of Definition 5.5, Lemma 5.6, Theorems 5.7, 5.9, 5.17, 5.23, 5.26, Corollary 5.27 and
Theorems 5.25, 5.30, §5.3 and §6. Their instances that Theorem 5.29's proof uses are proved, not
stated.
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS QCertBench.DENSITY

/-- **`CFHL20` §4.3**: "`Comp_x|⊥⟩ = |0̂⟩`. This turns `Comp_x` into a unitary on `ℂ[𝒴̄]`, and
correspondingly then for `Comp`." -/
def CompUnitary : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y],
    (comp : Matrix (X → Option Y) (X → Option Y) ℂ) ∈ Matrix.unitaryGroup (X → Option Y) ℂ

/-- **`CFHL20` (6) and §4.1, p. 9**: the purified oracle starts in the uniform superposition of all
function tables, which is `⊗_x |0̂⟩`, and `Comp` maps it to the trivial database:
`|Δ₀⟩ := Comp|Π₀⟩ = ⊗_x Comp_x|0̂⟩ = |⊥⟩`. -/
def PurifiedStart : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y],
    (∀ D : X → Option Y, (purStart : EuclideanSpace ℂ (X → Option Y)) D =
      ∏ x, fourierVec (0 : AddChar Y ℂ) (D x)) ∧
    opAct (comp : Matrix (X → Option Y) (X → Option Y) ℂ) purStart =
      EuclideanSpace.single emptyDB 1

/-- **`CFHL20` §4.1, p. 9**: the purified oracle "is indistinguishable from the original random oracle
for any (quantum) query algorithm since the queries commute with measuring the superposition". After
`t` queries the joint state is `∑_H |ψ_H⟩ ⊗ |H⟩ / √|𝔥|`, where `ψ_H` is the state with the standard
oracle `H`; so the algorithm's own state (the partial trace over the oracle's register) is the
average of `|ψ_H⟩⟨ψ_H|` over a uniformly random `H`. -/
def Purification : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (k : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Work X Y k Z)) (t : ℕ),
    (∀ (H : X → Y) (v : Work X Y k Z), purRun A t (v, tableDB H) =
      ((Real.sqrt (Fintype.card (X → Y)) : ℂ))⁻¹ * A.stateAfter (stdQuery k Z H) t v) ∧
    (∀ (D : X → Option Y) (v : Work X Y k Z), (∃ x, D x = none) → purRun A t (v, D) = 0) ∧
    trOracle (ketbra (purRun A t)) =
      ((Fintype.card (X → Y) : ℂ))⁻¹ • ∑ H : X → Y, ketbra (A.stateAfter (stdQuery k Z H) t)

/-- **`CFHL20` §4.1 and §4.3**: running the algorithm with the compressed oracle (start `|⊥⟩`, every
query `cO = Comp ∘ O ∘ Comp†`) gives `Comp` applied to the run with the purified oracle, after every
number `t` of queries (the commuting diagram of §4.3). -/
def CompressedRun : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (k : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Work X Y k Z)) (t : ℕ),
    compRun A t = opAct (compOn k Z) (purRun A t)

/-- **`CFHL20` §4.3–4.4**: with the response registers in the Fourier basis, a `k`-parallel query of
the compressed oracle acts as `|x⟩|ŷ⟩ ⊗ |Γ⟩ ↦ |x⟩|ŷ⟩ ⊗ cO_{xŷ}|Γ⟩` for every `|Γ⟩ ∈ ℂ[𝔇]`, where
`cO_{xŷ} = cO_{x₁ŷ₁} ⋯ cO_{x_kŷ_k}`. The points `xᵢ` need not be distinct. -/
def FourierAction : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (k : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ)
    (z : Z) (Gamma : EuclideanSpace ℂ (X → Option Y)),
    opAct (cO k Z) (fourierIn xs yh z Gamma) = fourierIn xs yh z (opAct (cOxy xs yh) Gamma)

/-- **`CFHL20` §4.1, p. 9, and Remark 5.8**: "the internal state of the compressed oracle after `q`
queries is supported by state vectors `|D⟩` … for which `D(x) = ⊥` for all but (at most) `q` choices
of `x`", and "the size of a database cannot grow by more than `k` with one `k`-parallel query": after
`t` of its `k`-parallel queries, the compressed run is supported on databases with at most `k t`
entries. -/
def SupportSize : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (k : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Work X Y k Z)) (t : ℕ),
    t ≤ A.queries → ∀ p : Work X Y k Z × (X → Option Y), compRun A t p ≠ 0 → dbSize p.2 ≤ k * t

/-- **`CFHL20` Lemma 4.3**: "For any `ŷ ≠ 0`, in the computational basis the unitary `cO_{xŷ}` on
`ℂ^{M+1}` is represented by the matrix given in Figure 1; i.e, for all `r, u ∈ 𝒴̄ := 𝒴 ∪ {⊥}` it holds
that `⟨u|cO_{xŷ}|r⟩ = γ^ŷ_{u,r}`. Furthermore, `cO_{x,0̂} = I`." The entry `γ_{⊥,r}` is `ŷ(r)/√M`, as the
lemma's proof derives it; Figure 1 prints `ŷ*(r)/√M`, which makes the matrix non-unitary for
`𝒴 = ℤ₃` (issue COMPORACLE-2). -/
def Lemma43 : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (yh : AddChar Y ℂ),
    (yh ≠ 0 → ∀ u r : Option Y, cOreg yh u r = gamma yh u r) ∧
    cOreg (0 : AddChar Y ℂ) = 1

/-- **`CFHL20` (8)**: for any `L ⊆ 𝒴` (so `⊥ ∉ L`) and any `ŷ`,
`∑_r P̃[r ≠ U ∈ L | r, ŷ] ≤ 10 P[U ∈ L] = 10|L|/M`, where `P̃[U = u | r, ŷ] = |γ^ŷ_{u,r}|²
= |⟨u|cO_{xŷ}|r⟩|²` and `r` ranges over `𝒴 ∪ {⊥}`. -/
def Ineq8 : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (yh : AddChar Y ℂ) (L : Finset Y),
    ∑ r : Option Y, ∑ u ∈ L, (if some u ≠ r then ‖cOreg yh (some u) r‖ ^ 2 else 0) ≤
      10 * #L / Fintype.card Y

/-- **`CFHL20` Lemma 4.1** (originally by Zhandry): "Consider an arbitrary (normalized)
`|Π⟩ ∈ ℂ[𝔥]`, and let `|Δ⟩ = Comp|Π⟩` in `ℂ[𝔇]` be the corresponding 'compressed database'. Let
`x = (x₁, …, x_ℓ)` consist of pairwise distinct `xᵢ ∈ 𝒳`, let `y = (y₁, …, y_ℓ) ∈ 𝒴^ℓ`, and set
`P_x := |y₁⟩⟨y₁| ⊗ ⋯ ⊗ |y_ℓ⟩⟨y_ℓ|` with the understanding that `|yᵢ⟩⟨yᵢ|` acts on register `xᵢ`. Then
`‖P_x|Π⟩‖ ≤ ‖P_x|Δ⟩‖ + √(ℓ/M)`." -/
def Lemma41 : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (ℓ : ℕ) (xs : Fin ℓ → X) (ys : Fin ℓ → Y) (Pi : EuclideanSpace ℂ (X → Y)),
    Function.Injective xs → ‖Pi‖ = 1 →
    ‖projH xs ys Pi‖ ≤ ‖projD xs ys (compress Pi)‖ + Real.sqrt (ℓ / Fintype.card Y)

/-- **`CFHL20` Corollary 4.2** (Zhandry): "Let `R ⊆ 𝒳^ℓ × 𝒴^ℓ` be a relation. Let `𝒜` be an oracle
quantum algorithm that outputs `x ∈ 𝒳^ℓ` and `y ∈ 𝒴^ℓ` [printed: `𝒳^ℓ`, issue COMPORACLE-3]. Let `p` be
the probability that `y = H(x)` and `(x, y) ∈ R` when `𝒜` has interacted with the standard random
oracle, initialized with a uniformly random function `H`. Similarly, let `p'` be the probability that
`y = D(x)` and `(x, y) ∈ R` when `𝒜` has interacted with the compressed oracle instead and `D` is
obtained by measuring its internal state (in the computational basis). Then `√p ≤ √p' + √(ℓ/M)`."

The algorithm makes `k`-parallel queries for any `k` (`k = 1` is the sequential case) and its output
`(x, y) = out v` is read from the label `v` of its measured workspace. The entries of `x` need not be
distinct. -/
def Corollary42 : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (k : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (ℓ : ℕ)
    (A : Algorithm (Work X Y k Z)) (out : Work X Y k Z → (Fin ℓ → X) × (Fin ℓ → Y))
    (R : (Fin ℓ → X) × (Fin ℓ → Y) → Prop) [DecidablePred R],
    Real.sqrt (probStd A fun H v => (∀ i, (out v).2 i = H ((out v).1 i)) ∧ R (out v)) ≤
      Real.sqrt (probComp A fun D v => (∀ i, D ((out v).1 i) = some ((out v).2 i)) ∧ R (out v)) +
        Real.sqrt (ℓ / Fintype.card Y)

/-- **`CFHL20` Theorem 5.29**: "The probability `p` of any `k`-parallel `q`-query algorithm outputting a
collision is bounded by `p ≤ (2(q+1)ek√(10(q+1)/M) + √(2/M))² = O(k²q³/M)`." A collision is an output
`(x, x')` with `x ≠ x'` and `H(x) = H(x')`; `q` is the algorithm's query count and `k ≥ 1` (§4.4). -/
def Theorem529 : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (k : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z]
    (A : Algorithm (Work X Y k Z)) (out : Work X Y k Z → X × X),
    1 ≤ k →
    probStd A (fun H v => (out v).1 ≠ (out v).2 ∧ H (out v).1 = H (out v).2) ≤
      (2 * (A.queries + 1) * Real.exp 1 * k *
          Real.sqrt (10 * (A.queries + 1) / Fintype.card Y) +
        Real.sqrt (2 / Fintype.card Y)) ^ 2

/-- **`CFHL20` Theorem 5.29, the `O(k²q³/M)` form**, with the constant `C` chosen before everything
else, for `k ≥ 1` and `q ≥ 1` (for `q = 0` the right-hand side `k²q³/M` is `0`, while a guess still
finds a collision with probability up to `1/M`). -/
def Theorem529BigO : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
      (k : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z]
      (A : Algorithm (Work X Y k Z)) (out : Work X Y k Z → X × X),
      1 ≤ k → 1 ≤ A.queries →
      probStd A (fun H v => (out v).1 ≠ (out v).2 ∧ H (out v).1 = H (out v).2) ≤
        C * k ^ 2 * A.queries ^ 3 / Fintype.card Y

/-- The item's statement: the construction, Lemmas 4.1 and 4.3, inequality (8), Corollary 4.2 and
Theorem 5.29. -/
def Statement : Prop :=
  CompUnitary ∧ PurifiedStart ∧ Purification ∧ CompressedRun ∧ FourierAction ∧ SupportSize ∧
    Lemma43 ∧ Ineq8 ∧ Lemma41 ∧ Corollary42 ∧ Theorem529 ∧ Theorem529BigO

end QCertBench.COMPORACLE
