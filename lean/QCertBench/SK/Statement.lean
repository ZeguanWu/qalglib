import QCertBench.SK.Defs

/-!
# SK: the Solovay–Kitaev theorem and algorithm (statement)

Item `SK` (`items/SK/ITEM.md`), library block `sk`. The definitions are in `QCertBench.SK.Defs`,
whose header records the model. This file states; it proves nothing. `QCertBench.SK.Main` states
`statement : Statement`, which step 3 proves.

## Target

C. M. Dawson, M. A. Nielsen, arXiv:quant-ph/0505030v2 (library source `DN05`), checked against
rendered PDF pages on 2026-11-09:

> Theorem 1 (Solovay-Kitaev) Let `𝒢` be an instruction set for `SU(d)`, and let a desired
> accuracy `ϵ > 0` be given. There is a constant `c` such that for any `U ∈ SU(d)` there exists
> a finite sequence `S` of gates from `𝒢` of length `O(log^c(1/ϵ))` and such that `d(U, S) < ϵ`.
>
> … the proof we describe gives `c ≈ 3.97`.

* `Lemma1`: DN05 Lemma 1, Eq. (14), as printed.
* `Lemma2`: DN05 Lemma 2, Eqs. (24)–(25), as printed.
* `Lemma3`: DN05 Lemma 3, Eq. (32), with "for some constant `c₁`" (the value `c₁ ≈ 4` is not
  stated: DN05 does not prove it).
* `GCApproxDecompose`: DN05 §5.2, "our goal is to show that if `U` satisfies `d(I, U) < ϵ` then
  there exist `V` and `W` satisfying `d(VWV†W†, U) < c_gc′ ϵ^{3/2}` and such that
  `d(I, V), d(I, W) < c_gc″ √ϵ`, for some constants `c_gc′` and `c_gc″`", in the form the
  algorithm uses: one routine for every `U ∈ SU(d)`, with `V, W ∈ SU(d)`. DN05's own combination
  (33) has a sign slip (see `ITEM.md`), so the statement asks only for some constants.
* `BasicApproximation`: DN05 §3, "Since `ϵ₀` is a constant, in principle this preprocessing stage
  may be accomplished simply by enumerating … up to some sufficiently large (but fixed) length
  `l₀`": for every `ϵ₀ > 0` some table length `l₀` makes `lookup` an `ϵ₀`-approximation.
* `Recursion`: DN05 §3/§5.1, the algorithm with any routines meeting the specifications returns a
  sequence from `𝒢` with error `< ϵ_n` of (1) and length at most `5ⁿ l₀` ((2), (5)), provided
  `ϵ₀ c_approx² < 1` (DN05: "we must have `ϵ₀ < 1/c²_approx`").
* `Eq4`: DN05 (4), `ϵ_n = (1/c²_approx)(ϵ₀ c²_approx)^{(3/2)ⁿ}`.
* `Theorem1Algorithm`: DN05 (7)–(8): with the depth `n` of (7), the algorithm's sequence is within
  `ϵ` of `U` for every `ϵ > 0`, and has length at most `C ln^{ln 5/ln(3/2)}(1/ϵ)` for
  `ϵ ≤ 1/2`, with `C` chosen before `ϵ` and `U`.
* `Theorem1`: Theorem 1 as printed, with `c = ln 5 / ln(3/2)`.

## Readings (see `ITEM.md`)

* `O(log^c(1/ϵ))` is `∃ C`, chosen after `𝒢` (and `d`) and before `ϵ` and `U`, with the bound
  `C · ln(1/ϵ)^c` for `0 < ϵ ≤ 1/2`, where `ln(1/ϵ) ≥ ln 2 > 0` (as `ϵ → 1`, `ln(1/ϵ) → 0` while
  a general `U` needs at least one gate). `log` is the natural logarithm, as in (8); another
  base changes only `C`.
* The exponent `c` is `ln 5 / ln(3/2)`, which DN05 (8) gives and rounds to `3.97`.
* The routine constants `c_gc′, c_gc″`, `c_approx`, `ϵ₀`, `l₀` and `C` may depend on `d` and `𝒢`,
  as DN05's do; `c₁` of Lemma 3 is one constant for all `d`.

## Not stated (see `ITEM.md`)

* The classical running time `O(log^{2.71}(1/ϵ))` ((3), (6), (9)), and the `O(log^{3.97}(1/ϵ))`
  time without pointers: no cost model for classical computation with exact real arithmetic
  (DN05's own caveat at the end of §3).
* The approximate values `c_gc ≈ 1/√2`, `c_approx ≈ 8 c_gc ≈ 4√2`, `ϵ₀ < 1/32`, `c₁ ≈ 4`,
  `c_gc″ ≈ d^{1/4} √((d−1)/2)`, `c_gc′ ≈ 4 d^{3/4} ((d−1)/2)^{3/2}`, the numerical `ϵ₀ ≈ 0.14`,
  `l₀ = 16` for `{H, T, T†}`, and the table-size estimate (23): stated without proof.
* §4.1 (balanced commutators in `SU(2)`, Eqs. (10)–(13)): a sketch without a rigorous constant;
  not needed, since §5.2 covers `d = 2`.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **DN05 Lemma 1, Eq. (14).** If `V, W, Ṽ, W̃` are unitaries with `d(V, Ṽ), d(W, W̃) < Δ` and
`d(I, V), d(I, W) < δ`, then
`d(VWV†W†, ṼW̃Ṽ†W̃†) < 8Δδ + 4Δδ² + 8Δ² + 4Δ³ + Δ⁴`. (`V'`, `W'` are `Ṽ`, `W̃`.) -/
def Lemma1 : Prop :=
  ∀ (d : ℕ) (V W V' W' : Mat d) (Δ δ : ℝ),
    V ∈ unitaryGroup (Fin d) ℂ → W ∈ unitaryGroup (Fin d) ℂ →
    V' ∈ unitaryGroup (Fin d) ℂ → W' ∈ unitaryGroup (Fin d) ℂ →
    opDist V V' < Δ → opDist W W' < Δ → opDist 1 V < δ → opDist 1 W < δ →
    opDist (groupComm V W) (groupComm V' W') <
      8 * Δ * δ + 4 * Δ * δ ^ 2 + 8 * Δ ^ 2 + 4 * Δ ^ 3 + Δ ^ 4

/-- **DN05 Lemma 2, Eqs. (24)–(25).** For a traceless `d × d` Hermitian `H` there are Hermitian
`F, G` with `[F, G] = iH` and `‖F‖, ‖G‖ ≤ d^{1/4} ((d − 1)/2)^{1/2} √‖H‖`. -/
def Lemma2 : Prop :=
  ∀ (d : ℕ) (H : Mat d), H.IsHermitian → H.trace = 0 →
    ∃ F G : Mat d, F.IsHermitian ∧ G.IsHermitian ∧ F * G - G * F = Complex.I • H ∧
      ‖F‖ ≤ (d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖ ∧
      ‖G‖ ≤ (d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖

/-- **DN05 Lemma 3, Eq. (32).** There is a constant `c₁` such that for Hermitian `F, G` with
`‖F‖, ‖G‖ < δ`,
`d(exp(iF) exp(iG) exp(−iF) exp(−iG), exp(i × i[F, G])) ≤ c₁ δ³`. -/
def Lemma3 : Prop :=
  ∃ c₁ : ℝ, ∀ (d : ℕ) (F G : Mat d) (δ : ℝ), F.IsHermitian → G.IsHermitian →
    ‖F‖ < δ → ‖G‖ < δ →
    opDist
        (NormedSpace.exp (Complex.I • F) * NormedSpace.exp (Complex.I • G) *
          NormedSpace.exp ((-Complex.I) • F) * NormedSpace.exp ((-Complex.I) • G))
        (NormedSpace.exp (Complex.I • (Complex.I • (F * G - G * F)))) ≤
      c₁ * δ ^ 3

/-- **DN05 §5.2** (balanced commutators in `SU(d)`), as the routine `GC-Approx-Decompose` of
§5.1 needs it: for every `d` there are constants `c_gc′, c_gc″` and a routine `gc` that returns,
for every `Δ ∈ SU(d)`, `V, W ∈ SU(d)` with `d(VWV†W†, Δ) < c_gc′ ϵ^{3/2}` and
`d(I, V), d(I, W) < c_gc″ √ϵ` whenever `d(I, Δ) < ϵ`. -/
def GCApproxDecompose : Prop :=
  ∀ d : ℕ, ∃ (c' c'' : ℝ) (gc : Mat d → Mat d × Mat d), IsGCApproxDecompose c' c'' gc

/-- **DN05 §3, the basic approximation:** for an instruction set `𝒢` and any `ϵ₀ > 0`, a table
of all sequences from `𝒢` up to some fixed length `l₀` gives every `U ∈ SU(d)` a closest
sequence within `ϵ₀`. -/
def BasicApproximation : Prop :=
  ∀ (d : ℕ) (𝒢 : Finset (Mat d)), IsInstructionSet 𝒢 →
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ l₀ : ℕ, ∀ U ∈ SU d, opDist U (seqOp (lookup 𝒢 l₀ U)) < ε₀

/-- **DN05 §3 and §5.1, the recursion, Eqs. (1)–(2) and (5).** Let `𝒢` be an instruction set,
`gc` a `GC-Approx-Decompose` routine with constants `c_gc′, c_gc″`, `c = cApprox c_gc′ c_gc″`,
and `l₀` a table length whose lookup approximates every `U ∈ SU(d)` within `ϵ₀`, where
`0 < ϵ₀` and `ϵ₀ c² < 1`. Then for every depth `n` and `U ∈ SU(d)`, `Solovay-Kitaev(U, n)` is a
sequence from `𝒢` of length at most `5ⁿ l₀` with `d(U, U_n) < ϵ_n`. -/
def Recursion : Prop :=
  ∀ (d : ℕ) (𝒢 : Finset (Mat d)), IsInstructionSet 𝒢 →
    ∀ (c' c'' : ℝ) (gc : Mat d → Mat d × Mat d), IsGCApproxDecompose c' c'' gc →
    ∀ (ε₀ : ℝ) (l₀ : ℕ), 0 < ε₀ → ε₀ * cApprox c' c'' ^ 2 < 1 →
      (∀ U ∈ SU d, opDist U (seqOp (lookup 𝒢 l₀ U)) < ε₀) →
      ∀ (n : ℕ), ∀ U ∈ SU d,
        IsSeq 𝒢 (solovayKitaev (lookup 𝒢 l₀) gc n U) ∧
        (solovayKitaev (lookup 𝒢 l₀) gc n U).length ≤ 5 ^ n * l₀ ∧
        opDist U (seqOp (solovayKitaev (lookup 𝒢 l₀) gc n U)) < epsSeq (cApprox c' c'') ε₀ n

/-- **DN05 (4):** the recurrence (1) solves to `ϵ_n = (1/c²)(ϵ₀ c²)^{(3/2)ⁿ}`. -/
def Eq4 : Prop :=
  ∀ (c ε₀ : ℝ), 0 < c → 0 < ε₀ → ∀ n : ℕ,
    epsSeq c ε₀ n = 1 / c ^ 2 * (ε₀ * c ^ 2) ^ ((3 / 2 : ℝ) ^ n)

/-- **DN05 (7)–(8), the algorithm's guarantee.** Under the hypotheses of `Recursion`, there is a
constant `C` such that for every `ϵ > 0` and `U ∈ SU(d)` the algorithm at the depth `n` of (7)
returns a sequence from `𝒢` within `ϵ` of `U`, of length at most `C ln^{ln 5/ln(3/2)}(1/ϵ)` when
`ϵ ≤ 1/2`. -/
def Theorem1Algorithm : Prop :=
  ∀ (d : ℕ) (𝒢 : Finset (Mat d)), IsInstructionSet 𝒢 →
    ∀ (c' c'' : ℝ) (gc : Mat d → Mat d × Mat d), IsGCApproxDecompose c' c'' gc →
    ∀ (ε₀ : ℝ) (l₀ : ℕ), 0 < ε₀ → ε₀ * cApprox c' c'' ^ 2 < 1 →
      (∀ U ∈ SU d, opDist U (seqOp (lookup 𝒢 l₀ U)) < ε₀) →
      ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ U ∈ SU d,
        IsSeq 𝒢 (solovayKitaev (lookup 𝒢 l₀) gc (depth (cApprox c' c'') ε₀ ε) U) ∧
        opDist U (seqOp (solovayKitaev (lookup 𝒢 l₀) gc (depth (cApprox c' c'') ε₀ ε) U)) < ε ∧
        (ε ≤ 1 / 2 →
          ((solovayKitaev (lookup 𝒢 l₀) gc (depth (cApprox c' c'') ε₀ ε) U).length : ℝ) ≤
            C * Real.log (1 / ε) ^ skExponent)

/-- **DN05 Theorem 1**, with `c = ln 5 / ln(3/2)` (Eq. (8)): for an instruction set `𝒢` for
`SU(d)` there is `C` such that every `U ∈ SU(d)` and `0 < ϵ ≤ 1/2` have a sequence `S` from `𝒢`
of length at most `C ln^c(1/ϵ)` with `d(U, S) < ϵ`. -/
def Theorem1 : Prop :=
  ∀ (d : ℕ) (𝒢 : Finset (Mat d)), IsInstructionSet 𝒢 →
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ U ∈ SU d,
      ∃ S : List (Mat d), IsSeq 𝒢 S ∧ (S.length : ℝ) ≤ C * Real.log (1 / ε) ^ skExponent ∧
        opDist U (seqOp S) < ε

/-- The statement of item `SK`. -/
def Statement : Prop :=
  Lemma1 ∧ Lemma2 ∧ Lemma3 ∧ GCApproxDecompose ∧ BasicApproximation ∧ Recursion ∧ Eq4 ∧
    Theorem1Algorithm ∧ Theorem1

end

end QCertBench.SK
