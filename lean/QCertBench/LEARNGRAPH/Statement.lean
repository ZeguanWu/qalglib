import QCertBench.LEARNGRAPH.Defs

/-!
# LEARNGRAPH: a learning graph gives a span program of witness size its complexity (statement)

Item `LEARNGRAPH` (`items/LEARNGRAPH/ITEM.md`), library block `learngraph`, the target of family
`LEARNGRAPH`: A. Belovs, arXiv:1105.4024v1 (`Bel12`). The definitions are in
`QCertBench.LEARNGRAPH.Defs`, whose header records the model and quotes the source; span programs and
their witness size are item `SPANALG`'s (`QCertBench.SPANALG.Defs`). This file states; it proves
nothing. `QCertBench.LEARNGRAPH.Main` proves `statement : Statement`.

## What is stated (all proved in `Bel12` §3.3)

Theorem 3 (p. 4): "For any learning graph for a function `f : [m]ⁿ → {0, 1}` with complexity `C`,
there exits a bounded error quantum query algorithm for the same function with complexity
`O(C log m)`." Its proof (§3.3, pp. 5–6) builds a span program and estimates its witness size, then
applies Theorem 1. The stated claims are what the proof itself proves:

* `FlowMinAttained`: the minimum over flows in the definition of the complexity for an input (§3.1,
  p. 4) exists whenever there is a flow, so `posComplexityAt` is that minimum.
* `Theorem3Boolean`: the Boolean case `m = 2`. The span program of (1) has `f_P = f` on `D`, a real
  negative witness of size `∑_e w_e` for every 0-input, and a real positive witness of size
  `∑_e p_e²/w_e` for every flow `p` of every 1-input; hence `wsize₀ ≤` the negative complexity,
  `wsize₁ ≤` the positive complexity, and Belovs' `wsize(P, D) ≤ C`.
* `Theorem3Expand`: the non-Boolean case's learning graph `G'` for the encoded function `f'`, with
  `k` times the negative complexity, every flow carried over with `k` times its complexity, and
  complexity at most `k C`.
* `Theorem3Encoded`: the two together: a real span program computing `f'` on the encoded inputs, with
  `wsize(P, D') ≤ k C`.
* `BitsSuffice`: `k = ⌈log₂ m⌉` bits give an injective representation of `[m]`.

## Not stated (`ITEM.md`, R1)

* Theorem 1 (p. 3) is quoted, "a combination of results from [11] and [10]" (issue LEARNGRAPH-1);
  so is the query algorithm in Theorems 3 and 8, which comes from Theorem 1 alone.
* Theorem 8 (p. 12), the learning graph of complexity `O(n^{35/27})` for triangle finding: its
  query conclusion needs Theorem 1, and its proof asserts several steps without proof (issue
  LEARNGRAPH-4).
* Proposition 5, Theorems 6–7, §3.4 and §4 are not claims of the block.

## Quantifier order

In every claim the data (`n`, `m`, `D`, `f`, the learning graph) come first. The span program `P`
is chosen next, from the data alone, and only then come the inputs `x` and the flows `p`. In
`Theorem3Expand` and `Theorem3Encoded`, the representation `enc` and the encoded function `f'` are
chosen before the learning graph `G'` or the span program.
-/

namespace QCertBench.LEARNGRAPH

open Finset QCertBench.SPANALG Matrix

/-- **`Bel12` §3.1**, p. 4: "The complexity for input `x` is the minimum complexity over all possible
flows satisfying these conditions." When `x` has a flow, the minimum is attained, so the `sInf` in
`posComplexityAt` is this minimum. -/
def FlowMinAttained : Prop :=
  ∀ (n : ℕ) (α : Type) (G : LearningGraph n) (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α))
    (x : Fin n → α), (∃ p, G.IsFlow f D x p) →
    ∃ p, G.IsFlow f D x p ∧ G.flowCost p = G.posComplexityAt f D x

/-- **`Bel12` Theorem 3, Boolean case** (§3.3, "Description of the Span Program", "Negative Witness
Size", "Positive Witness Size", pp. 5–6). For every learning graph `G` that is correct for
`f : D → {0, 1}`, `D ⊆ {0, 1}ⁿ`, and in which every 1-input has a flow, there is a real span program
`P` (`SPANALG`'s model) such that

* `P` computes `f` on `D`;
* every `x ∈ D` with `f(x) = 0` has a real negative witness `w'` of size `‖SA†w'‖² = ∑_e w_e`, the
  negative complexity ("we have the size of `w'` equal to `∑_e w_e`");
* every `x ∈ D` with `f(x) = 1` and every flow `p` for `x` give a real positive witness `w` of size
  `‖Sw‖² = ∑_e p_e²/w_e` ("The witness size is `∑_e p_e²/w_e`"); free input vectors cost nothing
  (`Rei09` Definition 2.3; `ITEM.md`, R6);
* hence `wsize₀(P, D)` is at most the negative complexity, `wsize₁(P, D)` at most the positive
  complexity, and `wsize(P, D) = √(wsize₀ wsize₁)` at most the complexity `C`. -/
def Theorem3Boolean : Prop :=
  ∀ (n : ℕ) (D : Finset (Fin n → Fin 2)) (f : (Fin n → Fin 2) → Fin 2) (G : LearningGraph n),
    G.IsCorrect f D → G.HasFlows f D →
    ∃ (ι I : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype I) (_ : DecidableEq I)
      (P : SpanProgram n ι I),
      IsRealProgram P ∧
      (∀ x ∈ D, P.eval x = f x) ∧
      (∀ x ∈ D, f x = 0 → ∃ w : ι → ℂ, IsRealVec w ∧ P.IsWitness0 x w ∧
        sqNorm (P.Smat 1 *ᵥ (P.Aᴴ *ᵥ w)) = G.negComplexity) ∧
      (∀ x ∈ D, f x = 1 → ∀ p, G.IsFlow f D x p → ∃ w : I → ℂ, IsRealVec w ∧ P.IsWitness1 x w ∧
        sqNorm (P.Smat 1 *ᵥ w) = G.flowCost p) ∧
      wsizeB P D f 0 ≤ G.negComplexity ∧
      wsizeB P D f 1 ≤ G.posComplexity f D ∧
      wsizeGM P D f ≤ G.complexity f D

/-- **`Bel12` Theorem 3, non-Boolean case: the learning graph `G'`** (§3.3, p. 6). For `m ≥ 2`, a
learning graph `G` for `f : D → {0, 1}`, `D ⊆ [m]ⁿ`, with a flow for every 1-input, an injective
representation `enc` of `[m]` by `k` bits, and any Boolean `f'` "obtained from `f` by encoding the
inputs variables" (`f'(enc(x)) = f(x)` on `D`), there is a learning graph `G'` on the `n k` Boolean
variables that is correct for `f'` on `D' = enc(D)`, has a flow for every 1-input, has `k` times the
negative complexity ("Clearly, the negative complexity of `G'` is `k` times the negative complexity of
`G`"), carries every flow of `G` for `x` to a flow of `G'` for `enc(x)` with `k` times its complexity
("This increases the complexity of the flow `k` times"), and has complexity at most `k` times that of
`G` ("Hence, the complexity of `G'` is at most `k` times the complexity of `G`"). -/
def Theorem3Expand : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → ∀ (D : Finset (Fin n → Fin m)) (f : (Fin n → Fin m) → Fin 2)
    (G : LearningGraph n), G.IsCorrect f D → G.HasFlows f D →
    ∀ (k : ℕ) (enc : Fin m → Fin k → Fin 2), Function.Injective enc →
    ∀ f' : (Fin (n * k) → Fin 2) → Fin 2, (∀ x ∈ D, f' (encodeInput enc x) = f x) →
    ∃ G' : LearningGraph (n * k),
      G'.IsCorrect f' (D.image (encodeInput enc)) ∧
      G'.HasFlows f' (D.image (encodeInput enc)) ∧
      G'.negComplexity = k * G.negComplexity ∧
      (∀ x ∈ D, f x = 1 → ∀ p, G.IsFlow f D x p → ∃ p',
        G'.IsFlow f' (D.image (encodeInput enc)) (encodeInput enc x) p' ∧
        G'.flowCost p' = k * G.flowCost p) ∧
      G'.posComplexity f' (D.image (encodeInput enc)) ≤ k * G.posComplexity f D ∧
      G'.complexity f' (D.image (encodeInput enc)) ≤ k * G.complexity f D

/-- **`Bel12` Theorem 3, non-Boolean case: the span program** (§3.3, p. 6: "for `G'`, we can apply the
construction from the first part of the proof"). Under the hypotheses of `Theorem3Expand`, there is a
real span program on the `n k` Boolean variables that computes `f'` on `D' = enc(D)` (so
`f_P(enc(x)) = f(x)` for `x ∈ D`), with `wsize₀(P, D') ≤ k` times the negative complexity of `G`,
`wsize₁(P, D') ≤ k` times its positive complexity, and `wsize(P, D') ≤ k C`. -/
def Theorem3Encoded : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → ∀ (D : Finset (Fin n → Fin m)) (f : (Fin n → Fin m) → Fin 2)
    (G : LearningGraph n), G.IsCorrect f D → G.HasFlows f D →
    ∀ (k : ℕ) (enc : Fin m → Fin k → Fin 2), Function.Injective enc →
    ∀ f' : (Fin (n * k) → Fin 2) → Fin 2, (∀ x ∈ D, f' (encodeInput enc x) = f x) →
    ∃ (ι I : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype I) (_ : DecidableEq I)
      (P : SpanProgram (n * k) ι I),
      IsRealProgram P ∧
      (∀ x' ∈ D.image (encodeInput enc), P.eval x' = f' x') ∧
      (∀ x ∈ D, P.eval (encodeInput enc x) = f x) ∧
      wsizeB P (D.image (encodeInput enc)) f' 0 ≤ k * G.negComplexity ∧
      wsizeB P (D.image (encodeInput enc)) f' 1 ≤ k * G.posComplexity f D ∧
      wsizeGM P (D.image (encodeInput enc)) f' ≤ k * G.complexity f D

/-- **`Bel12` §3.3**: "Fix a representation of elements of `[m]` using `k = ⌈log m⌉` bits": such an
injective representation exists, with `⌈log₂ m⌉ = Nat.clog 2 m`. -/
def BitsSuffice : Prop :=
  ∀ m : ℕ, ∃ enc : Fin m → Fin (Nat.clog 2 m) → Fin 2, Function.Injective enc

/-- The item's claims: `Bel12` Theorem 3 as far as its own proof goes (`ITEM.md`, R1). -/
def Statement : Prop :=
  FlowMinAttained ∧ Theorem3Boolean ∧ Theorem3Expand ∧ Theorem3Encoded ∧ BitsSuffice

end QCertBench.LEARNGRAPH
