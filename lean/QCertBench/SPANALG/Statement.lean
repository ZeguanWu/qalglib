import QCertBench.SPANALG.Defs
import QCertBench.ADVPOS.Model

/-!
# SPANALG: span programs, witness size and the effective spectral gap (statement)

Item `SPANALG` (`items/SPANALG/ITEM.md`), library block `spanalg`, the target of family `SPAN`:
B. W. Reichardt, arXiv:0904.2759v1 (`Rei09`). The definitions are in `QCertBench.SPANALG.Defs`, whose
header records the model and quotes the source. This file states; it proves nothing.
`QCertBench.SPANALG.Main` proves `statement : Statement`.

## What is stated (all proved in `Rei09`)

* `Lemma22`: Lemma 2.2, both forms (p. 7).
* `WsizeAttained`: the minima of Definition 2.3 exist ("there is a witness", "the minimum").
* `Theorem52`: Theorem 5.2, canonical span programs (pp. 25–27), without its sentence "If `P` is real,
  then so is `P̂`" (`ITEM.md`, R6).
* `Theorem85`: Theorem 8.5, the eigenvalue-zero analysis of `G_P(x)` (pp. 36–37).
* `Lemma810`, `Theorem89`: Lemma 8.10 and Theorem 8.9 (pp. 39–41).
* `Theorem87`: Theorem 8.7, the small-eigenvalue analysis of a bipartite graph (p. 38).
* `Theorem83`: Theorem 8.3, witness size controls the effective spectral gap (pp. 34–35). Its last
  inequality `≤ 16c²` is stated where `wsize(P, 𝒟) ≥ 1`; for `wsize(P, 𝒟) < 1` it is false
  (`ITEM.md`, R9, issue SPANALG-3).
* `Theorem61Lower`: the inequality `inf_P wsize_s(P, 𝒟) ≥ Adv^±_s(f)` of Theorem 6.1 (p. 27), which
  is `Rei09`'s direct proof of [RŠ08]'s Theorem 2.8 (p. 11).
* `Theorem14Lower`: the lower bound `Q(f) = Ω(Adv^±(f))` of Theorems 1.4 and 10.1 (pp. 6, 54), which
  the source takes from [HLS07] (Theorem 2.6); here it comes from item `ADVGEN`.

## Not stated (`ITEM.md`, R1)

Theorem 1.3 and the upper bound of Theorem 1.4: their proof quotes [CGM+08] (Theorem 9.11) in a
continuous-time query model the source does not define (issue SPANALG-1). The equality and its
attainment in Theorem 6.1, Theorem 6.2 and Theorem 7.1: they rest on SDP duality cited to
[Lov03, Theorem 3.4] (issue SPANALG-2).

## Quantifier order

In `Theorem14Lower` the constant `C` comes first, then the public data (`n`, the workspace, `𝒟`, `f`),
then the algorithm and the measurement, then the inputs (inside `ComputesOn`). In `Theorem83` the
span program `P'` is chosen after `P` and `𝒟`, before the input `x`, the eigenbasis and `c`.
-/

namespace QCertBench.SPANALG

open Matrix Finset QCertBench.ADVGEN QCertBench.ADVPOS QCertBench.HELSTROM
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The eigenvalue-zero equations of `M` at every vertex except the output vertex `μ₀`: "all the
eigenvalue-zero eigenvector equations ..., except for the constraint at the output vertex `μ₀`"
(`Rei09` Theorem 8.5). -/
def ZeroExceptOutput {T U : Type*} [Fintype T] [Fintype U] (M : Matrix (T ⊕ (Unit ⊕ U)) (T ⊕ (Unit ⊕ U)) ℂ)
    (ψ : T ⊕ (Unit ⊕ U) → ℂ) : Prop :=
  ∀ v, v ≠ outVertex → (M *ᵥ ψ) v = 0

/-- **`Rei09` Lemma 2.2**, p. 7. "For a span program `P`, `f_P(x) = 1` if and only if
`|t⟩ ∈ Range(AΠ(x))`. Equivalently, `f_P(x) = 0` if and only if
`Π(x)A†|t⟩ ∈ Range[Π(x)A†(1 − |t⟩⟨t|/‖|t⟩‖²)]`." The second form divides by `‖|t⟩‖²`, so it is stated
for `|t⟩ ≠ 0` (`ITEM.md`, R4). -/
def Lemma22 : Prop :=
  ∀ (n : ℕ) (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (P : SpanProgram n ι I) (x : Fin n → Fin 2),
    (P.eval x = 1 ↔ P.target ∈ LinearMap.range (Matrix.mulVecLin (P.A * P.Proj x))) ∧
    (P.target ≠ 0 →
      (P.eval x = 0 ↔
        P.Proj x *ᵥ (P.Aᴴ *ᵥ P.target) ∈
          LinearMap.range (Matrix.mulVecLin (P.Proj x * P.Aᴴ *
            (1 - ((sqNorm P.target : ℂ)⁻¹) • Matrix.vecMulVec P.target (star P.target))))))

/-- **`Rei09` Definition 2.3**, p. 8: "If `f_P(x) = 1`, then `|t⟩ ∈ Range(AΠ(x))`, so there is a witness
…  Then `wsize_s(P, x)` is the minimum squared length of any such witness, weighted by the costs"; "If
`f_P(x) = 0` … there is a witness `|w'⟩ ∈ V` satisfying `⟨t|w'⟩ = 1` and `Π(x)A†|w'⟩ = 0`". The minima
exist and are `wsize_s(P, x)`, for costs `s ∈ [0, ∞)ⁿ`. -/
def WsizeAttained : Prop :=
  ∀ (n : ℕ) (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (P : SpanProgram n ι I) (s : Fin n → ℝ) (x : Fin n → Fin 2), (∀ j, 0 ≤ s j) →
    (P.eval x = 1 →
      IsLeast {r | ∃ w, P.IsWitness1 x w ∧ r = sqNorm (P.Smat s *ᵥ w)} (P.wsize s x)) ∧
    (P.eval x = 0 →
      IsLeast {r | ∃ w, P.IsWitness0 x w ∧ r = sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ w))} (P.wsize s x))

/-- **`Rei09` Theorem 5.2**, p. 26. "For any cost vector `s ∈ [0, ∞)ⁿ`, a span program `P` can be converted
to a canonical span program `P̂` that computes the same function `f_P̂ = f_P`, with
`wsize_s(P̂, x) ≤ wsize_s(P, x)` for all `x ∈ Bⁿ`. In fact, for all `x ∈ Bⁿ` with `f_P(x) = 0`,
`wsize_s(P̂, x) = wsize_s(P, x)`, with `|x⟩` itself an optimal witness for `f_P̂(x) = 0`. Moreover, `P̂`
uses the same input vector index sets `I_{j,b}` as `P`, so in particular if `P` is monotone then `P̂` is
also monotone." `P̂`'s index set is `I` without `I_free` ("the free input vectors may be discarded"),
with the same labels. -/
def Theorem52 : Prop :=
  ∀ (n : ℕ) (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (P : SpanProgram n ι I) (s : Fin n → ℝ), (∀ j, 0 ≤ s j) →
    ∃ Q : SpanProgram n {x // P.eval x = 0} {i : I // P.label i ≠ none},
      IsCanonical P.eval Q ∧ (∀ x, Q.eval x = P.eval x) ∧
      (∀ x, Q.wsize s x ≤ P.wsize s x) ∧
      (∀ (x : Fin n → Fin 2) (hx : P.eval x = 0),
        Q.wsize s x = P.wsize s x ∧ Q.IsWitness0 x (Pi.single ⟨x, hx⟩ 1) ∧
          sqNorm (Q.Smat s *ᵥ (Q.Aᴴ *ᵥ Pi.single ⟨x, hx⟩ 1)) = Q.wsize s x) ∧
      (∀ i, Q.label i = P.label i.1) ∧ (P.IsMonotone → Q.IsMonotone)

/-- **`Rei09` Theorem 8.5**, pp. 36–37. For the equations of `A_{G_P(x)}` at eigenvalue `0` except the one
at `μ₀`: "These equations have a solution `|ψ⟩` with `ψ_{U,0} ≠ 0` if and only if `f_P(x) = 1`, and have a
solution `|ψ⟩` with `⟨t|ψ_{T,V}⟩ ≠ 0` if and only if `f_P(x) = 0`." For costs `s ∈ [0, ∞)ⁿ`:
"If `f_P(x) = 1`, `A_{G_P(x)}` has an eigenvalue-zero eigenvector `|ψ⟩ = (0, ψ_{U,0}, |ψ_{U,I}⟩)` with
`|ψ_{U,0}|² / (|ψ_{U,0}|² + ‖S|ψ_{U,I}⟩‖²) ≥ 1 / (1 + wsize_s(P, x))`" (8.12); "If `f_P(x) = 0`, let `|w'⟩`
be an optimal witness … Then there is a solution `|ψ⟩ = (|ψ_{T,V}⟩, |ψ_{T,I}⟩, 0)` to Eqs. (8.6a,b,d) at
`ρ = 0`, with `|⟨t|ψ_{T,V}⟩|² / (‖|ψ_{T,V}⟩‖² + ‖S|ψ_{T,I}⟩‖²) ≥ 1 / (‖|w'⟩‖² + wsize_s(P, x))`" (8.13). -/
def Theorem85 : Prop :=
  ∀ (n : ℕ) (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (P : SpanProgram n ι I) (x : Fin n → Fin 2) (s : Fin n → ℝ), (∀ j, 0 ≤ s j) →
    ((∃ ψ, ZeroExceptOutput (P.graphAdj x) ψ ∧ ψ outVertex ≠ 0) ↔ P.eval x = 1) ∧
    ((∃ ψ, ZeroExceptOutput (P.graphAdj x) ψ ∧
        ip P.target (fun k => ψ (Sum.inl (Sum.inl k))) ≠ 0) ↔ P.eval x = 0) ∧
    (P.eval x = 1 → ∃ ψ, P.graphAdj x *ᵥ ψ = 0 ∧ (∀ v, ψ (Sum.inl v) = 0) ∧
      1 / (1 + P.wsize s x) ≤
        ‖ψ outVertex‖ ^ 2 /
          (‖ψ outVertex‖ ^ 2 + sqNorm (P.Smat s *ᵥ fun i => ψ (Sum.inr (Sum.inr i))))) ∧
    (P.eval x = 0 → ∀ w', P.IsWitness0 x w' →
      sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ w')) = P.wsize s x →
      ∃ ψ, ZeroExceptOutput (P.graphAdj x) ψ ∧ (∀ u, ψ (Sum.inr u) = 0) ∧
        1 / (sqNorm w' + P.wsize s x) ≤
          ‖ip P.target (fun k => ψ (Sum.inl (Sum.inl k)))‖ ^ 2 /
            (sqNorm (fun k => ψ (Sum.inl (Sum.inl k))) +
              sqNorm (P.Smat s *ᵥ fun i => ψ (Sum.inl (Sum.inr i)))))

/-- **`Rei09` Lemma 8.10**, p. 39, under the conditions of Theorem 8.9: "for any `|ξ⟩ ∈ V`,
`δ|⟨t|ξ⟩|² ≤ ‖X'|ξ⟩‖²`. Moreover, if `|ξ⟩` is a linear combination of eigenvectors with corresponding
eigenvalues at most `κ`, i.e., `|ξ⟩ = ∑_{β : λ(β) ≤ κ} ⟨β|ξ⟩|β⟩`, then `δ|⟨t|ξ⟩|² ≤ κ²‖|ξ⟩‖²`." The
vector `|φ⟩ ∈ Ker(X)` of Theorem 8.9 is nonzero (`ITEM.md`, R5). -/
def Lemma810 : Prop :=
  ∀ (m : Type) [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) (t φ : m → ℂ) (δ : ℝ),
    X.PosSemidef → φ ≠ 0 → X *ᵥ φ = 0 → δ * sqNorm φ ≤ ‖ip t φ‖ ^ 2 →
    (∀ ξ : m → ℂ, δ * ‖ip t ξ‖ ^ 2 ≤ sqNorm ((X + Matrix.vecMulVec t (star t)) *ᵥ ξ)) ∧
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (β : κ → m → ℂ) (lam : κ → ℝ),
      IsOrthonormalEigenbasis (X + Matrix.vecMulVec t (star t)) β lam →
      ∀ (kap : ℝ) (ξ : m → ℂ), ξ = ∑ k ∈ univ.filter (fun k => lam k ≤ kap), ip (β k) ξ • β k →
        δ * ‖ip t ξ‖ ^ 2 ≤ kap ^ 2 * sqNorm ξ

/-- **`Rei09` Theorem 8.9**, p. 39. "Let `X ∈ 𝓛(V)` be a positive semi-definite matrix, `|t⟩ ∈ V` a
vector, and let `X' = X + |t⟩⟨t|`. Let `{|β⟩}` be a complete set of orthonormal eigenvectors of `X'`,
with corresponding eigenvalues `λ(β) ≥ 0`. Assume that there exists a `|φ⟩ ∈ Ker(X)` with
`|⟨t|φ⟩|² ≥ δ‖|φ⟩‖²`. Then for any `Λ ≥ 0`, `δ ∑_{β : λ(β) ≤ Λ, ⟨t|β⟩ ≠ 0} |⟨t|β⟩|²/λ(β) ≤ 4Λ`."
With the eigenvalues `λ(β) ≥ 0`, and the proof's first sentence: `⟨t|β⟩ ≠ 0` gives `λ(β) > 0`, so the
sum has no division by zero. `|φ⟩ ≠ 0` (`ITEM.md`, R5). -/
def Theorem89 : Prop :=
  ∀ (m : Type) [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) (t φ : m → ℂ) (δ : ℝ),
    X.PosSemidef → φ ≠ 0 → X *ᵥ φ = 0 → δ * sqNorm φ ≤ ‖ip t φ‖ ^ 2 →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (β : κ → m → ℂ) (lam : κ → ℝ),
      IsOrthonormalEigenbasis (X + Matrix.vecMulVec t (star t)) β lam →
      (∀ k, 0 ≤ lam k) ∧ (∀ k, ip t (β k) ≠ 0 → 0 < lam k) ∧
      ∀ Λ : ℝ, 0 ≤ Λ →
        δ * ∑ k ∈ univ.filter (fun k => lam k ≤ Λ ∧ ip t (β k) ≠ 0),
          1 / lam k * ‖ip t (β k)‖ ^ 2 ≤ 4 * Λ

/-- **`Rei09` Theorem 8.7**, p. 38. "Let `G` be a weighted bipartite graph with biadjacency matrix
`B_G ∈ 𝓛(ℂ^U, ℂ^T)`. Assume that for some `δ > 0` and `|t⟩ ∈ ℂ^T`, the weighted adjacency matrix `A_G`
has an eigenvalue-zero eigenvector `|ψ⟩` with `|⟨t|ψ_T⟩|² ≥ δ‖|ψ⟩‖²`. Let `G'` be the same as `G` except
with a new vertex, `μ₀`, added to the `U` side … Let `{|α⟩}` be a complete set of orthonormal
eigenvectors of `A_{G'}`, with corresponding eigenvalues `ρ(α)`. Then for all `Υ ≥ 0`, …
`∑_{α : |ρ(α)| ≤ Υ} |⟨α|0⟩|² ≤ 8Υ²/δ`." -/
def Theorem87 : Prop :=
  ∀ (T U : Type) [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] (B : Matrix T U ℂ)
    (t : T → ℂ) (δ : ℝ) (ψ : T ⊕ U → ℂ),
    0 < δ → ψ ≠ 0 → adjacency B *ᵥ ψ = 0 → δ * sqNorm ψ ≤ ‖ip t (fun i => ψ (Sum.inl i))‖ ^ 2 →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (β : κ → T ⊕ (Unit ⊕ U) → ℂ) (ρ : κ → ℝ),
      IsOrthonormalEigenbasis (adjacency (addOutput t B)) β ρ →
      ∀ Υ : ℝ, 0 ≤ Υ →
        ∑ k ∈ univ.filter (fun k => |ρ k| ≤ Υ), ‖ip (β k) (Pi.single outVertex 1)‖ ^ 2 ≤ 8 * Υ ^ 2 / δ

/-- **`Rei09` Theorem 8.3**, pp. 34–35, with uniform costs: "Let `P` be a span program and `𝒟 ⊆ Bⁿ`. Then
a span program `P'` can be constructed such that `f_{P'} = f_P` and, for all `x ∈ 𝒟`, If `f_P(x) = 1`,
then there is an eigenvalue-zero eigenvector `|ψ⟩` of `A_{G_{P'}(x)}` with `|⟨0|ψ⟩|²/‖|ψ⟩‖² ≥ 1/2`. If
`f_P(x) = 0`, let `{|α⟩}` be a complete set of orthonormal eigenvectors of `A_{G_{P'}(x)}`, with
corresponding eigenvalues `ρ(α)`. Then for any `c ≥ 0`, …
`∑_{α : |ρ(α)| ≤ c/wsize(P,𝒟)} |⟨α|0⟩|² ≤ 8c²(1 + 1/wsize(P, 𝒟)) ≤ 16c²`."
`wsize(P, 𝒟) > 0`, since the source divides by it (`ITEM.md`, R8); the last inequality is stated where
`wsize(P, 𝒟) ≥ 1` (R9). -/
def Theorem83 : Prop :=
  ∀ (n : ℕ) (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (P : SpanProgram n ι I) (D : Finset (Fin n → Fin 2)), 0 < P.wsizeOn 1 D →
    ∃ (ι' I' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype I') (_ : DecidableEq I')
      (P' : SpanProgram n ι' I'),
      (∀ x, P'.eval x = P.eval x) ∧ ∀ x ∈ D,
        (P.eval x = 1 → ∃ ψ, ψ ≠ 0 ∧ P'.graphAdj x *ᵥ ψ = 0 ∧
          1 / 2 ≤ ‖ip (Pi.single outVertex 1) ψ‖ ^ 2 / sqNorm ψ) ∧
        (P.eval x = 0 → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
          (β : κ → (ι' ⊕ I') ⊕ (Unit ⊕ I') → ℂ) (ρ : κ → ℝ),
          IsOrthonormalEigenbasis (P'.graphAdj x) β ρ → ∀ c : ℝ, 0 ≤ c →
          ∑ k ∈ univ.filter (fun k => |ρ k| ≤ c / P.wsizeOn 1 D),
              ‖ip (β k) (Pi.single outVertex 1)‖ ^ 2 ≤ 8 * c ^ 2 * (1 + 1 / P.wsizeOn 1 D) ∧
            (1 ≤ P.wsizeOn 1 D →
              ∑ k ∈ univ.filter (fun k => |ρ k| ≤ c / P.wsizeOn 1 D),
                ‖ip (β k) (Pi.single outVertex 1)‖ ^ 2 ≤ 16 * c ^ 2))

/-- **`Rei09` Theorem 6.1**, p. 27, the inequality `≥` of (6.1): "For any function `f : 𝒟 → B`, with
`𝒟 ⊆ Bⁿ`, and any cost vector `s ∈ [0, ∞)ⁿ`, `inf_{P : f_P|_𝒟 = f} wsize_s(P, 𝒟) = Adv^±_s(f)`". Every
span program that agrees with `f` on `𝒟` has `wsize_s(P, 𝒟) ≥ Adv^±_s(f)`; for `𝒟 = Bⁿ` and `s = 1⃗` this
is the first inequality of Theorem 2.8, which the source proves through Theorem 6.1 (p. 11). The
equality and "Moreover, this infimum is achieved" are not stated (`ITEM.md`, R1, SPANALG-2). -/
def Theorem61Lower : Prop :=
  ∀ (n : ℕ) (D : Finset (Fin n → Fin 2)) (f : D → Fin 2) (s : Fin n → ℝ), (∀ j, 0 ≤ s j) →
    ∀ (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] (P : SpanProgram n ι I),
      (∀ x : D, P.eval x.1 = f x) → advPMCost s f ≤ P.wsizeOn s D

/-- **`Rei09` Theorems 1.4 and 10.1**, the lower bound `Q(f) = Ω(Adv^±(f))` for every `f : 𝒟 → {0, 1}`,
`𝒟 ⊆ {0, 1}ⁿ`, with `Q(f) = Q_{1/10}(f)` (Definition 2.5): a constant `C > 0`, and every algorithm that
computes `f` with error at most `1/10` makes at least `C · Adv^±(f)` queries. The model is `ADVPOS`'s
`Algorithm` and `ComputesOn` with `ADVGEN`'s projective measurement; the query is the source's phase
flip `O_x : |b, j⟩ ↦ (−1)^{b x_j}|b, j⟩` (9.7) (`ADVPOS.phaseQuery`) or the bit query
(`ADVPOS.xorQuery`). `Adv^±` is the source's Definition 2.4 with costs `1⃗`. -/
def Theorem14Lower : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (D : Finset (Fin n → Fin 2)) (f : D → Fin 2)
      (A : Algorithm (Fin n × Fin 2 × Z))
      (μ : Fin 2 → Matrix (Fin n × Fin 2 × Z) (Fin n × Fin 2 × Z) ℂ),
      IsProjective μ →
      (ComputesOn A (fun x : D => phaseQuery Z x.1) μ f Set.univ (1 / 10) ∨
        ComputesOn A (fun x : D => xorQuery Z x.1) μ f Set.univ (1 / 10)) →
      C * advPMCost (fun _ => (1 : ℝ)) f ≤ A.queries

/-- The statement of item `SPANALG`. -/
def Statement : Prop :=
  Lemma22 ∧ WsizeAttained ∧ Theorem52 ∧ Theorem85 ∧ Lemma810 ∧ Theorem89 ∧ Theorem87 ∧
    Theorem83 ∧ Theorem61Lower ∧ Theorem14Lower

end QCertBench.SPANALG
