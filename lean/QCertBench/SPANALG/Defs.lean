import QCertBench.ADVGEN.Model

/-!
# SPANALG: span programs, witness size, the adversary bound with costs, and the graphs `G_P(x)`
(definitions)

Item `SPANALG` (`items/SPANALG/ITEM.md`), library block `spanalg`, the target of family `SPAN`.
This file only defines; it states and proves nothing. `QCertBench.SPANALG.Statement` states the
item's claims about these definitions.

## Source

B. W. Reichardt, *Span programs and quantum query complexity: The general adversary bound is nearly
tight for every boolean function*, arXiv:0904.2759v1 (library source `Rei09`), checked against
rendered PDF pages on 2026-11-06:

* §2, p. 6: `[n] = {1, …, n}`, `B = {0, 1}`, `b̄ = 1 − b`; `ℂ^X` has the orthonormal basis `{|x⟩}`.
* Definition 2.1, p. 7: a span program is a target `|t⟩` in a finite-dimensional inner-product space
  `V` over `ℂ` with input vectors `|v_i⟩ ∈ V`, `i ∈ I = I_free ⊔ ⨆_{j ∈ [n], b ∈ B} I_{j,b}`;
  `f_P(x) = 1` if `|t⟩ ∈ Span({|v_i⟩ : i ∈ I_free ∪ ⋃_{j∈[n]} I_{j,x_j}})`, `0` otherwise (2.1);
  `A = ∑_{i ∈ I} |v_i⟩⟨i|` (2.2); `I(x) = I_free ∪ ⋃_{j ∈ [n]} I_{j,x_j}` (2.3);
  `Π(x) = ∑_{i ∈ I(x)} |i⟩⟨i|` (2.4).
* Definition 2.3, p. 8: costs `s ∈ [0, ∞)ⁿ`, `S = ∑_{j ∈ [n], b ∈ B, i ∈ I_{j,b}} √s_j |i⟩⟨i|`;
  `wsize_s(P, x) = min_{|w⟩ : AΠ(x)|w⟩ = |t⟩} ‖S|w⟩‖²` if `f_P(x) = 1` (2.5),
  `wsize_s(P, x) = min_{|w'⟩ : ⟨t|w'⟩ = 1, Π(x)A†|w'⟩ = 0} ‖SA†|w'⟩‖²` if `f_P(x) = 0` (2.6);
  `wsize_s(P, 𝒟) = max_{x ∈ 𝒟} wsize_s(P, x)` (2.7); `wsize(P) = wsize_{1⃗}(P)`.
* Definition 2.4, p. 9: an adversary matrix for `f : 𝒟 → E` is "a nonzero, `|𝒟| × |𝒟|` real, symmetric
  matrix `Γ` that satisfies `⟨x|Γ|y⟩ = 0` for all `x, y ∈ 𝒟` with `f(x) = f(y)`";
  `Adv^±_s(f) = max_{adversary matrices Γ : ∀ j ∈ [n], ‖Γ ∘ Δ_j‖ ≤ s_j} ‖Γ‖` (2.10), with
  `Δ_j = ∑_{x, y ∈ 𝒟 : x_j ≠ y_j} |x⟩⟨y|` and the operator norm; `Adv^±(f) = Adv^±_{1⃗}(f)` (p. 10).
* Definition 4.9, pp. 22–23: `P` is strict if `I_free = ∅`, monotone if `I_{j,0} = ∅` for all `j`.
* Definition 5.1, p. 25: `P` is canonical if it is strict, `V = ℂ^{F₀}` with
  `F₀ = {x ∈ Bⁿ : f_P(x) = 0}`, `|t⟩ = ∑_{x ∈ F₀} |x⟩`, and `⟨x|v_i⟩ = 0` for all `x ∈ F₀`, `j ∈ [n]`,
  `i ∈ I_{j,x_j}`.
* Definition 8.1, p. 33: a bipartite graph is given by finite `T`, `U` and the biadjacency matrix
  `B_G ∈ 𝓛(ℂ^U, ℂ^T)`; `A_G = [[0, B_G], [B_G†, 0]]` on `ℂ^T ⊕ ℂ^U` (8.1); `Π̄(x) = 1 − Π(x)` (8.2).
* Definition 8.2, p. 34: `G_P(x)` has `T = [dim V] ⊔ I`, `U = {0} ⊔ I` and the biadjacency matrix
  `B_{G_P(x)} = [[|t⟩, A], [0, Π̄(x)]]` (rows `V`, `I`; columns `0`, `I`) (8.4); the output vertex
  is `μ₀`, and `|0⟩ = (0, 1, 0) ∈ ℂ^T ⊕ ℂ^{0} ⊕ ℂ^I`.
* Theorem 8.7, p. 38: `G'` adds the vertex `μ₀` to the `U` side, `B_{G'} = (|t⟩  B_G)` (8.17).

## Model (each point is a reading choice listed in `ITEM.md`)

* **`V` with its basis.** `V` is `ι → ℂ` for a finite type `ι`, with the standard inner product
  `ip u v = ∑ k, conj(u k) v k` and the squared length `sqNorm v = ∑ k, ‖v k‖²`. Every
  finite-dimensional inner-product space is of this form after a choice of orthonormal basis, which
  Definition 8.2 fixes anyway ("Fix an arbitrary orthonormal basis `{|k⟩}` for `V`").
* **Labels.** `[n]` is `Fin n` and `B` is `Fin 2`. The index set `I` is a finite type, and
  `label i = none` puts `i` in `I_free`, `label i = some (j, b)` in `I_{j,b}`: the disjoint union of
  Definition 2.1.
* **`f_P`** is `eval`, with values in `Fin 2`, by the span condition (2.1) itself.
* **Witness size.** `wsize s x` is the `sInf` of the printed objective over the printed witnesses.
  The source writes `min`; the claim `WsizeAttained` of `Statement.lean` states that the minimum is
  attained, so this is the printed minimum. `S` is the printed `∑ √s_j |i⟩⟨i|` (`Smat`), `0` on free
  indices. `wsizeOn s 𝒟` is the `iSup` over `𝒟` (`0` for empty `𝒟`).
* **The adversary bound with costs** (`advPMCost`) reuses `ADVGEN`'s `IsAdversaryMatrix` (Hermitian,
  zero where `f(x) = f(y)`) and `diffMask` (the printed `Δ_j`), on a finite input set `𝒟`, and adds
  "real" (`im = 0`, so with Hermitian, real symmetric) and "nonzero", as printed. The `max` is an
  `sSup`; for a constant `f` there is no adversary matrix and the value is `0`.
* **Eigenvectors.** An eigenvalue-zero eigenvector of `M` is `ψ ≠ 0` with `M *ᵥ ψ = 0`. "A complete set
  of orthonormal eigenvectors of `M`, with corresponding eigenvalues `ρ`" is
  `IsOrthonormalEigenbasis M β ρ`: as many vectors as dimensions, orthonormal, and `M β_k = ρ_k β_k`.
* **Graphs.** `adjacency B` is (8.1), `addOutput t B` is (8.17), `biadj P x` is (8.4), and
  `outVertex` is `μ₀`. The vertices of `G_P(x)` are `(ι ⊕ I) ⊕ (Unit ⊕ I)`.
-/

namespace QCertBench.SPANALG

open Matrix Finset QCertBench.ADVGEN
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Vectors and eigenvectors -/

section Vectors

variable {m : Type*} [Fintype m]

/-- The inner product `⟨u|v⟩ = ∑_k conj(u_k) v_k` of `ℂ^m` (`Rei09` §2, p. 6). -/
def ip (u v : m → ℂ) : ℂ :=
  star u ⬝ᵥ v

/-- The squared length `‖v‖² = ∑_k |v_k|²`. -/
def sqNorm (v : m → ℂ) : ℝ :=
  ∑ k, ‖v k‖ ^ 2

/-- **"A complete set of orthonormal eigenvectors of `M`, with corresponding eigenvalues `ρ`"**
(`Rei09` Theorems 8.3, 8.7, 8.9): `|κ| = |m|` vectors `β_k`, orthonormal, with `M β_k = ρ_k β_k`. -/
def IsOrthonormalEigenbasis {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix m m ℂ)
    (β : κ → m → ℂ) (ρ : κ → ℝ) : Prop :=
  Fintype.card κ = Fintype.card m ∧
    (∀ k l, ip (β k) (β l) = if k = l then 1 else 0) ∧
    ∀ k, M *ᵥ β k = (ρ k : ℂ) • β k

end Vectors

/-! ## Span programs (`Rei09` Definitions 2.1, 2.3, 4.9, 5.1) -/

/-- **`Rei09` Definition 2.1**: a span program on `n` input bits. `V = ℂ^ι`; the input vectors are
indexed by `I`; `label i = none` for `i ∈ I_free` and `label i = some (j, b)` for `i ∈ I_{j,b}`. -/
structure SpanProgram (n : ℕ) (ι I : Type*) where
  /-- The target vector `|t⟩ ∈ V`. -/
  target : ι → ℂ
  /-- The input vectors `|v_i⟩ ∈ V`. -/
  vec : I → ι → ℂ
  /-- `none` for a free input vector, `some (j, b)` for one labeled by `(j, b)`. -/
  label : I → Option (Fin n × Fin 2)

namespace SpanProgram

variable {n : ℕ} {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I] (P : SpanProgram n ι I)

/-- Whether input vector `i` is available on input `x`: free, or labeled by `(j, x_j)`. -/
def availB (x : Fin n → Fin 2) (i : I) : Bool :=
  match P.label i with
  | none => true
  | some (j, b) => decide (x j = b)

/-- **`Rei09` (2.3)**: `i ∈ I(x) = I_free ∪ ⋃_{j ∈ [n]} I_{j,x_j}`. -/
abbrev Avail (x : Fin n → Fin 2) (i : I) : Prop :=
  P.availB x i = true

open Classical in
/-- **`Rei09` (2.1)**: `f_P(x) = 1` if `|t⟩ ∈ Span({|v_i⟩ : i ∈ I(x)})`, and `0` otherwise. -/
def eval (x : Fin n → Fin 2) : Fin 2 :=
  if P.target ∈ Submodule.span ℂ (P.vec '' {i | P.Avail x i}) then 1 else 0

/-- **`Rei09` (2.2)**: `A = ∑_{i ∈ I} |v_i⟩⟨i|`; its columns are the input vectors. -/
def A : Matrix ι I ℂ :=
  Matrix.of fun k i => P.vec i k

/-- **`Rei09` (2.4)**: `Π(x) = ∑_{i ∈ I(x)} |i⟩⟨i|`. -/
def Proj (x : Fin n → Fin 2) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if P.Avail x i then 1 else 0

/-- The weight `s_j` of index `i ∈ I_{j,b}`, and `0` for `i ∈ I_free`. -/
def costW (s : Fin n → ℝ) (i : I) : ℝ :=
  match P.label i with
  | none => 0
  | some (j, _) => s j

/-- **`Rei09` Definition 2.3**: `S = ∑_{j ∈ [n], b ∈ B, i ∈ I_{j,b}} √s_j |i⟩⟨i|`. -/
def Smat (s : Fin n → ℝ) : Matrix I I ℂ :=
  Matrix.diagonal fun i => ((Real.sqrt (P.costW s i) : ℝ) : ℂ)

/-- **`Rei09` (2.5)**: `|w⟩ ∈ ℂ^I` is a witness for `f_P(x) = 1`: `AΠ(x)|w⟩ = |t⟩`. -/
def IsWitness1 (x : Fin n → Fin 2) (w : I → ℂ) : Prop :=
  P.A *ᵥ (P.Proj x *ᵥ w) = P.target

/-- **`Rei09` (2.6)**: `|w'⟩ ∈ V` is a witness for `f_P(x) = 0`: `⟨t|w'⟩ = 1` and `Π(x)A†|w'⟩ = 0`. -/
def IsWitness0 (x : Fin n → Fin 2) (w : ι → ℂ) : Prop :=
  ip P.target w = 1 ∧ P.Proj x *ᵥ (P.Aᴴ *ᵥ w) = 0

/-- **`Rei09` Definition 2.3, (2.5)–(2.6)**: the witness size `wsize_s(P, x)`, the least
`‖S|w⟩‖²` over witnesses for `f_P(x) = 1`, or the least `‖SA†|w'⟩‖²` over witnesses for
`f_P(x) = 0`. The claim `WsizeAttained` shows that these are minima. -/
def wsize (s : Fin n → ℝ) (x : Fin n → Fin 2) : ℝ :=
  if P.eval x = 1 then
    sInf {r | ∃ w, P.IsWitness1 x w ∧ r = sqNorm (P.Smat s *ᵥ w)}
  else
    sInf {r | ∃ w, P.IsWitness0 x w ∧ r = sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ w))}

/-- **`Rei09` (2.7)**: `wsize_s(P, 𝒟) = max_{x ∈ 𝒟} wsize_s(P, x)`. -/
def wsizeOn (s : Fin n → ℝ) (D : Finset (Fin n → Fin 2)) : ℝ :=
  ⨆ x : D, P.wsize s x

/-- **`Rei09` Definition 4.9**: `P` is strict if `I_free = ∅`. -/
def IsStrict : Prop :=
  ∀ i, P.label i ≠ none

/-- **`Rei09` Definition 4.9**: `P` is monotone if `I_{j,0} = ∅` for all `j`. -/
def IsMonotone : Prop :=
  ∀ i j, P.label i ≠ some (j, 0)

end SpanProgram

/-- **`Rei09` Definition 5.1**: a span program `Q` with `V = ℂ^{F₀}`, `F₀ = {x : g(x) = 0}`, is
canonical: it is strict, `|t⟩ = ∑_{x ∈ F₀} |x⟩`, and `⟨x|v_i⟩ = 0` for `x ∈ F₀`, `j ∈ [n]`,
`i ∈ I_{j,x_j}`. The definition is for `g = f_Q`, which the claims state separately. -/
def IsCanonical {n : ℕ} {I' : Type*} (g : (Fin n → Fin 2) → Fin 2)
    (Q : SpanProgram n {x // g x = 0} I') : Prop :=
  (∀ i, Q.label i ≠ none) ∧ (∀ x, Q.target x = 1) ∧
    ∀ (x : {x // g x = 0}) (i : I') (j : Fin n), Q.label i = some (j, x.1 j) → Q.vec i x = 0

/-! ## The general adversary bound with costs (`Rei09` Definition 2.4) -/

section Adversary

variable {P L α : Type*} [Fintype P] [DecidableEq L]

/-- **`Rei09` Definition 2.4**: an adversary matrix for `f`, "a nonzero, `|𝒟| × |𝒟|` real, symmetric
matrix `Γ` that satisfies `⟨x|Γ|y⟩ = 0` for all `x, y ∈ 𝒟` with `f(x) = f(y)`". `ADVGEN`'s
`IsAdversaryMatrix` is Hermitian with these zeros; real entries make it real symmetric. -/
def IsRealAdversary {S : Finset (P → L)} (f : S → α) (Γ : Matrix S S ℂ) : Prop :=
  IsAdversaryMatrix f Γ ∧ Γ ≠ 0 ∧ ∀ x y, (Γ x y).im = 0

/-- **`Rei09` (2.10)**: `Adv^±_s(f) = max ‖Γ‖` over adversary matrices with `‖Γ ∘ Δ_j‖ ≤ s_j` for
every `j`; `Δ_j` is `ADVGEN.diffMask`. -/
def advPMCost {S : Finset (P → L)} (s : P → ℝ) (f : S → α) : ℝ :=
  sSup {r | ∃ Γ : Matrix S S ℂ, IsRealAdversary f Γ ∧ (∀ j, ‖Γ ⊙ diffMask S j‖ ≤ s j) ∧ r = ‖Γ‖}

end Adversary

/-! ## Bipartite graphs and the graphs `G_P(x)` (`Rei09` Definitions 8.1, 8.2, (8.17)) -/

section Graphs

variable {T U : Type*}

/-- **`Rei09` (8.1)**: the weighted adjacency matrix `A_G = [[0, B_G], [B_G†, 0]]` of the bipartite graph
with biadjacency matrix `B_G ∈ 𝓛(ℂ^U, ℂ^T)`. -/
def adjacency (B : Matrix T U ℂ) : Matrix (T ⊕ U) (T ⊕ U) ℂ :=
  Matrix.fromBlocks 0 B Bᴴ 0

/-- **`Rei09` (8.17)**: `B_{G'} = (|t⟩  B_G)`, a new vertex `μ₀` on the `U` side with the edges
`(τ_i, μ₀)` weighted by `⟨i|t⟩`. -/
def addOutput (t : T → ℂ) (B : Matrix T U ℂ) : Matrix T (Unit ⊕ U) ℂ :=
  Matrix.fromCols (Matrix.of fun k (_ : Unit) => t k) B

/-- The output vertex `μ₀`, with `|0⟩ = (0, 1, 0) ∈ ℂ^T ⊕ ℂ^{0} ⊕ ℂ^U`. -/
def outVertex : T ⊕ (Unit ⊕ U) :=
  Sum.inr (Sum.inl ())

end Graphs

namespace SpanProgram

variable {n : ℕ} {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I] (P : SpanProgram n ι I)

/-- **`Rei09` (8.4)**: `B_{G_P(x)} = [[|t⟩, A], [0, Π̄(x)]]`, rows `V ⊕ ℂ^I`, columns `ℂ^{0} ⊕ ℂ^I`, with
`Π̄(x) = 1 − Π(x)` (8.2). -/
def biadj (x : Fin n → Fin 2) : Matrix (ι ⊕ I) (Unit ⊕ I) ℂ :=
  Matrix.fromBlocks (Matrix.of fun k (_ : Unit) => P.target k) P.A 0 (1 - P.Proj x)

/-- **`Rei09` Definition 8.2**: the weighted adjacency matrix `A_{G_P(x)}`. -/
def graphAdj (x : Fin n → Fin 2) :
    Matrix ((ι ⊕ I) ⊕ (Unit ⊕ I)) ((ι ⊕ I) ⊕ (Unit ⊕ I)) ℂ :=
  adjacency (P.biadj x)

end SpanProgram

end

end QCertBench.SPANALG
