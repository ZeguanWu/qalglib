import QCertBench.HELSTROM.Model

/-!
# CPTP: maps on operators, their Choi, Kraus and Stinespring forms, channels (definitions)

Item `CPTP` (`items/CPTP/ITEM.md`), library block `cptp`, the target of the family `CHAN`. This file
only defines; it states and proves nothing. `QCertBench.CPTP.Statement` states the item's claims
about these definitions. Later items (`diamond` first) build on this file, so every definition below
is part of the frozen statement.

## Sources

J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, author's PDF
(library source `TQI`; printed page = PDF page − 8):
* §1.1.1, p. 1: "An alphabet is a finite and nonempty set"; a complex Euclidean space is `ℂ^Σ`.
* §1.1.2, p. 19, item 7, (1.98): `U(X, Y) = {A ∈ L(X, Y) : A*A = 1_X}`, the isometries.
* §1.1.2, p. 15, (1.81): `⟨A, B⟩ = Tr(A*B)` (`QCertBench.HELSTROM.hsInner`).
* §1.1.2, pp. 21–22, (1.112): `Φ*` is "the unique map" with `⟨Φ*(Y), X⟩ = ⟨Y, Φ(X)⟩`; (1.115): the
  tensor product of maps is "the unique linear map" with
  `(Φ₁ ⊗ ⋯ ⊗ Φ_n)(X₁ ⊗ ⋯ ⊗ X_n) = Φ₁(X₁) ⊗ ⋯ ⊗ Φ_n(X_n)`; (1.116): the identity map `1_{L(X)}`;
  (1.119)–(1.121): the partial traces `Tr_X = Tr ⊗ 1_{L(Y)}` and `Tr_Y = 1_{L(X)} ⊗ Tr`.
* §1.1.2, p. 23: (1.123) positive maps; (1.124) "`Φ` is completely positive if it holds that
  `Φ ⊗ 1_{L(Z)}` is a positive map for every complex Euclidean space `Z`"; (1.125) trace-preserving;
  (1.126) unital.
* §1.1.2, p. 23, (1.127)–(1.128): `vec : L(Y, X) → X ⊗ Y`, `vec(E_{a,b}) = e_a ⊗ e_b`.
* §2.2.1, p. 73, Definition 2.13: a channel is a linear map that is completely positive and trace
  preserving.
* §2.2.2, p. 78, (2.64)–(2.65): `J : T(X, Y) → L(Y ⊗ X)`, `J(Φ) = ∑_{a,b∈Σ} Φ(E_{a,b}) ⊗ E_{a,b}`;
  "the rank of its Choi representation `J(Φ)` is called the Choi rank of `Φ`".
* §2.2.2, p. 79, (2.68): Kraus representations `Φ(X) = ∑_{a∈Σ} A_a X B_a*`.
* §2.2.2, p. 79, (2.71): Stinespring representations `Φ(X) = Tr_Z(A X B*)`, for
  `A, B ∈ L(X, Y ⊗ Z)`.
* §2.2.2, p. 81, (2.77): `A = ∑_{a∈Σ} A_a ⊗ e_a`.

Formulas checked against rendered PDF pages on 2026-11-01 (printed pp. 78, 82, 87, 89).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Spaces.** `X = ℂ^X` for a finite type `X` of any universe level, and `L(X, Y) = Matrix Y X ℂ`:
  the row index is the output, as in TQI's `M(a, b)`, `a ∈ Γ`, `b ∈ Σ` for `L(ℂ^Σ, ℂ^Γ)`. TQI's
  alphabets are nonempty; Lean's finite types may be empty.
* **Maps.** `T(X, Y)` is `Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ`.
* **Tensor products.** `X ⊗ Z` is the index `X × Z` with Mathlib's Kronecker product `⊗ₖ`, first
  factor first, as HELSTROM and DENSITY use it. A third factor is not needed in any definition.
* **`Φ ⊗ 1_{L(Z)}`** (`tensorId`) acts on each block: its entry at `((y, z), (y', z'))` is the entry
  `(y, y')` of `Φ` applied to the block `(x, x') ↦ P((x, z), (x', z'))`. The claim `TensorIdentity`
  of the statement shows that it is the unique linear map of TQI (1.115).
* **Partial traces** (`traceRight`, `traceLeft`) are defined by TQI's entries (2.34), on a product
  index. DENSITY's `trB` and `trA` are the same operations on qubit registers split by
  `Fin.append`; `Sanity.lean` gives the bridge. So TQI's `Tr_Z` on `Y ⊗ Z` is `traceRight`, and TQI's
  `Tr_Y` on `Y ⊗ X` (Theorem 2.26, Corollary 2.27) is `traceLeft`: it sums over the *first* factor.
* **Complete positivity** (`IsCompletelyPositive`) quantifies over every finite type `Z` in one
  universe `w`, a universe parameter of the definition. Every finite set has a copy in every
  universe, so the level loses nothing: the statement holds for every `w`, and therefore the
  definition does not depend on it.
* **The Choi operator** (`choi`) is TQI (2.65) literally, with `Matrix.single a b 1 = E_{a,b}`; the
  claim `ChoiOperator` of the statement gives (2.64).
-/

namespace QCertBench.CPTP

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

universe u v w s z

variable {X : Type u} {Y : Type v}

/-- **TQI (1.123)**: a linear map of operators is positive if it maps `Pos` into `Pos`. -/
def IsPositiveMap {ι : Type u} {κ : Type v} (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ P : Matrix ι ι ℂ, P.PosSemidef → (Ψ P).PosSemidef

/-- **`Φ ⊗ 1_{L(Z)}`** (TQI (1.115), (1.116)), blockwise: the block of `(Φ ⊗ 1_{L(Z)})(P)` at
`(z, z')` is `Φ` applied to the block of `P` at `(z, z')`. -/
def tensorId (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (Z : Type w) :
    Matrix (X × Z) (X × Z) ℂ →ₗ[ℂ] Matrix (Y × Z) (Y × Z) ℂ where
  toFun P := Matrix.of fun p q => Φ (Matrix.of fun x x' => P (x, p.2) (x', q.2)) p.1 q.1
  map_add' P Q := by
    ext p q
    have h : (Matrix.of fun x x' => (P + Q) (x, p.2) (x', q.2)) =
        (Matrix.of fun x x' => P (x, p.2) (x', q.2)) +
          Matrix.of fun x x' => Q (x, p.2) (x', q.2) := by
      ext x x'
      simp
    change Φ (Matrix.of fun x x' => (P + Q) (x, p.2) (x', q.2)) p.1 q.1 =
      Φ (Matrix.of fun x x' => P (x, p.2) (x', q.2)) p.1 q.1 +
        Φ (Matrix.of fun x x' => Q (x, p.2) (x', q.2)) p.1 q.1
    rw [h, map_add]
    rfl
  map_smul' c P := by
    ext p q
    have h : (Matrix.of fun x x' => (c • P) (x, p.2) (x', q.2)) =
        c • Matrix.of fun x x' => P (x, p.2) (x', q.2) := by
      ext x x'
      simp
    change Φ (Matrix.of fun x x' => (c • P) (x, p.2) (x', q.2)) p.1 q.1 =
      c • Φ (Matrix.of fun x x' => P (x, p.2) (x', q.2)) p.1 q.1
    rw [h, map_smul]
    rfl

/-- **TQI (1.124)**: `Φ` is completely positive if `Φ ⊗ 1_{L(Z)}` is positive for every complex
Euclidean space `Z`, read as: for every finite type `Z` in the universe `w`. -/
def IsCompletelyPositive.{c, a, b} {X : Type a} {Y : Type b}
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ (Z : Type c) [Fintype Z], IsPositiveMap (tensorId Φ Z)

/-- **TQI (1.125)**: `Tr(Φ(X)) = Tr(X)` for all `X`. -/
def IsTracePreserving [Fintype X] [Fintype Y] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ M : Matrix X X ℂ, trace (Φ M) = trace M

/-- **TQI (1.126)**: `Φ(1_X) = 1_Y`. -/
def IsUnital [DecidableEq X] [DecidableEq Y] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  Φ 1 = 1

/-- **TQI Definition 2.13**: a channel is a linear map that is completely positive and trace
preserving. -/
def IsChannel.{c, a, b} {X : Type a} {Y : Type b} [Fintype X] [Fintype Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  IsCompletelyPositive.{c} Φ ∧ IsTracePreserving Φ

/-- **TQI (1.98)**: `A ∈ L(X, Y)` is an isometry if `A*A = 1_X`. -/
def IsIsometry {κ : Type v} [Fintype κ] [DecidableEq X] (A : Matrix κ X ℂ) : Prop :=
  Aᴴ * A = 1

/-- **The partial trace over the second factor** (TQI's `Tr_Z` on `Y ⊗ Z`, (1.121), by the entries
(2.34)): `(Tr_Z N)(y, y') = ∑_z N((y, z), (y', z))`. -/
def traceRight {Z : Type w} [Fintype Z] (N : Matrix (Y × Z) (Y × Z) ℂ) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => ∑ c : Z, N (y, c) (y', c)

/-- **The partial trace over the first factor** (TQI's `Tr_Y` on `Y ⊗ X`, (1.119)–(1.120), by the
entries (2.34)): `(Tr_Y N)(a, b) = ∑_y N((y, a), (y, b))`. -/
def traceLeft [Fintype Y] (N : Matrix (Y × X) (Y × X) ℂ) : Matrix X X ℂ :=
  Matrix.of fun a b => ∑ y : Y, N (y, a) (y, b)

/-- **TQI's `vec`** (1.127)–(1.128) on `L(X, Y) → Y ⊗ X`: entry `(y, x)` of `vec A` is `A y x`, so
`vec(E_{y,x}) = e_y ⊗ e_x`. -/
def vec (A : Matrix Y X ℂ) : Y × X → ℂ :=
  fun p => A p.1 p.2

/-- **The Choi operator** `J(Φ) = ∑_{a,b} Φ(E_{a,b}) ⊗ E_{a,b}` on `Y ⊗ X` (TQI (2.65)). -/
def choi [Fintype X] [DecidableEq X] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    Matrix (Y × X) (Y × X) ℂ :=
  ∑ a : X, ∑ b : X, Φ (Matrix.single a b 1) ⊗ₖ Matrix.single a b 1

/-- **The Choi rank** of `Φ` (TQI p. 78): `rank J(Φ)`. -/
def choiRank [Fintype X] [DecidableEq X] [Fintype Y] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : ℕ :=
  (choi Φ).rank

/-- **The adjoint** `Φ*` of `Φ` (TQI (1.112)), by its entries `Φ*(N)(a, b) = ⟨Φ(E_{a,b}), N⟩`
with `⟨·, ·⟩` the inner product (1.81). The claim `AdjointMap` of the statement shows that it is the
unique map with `⟨Φ*(N), M⟩ = ⟨N, Φ(M)⟩`. -/
def hsAdjoint [DecidableEq X] [Fintype Y] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun N := Matrix.of fun a b => HELSTROM.hsInner (Φ (Matrix.single a b 1)) N
  map_add' N N' := by
    ext a b
    simp [HELSTROM.hsInner, Matrix.mul_add]
  map_smul' c N := by
    ext a b
    simp [HELSTROM.hsInner, Matrix.mul_smul]

/-- **TQI (2.68)**: `{A_a}`, `{B_a}` give a Kraus representation of `Φ`:
`Φ(M) = ∑_{a∈S} A_a M B_a*` for all `M`. TQI's case `A_a = B_a` is `IsKrausRep Φ A A`. -/
def IsKrausRep [Fintype X] {S : Type s} [Fintype S] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (A B : S → Matrix Y X ℂ) : Prop :=
  ∀ M : Matrix X X ℂ, Φ M = ∑ a, A a * M * (B a)ᴴ

/-- **TQI (2.71)**: `A`, `B ∈ L(X, Y ⊗ Z)` give a Stinespring representation of `Φ`:
`Φ(M) = Tr_Z(A M B*)` for all `M`. TQI's case `A = B` is `IsStinespringRep Φ A A`. -/
def IsStinespringRep [Fintype X] {Z : Type z} [Fintype Z] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (A B : Matrix (Y × Z) X ℂ) : Prop :=
  ∀ M : Matrix X X ℂ, Φ M = traceRight (A * M * Bᴴ)

/-- **TQI (2.77)**: `∑_{a∈S} A_a ⊗ e_a ∈ L(X, Y ⊗ ℂ^S)`, with entry `A_a(y, x)` at `((y, a), x)`. -/
def krausStack {S : Type s} (A : S → Matrix Y X ℂ) : Matrix (Y × S) X ℂ :=
  Matrix.of fun p x => A p.2 p.1 x

end

end QCertBench.CPTP
