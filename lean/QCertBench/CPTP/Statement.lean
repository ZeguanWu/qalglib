import QCertBench.CPTP.Model

/-!
# CPTP: representations of completely positive maps and channels (statement)

Item `CPTP` (`items/CPTP/ITEM.md`), library block `cptp`, the target of the family `CHAN`. The
definitions are in `QCertBench.CPTP.Model`, whose header records the model and quotes the sources.
This file states; it proves nothing. `QCertBench.CPTP.Main` states `statement : Statement`, which
step 3 proves.

## What is stated

From J. Watrous, *The Theory of Quantum Information*, 2018, author's PDF (library source `TQI`):

* `Theorem_2_22`: the seven equivalent statements on completely positive maps, for a **nonzero** map
  as printed (p. 82).
* `ZeroMapCase`: the block has no "nonzero". The book needs it only because its alphabets are
  nonempty, so an alphabet with `|Σ| = 0` does not exist. With Lean's finite types all seven
  statements hold for `Φ = 0`, with an empty alphabet and an empty `Z`. Local derivation, not in
  the book (reading R3).
* `Theorem_2_26`: the seven equivalent statements on trace-preserving maps (pp. 87–89), with `{B_a}`
  and `B` as printed. The "for all representations" forms are its statements 5 and 7.
* `Corollary_2_27`: the six equivalent statements on channels (p. 89), all existential as printed.
* The objects these statements use, proved to be the book's: `TensorIdentity` (`Φ ⊗ 1_{L(Z)}` is
  the unique linear map of (1.115)), `AdjointMap` (`Φ*` is the unique map of (1.112)), `ChoiOperator`
  (J(Φ) of (2.65) is (2.64)), and `Proposition_2_20` (statements 2–4, the translation between the
  Choi, Kraus and Stinespring forms, p. 80).

Not stated (reading R1 in `ITEM.md`): the natural representation `K(Φ)`, statement 1 of Proposition
2.20; Corollary 2.21 (non-Hermitian forms of Choi-rank size); Corollaries 2.23–2.24 (unitary
freedom); Theorem 2.25; the bijectivity of `J` and its inverse (2.66), asserted without proof
(issue CPTP-1).
-/

namespace QCertBench.CPTP

open Matrix
open scoped Kronecker ComplexOrder

/-- **`Φ ⊗ 1_{L(Z)}`** is TQI's tensor product of maps (1.115), (1.116): `tensorId Φ Z` satisfies
`(Φ ⊗ 1_{L(Z)})(A ⊗ B) = Φ(A) ⊗ B`, and is the only linear map that does. -/
def TensorIdentity.{a, b, c} : Prop :=
  ∀ (X : Type a) (Y : Type b) (Z : Type c) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    (∀ (A : Matrix X X ℂ) (B : Matrix Z Z ℂ), tensorId Φ Z (A ⊗ₖ B) = Φ A ⊗ₖ B) ∧
    (∀ Ψ : Matrix (X × Z) (X × Z) ℂ →ₗ[ℂ] Matrix (Y × Z) (Y × Z) ℂ,
      (∀ (A : Matrix X X ℂ) (B : Matrix Z Z ℂ), Ψ (A ⊗ₖ B) = Φ A ⊗ₖ B) → Ψ = tensorId Φ Z)

/-- **The adjoint** (TQI (1.112)): `⟨Φ*(N), M⟩ = ⟨N, Φ(M)⟩`, and `Φ*` is the only map with this
property. -/
def AdjointMap.{a, b} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    (∀ (N : Matrix Y Y ℂ) (M : Matrix X X ℂ),
      HELSTROM.hsInner (hsAdjoint Φ N) M = HELSTROM.hsInner N (Φ M)) ∧
    (∀ Ψ : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ,
      (∀ (N : Matrix Y Y ℂ) (M : Matrix X X ℂ),
        HELSTROM.hsInner (Ψ N) M = HELSTROM.hsInner N (Φ M)) → Ψ = hsAdjoint Φ)

/-- **The Choi operator** (TQI (2.64)–(2.65), p. 78): `∑_{a,b} Φ(E_{a,b}) ⊗ E_{a,b}` equals
`(Φ ⊗ 1_{L(X)})(vec(1_X) vec(1_X)*)`, and its entry at `((y, a), (y', b))` is `Φ(E_{a,b})(y, y')`. -/
def ChoiOperator.{a, b} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    choi Φ = tensorId Φ X (vecMulVec (vec (1 : Matrix X X ℂ)) (star (vec (1 : Matrix X X ℂ)))) ∧
    ∀ (y y' : Y) (a b : X), choi Φ (y, a) (y', b) = Φ (Matrix.single a b 1) y y'

/-- **TQI Proposition 2.20, statements 2, 3, 4** (p. 80–81). For collections `{A_a}`, `{B_a}` in
`L(X, Y)` indexed by an alphabet `S`, with `Z = ℂ^S`: the Choi form (2.75)
`J(Φ) = ∑_a vec(A_a) vec(B_a)*`, the Kraus form (2.76) and the Stinespring form (2.77)–(2.78) are
equivalent. -/
def Proposition_2_20.{a, b, c} : Prop :=
  ∀ (X : Type a) (Y : Type b) (S : Type c) [Fintype X] [DecidableEq X] [Fintype Y] [Fintype S]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (A B : S → Matrix Y X ℂ),
    List.TFAE [
      choi Φ = ∑ c, vecMulVec (vec (A c)) (star (vec (B c))),
      IsKrausRep Φ A B,
      IsStinespringRep Φ (krausStack A) (krausStack B)]

/-- The seven statements of **TQI Theorem 2.22** for `Φ ∈ T(X, Y)`, in the printed order:
1. `Φ` is completely positive;
2. `Φ ⊗ 1_{L(X)}` is positive;
3. `J(Φ) ∈ Pos(Y ⊗ X)`;
4. `Φ(M) = ∑_a A_a M A_a*` (2.87) for some alphabet `S`;
5. statement 4 for an alphabet with `|S| = rank J(Φ)`;
6. `Φ(M) = Tr_Z(A M A*)` (2.88) for some `A ∈ L(X, Y ⊗ Z)`;
7. statement 6 with `dim Z = rank J(Φ)`. -/
def cpConditions.{c, d, e, a, b} {X : Type a} {Y : Type b} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : List Prop :=
  [IsCompletelyPositive.{c} Φ,
   IsPositiveMap (tensorId Φ X),
   (choi Φ).PosSemidef,
   ∃ (S : Type d) (_ : Fintype S) (A : S → Matrix Y X ℂ), IsKrausRep Φ A A,
   ∃ (S : Type d) (_ : Fintype S) (A : S → Matrix Y X ℂ),
     Fintype.card S = choiRank Φ ∧ IsKrausRep Φ A A,
   ∃ (Z : Type e) (_ : Fintype Z) (A : Matrix (Y × Z) X ℂ), IsStinespringRep Φ A A,
   ∃ (Z : Type e) (_ : Fintype Z) (A : Matrix (Y × Z) X ℂ),
     Fintype.card Z = choiRank Φ ∧ IsStinespringRep Φ A A]

/-- The seven statements of **TQI Theorem 2.26** for `Φ ∈ T(X, Y)`, in the printed order:
1. `Φ` is trace preserving;
2. `Φ*` is unital;
3. `Tr_Y J(Φ) = 1_X`, the partial trace over the first factor `Y` of `Y ⊗ X`;
4. there are `{A_a}`, `{B_a}` with `Φ(M) = ∑_a A_a M B_a*` (2.115) and `∑_a A_a* B_a = 1_X` (2.116);
5. every `{A_a}`, `{B_a}` satisfying (2.115) satisfy (2.116);
6. there are `A, B ∈ L(X, Y ⊗ Z)`, for some `Z`, with `Φ(M) = Tr_Z(A M B*)` (2.117) and `A*B = 1_X`;
7. for every `Z`, every `A, B ∈ L(X, Y ⊗ Z)` satisfying (2.117) have `A*B = 1_X`. -/
def tpConditions.{d, e, a, b} {X : Type a} {Y : Type b} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : List Prop :=
  [IsTracePreserving Φ,
   IsUnital (hsAdjoint Φ),
   traceLeft (choi Φ) = 1,
   ∃ (S : Type d) (_ : Fintype S) (A B : S → Matrix Y X ℂ),
     IsKrausRep Φ A B ∧ ∑ c, (A c)ᴴ * B c = 1,
   ∀ (S : Type d) [Fintype S] (A B : S → Matrix Y X ℂ),
     IsKrausRep Φ A B → ∑ c, (A c)ᴴ * B c = 1,
   ∃ (Z : Type e) (_ : Fintype Z) (A B : Matrix (Y × Z) X ℂ),
     IsStinespringRep Φ A B ∧ Aᴴ * B = 1,
   ∀ (Z : Type e) [Fintype Z] (A B : Matrix (Y × Z) X ℂ),
     IsStinespringRep Φ A B → Aᴴ * B = 1]

/-- The six statements of **TQI Corollary 2.27** for `Φ ∈ T(X, Y)`, in the printed order:
1. `Φ` is a channel;
2. `J(Φ) ∈ Pos(Y ⊗ X)` and `Tr_Y J(Φ) = 1_X`;
3. there are an alphabet `S` and `{A_a}` with `∑_a A_a* A_a = 1_X` and `Φ(M) = ∑_a A_a M A_a*`
   (2.129);
4. statement 3 for `|S| = rank J(Φ)`;
5. there is an isometry `A ∈ U(X, Y ⊗ Z)`, for some `Z`, with `Φ(M) = Tr_Z(A M A*)` (2.130);
6. statement 5 with `dim Z = rank J(Φ)`. -/
def channelConditions.{c, d, e, a, b} {X : Type a} {Y : Type b} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : List Prop :=
  [IsChannel.{c} Φ,
   (choi Φ).PosSemidef ∧ traceLeft (choi Φ) = 1,
   ∃ (S : Type d) (_ : Fintype S) (A : S → Matrix Y X ℂ),
     ∑ c, (A c)ᴴ * A c = 1 ∧ IsKrausRep Φ A A,
   ∃ (S : Type d) (_ : Fintype S) (A : S → Matrix Y X ℂ),
     Fintype.card S = choiRank Φ ∧ ∑ c, (A c)ᴴ * A c = 1 ∧ IsKrausRep Φ A A,
   ∃ (Z : Type e) (_ : Fintype Z) (A : Matrix (Y × Z) X ℂ),
     IsIsometry A ∧ IsStinespringRep Φ A A,
   ∃ (Z : Type e) (_ : Fintype Z) (A : Matrix (Y × Z) X ℂ),
     Fintype.card Z = choiRank Φ ∧ IsIsometry A ∧ IsStinespringRep Φ A A]

/-- **TQI Theorem 2.22** (p. 82), as printed: for a nonzero `Φ ∈ T(X, Y)`, the seven statements of
`cpConditions` are equivalent. -/
def Theorem_2_22.{a, b, c, d, e} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ), Φ ≠ 0 →
    (cpConditions.{c, d, e} Φ).TFAE

/-- **The zero map** (not in the book; the block has no "nonzero"; reading R3): all seven statements
of `cpConditions` hold for `Φ = 0`, with the rank-size alphabet and `Z` empty. -/
def ZeroMapCase.{a, b, c, d, e} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y],
    ∀ p ∈ cpConditions.{c, d, e} (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ), p

/-- **TQI Theorem 2.26** (p. 87): for every `Φ ∈ T(X, Y)`, the seven statements of `tpConditions`
are equivalent. -/
def Theorem_2_26.{a, b, d, e} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    (tpConditions.{d, e} Φ).TFAE

/-- **TQI Corollary 2.27** (p. 89): for every `Φ ∈ T(X, Y)`, the six statements of
`channelConditions` are equivalent. -/
def Corollary_2_27.{a, b, c, d, e} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    (channelConditions.{c, d, e} Φ).TFAE

/-- The statement of item `CPTP`, for all universe levels: `a`, `b` of the alphabets of `X` and `Y`,
`c` of the `Z` in complete positivity, `d` of the Kraus alphabets, `e` of the Stinespring `Z`. -/
def Statement.{a, b, c, d, e} : Prop :=
  TensorIdentity.{a, b, c} ∧ AdjointMap.{a, b} ∧ ChoiOperator.{a, b} ∧
    Proposition_2_20.{a, b, d} ∧ Theorem_2_22.{a, b, c, d, e} ∧ ZeroMapCase.{a, b, c, d, e} ∧
    Theorem_2_26.{a, b, d, e} ∧ Corollary_2_27.{a, b, c, d, e}

end QCertBench.CPTP
