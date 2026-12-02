import Mathlib

/-!
# JORDAN: Jordan's lemma on two orthogonal projectors (statement)

Item `JORDAN` (`items/JORDAN/ITEM.md`), library block `jordan`. This file states; it proves
nothing. `QCertBench.JORDAN.Main` states `statement : Statement E`, which step 3 proves.

## The block

"For two orthogonal projectors `P, Q` on `ℂ^N`, the space is an orthogonal sum of subspaces of
dimension one or two, each invariant under both `P` and `Q`. On each two-dimensional block, `P`
and `Q` project onto lines at a principal angle `θ_j ∈ (0, π/2)`."

## Sources (reading choice R1 in `ITEM.md`)

The block's locators state the lemma without proving it: A. Gilyén, Y. Su, G. H. Low, N. Wiebe,
arXiv:1806.01838v1 (`GSLW`), §3.2, p. 14, cites C. Jordan (1875) for it, and Lin Lin,
arXiv:2201.08309v1 (`LL`), Remark 7.2, pp. 93–94, only names it (issue JOR-1). The proof
formalized is the one in the same section of GSLW: Definitions 11–12, Table 2 and **Lemma 14**
with its proof, pp. 15–17, for a projected unitary `A = Π̃UΠ`, taken at `U = I`, `Π = Q`,
`Π̃ = P`. There the two-dimensional subspaces are `H_i = span{|ψ_i⟩, |ψ_i^⊥⟩}` for the singular
values `0 < ς_i < 1` of `A = PQ`, and Eq. (24) at `U = I` reads
`|ψ_i⟩ = ς_i|ψ̃_i⟩ + √(1 − ς_i²)|ψ̃_i^⊥⟩`: `Q` projects onto `|ψ_i⟩`, `P` onto `|ψ̃_i⟩`, and
`⟨ψ̃_i|ψ_i⟩ = ς_i = cos θ_i` with `θ_i ∈ (0, π/2)`. O. Regev's lecture notes (Tel Aviv
University, Spring 2006, Lecture 2, Lemma 1) prove the two-projector form directly, with angles
in `[0, π/2]` (issue JOR-2).

## Model (each point is a reading choice in `ITEM.md`)

* `E` is any finite-dimensional complex inner product space, GSLW's "finite-dimensional Hilbert
  space `H_U`" (R2). The block's `ℂ^N` is `E = EuclideanSpace ℂ (Fin N)`.
* An orthogonal projector is a continuous linear map `P` with `IsStarProjection P`: `P ∘ P = P`
  and `P† = P` (R3). Mathlib's `isStarProjection_iff_eq_starProjection` shows these are exactly
  the maps `K.starProjection`, the projections ROT2's `reflSub K` is built from.
* "An orthogonal sum of subspaces" is a finite family `V 0, …, V (n−1)` of pairwise orthogonal
  subspaces whose span is `E` (R4). "Invariant under `T`" is `∀ x ∈ V, T x ∈ V` (R5).
* "On a two-dimensional block, `P` and `Q` project onto lines at a principal angle `θ`" is
  `IsAngleBlock`: there are unit vectors `v, w` in the block such that on the block `P` is
  `|v⟩⟨v|`, `Q` is `|w⟩⟨w|`, and `⟨v|w⟩ = cos θ` (R6). The phases are chosen so that the
  overlap is real and non-negative, as in GSLW's `⟨ψ̃_i|ψ_i⟩ = ς_i ≥ 0` and in Regev's notes.
* One-dimensional blocks carry only what the block says: dimension one and invariance (R7).
* The claim is existence; the decomposition is not unique (R8).

Mathlib's inner product `⟪v, x⟫_ℂ` is conjugate-linear in `v`, so `⟪v, x⟫_ℂ • v` is
`|v⟩⟨v|x⟩`.
-/

namespace QCertBench.JORDAN

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `V` is invariant under `T`: `T` maps `V` into itself. -/
def Invariant (T : E →L[ℂ] E) (V : Submodule ℂ E) : Prop :=
  ∀ x ∈ V, T x ∈ V

/-- **On `V`, `P` and `Q` project onto two lines at angle `θ`** (the block's last sentence; GSLW
Eq. (24) at `U = I`): unit vectors `v, w ∈ V` with `P x = ⟨v|x⟩v` and `Q x = ⟨w|x⟩w` for every
`x ∈ V`, and `⟨v|w⟩ = cos θ`. -/
def IsAngleBlock (P Q : E →L[ℂ] E) (V : Submodule ℂ E) (θ : ℝ) : Prop :=
  ∃ v w : E, v ∈ V ∧ w ∈ V ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = (Real.cos θ : ℂ) ∧
    ∀ x ∈ V, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w

/-- **A block of the decomposition**: `V` is invariant under `P` and `Q`, and either has
dimension one, or has dimension two and on it `P` and `Q` project onto lines at an angle
`θ ∈ (0, π/2)`. -/
def IsBlock (P Q : E →L[ℂ] E) (V : Submodule ℂ E) : Prop :=
  Invariant P V ∧ Invariant Q V ∧
    (Module.finrank ℂ V = 1 ∨
      (Module.finrank ℂ V = 2 ∧ ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), IsAngleBlock P Q V θ))

/-- **A Jordan decomposition of the space for `P` and `Q`**: subspaces `V 0, …, V (n−1)` that
are pairwise orthogonal, span the whole space, and are each a block. -/
def IsJordanDecomposition (P Q : E →L[ℂ] E) {n : ℕ} (V : Fin n → Submodule ℂ E) : Prop :=
  (∀ i j, i ≠ j → V i ⟂ V j) ∧ (⨆ i, V i) = ⊤ ∧ ∀ i, IsBlock P Q (V i)

variable (E) [FiniteDimensional ℂ E]

/-- **Jordan's lemma** (library block `jordan`; GSLW v1 §3.2, Lemma 14 at `U = I`): for any two
orthogonal projectors `P` and `Q` on a finite-dimensional complex inner product space, the space
has a Jordan decomposition for `P` and `Q`. -/
def Statement : Prop :=
  ∀ P Q : E →L[ℂ] E, IsStarProjection P → IsStarProjection Q →
    ∃ (n : ℕ) (V : Fin n → Submodule ℂ E), IsJordanDecomposition P Q V

end QCertBench.JORDAN
