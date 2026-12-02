import QCertBench.LATTICEUNIV.Model

/-!
# LATTICEUNIV: the statement (VMDB06 Theorem 2; VDMB07 Theorem 11 and Fig. 2)

Item `LATTICEUNIV` (`items/LATTICEUNIV/ITEM.md`), library block `latticeuniv`. The definitions are in
`QCertBench.LATTICEUNIV.Model` (with item UNIVRESOURCE's deterministic LOCC, `pad` and `IsUniversal`).

## The source claims

VMDB06 Theorem 2 (p. 3): the graph states of the hexagonal, triangular and Kagome lattices are universal; the proof is
Fig. 1, an LOCC transformation from (a) to the 2D cluster (d) via (b) and (c) by graph rules for `σ_y` (squares) and
`σ_z` (diamonds) measurements.

VDMB07 Theorem 11 (p. 31): the graph states of the 2D square, hexagonal, triangular and Kagome lattices are efficient
universal resources. Proof (pp. 31–32, Fig. 2, the same picture): an explicit deterministic LOCC protocol turns the
other lattices into the 2D cluster state with constant overhead, by `σ_y` measurements (local complementation, then
deletion) and `σ_z` measurements (deletion) with local Clifford corrections: (a) → (b) by `σ_y` on the squares,
(b) → (c) by `σ_z` on the diamonds, (c) → (d) by `σ_y` and `σ_z` measurements in the order 1, 2, 3 of Fig. 2(c); a unit
square of (d) comes from eight hexagons of (a). The strategy (p. 31): the 2D cluster states are (efficient) universal
resources [RB01, RBB03], so it suffices to transform the other resources into them.

## The claims

* `HexToTri` (Fig. 2 (a) → (b)): `σ_y` on the `A` sites of the hexagonal patch of side `d` leaves the triangular patch
  of side `d` on its `B` sites.
* `TriToKagome` (Fig. 2 (b) → (c)): `σ_z` on the sites with both coordinates odd turns the triangular patch of side
  `2d` into the Kagome patch of side `d`.
* `KagomeToSquare` (Fig. 2 (c) → (d)): the Kagome patch of side `2d + 2` gives the `d × d` cluster on the output sites
  `outSite m n = (3, 2) + m·(3, 1) + n·(1, 3)`.
* `HexToSquare`, `TriToSquare`: the composites, from the patches of side `4d + 4`.
* `Density` (VDMB07 p. 32, "eight hexagons" per unit square): every row of the triangular lattice has exactly one
  output site in every eight consecutive sites, so one output site per eight `B` sites, i.e. per eight hexagons.
* `Theorem2FromSquare` (the implication VMDB06's proof of Theorem 2 gives): if the square-lattice resource
  `{|C_{d×d}⟩}` is a universal resource (Definition 1, item UNIVRESOURCE's `IsUniversal`), then so are the hexagonal,
  triangular and Kagome resources.
* `Theorem11FromSquare` (the implication VDMB07's proof of Theorem 11 gives): if the square-lattice resource is an
  efficient universal resource (Definition 2, `IsEffUniversal`), then so are the hexagonal, triangular and Kagome
  resources.

Each conversion is a valid deterministic LOCC protocol whose operations with more than one outcome are `σ_y` or `σ_z`
measurements and whose other operations are local unitaries (`PauliLOCC`), ending on every branch in the target state
on the stated sites and `|0⟩` on all others (UNIVRESOURCE's `pad`, the form of `≥_LOCC`, Eq. (3)).

**Not claimed:** VMDB06 Theorem 2 and VDMB07 Theorem 11 outright. Both rest on the square-lattice resource being an
(efficient) universal resource, which VDMB07 and VMDB06 cite (RB01, RBB03; VDMB07 Observation 1) and which is not
asserted here; in the library it exists only in Scheme-1 semantics (item CLUSTERLAYOUT). It is the hypothesis of
`Theorem2FromSquare` and `Theorem11FromSquare` (`ITEM.md`, R8). Classical side processing (Definition 2) is not
modelled.
-/

namespace QCertBench.LATTICEUNIV

open QCertBench.CIRCUIT QCertBench.UNIVRESOURCE

/-- **Fig. 2 (a) → (b)**: for `d ≥ 1`, the hexagonal patch of side `d` is transformed into the triangular patch of
side `d` on the `B` sites (`B(i, j)` holds the site `(i, j)`), `|0⟩` on the `A` sites. -/
def HexToTri : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ e : Fin (d * d) ↪ Fin (2 * (d * d)),
    (∀ k, hexCoord d (e k) = (1, blockCoord d k)) ∧ PauliLOCC (hexState d) (pad e (triState d))

/-- **Fig. 2 (b) → (c)**: for `d ≥ 1`, the triangular patch of side `2d` is transformed into the Kagome patch of side
`d` on its own sites, `|0⟩` on the sites with both coordinates odd. -/
def TriToKagome : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ e : Fin (3 * (d * d)) ↪ Fin (2 * d * (2 * d)),
    (∀ k, blockCoord (2 * d) (e k) = kagCoord d k) ∧ PauliLOCC (triState (2 * d)) (pad e (kagState d))

/-- **Fig. 2 (c) → (d)**: for `d ≥ 1`, the Kagome patch of side `2d + 2` is transformed into the `d × d` cluster
state, site `(m, n)` of the cluster on the output site `outSite m n`, `|0⟩` on all other sites. -/
def KagomeToSquare : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ e : Fin (d * d) ↪ Fin (3 * ((2 * d + 2) * (2 * d + 2))),
    (∀ k, kagCoord (2 * d + 2) (e k) = outSite (blockCoord d k).1 (blockCoord d k).2) ∧
      PauliLOCC (kagState (2 * d + 2)) (pad e (sqState d))

/-- **Fig. 2 (a) → (d)**: for `d ≥ 1`, the hexagonal patch of side `4d + 4` is transformed into the `d × d` cluster
state, site `(m, n)` on the `B` site at `outSite m n`. -/
def HexToSquare : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ e : Fin (d * d) ↪ Fin (2 * ((4 * d + 4) * (4 * d + 4))),
    (∀ k, hexCoord (4 * d + 4) (e k) = (1, outSite (blockCoord d k).1 (blockCoord d k).2)) ∧
      PauliLOCC (hexState (4 * d + 4)) (pad e (sqState d))

/-- **Fig. 2 (b) → (d)**: for `d ≥ 1`, the triangular patch of side `4d + 4` is transformed into the `d × d` cluster
state, site `(m, n)` on `outSite m n`. -/
def TriToSquare : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ e : Fin (d * d) ↪ Fin ((4 * d + 4) * (4 * d + 4)),
    (∀ k, blockCoord (4 * d + 4) (e k) = outSite (blockCoord d k).1 (blockCoord d k).2) ∧
      PauliLOCC (triState (4 * d + 4)) (pad e (sqState d))

/-- **One output site per eight hexagons** (VDMB07 p. 32): in every row `j` of the triangular lattice (the `B`
sites, one per hexagon), every eight consecutive sites `i₀ ≤ i < i₀ + 8` contain exactly one output site. -/
def Density : Prop :=
  ∀ i₀ j : ℤ, ∃! i : ℤ, i₀ ≤ i ∧ i < i₀ + 8 ∧ ∃ m n : ℤ, outSite m n = (i, j)

/-- **The implication of VMDB06's proof of Theorem 2**, conditional on the cited universality of the square-lattice
resource, which is not asserted: if the square-lattice resource is a universal resource, then so are the hexagonal,
triangular and Kagome resources. -/
def Theorem2FromSquare : Prop :=
  IsUniversal sqFamily → IsUniversal hexFamily ∧ IsUniversal triFamily ∧ IsUniversal kagFamily

/-- **The implication of VDMB07's proof of Theorem 11**, conditional on the cited efficient universality of the
square-lattice resource, which is not asserted: if the square-lattice resource is an efficient universal resource, then
so are the hexagonal, triangular and Kagome resources. -/
def Theorem11FromSquare : Prop :=
  IsEffUniversal sqFamily →
    IsEffUniversal hexFamily ∧ IsEffUniversal triFamily ∧ IsEffUniversal kagFamily

/-- **The statement of item `LATTICEUNIV`.** -/
def Statement : Prop :=
  HexToTri ∧ TriToKagome ∧ KagomeToSquare ∧ HexToSquare ∧ TriToSquare ∧ Density ∧ Theorem2FromSquare ∧
    Theorem11FromSquare

end QCertBench.LATTICEUNIV
