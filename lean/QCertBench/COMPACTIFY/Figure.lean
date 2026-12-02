import QCertBench.COMPACTIFY.Model

/-!
# COMPACTIFY: the graphs of Fig. S2

The panels (1d), (2d), (3), (4), (5d), (6d), (7d) of LQRSS22 Fig. S2 (SM p. 5, PDF p. 12, read at
300 dpi), written as edge lists, and the square-lattice cluster of Fig. S1(a) (`fig0`). Each step
`G_t` of the procedure is the drawn panel (`G₁_eq`, …, `G₇_eq`), checked by kernel evaluation.

Sites: `a = (1,1)`, `b = (1,3)` (inputs), `c = (2,2)` (centre), `o₁ = (5,1)`, `o₂ = (5,3)` (outputs),
`j₁ = (2,1)`, `j₂ = (2,3)`, `j₃ = (3,1)`, `j₄ = (3,3)`, `j₅ = (4,1)`, `j₆ = (4,3)`, `j₇ = (3,2)`.
-/

namespace QCertBench.COMPACTIFY

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.LOCALCOMP

/-- The graph on `sites₂` with the listed edges (either orientation). -/
def listGraph (l : List (Site 2 × Site 2)) : SimpleGraph sites₂ where
  Adj u v := u ≠ v ∧ ((u.1, v.1) ∈ l ∨ (v.1, u.1) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (l : List (Site 2 × Site 2)) : DecidableRel (listGraph l).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.1, v.1) ∈ l ∨ (v.1, u.1) ∈ l)))

/-- Two graphs with the same adjacency are equal. -/
theorem graph_eq_of_adj {V : Type*} {G H : SimpleGraph V} (h : ∀ u v, G.Adj u v ↔ H.Adj u v) :
    G = H :=
  SimpleGraph.ext (funext₂ fun u v => propext (h u v))

/-- **Fig. S1(a) / Fig. S2 (1a) before the first step**: the 13 lattice edges. -/
abbrev fig0 : SimpleGraph sites₂ :=
  listGraph [(sq 1 1, sq 2 1), (sq 2 1, sq 3 1), (sq 3 1, sq 4 1), (sq 4 1, sq 5 1),
    (sq 1 3, sq 2 3), (sq 2 3, sq 3 3), (sq 3 3, sq 4 3), (sq 4 3, sq 5 3),
    (sq 2 1, sq 2 2), (sq 2 2, sq 2 3), (sq 3 1, sq 3 2), (sq 3 2, sq 3 3), (sq 2 2, sq 3 2)]

/-- **Fig. S2 (1d)**: `a–j₃, a–j₅, a–j₇, j₃–c, c–j₅, j₅–o₁, b–j₂, j₂–j₄, j₄–j₆, j₆–o₂, c–j₂, j₇–j₄`. -/
abbrev fig1 : SimpleGraph sites₂ :=
  listGraph [(sq 1 1, sq 3 1), (sq 1 1, sq 4 1), (sq 1 1, sq 3 2), (sq 3 1, sq 2 2),
    (sq 2 2, sq 4 1), (sq 4 1, sq 5 1), (sq 1 3, sq 2 3), (sq 2 3, sq 3 3), (sq 3 3, sq 4 3),
    (sq 4 3, sq 5 3), (sq 2 2, sq 2 3), (sq 3 2, sq 3 3)]

/-- **Fig. S2 (2d)**: `a–j₃, a–j₅, a–j₇, j₃–c, c–j₅, j₅–o₁, j₆–o₂, b–j₄, b–j₆, b–j₇, j₄–c, c–j₆, c–j₇`. -/
abbrev fig2 : SimpleGraph sites₂ :=
  listGraph [(sq 1 1, sq 3 1), (sq 1 1, sq 4 1), (sq 1 1, sq 3 2), (sq 3 1, sq 2 2),
    (sq 2 2, sq 4 1), (sq 4 1, sq 5 1), (sq 4 3, sq 5 3), (sq 1 3, sq 3 3), (sq 1 3, sq 4 3),
    (sq 1 3, sq 3 2), (sq 3 3, sq 2 2), (sq 2 2, sq 4 3), (sq 2 2, sq 3 2)]

/-- **Fig. S2 (3)**: (2d) without the edges at `j₃`. -/
abbrev fig3 : SimpleGraph sites₂ :=
  listGraph [(sq 1 1, sq 4 1), (sq 1 1, sq 3 2), (sq 2 2, sq 4 1), (sq 4 1, sq 5 1),
    (sq 4 3, sq 5 3), (sq 1 3, sq 3 3), (sq 1 3, sq 4 3), (sq 1 3, sq 3 2), (sq 3 3, sq 2 2),
    (sq 2 2, sq 4 3), (sq 2 2, sq 3 2)]

/-- **Fig. S2 (4)**: (3) without the edges at `j₄`. -/
abbrev fig4 : SimpleGraph sites₂ :=
  listGraph [(sq 1 1, sq 4 1), (sq 1 1, sq 3 2), (sq 2 2, sq 4 1), (sq 4 1, sq 5 1),
    (sq 4 3, sq 5 3), (sq 1 3, sq 4 3), (sq 1 3, sq 3 2), (sq 2 2, sq 4 3), (sq 2 2, sq 3 2)]

/-- **Fig. S2 (5d)**: `a–j₇, j₆–o₂, b–j₆, b–j₇, c–j₆, c–j₇, a–o₁, c–o₁`. -/
abbrev fig5 : SimpleGraph sites₂ :=
  listGraph [(sq 1 1, sq 3 2), (sq 4 3, sq 5 3), (sq 1 3, sq 4 3), (sq 1 3, sq 3 2),
    (sq 2 2, sq 4 3), (sq 2 2, sq 3 2), (sq 1 1, sq 5 1), (sq 2 2, sq 5 1)]

/-- **Fig. S2 (6d)**: `a–j₇, b–j₇, c–j₇, a–o₁, c–o₁, b–o₂, c–o₂`. -/
abbrev fig6 : SimpleGraph sites₂ :=
  listGraph [(sq 1 1, sq 3 2), (sq 1 3, sq 3 2), (sq 2 2, sq 3 2), (sq 1 1, sq 5 1),
    (sq 2 2, sq 5 1), (sq 1 3, sq 5 3), (sq 2 2, sq 5 3)]

set_option maxRecDepth 100000

theorem G₀_eq : clusterGraph sites₂ = fig0 :=
  graph_eq_of_adj (by decide +kernel)

theorem G₁_eq : G₁ = fig1 := by
  rw [G₁, G₀_eq]
  exact graph_eq_of_adj (by decide +kernel)

theorem G₂_eq : G₂ = fig2 := by
  rw [G₂, G₁_eq]
  exact graph_eq_of_adj (by decide +kernel)

theorem G₃_eq : G₃ = fig3 := by
  rw [G₃, G₂_eq]
  exact graph_eq_of_adj (by decide +kernel)

theorem G₄_eq : G₄ = fig4 := by
  rw [G₄, G₃_eq]
  exact graph_eq_of_adj (by decide +kernel)

theorem G₅_eq : G₅ = fig5 := by
  rw [G₅, G₄_eq]
  exact graph_eq_of_adj (by decide +kernel)

theorem G₆_eq : G₆ = fig6 := by
  rw [G₆, G₅_eq]
  exact graph_eq_of_adj (by decide +kernel)

theorem G₇_eq : G₇ = ccsLift := by
  rw [G₇, G₆_eq]
  exact graph_eq_of_adj (by decide +kernel)

end QCertBench.COMPACTIFY
