import QCertBench.RANKWIDTH.Defs

/-!
# EWRANKWIDTH: the entanglement width of a graph state is the rank-width of its graph (statement)

Item `EWRANKWIDTH` (`items/EWRANKWIDTH/ITEM.md`), library block `ewrankwidth` (family MBRES). The statement uses only
accepted definitions, so there is no `Defs.lean`:
* the graph state `|G⟩` is item GRAPHSTATE's `graphState G`;
* `ρ_A = Tr_B |G⟩⟨G|`, `χ_{A,B}` (the Schmidt rank `rank ρ_A`), `E_{A,B}` (`−Tr ρ_A log₂ ρ_A`), `E_wd` and `χ_wd` are
  item ENTWIDTH's `cutState`, `cutRank`, `cutEntropy`, `entWidth` and `chiWidth`; for `ψ = |G⟩`, `cutState A ψ` is
  item SCHMIDTGRAPH's `rhoA G A` by definition;
* `rank_{𝔽₂} Γ(A, B)` and `rwd(G)` are item RANKWIDTH's `cutRank G A` and `rankWidth G`.

## Source

M. Van den Nest, W. Dür, G. Vidal, H. J. Briegel, *Classical simulation versus universality in measurement based
quantum computation*, arXiv:quant-ph/0608060v1 (`VDVB07`), §II A, Eq. (7) and the text after it, p. 3; §IV B,
Eqs. (41)–(45), pp. 11–12. Checked on rendered pages (2026-11-14).

* `Eq7` (p. 3): for every bipartition `(A, B)`, `rank_{𝔽₂} Γ(A, B) = log₂ χ_{A,B}(|G⟩) = E_{A,B}(|G⟩)`. VDVB07 cites
  the identity ("see e.g. [14]"); its first equality is item SCHMIDTGRAPH's `SchmidtRank` (Hein et al.), and its
  second follows from the flat spectrum that VDVB07 proves on pp. 11–12.
* `Eq45` (Eqs. (44)–(45), p. 12): every nonzero eigenvalue of `ρ_A` (the squares of the Schmidt coefficients of `|G⟩`
  across `(A, B)`) equals `r⁻¹` with `r = rank ρ_A`.
* `Widths` (p. 3): "the χ-width (and entropic entanglement width) of the graph state `|G⟩` coincides with the rank
  width `rwd(G)`": `E_wd(|G⟩) = χ_wd(|G⟩) = rwd(G)`, for every finite graph, with item ENTWIDTH's and item
  RANKWIDTH's value `0` on fewer than two vertices (issue MBR-2).
-/

namespace QCertBench.EWRANKWIDTH

open QCertBench.VREG QCertBench.GRAPHSTATE

/-- **VDVB07 Eq. (7)** (p. 3): for the graph state `|G⟩` and every bipartition `(A, B)` of the vertices,
`rank_{𝔽₂} Γ(A, B) = log₂ χ_{A,B}(|G⟩) = E_{A,B}(|G⟩)`. -/
def Eq7 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V),
    ((RANKWIDTH.cutRank G A : ℕ) : ℝ) = Real.logb 2 (ENTWIDTH.cutRank A (graphState G)) ∧
      Real.logb 2 (ENTWIDTH.cutRank A (graphState G)) = ENTWIDTH.cutEntropy A (graphState G)

/-- **VDVB07 Eqs. (44)–(45)** (p. 12): "all nonzero eigenvalues of `ρ_A` … are equal to `r⁻¹`", and, `ρ_A` having unit
trace, `r⁻¹ · rank(ρ_A) = 1`: every eigenvalue `μ` of `ρ_A = Tr_B |G⟩⟨G|` is `0` or `(rank ρ_A)⁻¹`. -/
def Eq45 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (μ : ℂ) (v : VState {a // a ∈ A}),
    v ≠ 0 → vact (ENTWIDTH.cutState A (graphState G)) v = μ • v →
      μ = 0 ∨ μ = ((ENTWIDTH.cutState A (graphState G)).rank : ℂ)⁻¹

/-- **VDVB07 p. 3**: the χ-width and the entropic entanglement width of the graph state `|G⟩` coincide with the
rank-width of `G`: `E_wd(|G⟩) = χ_wd(|G⟩) = rwd(G)`. -/
def Widths : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ENTWIDTH.entWidth (graphState G) = (RANKWIDTH.rankWidth G : ℝ) ∧
      ENTWIDTH.chiWidth (graphState G) = (RANKWIDTH.rankWidth G : ℝ)

/-- **The statement of item `EWRANKWIDTH`.** -/
def Statement : Prop :=
  Eq7 ∧ Eq45 ∧ Widths

end QCertBench.EWRANKWIDTH
