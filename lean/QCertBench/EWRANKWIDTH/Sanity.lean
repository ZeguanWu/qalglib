import QCertBench.EWRANKWIDTH.Proof
import QCertBench.RANKWIDTH.Sanity

/-!
# EWRANKWIDTH: sanity checks

* **The claims are not trivial**: the one-edge graph `K₂` on two vertices has `E_{A,B}(|K₂⟩) = 1` across its cut and
  `E_wd(|K₂⟩) = χ_wd(|K₂⟩) = rwd(K₂) = 1` (`cutEntropy_top_two`, `widths_top_two`); the edgeless graph, whose graph
  state is the product state `|+⟩^V`, has width `0` (`widths_bot`); one vertex gives `0` (the convention, MBR-2).
* **`Eq45`'s hypothesis can hold**: `ρ_A` has a nonzero eigenvector for every graph and cut (`exists_eigenvector`), and
  for `K₂` the eigenvalue `(rank ρ_A)⁻¹ = 1/2` occurs (`eigenvalue_top_two`).
-/

namespace QCertBench.EWRANKWIDTH

open Matrix QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

/-- **`K₂`: `E_{A,B} = 1` across the cut `({a}, {b})`.** -/
theorem cutEntropy_top_two (a : Fin 2) :
    ENTWIDTH.cutEntropy {a} (graphState (⊤ : SimpleGraph (Fin 2))) = 1 := by
  rw [← (eq7 (Fin 2) ⊤ {a}).2, ← (eq7 (Fin 2) ⊤ {a}).1, RANKWIDTH.cutRank_top_two, Nat.cast_one]

/-- **`K₂`: `E_wd = χ_wd = 1`**, its rank-width. -/
theorem widths_top_two :
    ENTWIDTH.entWidth (graphState (⊤ : SimpleGraph (Fin 2))) = 1 ∧
      ENTWIDTH.chiWidth (graphState (⊤ : SimpleGraph (Fin 2))) = 1 := by
  obtain ⟨h1, h2⟩ := widths (Fin 2) ⊤
  rw [h1, h2, RANKWIDTH.rankWidth_top_two, Nat.cast_one]
  exact ⟨rfl, rfl⟩

/-- **The edgeless graph** (`|G⟩ = |+⟩^V`, a product state) has `E_wd = χ_wd = 0`. -/
theorem widths_bot (V : Type) [Fintype V] [DecidableEq V] :
    ENTWIDTH.entWidth (graphState (⊥ : SimpleGraph V)) = 0 ∧
      ENTWIDTH.chiWidth (graphState (⊥ : SimpleGraph V)) = 0 := by
  obtain ⟨h1, h2⟩ := widths V ⊥
  rw [h1, h2, RANKWIDTH.rankWidth_bot, Nat.cast_zero]
  exact ⟨rfl, rfl⟩

/-- **One vertex** gives width `0` (the convention of items ENTWIDTH and RANKWIDTH, MBR-2). -/
theorem widths_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj] :
    ENTWIDTH.entWidth (graphState G) = 0 ∧ ENTWIDTH.chiWidth (graphState G) = 0 := by
  obtain ⟨h1, h2⟩ := widths (Fin 1) G
  rw [h1, h2, RANKWIDTH.rankWidth_one, Nat.cast_zero]
  exact ⟨rfl, rfl⟩

/-- **`Eq45`'s hypothesis can hold**: `ρ_A` has a nonzero eigenvector, for every graph and cut. -/
theorem exists_eigenvector {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    ∃ (μ : ℂ) (v : VState {a // a ∈ A}), v ≠ 0 ∧ vact (ENTWIDTH.cutState A (graphState G)) v = μ • v := by
  have h := ENTWIDTH.cutState_isHermitian A (graphState G)
  let i : VQubits {a // a ∈ A} := fun _ => 0
  refine ⟨(h.eigenvalues i : ℂ), h.eigenvectorBasis i, h.eigenvectorBasis.orthonormal.ne_zero i, ?_⟩
  rw [vact_eq, h.mulVec_eigenvectorBasis i]
  ext x
  simp [Complex.real_smul]

/-- **`K₂`: the eigenvalue `(rank ρ_A)⁻¹ = 1/2` occurs** across the cut `({0}, {1})`, so `Eq45`'s second case is
reached. -/
theorem eigenvalue_top_two :
    ∃ v : VState {a // a ∈ ({0} : Finset (Fin 2))}, v ≠ 0 ∧
      vact (ENTWIDTH.cutState {0} (graphState (⊤ : SimpleGraph (Fin 2)))) v = (1 / 2 : ℂ) • v := by
  set ρ := ENTWIDTH.cutState {0} (graphState (⊤ : SimpleGraph (Fin 2)))
  have h : ρ.IsHermitian := ENTWIDTH.cutState_isHermitian _ _
  have hr : ρ.rank = 2 := by
    have := cutRank_graphState (⊤ : SimpleGraph (Fin 2)) {0}
    rw [RANKWIDTH.cutRank_top_two, pow_one] at this
    exact this
  -- some eigenvalue is nonzero, since the rank is `2`
  have hne : ∃ i, h.eigenvalues i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Fintype.card {i // h.eigenvalues i ≠ 0} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun i => i.2 (hcon i.1)⟩
    rw [← h.rank_eq_card_non_zero_eigs, hr] at this
    exact two_ne_zero this
  obtain ⟨i, hi⟩ := hne
  have hv : h.eigenvectorBasis i ≠ 0 := h.eigenvectorBasis.orthonormal.ne_zero i
  have hmul : vact ρ (h.eigenvectorBasis i) = ((h.eigenvalues i : ℝ) : ℂ) • h.eigenvectorBasis i := by
    rw [vact_eq, h.mulVec_eigenvectorBasis i]
    ext x
    simp [Complex.real_smul]
  refine ⟨h.eigenvectorBasis i, hv, ?_⟩
  rcases eq45 (Fin 2) ⊤ {0} _ _ hv hmul with h0 | h1
  · exact absurd (by exact_mod_cast h0) hi
  · rw [hmul, h1, hr]
    norm_num

end

end QCertBench.EWRANKWIDTH
