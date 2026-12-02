import QCertBench.EWUNBOUNDED.Statement
import QCertBench.UNIVRESOURCE.Main
import QCertBench.ENTWIDTH.Main
import QCertBench.RANKWIDTH.Main
import QCertBench.EWRANKWIDTH.Statement
import QCertBench.GRAPHSTATE.Graph

/-!
# EWUNBOUNDED: the proofs (VDMB07 p. 24; VMDB06 p. 3)

* `clusterBound`: item UNIVRESOURCE's `theorem1` with item ENTWIDTH's `theorem3` gives `E_wd(Ψ) = E*_wd`; `|C_{k×k}⟩` is
  a state on `k² ≥ 1` qubits, so `E_wd(|C_{k×k}⟩) ≤ E*_wd`; ENTWIDTH's `eq15` member by member gives
  `E_wd(Ψ) ≤ χ_wd(Ψ)`.
* `gridWidth_of`: item EWRANKWIDTH's `Widths` on `gridGraph k`, and item RANKWIDTH's `rankWidthRelabel` along
  `gridIso`.
* `theorem5_of`, `notUniversal_of`, `boundedRankWidth_of`: under `GridUnbounded`, `E_wd(Ψ) ≥ rwd(C_{k×k})` for every `k`
  forces `E_wd(Ψ) = ∞`; the rest follows.

The lemmas that use item EWRANKWIDTH take its `Widths` as a hypothesis; `Main` applies them to that item's theorem.
-/

namespace QCertBench.EWUNBOUNDED

open QCertBench.CIRCUIT QCertBench.GRAPHSTATE QCertBench.CLUSTER QCertBench.UNIVRESOURCE

noncomputable section

/-- `gridGraph k` is item CLUSTER's lattice graph of the `k × k` square, with the sites numbered. -/
def gridIso (k : ℕ) : gridGraph k ≃g clusterGraph (sq k) where
  toEquiv := (sq k).equivFin.symm
  map_rel_iff' := Iff.rfl

lemma card_sq (k : ℕ) : (sq k).card = k * k := by
  rw [sq, Finset.card_image_of_injective, Finset.card_product, Finset.card_range]
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h0 h1
  exact Prod.ext h0 h1

lemma one_le_card_sq {k : ℕ} (hk : 1 ≤ k) : 1 ≤ (sq k).card := by
  rw [card_sq]
  exact Nat.mul_le_mul hk hk

/-- `E_wd(|C_{k×k}⟩) ≤ E*_wd` for `k ≥ 1`. -/
lemma clusterSq_le_supAll {k : ℕ} (hk : 1 ≤ k) :
    ((ENTWIDTH.ewd _ (clusterSq k) : ℝ) : EReal) ≤ supAll ENTWIDTH.ewd :=
  le_iSup_of_le (sq k).card (le_iSup_of_le (one_le_card_sq hk)
    (le_iSup_of_le (⟨clusterSq k, norm_graphState _⟩ : {φ : State _ // ‖φ‖ = 1}) le_rfl))

/-- **The proved part of VDMB07 Theorem 5's argument.** -/
theorem clusterBound : ClusterBound := by
  intro ι Ψ hΨ hU
  have h1 := UNIVRESOURCE.theorem1 ι Ψ ENTWIDTH.ewd hΨ hU ENTWIDTH.theorem3
  refine ⟨h1, fun k hk => by rw [h1]; exact clusterSq_le_supAll hk, ?_⟩
  exact iSup_mono fun i => EReal.coe_le_coe_iff.2 (ENTWIDTH.eq15 (Fin (Ψ i).1) (Ψ i).2 (hΨ i).2)

/-- **The widths of the `k × k` cluster state**, from item EWRANKWIDTH's `Widths`. -/
theorem gridWidth_of (hW : EWRANKWIDTH.Widths) : GridWidth := by
  intro k
  obtain ⟨h1, h2⟩ := hW (Fin (sq k).card) (gridGraph k)
  have hr : RANKWIDTH.rankWidth (clusterGraph (sq k)) = RANKWIDTH.rankWidth (gridGraph k) :=
    RANKWIDTH.rankWidthRelabel (Fin (sq k).card) {a // a ∈ sq k} (gridGraph k) (clusterGraph (sq k))
      (gridIso k)
  exact ⟨by rw [hr]; exact h1, by rw [hr]; exact h2⟩

/-- The `0 × 0` square has rank-width `0`. -/
lemma rankWidth_sq_zero : RANKWIDTH.rankWidth (clusterGraph (sq 0)) = 0 :=
  (RANKWIDTH.statement.2.2.2.2.2.1 {a // a ∈ sq 0} (clusterGraph (sq 0))
    (by rw [Fintype.card_coe]; simp [sq])).2

/-- **VDMB07 Theorem 5**, under the cited step and item EWRANKWIDTH's `Widths`. -/
theorem theorem5_of (hW : EWRANKWIDTH.Widths) : Theorem5 := by
  intro hG ι Ψ hΨ hU
  obtain ⟨_, hk, hchi⟩ := clusterBound ι Ψ hΨ hU
  have htop : supOn ENTWIDTH.ewd Ψ = ⊤ := by
    rw [EReal.eq_top_iff_forall_lt]
    intro y
    obtain ⟨k, hkr⟩ := hG (⌈y⌉₊ + 1)
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        rw [rankWidth_sq_zero] at hkr
        omega
      · exact h0
    refine lt_of_lt_of_le ?_ (hk k hk1)
    rw [(gridWidth_of hW k).1, EReal.coe_lt_coe_iff]
    have h2 : ((⌈y⌉₊ + 1 : ℕ) : ℝ) ≤ RANKWIDTH.rankWidth (clusterGraph (sq k)) := by exact_mod_cast hkr
    push_cast at h2
    linarith [Nat.le_ceil y]
  rw [htop] at hchi
  exact ⟨htop, top_le_iff.1 hchi⟩

/-- **VDMB07 Theorem 5's "Hence"**, under the cited step and item EWRANKWIDTH's `Widths`. -/
theorem notUniversal_of (hW : EWRANKWIDTH.Widths) : NotUniversal := by
  intro hG ι Ψ hΨ hlt hU
  obtain ⟨h1, h2⟩ := theorem5_of hW hG ι Ψ hΨ hU
  rcases hlt with h | h
  · rw [h1] at h
    exact lt_irrefl _ h
  · rw [h2] at h
    exact lt_irrefl _ h

/-- **Graph-state resources of bounded rank-width are not universal**, under the cited step and item EWRANKWIDTH's
`Widths`. -/
theorem boundedRankWidth_of (hW : EWRANKWIDTH.Widths) : BoundedRankWidth := by
  intro hG ι N G _ r hN hr hU
  have hΨ : ∀ i, 1 ≤ ((⟨N i, graphState (G i)⟩ : Σ N : ℕ, State N)).1 ∧
      ‖((⟨N i, graphState (G i)⟩ : Σ N : ℕ, State N)).2‖ = 1 := fun i => ⟨hN i, norm_graphState _⟩
  have hlt : supOn ENTWIDTH.ewd (fun i => (⟨N i, graphState (G i)⟩ : Σ N : ℕ, State N)) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun i => ?_) (EReal.coe_lt_top (r : ℝ))
    rw [EReal.coe_le_coe_iff]
    show ENTWIDTH.entWidth (graphState (G i)) ≤ (r : ℝ)
    rw [(hW (Fin (N i)) (G i)).1]
    exact_mod_cast hr i
  exact notUniversal_of hW hG ι _ hΨ (Or.inl hlt) hU

end

end QCertBench.EWUNBOUNDED
