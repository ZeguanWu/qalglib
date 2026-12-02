import QCertBench.LOCALCOMP.Statement

/-!
# LOCALCOMP: local complementation on graphs and adjacency matrices (proof)

`LocalComplement` (the induced subgraph on `N_a` is complemented, the rest unchanged; HEB04's edge
form; `N_a` fixed; involution), `MatrixForm` (VDD04 Definition 1) and `BinaryTheorem2` (VDD04
Theorem 2 on binary matrices). The proofs are case analyses on the adjacency of `τ_a(G)`; over
`ZMod 2` the entries of `θΛ_aθ` are `θ_{ja} θ_{ak}`, and `(Λ_aθ + I)² = I` because `θ_{aa} = 0`, which
is VDD04's "the matrix `Λ_iθ + I` is its own inverse".
-/

namespace QCertBench.LOCALCOMP

open Matrix

universe u

section Adj

variable {V : Type u} (G : SimpleGraph V) (a : V)

lemma localComp_adj {b c : V} :
    (localComp G a).Adj b c ↔ (G.Adj a b ∧ G.Adj a c ∧ b ≠ c ∧ ¬ G.Adj b c) ∨
      (¬ (G.Adj a b ∧ G.Adj a c) ∧ G.Adj b c) :=
  Iff.rfl

/-- Two vertices of `N_a` are adjacent in `τ_a(G)` iff they are distinct and not adjacent in `G`. -/
lemma localComp_adj_of_mem {b c : V} (hb : G.Adj a b) (hc : G.Adj a c) :
    (localComp G a).Adj b c ↔ b ≠ c ∧ ¬ G.Adj b c := by
  rw [localComp_adj]
  tauto

/-- A pair not inside `N_a` keeps its adjacency. -/
lemma localComp_adj_of_not {b c : V} (h : ¬ (G.Adj a b ∧ G.Adj a c)) :
    (localComp G a).Adj b c ↔ G.Adj b c := by
  rw [localComp_adj]
  tauto

lemma localComp_adj_left {c : V} : (localComp G a).Adj a c ↔ G.Adj a c :=
  localComp_adj_of_not G a fun h => G.irrefl h.1

lemma localComp_adj_right {b : V} : (localComp G a).Adj b a ↔ G.Adj b a :=
  localComp_adj_of_not G a fun h => G.irrefl h.2

theorem localComp_induce :
    (localComp G a).induce (G.neighborSet a) = (G.induce (G.neighborSet a))ᶜ := by
  ext ⟨b, hb⟩ ⟨c, hc⟩
  rw [SimpleGraph.mem_neighborSet] at hb hc
  simp only [SimpleGraph.comap_adj, SimpleGraph.compl_adj, Function.Embedding.coe_subtype, ne_eq,
    Subtype.mk.injEq]
  exact localComp_adj_of_mem G a hb hc

theorem localComp_edgeSet :
    (localComp G a).edgeSet =
      symmDiff G.edgeSet {e : Sym2 V | ¬ e.IsDiag ∧ ∀ v ∈ e, G.Adj a v} := by
  ext e
  induction e using Sym2.ind with
  | h b c =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_symmDiff, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq, localComp_adj]
    by_cases hbc : b = c
    · subst hbc
      simp
    · have := G.ne_of_adj (a := b) (b := c)
      tauto

theorem localComp_neighborSet : (localComp G a).neighborSet a = G.neighborSet a := by
  ext c
  exact localComp_adj_left G a

theorem localComp_localComp : localComp (localComp G a) a = G := by
  ext b c
  rw [localComp_adj, localComp_adj_left, localComp_adj_left]
  by_cases hb : G.Adj a b <;> by_cases hc : G.Adj a c
  · rw [localComp_adj_of_mem G a hb hc]
    by_cases hbc : b = c
    · subst hbc
      simp
    · tauto
  all_goals
    rw [localComp_adj_of_not G a (by tauto)]
    tauto

theorem localComplement : LocalComplement.{u} := fun _ G a =>
  ⟨localComp_induce G a, fun _ _ h => localComp_adj_of_not G a h, localComp_edgeSet G a,
    localComp_neighborSet G a, localComp_localComp G a⟩

end Adj

section Matrix

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)

lemma mul_single_mul_apply (θ : Matrix V V (ZMod 2)) (j k : V) :
    (θ * diagonal (Pi.single a 1) * θ : Matrix V V (ZMod 2)) j k = θ j a * θ a k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [Matrix.mul_diagonal, Pi.single_eq_same, mul_one]
  · intro l _ hl
    rw [Matrix.mul_diagonal, Pi.single_eq_of_ne hl, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Off the diagonal, `θ + θΛ_aθ` is the adjacency matrix of `τ_a(G)`. -/
lemma matrixForm_off_diag {j k : V} (hjk : j ≠ k) :
    (G.adjMatrix (ZMod 2) + G.adjMatrix (ZMod 2) * diagonal (Pi.single a 1) *
      G.adjMatrix (ZMod 2) : Matrix V V (ZMod 2)) j k = (localComp G a).adjMatrix (ZMod 2) j k := by
  rw [Matrix.add_apply, mul_single_mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, localComp_adj, G.adj_comm j a]
  by_cases h1 : G.Adj a j <;> by_cases h2 : G.Adj a k <;> by_cases h3 : G.Adj j k <;>
    simp [h1, h2, h3, hjk] <;> decide

theorem matrixForm : MatrixForm.{u} := by
  intro V _ _ G _ a
  dsimp only
  set θ := G.adjMatrix (ZMod 2)
  refine ⟨⟨fun j => -(θ j a * θ a j), fun j => ?_, fun d hd => ?_⟩, fun d hd => ?_⟩
  · rw [Matrix.add_apply, Matrix.add_apply, mul_single_mul_apply, diagonal_apply_eq, add_assoc,
      add_neg_cancel, add_zero]
    simp [θ]
  · funext j
    have h := hd j
    rw [Matrix.add_apply, Matrix.add_apply, mul_single_mul_apply, diagonal_apply_eq] at h
    simp only [θ, SimpleGraph.adjMatrix_apply, G.irrefl, ↓reduceIte, zero_add] at h ⊢
    exact eq_neg_of_add_eq_zero_right h
  · ext j k
    by_cases hjk : j = k
    · subst hjk
      rw [hd j]
      simp
    · rw [Matrix.add_apply, diagonal_apply_ne _ hjk, add_zero]
      exact matrixForm_off_diag G a hjk

lemma single_mul_self (θ : Matrix V V (ZMod 2)) (hθ : θ a a = 0) :
    diagonal (Pi.single a 1) * θ * (diagonal (Pi.single a 1) * θ) = 0 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  by_cases hl : l = a
  · by_cases hj : j = a
    · rw [hj, hl, hθ]
      simp
    · rw [Pi.single_eq_of_ne hj]
      simp
  · rw [Pi.single_eq_of_ne hl]
    simp

theorem binaryTheorem2 : BinaryTheorem2.{u} := by
  intro V _ _ G _ a
  dsimp only
  set θ := G.adjMatrix (ZMod 2)
  have hθ : θ a a = 0 := by simp [θ]
  have hsq : (diagonal (Pi.single a 1) * θ + 1) * (diagonal (Pi.single a 1) * θ + 1) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, single_mul_self a θ hθ, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, zero_add, ← add_assoc, ← two_smul (ZMod 2),
      show (2 : ZMod 2) = 0 from rfl, zero_smul, zero_add]
  have hinv : (diagonal (Pi.single a 1) * θ + 1)⁻¹ = diagonal (Pi.single a 1) * θ + 1 :=
    Matrix.inv_eq_left_inv hsq
  have hunit : IsUnit (diagonal (Pi.single a 1) * θ + 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_exists_inv.2 ⟨_, by rw [← Matrix.det_mul, hsq, Matrix.det_one]⟩
  have hBΛ : (diagonal fun j => θ a j) * diagonal (Pi.single a 1) = 0 := by
    have h0 : (fun j => θ a j * (Pi.single a 1 : V → ZMod 2) j) = fun _ => 0 := by
      funext j
      by_cases hj : j = a
      · rw [hj, hθ, zero_mul]
      · rw [Pi.single_eq_of_ne hj, mul_zero]
    rw [Matrix.diagonal_mul_diagonal, h0, diagonal_zero]
  have hQ : (1 * θ + diagonal fun j => θ a j) * (diagonal (Pi.single a 1) * θ + 1)⁻¹ =
      θ + θ * diagonal (Pi.single a 1) * θ + diagonal fun j => θ a j := by
    rw [hinv, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBΛ, Matrix.zero_mul, zero_add]
    abel
  have hdiag : ∀ j, (θ + θ * diagonal (Pi.single a 1) * θ + diagonal (fun j => θ a j) :
      Matrix V V (ZMod 2)) j j = 0 := by
    intro j
    rw [Matrix.add_apply, Matrix.add_apply, mul_single_mul_apply, diagonal_apply_eq]
    simp only [θ, SimpleGraph.adjMatrix_apply, G.irrefl, ↓reduceIte, zero_add, G.adj_comm j a]
    split_ifs <;> decide
  have hMF := matrixForm V G a
  dsimp only at hMF
  have hτ : θ + θ * diagonal (Pi.single a 1) * θ + (diagonal fun j => θ a j) =
      (localComp G a).adjMatrix (ZMod 2) := hMF.2 _ hdiag
  refine ⟨fun j => ?_, hunit, fun j => ?_, ?_⟩
  · by_cases hj : j = a
    · subst hj
      simp [hθ]
    · simp [Pi.single_eq_of_ne hj]
  · rw [hQ, hτ]
    simp
  · rw [hQ, hτ]

end Matrix

end QCertBench.LOCALCOMP
