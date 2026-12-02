import QCertBench.VTQLSA.Statement
import QCertBench.GAPPEDPE.Cost

/-!
# VTQLSA: the uses of `U`, read from the program terms

* `uses_ofUProgram`: a GAPPEDPE program with its box implemented by `G` uses `U` `G.uses` times per query.
* `uses_corW`: Corollary 29's `W(λ, ε)` uses `U` as often as Lemma 9's algorithm (the flip and the rotation are free).
* `uses_gpeAlg`: GPE at stage `k` uses `U` `gpeCalls` times the simulation's uses.
* `uses_stageAlg`: a stage uses `U` as often as its GPE and its `W` together (controls and placement are free).
* `simAlg_uses`, `invPair_uses`: MATPOWER's use bounds for the chosen algorithms.
-/

namespace QCertBench.VTQLSA

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

lemma uses_ofQSym {k q : ℕ} (G : MATPOWER.Alg k q) {j : ℕ}
    (σ : QSym Unit (fun _ => q) GAPPEDPE.uAccess j) :
    (ofQSym G σ).uses = if σ.isRight then G.uses else 0 := by
  rcases σ with g | ⟨_, b⟩
  · rfl
  · cases b <;> rfl

lemma uses_ofUProgram {k q : ℕ} (G : MATPOWER.Alg k q) {N : ℕ} (P : GAPPEDPE.UProgram q N) :
    (ofUProgram G P).uses = G.uses * P.queries := by
  induction P with
  | nil => simp [ofUProgram, MATPOWER.Alg.uses, Program.queries, Circuit.count]
  | cons i P ih =>
    show (ofQSym G i.gate).uses + (ofUProgram G P).uses = _
    rw [ih, uses_ofQSym]
    simp only [Program.queries, Circuit.count, List.countP_cons] at ih ⊢
    split_ifs <;> simp [mul_add, add_comm]

lemma uses_corW (a s : ℕ) (α αmax lam ε : ℝ) :
    (corW a s α αmax lam ε).2.uses = (invPair a s lam⁻¹ α ε).2.uses := by
  simp [corW, MATPOWER.Alg.uses, circAlg]

lemma uses_gpeAlg (a s : ℕ) (κ α ε : ℝ) (k : ℕ) :
    (gpeAlg a s κ α ε k).uses =
      (simAlg a s α (simPrec κ ε k)).uses * gpeCalls (prec k) (epsPrime κ ε) := by
  rw [gpeAlg, uses_ofUProgram, GAPPEDPE.queries_gpeProgram]
  rfl

lemma uses_stageAlg (a s : ℕ) (κ α ε : ℝ) (j : Fin (numStages κ)) :
    (stageAlg a s κ α ε j).uses =
      (gpeAlg a s κ α ε (j.val + 1)).uses + (stageW a s κ α ε (j.val + 1)).2.uses :=
  rfl

/-- MATPOWER's Theorem 7 constant. -/
def C7 : ℝ :=
  MATPOWER.statement.2.1.choose

lemma C7_pos : 0 < C7 :=
  MATPOWER.statement.2.1.choose_spec.1

lemma simAlg_uses (a s : ℕ) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (hη1 : η < 1) :
    ((simAlg a s α η).uses : ℝ) ≤ C7 * (α + Real.log (1 / η) + 1) := by
  have h := (MATPOWER.statement.2.1.choose_spec.2 a s α 1 η hα hη hη1).choose_spec.1
  unfold simAlg
  rw [dite_eq_left ⟨hα, hη, hη1⟩]
  simpa [C7] using h

/-- MATPOWER's Lemma 9 constant (of the use count). -/
def C9 : ℝ :=
  MATPOWER.statement.2.2.2.2.2.1.choose_spec.choose

lemma C9_pos : 0 < C9 :=
  MATPOWER.statement.2.2.2.2.2.1.choose_spec.choose_spec.2.1

lemma invPair_uses (a s : ℕ) {κ α ε : ℝ} (hκ : 2 ≤ κ) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε < 1) :
    ((invPair a s κ α ε).2.uses : ℝ) ≤ C9 * α * κ * (1 + 1) * Real.log (κ ^ ((1 : ℝ) + 1) / ε) ^ 2 := by
  have h := (MATPOWER.statement.2.2.2.2.2.1.choose_spec.choose_spec.2.2 a s 1 κ α ε one_pos hκ hα hε
    hε1).choose_spec.choose_spec.2.1
  unfold invPair
  rw [dite_eq_left ⟨hκ, hα, hε, hε1⟩]
  exact h

end

end QCertBench.VTQLSA
