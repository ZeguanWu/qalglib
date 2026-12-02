import QCertBench.COMPORACLE.Cor42

/-!
# COMPORACLE: the collision property along the compressed run (proofs)

`CFHL20` Lemma 5.6 with Remark 5.8, as bounds on vectors: after `t` of its `k`-parallel queries, the
compressed run's component on the databases with a collision has norm at most
`∑_{s<t} β(k, ks)`, with `β(k, n) = √(10(4k² + kn)/M)` the one-query bound from databases of size
at most `n` without a collision (`compRun_coll_le`).
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

section Steps

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {k : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The one-query bound `β(k, n) = √(10(4k² + kn)/M)`. -/
def beta (Y : Type*) [Fintype Y] (k n : ℕ) : ℝ :=
  Real.sqrt (10 * (4 * k ^ 2 + k * n) / Fintype.card Y)

lemma beta_nonneg (k n : ℕ) : 0 ≤ beta Y k n :=
  Real.sqrt_nonneg _

lemma oracleQuery_mem :
    oracleQuery k Z ∈ Matrix.unitaryGroup (Work X Y k Z × (X → Option Y)) ℂ := by
  have hinj : Function.Injective fun p : Work X Y k Z × (X → Option Y) =>
      ((p.1.1, p.1.2.1 + resp p.1.1 p.2, p.1.2.2), p.2) := by
    rintro ⟨⟨a, b, c⟩, D⟩ ⟨⟨a', b', c'⟩, D'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hb, rfl⟩, rfl⟩ := h
    rw [add_left_inj] at hb
    rw [hb]
  exact perm_mem_unitaryGroup hinj

lemma cO_mem : cO k Z ∈ Matrix.unitaryGroup (Work X Y k Z × (X → Option Y)) ℂ := by
  rw [cO]
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ compOn_mem_unitaryGroup oracleQuery_mem) ?_
  rw [compOn_conjTranspose]
  exact compOn_mem_unitaryGroup

lemma norm_compRun (A : Algorithm (Work X Y k Z)) (t : ℕ) : ‖compRun A t‖ = 1 := by
  rw [compRun, jointRun]
  have hfold : ∀ (l : List (Matrix.unitaryGroup (Work X Y k Z) ℂ))
      (ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))),
      ‖l.foldl (fun ψ (U : Matrix.unitaryGroup (Work X Y k Z) ℂ) =>
          opAct ((U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ
            (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) (opAct (cO k Z) ψ)) ψ‖ = ‖ψ‖ := by
    intro l
    induction l with
    | nil => intro ψ; rfl
    | cons U l ih =>
      intro ψ
      rw [List.foldl_cons, ih, norm_opAct (kron_one_mem_unitaryGroup U.2), norm_opAct cO_mem]
  rw [hfold, norm_opAct (kron_one_mem_unitaryGroup A.first.2)]
  simp

lemma restrict_kron (S : (X → Option Y) → Prop) [DecidablePred S]
    (U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ)
    (ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    restrict S (opAct (U ⊗ₖ (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) ψ) =
      opAct (U ⊗ₖ (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) (restrict S ψ) := by
  ext ⟨v, D⟩
  rw [restrict_apply, opAct_kron_one_apply, opAct_kron_one_apply]
  simp only [restrict_apply]
  split_ifs <;> simp

lemma restrict_add_not (S : (X → Option Y) → Prop) [DecidablePred S]
    (ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    restrict S ψ + restrict (fun D => ¬ S D) ψ = ψ := by
  ext p
  simp only [PiLp.add_apply, restrict_apply]
  split_ifs <;> simp_all

lemma restrict_add (S : (X → Option Y) → Prop) [DecidablePred S]
    (ψ φ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    restrict S (ψ + φ) = restrict S ψ + restrict S φ := by
  ext p
  simp only [PiLp.add_apply, restrict_apply]
  split_ifs <;> simp

lemma norm_restrict_le (S : (X → Option Y) → Prop) [DecidablePred S]
    (ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) : ‖restrict S ψ‖ ≤ ‖ψ‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [restrict_apply]
  split_ifs
  · rfl
  · simp

/-- **One query** (`CFHL20` Theorem 5.26 with Example 5.28, through the blocks of `cO`): from states
without a collision on databases of size at most `n`, a `k`-parallel query reaches the collisions
with amplitude at most `β(k, n)`. -/
lemma cO_coll_le (n : ℕ) (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)))
    (hΨ : ∀ p, ¬ (¬ coll p.2 ∧ dbSize p.2 ≤ n) → Ψ p = 0) :
    ‖restrict coll (opAct (cO k Z) Ψ)‖ ≤ beta Y k n * ‖Ψ‖ := by
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  refine cO_bound coll (fun D => ¬ coll D ∧ dbSize D ≤ n) (beta Y k n) (beta_nonneg k n) ?_ Ψ hΨ
  intro xs yh f hf
  rw [beta, Real.sq_sqrt (by positivity)]
  exact block_bound xs yh n f hf

/-- **`CFHL20` Lemma 5.6 with Remark 5.8**: the collision component of the compressed run after `t`
queries. -/
lemma compRun_coll_le (A : Algorithm (Work X Y k Z)) {t : ℕ} (ht : t ≤ A.queries) :
    ‖restrict coll (compRun A t)‖ ≤ ∑ s ∈ Finset.range t, beta Y k (k * s) := by
  induction t with
  | zero =>
    have h0 : restrict coll (compRun A 0) = 0 := by
      ext ⟨v, D⟩
      rw [restrict_apply, PiLp.zero_apply]
      split_ifs with hc
      · by_contra hne
        have hs := compRun_sizeLE A (Nat.zero_le _) (v, D) hne
        rw [mul_zero, Nat.le_zero, dbSize, Finset.card_eq_zero] at hs
        obtain ⟨x, x', -, hx, -⟩ := hc
        have hmem : x ∈ univ.filter (fun x => D x ≠ none) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
        rw [hs] at hmem
        simp at hmem
      · rfl
    rw [h0, norm_zero, Finset.range_zero, Finset.sum_empty]
  | succ t ih =>
    have ht' : t < A.queries := ht
    rw [Finset.sum_range_succ, compRun, jointRun_succ _ _ _ ht', ← compRun, restrict_kron,
      norm_opAct (kron_one_mem_unitaryGroup (A.rest[t]'ht').2)]
    conv_lhs => rw [← restrict_add_not coll (compRun A t), map_add, restrict_add]
    have h1 : ‖restrict coll (opAct (cO k Z) (restrict coll (compRun A t)))‖ ≤
        ∑ s ∈ Finset.range t, beta Y k (k * s) :=
      (norm_restrict_le _ _).trans ((norm_opAct cO_mem _).le.trans (ih ht'.le))
    have h2 : ‖restrict coll (opAct (cO k Z) (restrict (fun D => ¬ coll D) (compRun A t)))‖ ≤
        beta Y k (k * t) := by
      refine (cO_coll_le (k * t) _ ?_).trans ?_
      · intro p hp
        rw [restrict_apply]
        by_cases hc : coll p.2
        · simp [hc]
        · rw [if_pos hc]
          by_contra hne
          exact hp ⟨hc, compRun_sizeLE A ht'.le p hne⟩
      · calc beta Y k (k * t) * ‖restrict (fun D => ¬ coll D) (compRun A t)‖
            ≤ beta Y k (k * t) * ‖compRun A t‖ :=
              mul_le_mul_of_nonneg_left (norm_restrict_le _ _) (beta_nonneg _ _)
          _ = beta Y k (k * t) := by rw [norm_compRun, mul_one]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Steps

end

end QCertBench.COMPORACLE
