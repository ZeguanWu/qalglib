import QCertBench.ADVPOS.Statement

/-!
# ADVPOS: operators, states and query operators

Route lemmas for item `ADVPOS`:

* `inner_opAct`: unitaries preserve inner products;
* `stateAfter_zero`, `stateAfter_succ`, `norm_stateAfter`: the states of an algorithm;
* `phaseQuery_mem_unitaryGroup`, `xorQuery_mem_unitaryGroup`: the query operators are unitary;
* `blockQuery`: a query that acts on `|i, a, z⟩` by a unitary on `a` that depends only on `x_i`. The
  phase query, the bit query and the XOR query are such queries. This is the only property of a query
  that the per-query bound uses, so later lower-bound items can reuse it for other oracles.
-/

namespace QCertBench.ADVPOS

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

section Op

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma opAct_eq (U : Matrix W W ℂ) (φ : EuclideanSpace ℂ W) :
    opAct U φ = WithLp.toLp 2 (U *ᵥ WithLp.ofLp φ) :=
  Matrix.toEuclideanCLM_toLp U (WithLp.ofLp φ)

lemma opAct_apply (U : Matrix W W ℂ) (φ : EuclideanSpace ℂ W) (w : W) :
    opAct U φ w = ∑ v, U w v * φ v := by
  rw [opAct_eq]
  rfl

/-- Unitaries preserve inner products. -/
lemma inner_opAct {U : Matrix W W ℂ} (hU : U ∈ Matrix.unitaryGroup W ℂ)
    (ψ φ : EuclideanSpace ℂ W) : ⟪opAct U ψ, opAct U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have h1 : star (opAct U) = opAct (star U) :=
    (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W)) U).symm
  have h2 : opAct (star U) * opAct U = 1 := by
    have h := map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W)) (star U) U
    rw [Matrix.mem_unitaryGroup_iff'.1 hU, map_one] at h
    exact h.symm
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, h1]
  have h3 : opAct (star U) (opAct U φ) = φ := by
    have := congrArg (fun T : EuclideanSpace ℂ W →L[ℂ] EuclideanSpace ℂ W => T φ) h2
    simpa using this
  rw [h3]

lemma norm_opAct {U : Matrix W W ℂ} (hU : U ∈ Matrix.unitaryGroup W ℂ)
    (ψ : EuclideanSpace ℂ W) : ‖opAct U ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_opAct hU, ← norm_eq_sqrt_re_inner]

/-- A permutation matrix is unitary. -/
lemma perm_mem_unitaryGroup {f : W → W} (hf : Function.Injective f) :
    (Matrix.of fun u w => if u = f w then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup W ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (f a)]
  · by_cases h : a = b
    · simp [h]
    · simp [h, hf.ne h]
  · intro c _ hc
    simp [hc]
  · simp

/-- A diagonal matrix of signs is unitary. -/
lemma sign_mem_unitaryGroup (e : W → ℕ) :
    Matrix.diagonal (fun w => (-1 : ℂ) ^ e w) ∈ Matrix.unitaryGroup W ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext w
  simp only [Pi.star_apply, star_pow, star_neg, star_one]
  rw [← mul_pow]
  simp

end Op

/-! ## The states of an algorithm -/

section States

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Algorithm

/-- The state after `t` queries as a fold over the unitaries themselves. In the frozen definition, Lean
elaborates the coercion of the list `U₁, …, U_T` to matrices through the list monad; this lemma shows
it is the elementwise coercion (`ITEM.md`, R2). -/
lemma stateAfter_eq (A : Algorithm W) (O : Matrix W W ℂ) (t : ℕ) :
    A.stateAfter O t = (A.rest.take t).foldl
      (fun ψ (U : Matrix.unitaryGroup W ℂ) => opAct (U : Matrix W W ℂ) (opAct O ψ))
      (opAct (A.first : Matrix W W ℂ) (EuclideanSpace.single A.zero 1)) := by
  have hcoe : ∀ l : List (Matrix.unitaryGroup W ℂ),
      (do let a ← l; pure (a : Matrix W W ℂ) : List (Matrix W W ℂ)) =
        l.map (fun U : Matrix.unitaryGroup W ℂ => (U : Matrix W W ℂ)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons _) ih
  rw [stateAfter, hcoe, List.foldl_map]

lemma stateAfter_zero (A : Algorithm W) (O : Matrix W W ℂ) :
    A.stateAfter O 0 = opAct (A.first : Matrix W W ℂ) (EuclideanSpace.single A.zero 1) := by
  rw [stateAfter_eq]
  rfl

/-- The state after `k + 1` queries is `U_{k+1} O` applied to the state after `k` queries, with
`U_{k+1}` independent of the query operator. -/
lemma stateAfter_succ (A : Algorithm W) {k : ℕ} (hk : k < A.queries) :
    ∃ U : Matrix.unitaryGroup W ℂ, ∀ O : Matrix W W ℂ,
      A.stateAfter O (k + 1) = opAct (U : Matrix W W ℂ) (opAct O (A.stateAfter O k)) := by
  have hk' : k < A.rest.length := hk
  refine ⟨A.rest[k], fun O => ?_⟩
  rw [stateAfter_eq, stateAfter_eq, List.take_add_one, List.getElem?_eq_getElem hk',
    Option.toList_some, List.foldl_append]
  rfl

lemma norm_foldl {O : Matrix W W ℂ} (hO : O ∈ Matrix.unitaryGroup W ℂ)
    (l : List (Matrix.unitaryGroup W ℂ)) (ψ : EuclideanSpace ℂ W) :
    ‖l.foldl (fun ψ (U : Matrix.unitaryGroup W ℂ) => opAct (U : Matrix W W ℂ) (opAct O ψ)) ψ‖ =
      ‖ψ‖ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons U l ih =>
    rw [List.foldl_cons, ih, norm_opAct U.2, norm_opAct hO]

/-- All states of an algorithm are unit vectors, when the query operator is unitary. -/
lemma norm_stateAfter (A : Algorithm W) {O : Matrix W W ℂ} (hO : O ∈ Matrix.unitaryGroup W ℂ)
    (t : ℕ) : ‖A.stateAfter O t‖ = 1 := by
  rw [stateAfter_eq, norm_foldl hO, norm_opAct A.first.2]
  simp

end Algorithm

end States

/-! ## The query operators are unitary -/

section Queries

variable {P A : Type*} (Z : Type*) [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [Fintype Z] [DecidableEq Z]

lemma xorQuery_mem_unitaryGroup [AddGroup A] (x : P → A) :
    xorQuery Z x ∈ Matrix.unitaryGroup (P × A × Z) ℂ := by
  refine perm_mem_unitaryGroup (f := fun w : P × A × Z => (w.1, w.2.1 + x w.1, w.2.2)) ?_
  rintro ⟨i, a, z⟩ ⟨j, b, w⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, hab, rfl⟩ := h
  rw [add_left_inj] at hab
  rw [hab]

omit [Fintype A] [DecidableEq A] in
lemma phaseQuery_mem_unitaryGroup (x : P → Fin 2) :
    phaseQuery Z x ∈ Matrix.unitaryGroup (P × Fin 2 × Z) ℂ :=
  sign_mem_unitaryGroup _

/-! ## Block queries -/

/-- A query that acts on `|i, a, z⟩` by the operator `V (x_i)` on the register `a`. -/
def blockQuery {L : Type*} (V : L → Matrix A A ℂ) (x : P → L) : Matrix (P × A × Z) (P × A × Z) ℂ :=
  Matrix.of fun w' w => if w'.1 = w.1 ∧ w'.2.2 = w.2.2 then V (x w.1) w'.2.1 w.2.1 else 0

/-- The operator of the XOR query on the register: `a ↦ a + c`. -/
def xorBlock [Add A] (c : A) : Matrix A A ℂ :=
  Matrix.of fun a' a => if a' = a + c then 1 else 0

/-- The operator of the phase query on the bit `b`: `b ↦ (-1)^{b·c} b`. -/
def phaseBlock (c : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun b => (-1 : ℂ) ^ ((b : ℕ) * (c : ℕ))

lemma xorBlock_mem_unitaryGroup [AddGroup A] (c : A) :
    xorBlock c ∈ Matrix.unitaryGroup A ℂ :=
  perm_mem_unitaryGroup (f := fun a : A => a + c) (add_left_injective c)

lemma phaseBlock_mem_unitaryGroup (c : Fin 2) :
    phaseBlock c ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  sign_mem_unitaryGroup _

omit [Fintype P] [Fintype A] [Fintype Z] in
lemma xorQuery_eq_blockQuery [Add A] : (xorQuery Z : (P → A) → _) = blockQuery Z xorBlock := by
  funext x
  ext ⟨i', a', z'⟩ ⟨i, a, z⟩
  simp only [xorQuery, blockQuery, xorBlock, Matrix.of_apply, Prod.mk.injEq]
  by_cases hi : i' = i <;> by_cases hz : z' = z <;> simp [hi, hz]

omit [Fintype P] [Fintype A] [DecidableEq A] [Fintype Z] in
lemma phaseQuery_eq_blockQuery : (phaseQuery Z : (P → Fin 2) → _) = blockQuery Z phaseBlock := by
  funext x
  ext ⟨i', a', z'⟩ ⟨i, a, z⟩
  simp only [phaseQuery, blockQuery, phaseBlock, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hi : i' = i <;> by_cases hz : z' = z <;> by_cases ha : a' = a <;>
    simp [hi, hz, ha]

end Queries

end

end QCertBench.ADVPOS
