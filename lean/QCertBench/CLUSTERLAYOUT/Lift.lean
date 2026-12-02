import QCertBench.CLUSTERLAYOUT.Transport
import QCertBench.DENSITY.Basic

/-!
# CLUSTERLAYOUT: sequences of gate simulations side by side

Item CLUSTER2DUNIV's `stepsOp L b` is the operator realized by a sequence of gate simulations, each
adapted to the byproduct accumulated before it. Two such sequences on disjoint blocks of logical
qubits, placed side by side (`SideBySide`, item DENSITY's `kron`), are one sequence on the joined
qubits: the steps of the first block lifted to the left (`Fin.castAdd`), then those of the second
lifted to the right (`Fin.natAdd`), with the byproduct exponents joined (`stepsOp_join`).
-/

namespace QCertBench.CLUSTERLAYOUT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.CLUSTER2DUNIV QCertBench.DENSITY
  QCertBench.PAULI QCertBench.CLUSTERGATES

noncomputable section

/-- Byproduct exponents `(x, z)` on `n` logical qubits. -/
abbrev Byp (n : ℕ) : Type :=
  (Fin n → Fin 2) × (Fin n → Fin 2)

variable {n₁ n₂ : ℕ}

/-- The exponents of two blocks, joined (`Fin.append`). -/
def joinB (b₁ : Byp n₁) (b₂ : Byp n₂) : Byp (n₁ + n₂) :=
  (Fin.append b₁.1 b₂.1, Fin.append b₁.2 b₂.2)

lemma joinB_add (b₁ c₁ : Byp n₁) (b₂ c₂ : Byp n₂) :
    joinB b₁ b₂ + joinB c₁ c₂ = joinB (b₁ + c₁) (b₂ + c₂) := by
  ext i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [joinB]

/-- A gate of the left block on the joined qubits. -/
def liftSymL : Sym n₁ → Sym (n₁ + n₂)
  | .cnot c t h => .cnot (Fin.castAdd n₂ c) (Fin.castAdd n₂ t) (fun e => h (Fin.castAdd_inj.1 e))
  | .rot i ξ η ζ => .rot (Fin.castAdd n₂ i) ξ η ζ
  | .had i => .had (Fin.castAdd n₂ i)
  | .phaseS i => .phaseS (Fin.castAdd n₂ i)

/-- A gate of the right block on the joined qubits. -/
def liftSymR : Sym n₂ → Sym (n₁ + n₂)
  | .cnot c t h => .cnot (Fin.natAdd n₁ c) (Fin.natAdd n₁ t) (fun e => h ((Fin.natAdd_inj n₁).1 e))
  | .rot i ξ η ζ => .rot (Fin.natAdd n₁ i) ξ η ζ
  | .had i => .had (Fin.natAdd n₁ i)
  | .phaseS i => .phaseS (Fin.natAdd n₁ i)

/-- A step of the left block, lifted. -/
def stepL (st : Sym n₁ × Byp n₁) : Sym (n₁ + n₂) × Byp (n₁ + n₂) :=
  (liftSymL st.1, joinB st.2 0)

/-- A step of the right block, lifted. -/
def stepR (st : Sym n₂ × Byp n₂) : Sym (n₁ + n₂) × Byp (n₁ + n₂) :=
  (liftSymR st.1, joinB 0 st.2)

/-! ## The operators lift -/

lemma byp_zero {n : ℕ} : byp (0 : Byp n) = 1 := by
  ext x y
  simp only [byp, siteProd, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    Fin.val_zero, pow_zero, Matrix.mul_one, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma byp_joinB (b₁ : Byp n₁) (b₂ : Byp n₂) : byp (joinB b₁ b₂) = kron (byp b₁) (byp b₂) := by
  ext x y
  rw [kron, reindex_apply, submatrix_apply, kroneckerMap_apply]
  simp only [byp, siteProd, Matrix.of_apply, joinB, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, Fin.appendEquiv_symm_apply]

lemma site_castAdd (i : Fin n₁) :
    site (Fin.castAdd n₂ i) = (site i).trans (Fin.castAddEmb n₂) := by
  ext j
  rfl

lemma site_natAdd (i : Fin n₂) :
    site (Fin.natAdd n₁ i) = (site i).trans (Fin.natAddEmb n₁) := by
  ext j
  rfl

lemma sitePair_castAdd (c t : Fin n₁) (h : c ≠ t) (h' : Fin.castAdd n₂ c ≠ Fin.castAdd n₂ t) :
    sitePair (Fin.castAdd n₂ c) (Fin.castAdd n₂ t) h' = (sitePair c t h).trans (Fin.castAddEmb n₂) := by
  ext j
  fin_cases j <;> rfl

lemma sitePair_natAdd (c t : Fin n₂) (h : c ≠ t) (h' : Fin.natAdd n₁ c ≠ Fin.natAdd n₁ t) :
    sitePair (Fin.natAdd n₁ c) (Fin.natAdd n₁ t) h' = (sitePair c t h).trans (Fin.natAddEmb n₁) := by
  ext j
  fin_cases j <;> rfl

lemma symOp_liftL (g : Sym n₁) : symOp (liftSymL (n₂ := n₂) g) = kron (symOp g) 1 := by
  cases g with
  | cnot c t h => rw [liftSymL, symOp, symOp, sitePair_castAdd c t h, embed_trans_castAdd]; rfl
  | rot i ξ η ζ => rw [liftSymL, symOp, symOp, site_castAdd, embed_trans_castAdd]; rfl
  | had i => rw [liftSymL, symOp, symOp, site_castAdd, embed_trans_castAdd]; rfl
  | phaseS i => rw [liftSymL, symOp, symOp, site_castAdd, embed_trans_castAdd]; rfl

lemma symOp_liftR (g : Sym n₂) : symOp (liftSymR (n₁ := n₁) g) = kron 1 (symOp g) := by
  cases g with
  | cnot c t h => rw [liftSymR, symOp, symOp, sitePair_natAdd c t h, embed_trans_natAdd]; rfl
  | rot i ξ η ζ => rw [liftSymR, symOp, symOp, site_natAdd, embed_trans_natAdd]; rfl
  | had i => rw [liftSymR, symOp, symOp, site_natAdd, embed_trans_natAdd]; rfl
  | phaseS i => rw [liftSymR, symOp, symOp, site_natAdd, embed_trans_natAdd]; rfl

/-! ## Adaptation and propagation lift -/

lemma adapt_liftL (g : Sym n₁) (b₁ : Byp n₁) (b₂ : Byp n₂) :
    adapt (liftSymL g) (joinB b₁ b₂) = liftSymL (adapt g b₁) := by
  cases g <;> simp [liftSymL, adapt, joinB]

lemma adapt_liftR (g : Sym n₂) (b₁ : Byp n₁) (b₂ : Byp n₂) :
    adapt (liftSymR g) (joinB b₁ b₂) = liftSymR (adapt g b₂) := by
  cases g <;> simp [liftSymR, adapt, joinB]

lemma castAdd_ne_natAdd (i : Fin n₁) (k : Fin n₂) : Fin.castAdd n₂ i ≠ Fin.natAdd n₁ k := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

lemma append_update_left {α : Type*} (u : Fin n₁ → α) (v : Fin n₂ → α) (i : Fin n₁) (a : α) :
    Function.update (Fin.append u v) (Fin.castAdd n₂ i) a = Fin.append (Function.update u i a) v := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [Fin.append_left, Function.update_apply, Fin.castAdd_inj]
  · simp only [Fin.append_right, Function.update_apply]
    rw [ite_eq_right (fun h => castAdd_ne_natAdd _ _ h.symm)]

lemma append_update_right {α : Type*} (u : Fin n₁ → α) (v : Fin n₂ → α) (i : Fin n₂) (a : α) :
    Function.update (Fin.append u v) (Fin.natAdd n₁ i) a = Fin.append u (Function.update v i a) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [Fin.append_left, Function.update_apply]
    rw [ite_eq_right (fun h => castAdd_ne_natAdd _ _ h)]
  · simp only [Fin.append_right, Function.update_apply, Fin.natAdd_inj]

lemma propagate_liftL (g : Sym n₁) (b₁ : Byp n₁) (b₂ : Byp n₂) :
    propagate (liftSymL g) (joinB b₁ b₂) = joinB (propagate g b₁) b₂ := by
  cases g <;> simp [liftSymL, propagate, joinB, append_update_left]

lemma propagate_liftR (g : Sym n₂) (b₁ : Byp n₁) (b₂ : Byp n₂) :
    propagate (liftSymR g) (joinB b₁ b₂) = joinB b₁ (propagate g b₂) := by
  cases g <;> simp [liftSymR, propagate, joinB, append_update_right]

/-! ## Sequences of steps -/

lemma stepsOp_append {n : ℕ} (A B : List (Sym n × Byp n)) (b : Byp n) :
    stepsOp (A ++ B) b = stepsOp B (accByp A b) * stepsOp A b ∧
      accByp (A ++ B) b = accByp B (accByp A b) := by
  induction A generalizing b with
  | nil => simp [stepsOp, accByp]
  | cons st A ih =>
    obtain ⟨g, B'⟩ := st
    simp only [List.cons_append, stepsOp, accByp, (ih _).1, (ih _).2, Matrix.mul_assoc, and_self]

lemma stepsOp_mapL (L : List (Sym n₁ × Byp n₁)) (b₁ : Byp n₁) (b₂ : Byp n₂) :
    stepsOp (L.map stepL) (joinB b₁ b₂) = kron (stepsOp L b₁) 1 ∧
      accByp (L.map stepL) (joinB b₁ b₂) = joinB (accByp L b₁) b₂ := by
  induction L generalizing b₁ with
  | nil => simp [stepsOp, accByp, kron_one_one]
  | cons st L ih =>
    obtain ⟨g, B⟩ := st
    have hb : propagate (liftSymL g) (joinB b₁ b₂) + joinB B 0 = joinB (propagate g b₁ + B) b₂ := by
      rw [propagate_liftL, joinB_add, add_zero]
    simp only [List.map_cons, stepL, stepsOp, accByp, hb, (ih _).1, (ih _).2, adapt_liftL,
      symOp_liftL, byp_joinB, byp_zero, kron_mul_kron, Matrix.mul_one, and_true]

lemma stepsOp_mapR (L : List (Sym n₂ × Byp n₂)) (b₁ : Byp n₁) (b₂ : Byp n₂) :
    stepsOp (L.map stepR) (joinB b₁ b₂) = kron 1 (stepsOp L b₂) ∧
      accByp (L.map stepR) (joinB b₁ b₂) = joinB b₁ (accByp L b₂) := by
  induction L generalizing b₂ with
  | nil => simp [stepsOp, accByp, kron_one_one]
  | cons st L ih =>
    obtain ⟨g, B⟩ := st
    have hb : propagate (liftSymR g) (joinB b₁ b₂) + joinB 0 B = joinB b₁ (propagate g b₂ + B) := by
      rw [propagate_liftR, joinB_add, add_zero]
    simp only [List.map_cons, stepR, stepsOp, accByp, hb, (ih _).1, (ih _).2, adapt_liftR,
      symOp_liftR, byp_joinB, byp_zero, kron_mul_kron, Matrix.mul_one, and_true]

/-- **Two sequences side by side are one sequence** on the joined qubits. -/
theorem stepsOp_join (L₁ : List (Sym n₁ × Byp n₁)) (L₂ : List (Sym n₂ × Byp n₂)) (b₁ : Byp n₁)
    (b₂ : Byp n₂) :
    stepsOp (L₁.map stepL ++ L₂.map stepR) (joinB b₁ b₂) = kron (stepsOp L₁ b₁) (stepsOp L₂ b₂) ∧
      accByp (L₁.map stepL ++ L₂.map stepR) (joinB b₁ b₂) =
        joinB (accByp L₁ b₁) (accByp L₂ b₂) := by
  obtain ⟨h1, h2⟩ := stepsOp_append (L₁.map stepL) (L₂.map stepR) (joinB b₁ b₂)
  obtain ⟨hL, hLa⟩ := stepsOp_mapL L₁ b₁ b₂
  rw [hLa] at h1 h2
  obtain ⟨hR, hRa⟩ := stepsOp_mapR L₂ (accByp L₁ b₁) b₂
  refine ⟨?_, by rw [h2, hRa]⟩
  rw [h1, hR, hL, kron_mul_kron, Matrix.one_mul, Matrix.mul_one]

end

end QCertBench.CLUSTERLAYOUT
