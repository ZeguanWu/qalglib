import QCertBench.CIRCUIT.Basic

/-!
# CIRCUIT: composing and inverting circuits

Proves the claims `Sequential`, `Parallel` and `Inverse` of `QCertBench.CIRCUIT.Statement`, for
circuits over any alphabet. The lemmas `Circuit.eval_append`, `Circuit.eval_mapWires_castAdd`,
`Circuit.eval_mapWires_natAdd` and `Circuit.eval_inverse` are for later items.
-/

namespace QCertBench.CIRCUIT

open Matrix
open scoped Kronecker

noncomputable section

variable {G : ℕ → Type} (I : ∀ k, G k → Op k)

namespace Circuit

@[simp] lemma eval_nil {n : ℕ} : Circuit.eval I ([] : Circuit G n) = 1 := rfl

@[simp] lemma eval_cons {n : ℕ} (i : Instr G n) (C : Circuit G n) :
    Circuit.eval I (i :: C) = Circuit.eval I C * i.eval I := rfl

/-- Running `C₁` and then `C₂`. -/
lemma eval_append {n : ℕ} (C₁ C₂ : Circuit G n) :
    Circuit.eval I (C₁ ++ C₂) = Circuit.eval I C₂ * Circuit.eval I C₁ := by
  induction C₁ with
  | nil => simp
  | cons i C ih => rw [List.cons_append, eval_cons, ih, eval_cons, mul_assoc]

lemma eval_mem_unitaryGroup (hI : ∀ (k : ℕ) (g : G k), I k g ∈ unitaryGroup (Qubits k) ℂ)
    {n : ℕ} (C : Circuit G n) : Circuit.eval I C ∈ unitaryGroup (Qubits n) ℂ := by
  induction C with
  | nil => exact one_mem _
  | cons i C ih => exact mul_mem ih (embed_mem_unitaryGroup _ (hI _ _))

lemma reindex_one_eq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    reindex e e (1 : Matrix α α ℂ) = 1 := by
  rw [reindex_apply, submatrix_one_equiv]

/-- A circuit on the first register of two joined registers acts as `U_C ⊗ I`. -/
lemma eval_mapWires_castAdd {m n : ℕ} (C : Circuit G m) :
    Circuit.eval I (Circuit.mapWires (Fin.castAddEmb n) C) =
      reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (Circuit.eval I C ⊗ₖ (1 : Op n)) := by
  induction C with
  | nil =>
    show (1 : Op (m + n)) = _
    rw [eval_nil, one_kronecker_one, reindex_one_eq]
  | cons i C ih =>
    show Circuit.eval I (Circuit.mapWires (Fin.castAddEmb n) C) * embed (i.wires.trans (Fin.castAddEmb n))
      (I i.arity i.gate) = _
    rw [ih, embed_trans_castAdd, reindex_mul_reindex, ← mul_kronecker_mul, mul_one]
    rfl

/-- A circuit on the second register of two joined registers acts as `I ⊗ U_C`. -/
lemma eval_mapWires_natAdd {m n : ℕ} (C : Circuit G n) :
    Circuit.eval I (Circuit.mapWires (Fin.natAddEmb m) C) =
      reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) ((1 : Op m) ⊗ₖ Circuit.eval I C) := by
  induction C with
  | nil =>
    show (1 : Op (m + n)) = _
    rw [eval_nil, one_kronecker_one, reindex_one_eq]
  | cons i C ih =>
    show Circuit.eval I (Circuit.mapWires (Fin.natAddEmb m) C) * embed (i.wires.trans (Fin.natAddEmb m))
      (I i.arity i.gate) = _
    rw [ih, embed_trans_natAdd, reindex_mul_reindex, ← mul_kronecker_mul, mul_one]
    rfl

/-- The inverse circuit has the conjugate-transposed operator. -/
lemma eval_inverse (adj : ∀ k, G k → G k) (hadj : ∀ (k : ℕ) (g : G k), I k (adj k g) = (I k g)ᴴ)
    {n : ℕ} (C : Circuit G n) : Circuit.eval I (Circuit.inverse adj C) = (Circuit.eval I C)ᴴ := by
  induction C with
  | nil => simp [Circuit.inverse]
  | cons i C ih =>
    have h : Circuit.inverse adj C ++ [⟨adj i.arity i.gate, i.wires⟩] = Circuit.inverse adj (i :: C) := by
      simp [Circuit.inverse]
    rw [← h, eval_append, eval_cons, eval_nil, one_mul, ih, eval_cons, conjTranspose_mul]
    show embed i.wires (I i.arity (adj i.arity i.gate)) * _ = _
    rw [hadj, embed_conjTranspose]
    rfl

end Circuit

/-! ## The claims -/

theorem sequential : Sequential :=
  fun _ I _ => ⟨Circuit.eval_append I, fun hI C => Circuit.eval_mem_unitaryGroup I hI C⟩

theorem parallel : Parallel := by
  intro G I m n C₁ C₂
  refine ⟨?_, ?_⟩
  · rw [Circuit.eval_append, Circuit.eval_mapWires_castAdd, Circuit.eval_mapWires_natAdd,
      reindex_mul_reindex, ← mul_kronecker_mul, one_mul, mul_one]
  · simp [Circuit.size, Circuit.mapWires]

theorem inverse_claim : Inverse := by
  intro G I adj n C hadj
  have hinv := Circuit.eval_inverse I adj hadj C
  refine ⟨hinv, fun hI => ?_, by simp [Circuit.size, Circuit.inverse], fun p hp => ?_⟩
  · have hU := Circuit.eval_mem_unitaryGroup I hI C
    rw [hinv]
    exact ⟨by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hU,
      by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 hU⟩
  · simp only [Circuit.count, Circuit.inverse, List.countP_reverse, List.countP_map]
    congr 1
    funext i
    exact hp _ _

end

end QCertBench.CIRCUIT
