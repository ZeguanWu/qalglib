import QCertBench.CASQLSP.Gates

/-!
# CASQLSP: relabelling the wires of a register

For a bijection `e : Fin N ≃ Fin N'` of wires, `relab e ψ` is the state `ψ` with wire `i` renamed
`e i`: `(relab e ψ)(z) = ψ(z ∘ e)`. It is a linear isometry (`norm_relab`), it maps `|0⋯0⟩` to itself,
an operator placed on the renamed wires acts on renamed states as before (`act_embed_relab`), and so
measuring renamed wires of a renamed state gives the same probabilities and renamed post-measurement
states (`prob_relab`, `post_relab`). Regrouping and swapping registers move tensor factors
(`relab_assoc`, `relab_flip`).
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {N N' N'' : ℕ}

/-- The state `ψ` with its wires renamed through `e`. -/
def relab (e : Fin N ≃ Fin N') (ψ : State N) : State N' :=
  WithLp.toLp 2 fun z => ψ (z ∘ e)

lemma relab_apply (e : Fin N ≃ Fin N') (ψ : State N) (z : Qubits N') : relab e ψ z = ψ (z ∘ e) := rfl

/-- Renaming the wires of basis labels. -/
def labEquiv (e : Fin N ≃ Fin N') : Qubits N' ≃ Qubits N where
  toFun z := z ∘ e
  invFun x := x ∘ e.symm
  left_inv z := by funext i; simp
  right_inv x := by funext i; simp

lemma relab_add (e : Fin N ≃ Fin N') (ψ χ : State N) : relab e (ψ + χ) = relab e ψ + relab e χ := by
  ext z; simp [relab_apply]

lemma relab_smul (e : Fin N ≃ Fin N') (c : ℂ) (ψ : State N) : relab e (c • ψ) = c • relab e ψ := by
  ext z; simp [relab_apply]

lemma relab_sub (e : Fin N ≃ Fin N') (ψ χ : State N) : relab e (ψ - χ) = relab e ψ - relab e χ := by
  ext z; simp [relab_apply]

lemma norm_relab (e : Fin N ≃ Fin N') (ψ : State N) : ‖relab e ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (labEquiv e) _ _ (fun z => rfl)

lemma relab_ket (e : Fin N ≃ Fin N') (x : Qubits N) : relab e (ket x) = ket (x ∘ e.symm) := by
  ext z
  rw [relab_apply, ket_apply, ket_apply]
  have : z ∘ e = x ↔ z = x ∘ e.symm := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  simp only [this]

lemma relab_ket_zero (e : Fin N ≃ Fin N') : relab e (ket 0) = ket 0 := by
  rw [relab_ket]; rfl

lemma relab_trans (e₁ : Fin N ≃ Fin N') (e₂ : Fin N' ≃ Fin N'') (ψ : State N) :
    relab (e₁.trans e₂) ψ = relab e₂ (relab e₁ ψ) := rfl

lemma embed_equiv_apply (e : Fin N ≃ Fin N') (M : Op N) (x y : Qubits N') :
    embed e.toEmbedding M x y = M (x ∘ e) (y ∘ e) := by
  rw [embed_apply, if_pos]
  · rfl
  · intro j hj
    exact absurd (e.apply_symm_apply j) (hj (e.symm j))

/-- **An operator on renamed wires acts on renamed states as before.** -/
lemma act_embed_relab (e : Fin N ≃ Fin N') (M : Op N) (ψ : State N) :
    act (embed e.toEmbedding M) (relab e ψ) = relab e (act M ψ) := by
  ext x
  rw [act_apply, relab_apply, act_apply]
  simp_rw [embed_equiv_apply, relab_apply]
  exact Fintype.sum_equiv (labEquiv e) _ _ (fun y => rfl)

lemma measProj_relab {k : ℕ} (e : Fin N ≃ Fin N') (w : Fin k ↪ Fin N) (a : Qubits k) (ψ : State N) :
    measProj (w.trans e.toEmbedding) a (relab e ψ) = relab e (measProj w a ψ) := by
  rw [measProj, measProj, QUBITIZATION.embed_trans, act_embed_relab]

lemma prob_relab {k : ℕ} (e : Fin N ≃ Fin N') (w : Fin k ↪ Fin N) (a : Qubits k) (ψ : State N) :
    prob (measProj (w.trans e.toEmbedding)) (relab e ψ) a = prob (measProj w) ψ a := by
  rw [prob, prob, measProj_relab, norm_relab]

lemma post_relab {k : ℕ} (e : Fin N ≃ Fin N') (w : Fin k ↪ Fin N) (a : Qubits k) (ψ : State N) :
    post (measProj (w.trans e.toEmbedding)) (relab e ψ) a = relab e (post (measProj w) ψ a) := by
  rw [post, post, measProj_relab, norm_relab, relab_smul]

/-! ## Regrouping and swapping registers -/

/-- `a + (b + c)` wires as `(a + b) + c` wires. -/
def assocE (a b c : ℕ) : Fin (a + (b + c)) ≃ Fin (a + b + c) := finCongr (Nat.add_assoc a b c).symm

lemma relab_assoc {a b c : ℕ} (u : State a) (v : State b) (w : State c) :
    relab (assocE a b c) (tensor u (tensor v w)) = tensor (tensor u v) w := by
  ext z
  simp only [relab_apply, tensor_apply, Function.comp_apply]
  rw [mul_assoc]
  have e1 : ∀ i : Fin a, assocE a b c (Fin.castAdd (b + c) i) = Fin.castAdd c (Fin.castAdd b i) :=
    fun i => Fin.ext (by simp [assocE])
  have e2 : ∀ j : Fin b, assocE a b c (Fin.natAdd a (Fin.castAdd c j)) = Fin.castAdd c (Fin.natAdd a j) :=
    fun j => Fin.ext (by simp [assocE])
  have e3 : ∀ k : Fin c, assocE a b c (Fin.natAdd a (Fin.natAdd b k)) = Fin.natAdd (a + b) k :=
    fun k => Fin.ext (by simp [assocE, Nat.add_assoc])
  simp only [e1, e2, e3]

lemma relab_flip {a b : ℕ} (u : State a) (v : State b) :
    relab finAddFlip (tensor u v) = tensor v u := by
  ext z
  simp only [relab_apply, tensor_apply, Function.comp_apply, finAddFlip_apply_castAdd,
    finAddFlip_apply_natAdd]
  ring

end

end QCertBench.CASQLSP
