import QAlgLib.LIUSELECT.Catalyst
import QAlgLib.CTMODEL.Compose

/-!
# LIUSELECT, part 1: the four registers (proof)

The registers of (C3): address (`μ` qubits), target (`κ`), work (`w`) and catalyst (`B + 1`).
`big x ψ z Φ` is `|x⟩ ⊗ ψ ⊗ |z⟩ ⊗ Φ`. Three frame lemmas reduce the circuits to basis labels:
- `act_big_data`: a program that maps `|x, y, z, k⟩` to `|x, y, z', k⟩` maps `big x ψ z Φ` to
  `big x ψ z' Φ`;
- `act_big_phase`: a program that adds `a(y)` to the catalyst register multiplies the branch `y`
  by `e^{2πia(y)/2^{B+1}}` (phase kickback, `kickback`);
- `act_big_tgt`: an operator on the target wires acts on `ψ`.
`Acts P x z O` says that `P` acts as `O` on the target, given `x`, the work content `z` and the
catalyst.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-! ## Tensor products and sums -/

lemma tensor_sum_left' {m n : ℕ} {ι : Type*} (s : Finset ι) (u : ι → State m) (v : State n) :
    tensor (∑ i ∈ s, u i) v = ∑ i ∈ s, tensor (u i) v := by
  ext z
  simp [tensor_apply, Finset.sum_mul]

lemma tensor_sum_right' {m n : ℕ} {ι : Type*} (s : Finset ι) (u : State m) (v : ι → State n) :
    tensor u (∑ i ∈ s, v i) = ∑ i ∈ s, tensor u (v i) := by
  ext z
  simp [tensor_apply, Finset.mul_sum]

lemma act_mul_apply'' {n : ℕ} (A C : Op n) (v : State n) : act (A * C) v = act A (act C v) := by
  rw [act_mul]
  rfl

lemma act_diagonal_ket {n : ℕ} (d : Qubits n → ℂ) (y : Qubits n) :
    act (Matrix.diagonal d) (ket y) = d y • ket y := by
  rw [act_ket]
  ext z
  show Matrix.diagonal d z y = (d y • ket y) z
  rw [Matrix.diagonal_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases h : z = y
  · subst h
    simp
  · simp [h]

variable {μ κ w B : ℕ}

/-! ## The four registers -/

/-- The basis label `|x⟩|y⟩|z⟩|k⟩`. -/
def lab (x : Qubits μ) (y : Qubits κ) (z : Qubits w) (k : Qubits (B + 1)) :
    Qubits (((μ + κ) + w) + (B + 1)) :=
  Fin.append (Fin.append (Fin.append x y) z) k

/-- The state `|x⟩ ⊗ ψ ⊗ |z⟩ ⊗ Φ`. -/
def big (x : Qubits μ) (ψ : State κ) (z : Qubits w) (Φ : State (B + 1)) :
    State (((μ + κ) + w) + (B + 1)) :=
  tensor (tensor (tensor (ket x) ψ) (ket z)) Φ

lemma big_ket (x : Qubits μ) (y : Qubits κ) (z : Qubits w) (k : Qubits (B + 1)) :
    big x (ket y) z (ket k) = ket (lab x y z k) := by
  rw [big, tensor_ket, tensor_ket, tensor_ket, lab]

lemma big_sum_left (x : Qubits μ) (c : Qubits κ → ℂ) (u : Qubits κ → State κ) (z : Qubits w)
    (Φ : State (B + 1)) : big x (∑ y, c y • u y) z Φ = ∑ y, c y • big x (u y) z Φ := by
  simp only [big, tensor_sum_right', tensor_sum_left', tensor_smul_left, tensor_smul_right]

lemma big_sum_right (x : Qubits μ) (ψ : State κ) (z : Qubits w) (c : Qubits (B + 1) → ℂ)
    (v : Qubits (B + 1) → State (B + 1)) :
    big x ψ z (∑ k, c k • v k) = ∑ k, c k • big x ψ z (v k) := by
  simp only [big, tensor_sum_right', tensor_smul_right]

lemma big_smul_right (x : Qubits μ) (ψ : State κ) (z : Qubits w) (c : ℂ) (Φ : State (B + 1)) :
    big x ψ z (c • Φ) = c • big x ψ z Φ :=
  tensor_smul_right _ _ _

/-- **Data frame**: a program that maps `|x, y, z, k⟩` to `|x, y, z', k⟩` for all `y`, `k` maps
`|x⟩ ⊗ ψ ⊗ |z⟩ ⊗ Φ` to `|x⟩ ⊗ ψ ⊗ |z'⟩ ⊗ Φ`. -/
lemma act_big_data (U : Op (((μ + κ) + w) + (B + 1))) (x : Qubits μ) (z z' : Qubits w)
    (h : ∀ y k, act U (ket (lab x y z k)) = ket (lab x y z' k)) (ψ : State κ)
    (Φ : State (B + 1)) : act U (big x ψ z Φ) = big x ψ z' Φ := by
  rw [eq_sum_ket ψ, eq_sum_ket Φ]
  simp only [big_sum_left, big_sum_right, map_sum, map_smul, big_ket, h]

/-- **Phase frame** (phase kickback, Liu26 p. 18): a program that adds `a(y)` modulo `2^{B+1}` to
the catalyst register on the branch `y` acts on the target as `diag(e^{2πia(y)/2^{B+1}})`. -/
lemma act_big_phase (U : Op (((μ + κ) + w) + (B + 1))) (x : Qubits μ) (z : Qubits w)
    (a : Qubits κ → ℤ) (h : ∀ y k, act U (ket (lab x y z k)) = ket (lab x y z (addLab B (a y) k)))
    (ψ : State κ) :
    act U (big x ψ z (catalyst B)) =
      big x (act (Matrix.diagonal fun y => phz B (a y)) ψ) z (catalyst B) := by
  have hy : ∀ y, act U (big x (ket y) z (catalyst B)) =
      phz B (a y) • big x (ket y) z (catalyst B) := by
    intro y
    have e1 : act U (big x (ket y) z (catalyst B)) =
        big x (ket y) z (act (addMod B (a y)) (catalyst B)) := by
      conv_lhs => rw [eq_sum_ket (catalyst B)]
      conv_rhs => rw [eq_sum_ket (catalyst B)]
      simp only [big_sum_right, map_sum, map_smul, big_ket, h, act_addMod_ket]
    rw [e1, kickback, big_smul_right]
    rfl
  conv_lhs => rw [eq_sum_ket ψ]
  conv_rhs => rw [eq_sum_ket ψ]
  simp only [big_sum_left, map_sum, map_smul, hy, act_diagonal_ket, smul_smul]

/-! ## Operators on the target wires -/

/-- The target register's wires in the big register. -/
def tgtEmb (μ κ w B : ℕ) : Fin κ ↪ Fin (((μ + κ) + w) + (B + 1)) :=
  ((Fin.natAddEmb μ).trans (Fin.castAddEmb w)).trans (Fin.castAddEmb (B + 1))

lemma act_embed_trans_castAdd' {k m n : ℕ} (e : Fin k ↪ Fin m) (U : Op k) (u : State m)
    (v : State n) :
    act (embed (e.trans (Fin.castAddEmb n)) U) (tensor u v) = tensor (act (embed e U) u) v := by
  rw [embed_trans_castAdd, act_reindex_kronecker, act_one, one_apply_eq_self]

lemma act_embed_natAddEmb' {m n : ℕ} (U : Op n) (u : State m) (v : State n) :
    act (embed (Fin.natAddEmb m) U) (tensor u v) = tensor u (act U v) := by
  rw [embed_natAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

/-- **Target frame**: an operator on the target wires acts on `ψ`. -/
lemma act_big_tgt (V : Op κ) (x : Qubits μ) (ψ : State κ) (z : Qubits w) (Φ : State (B + 1)) :
    act (embed (tgtEmb μ κ w B) V) (big x ψ z Φ) = big x (act V ψ) z Φ := by
  rw [tgtEmb, big, act_embed_trans_castAdd', act_embed_trans_castAdd', act_embed_natAddEmb']
  rfl

/-! ## Acting on the target, given the catalyst -/

/-- **`P` acts as `O` on the target**, given the address `x`, the work content `z` and the
catalyst: `P (|x⟩ ⊗ ψ ⊗ |z⟩ ⊗ |Ψ⟩) = |x⟩ ⊗ Oψ ⊗ |z⟩ ⊗ |Ψ⟩` for every `ψ`. -/
def Acts (P : Program (((μ + κ) + w) + (B + 1))) (x : Qubits μ) (z : Qubits w) (O : Op κ) :
    Prop :=
  ∀ ψ : State κ, act (progOp P) (big x ψ z (catalyst B)) = big x (act O ψ) z (catalyst B)

lemma Acts.append {P₁ P₂ : Program (((μ + κ) + w) + (B + 1))} {x : Qubits μ} {z : Qubits w}
    {O₁ O₂ : Op κ} (h₁ : Acts P₁ x z O₁) (h₂ : Acts P₂ x z O₂) : Acts (P₁ ++ P₂) x z (O₂ * O₁) := by
  intro ψ
  rw [progOp_append, act_mul_apply'', h₁, h₂, act_mul_apply'']

lemma acts_nil (x : Qubits μ) (z : Qubits w) :
    Acts ([] : Program (((μ + κ) + w) + (B + 1))) x z 1 := by
  intro ψ
  rw [progOp_nil, act_one, act_one, one_apply_eq_self, one_apply_eq_self]

lemma acts_tgt (C : Program κ) (x : Qubits μ) (z : Qubits w) :
    Acts (B := B) (Circuit.mapWires (tgtEmb μ κ w B) C) x z (progOp C) := by
  intro ψ
  rw [progOp_mapWires, act_big_tgt]

lemma acts_flatten (x : Qubits μ) (z : Qubits w) :
    ∀ l : List (Program (((μ + κ) + w) + (B + 1)) × Op κ), (∀ p ∈ l, Acts p.1 x z p.2) →
      Acts (l.map Prod.fst).flatten x z ((l.map Prod.snd).reverse.prod)
  | [], _ => by simpa using acts_nil x z
  | p :: l, h => by
    have hp := h p List.mem_cons_self
    have hl := acts_flatten x z l fun q hq => h q (List.mem_cons_of_mem p hq)
    have := hp.append hl
    simpa [List.reverse_cons, List.prod_append] using this

end

end QAlgLib.LIUSELECT
