import QCertBench.CASQLSP.BlockU
import QCertBench.CASQLSP.WalkSym

/-!
# CASQLSP: splitting a register at its first qubit

`v = |0⟩ ⊗ v₀ + |1⟩ ⊗ v₁` (`split_eq`), the components `cmp b v`, the norm
`‖|0⟩a + |1⟩b‖² = ‖a‖² + ‖b‖²`, and the action of `A ⊗ B` on `|b⟩ ⊗ w`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT
open QCertBench.QSP (anc act_anc_tensor)
open scoped InnerProductSpace

noncomputable section

variable {K : ℕ}

/-- The component of `v` with first qubit `b`. -/
def cmp (b : Fin 2) (v : State (1 + K)) : State K :=
  WithLp.toLp 2 fun x => v (Fin.append ![b] x)

lemma cmp_apply (b : Fin 2) (v : State (1 + K)) (x : Qubits K) : cmp b v x = v (Fin.append ![b] x) :=
  rfl

lemma tensor_ket1_apply (b : Fin 2) (w : State K) (z : Qubits (1 + K)) :
    tensor (ket ![b]) w z = (if z (Fin.castAdd K 0) = b then 1 else 0) * w (fun j => z (Fin.natAdd 1 j)) := by
  rw [tensor_apply, ket_apply]
  congr 1
  have : (fun i : Fin 1 => z (Fin.castAdd K i)) = ![b] ↔ z (Fin.castAdd K 0) = b := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; rw [Subsingleton.elim i 0]; simpa using h
  by_cases hb : z (Fin.castAdd K 0) = b
  · rw [if_pos (this.2 hb), if_pos hb]
  · rw [if_neg (fun h => hb (this.1 h)), if_neg hb]

lemma split_eq (v : State (1 + K)) :
    v = tensor (ket ![0]) (cmp 0 v) + tensor (ket ![1]) (cmp 1 v) := by
  ext z
  rw [PiLp.add_apply, tensor_ket1_apply, tensor_ket1_apply, cmp_apply, cmp_apply]
  have hz : ∀ b : Fin 2, z (Fin.castAdd K 0) = b →
      Fin.append ![b] (fun j => z (Fin.natAdd 1 j)) = z := by
    intro b hb
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Subsingleton.elim i 0, ← hb]; rfl
    · rw [Fin.append_right]
  rcases Fin.exists_fin_two.1 ⟨z (Fin.castAdd K 0), rfl⟩ with h | h
  · rw [hz 0 h, if_pos h, if_neg (by rw [h]; decide)]; ring
  · rw [hz 1 h, if_neg (by rw [h]; decide), if_pos h]; ring

lemma cmp_tensor (b b' : Fin 2) (w : State K) :
    cmp b (tensor (ket ![b']) w) = if b = b' then w else 0 := by
  ext x
  rw [cmp_apply, tensor_ket1_apply, Fin.append_left]
  have : (fun j => Fin.append ![b] x (Fin.natAdd 1 j)) = x := funext fun j => Fin.append_right _ _ _
  rw [this]
  by_cases h : b = b'
  · simp [h]
  · simp [h]

lemma cmp_add (b : Fin 2) (v w : State (1 + K)) : cmp b (v + w) = cmp b v + cmp b w := by
  ext x; simp [cmp_apply]
lemma cmp_smul (b : Fin 2) (c : ℂ) (v : State (1 + K)) : cmp b (c • v) = c • cmp b v := by
  ext x; simp [cmp_apply]

lemma cmp_sub' (b : Fin 2) (v w : State (1 + K)) : cmp b (v - w) = cmp b v - cmp b w := by
  ext x; simp [cmp_apply]
lemma cmp_zero' (b : Fin 2) : cmp b (0 : State (1 + K)) = 0 := by
  ext x; simp [cmp_apply]

lemma inner_ket01 : ⟪(ket ![0] : State 1), ket ![1]⟫_ℂ = 0 := by
  rw [show (ket ![0] : State 1) = EuclideanSpace.single ![0] 1 from rfl,
    EuclideanSpace.inner_single_left, ket_apply]
  simp

lemma norm_split_sq (a b : State K) :
    ‖tensor (ket ![0]) a + tensor (ket ![1]) b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h0 : ⟪tensor (ket ![0]) a, tensor (ket ![1]) b⟫_ℂ = 0 := by
    rw [QUBITIZATION.inner_tensor, inner_ket01, zero_mul]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [sq, this, norm_tensor, norm_tensor, norm_ket, norm_ket]; ring

lemma tensor_zero_r {m : ℕ} (u : State m) : tensor u (0 : State K) = 0 := by
  ext z; simp [tensor_apply]

lemma tensor_add_r {m : ℕ} (u : State m) (v v' : State K) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z; simp only [tensor_apply, PiLp.add_apply]; ring

lemma tensor_sub_r {m : ℕ} (u : State m) (v v' : State K) :
    tensor u (v - v') = tensor u v - tensor u v' := by
  ext z; simp only [tensor_apply, PiLp.sub_apply]; ring

lemma tensor_neg_r {m : ℕ} (u : State m) (v : State K) : tensor u (-v) = -tensor u v := by
  ext z; simp only [tensor_apply, PiLp.neg_apply]; ring

lemma split_ne_zero {a b : State K} (h : tensor (ket ![0]) a + tensor (ket ![1]) b ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  push Not at hc
  rw [hc.1, hc.2, tensor_zero_r, tensor_zero_r, add_zero] at h
  exact h rfl

/-- `A ⊗ B` on `|b⟩ ⊗ w`. -/
lemma act_anc_ket (A : M2) (B : Op K) (b : Fin 2) (w : State K) :
    act (anc A B) (tensor (ket ![b]) w) =
      A 0 b • tensor (ket ![0]) (act B w) + A 1 b • tensor (ket ![1]) (act B w) := by
  rw [act_anc_tensor, act_op1_ket, tensor_add_left, tensor_smul_left, tensor_smul_left]

end

end QCertBench.CASQLSP
