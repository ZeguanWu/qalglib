import QAlgLib.BLOCKDIL.Statement
import QAlgLib.BLOCKFLAT.Setup
import QAlgLib.CTMODEL.Basic
import QAlgLib.HALMOSDIL.Qubit

/-!
# BLOCKDIL: facts about the definitions (YZZ26 p. 5, the setup of Lemma IV.1)

* `flatBound_pos`, `rho_pos`: `g > 0` and `ρ > 0`, so (42) and (50) divide by positive numbers.
* `norm_normBlock_le`: `‖C_{IJ}‖ ≤ 1`, the line after (42).
* `ket_label`, `act_regX`, `act_regB`, `act_selectOp`, `act_swap`: how the four steps of `W` act on
  product states of the registers `X`, `B`, `f`, `Y`.
* `cleanEmb_apply`, `conj_mul_mul_cleanEmb_apply`: `J₀` in coordinates. An entry of `J₀†MJ₀` is the
  entry of `M` at the labels with `X = 0^r` and `f = 0`.
* `cleanEmb_conj_mul_self`: `J₀` is an isometry (p. 6, the last line of the proof of Lemma IV.2).

These facts are used by the proof and by `Sanity.lean`.
-/

namespace QAlgLib.BLOCKDIL

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {r k : ℕ}

/-! ## `g`, `ρ` and the normalized blocks -/

/-- `log₂(2d) = n + 1`. -/
lemma logb_two_mul_two_pow (n : ℕ) : Real.logb 2 (2 * 2 ^ n) = n + 1 := by
  rw [← pow_succ', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  push_cast
  ring

/-- `g > 0`. -/
lemma flatBound_pos (n k : ℕ) : 0 < BLOCKFLAT.flatBound n k := by
  have h := Real.log_pos one_lt_two
  rw [BLOCKFLAT.flatBound, BLOCKFLAT.Cflat, logb_two_mul_two_pow]
  exact lt_min one_pos (by positivity)

/-- `ρ > 0`. -/
lemma rho_pos (r k : ℕ) : 0 < rho r k :=
  mul_pos (by positivity) (flatBound_pos _ _)

/-- **`C_{IJ}` is a contraction** (YZZ26 p. 5, after (42)). -/
lemma norm_normBlock_le {V : Op (r + k)} (hV : IsBlockFlat V) (I J : Qubits r) :
    ‖normBlock V I J‖ ≤ 1 := by
  have hg := flatBound_pos (r + k) k
  rw [normBlock, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hg.le,
    inv_mul_le_iff₀ hg, mul_one]
  exact hV.2 I J

/-- The entries of `C_{IJ}`. -/
lemma normBlock_apply (V : Op (r + k)) (I J : Qubits r) (y y' : Qubits k) :
    normBlock V I J y y' =
      ((BLOCKFLAT.flatBound (r + k) k : ℝ) : ℂ)⁻¹ * V (Fin.append I y) (Fin.append J y') := by
  rw [normBlock, Matrix.smul_apply, BLOCKFLAT.blockIJ_apply, smul_eq_mul]

/-! ## The registers -/

lemma label_inj {I J I' J' : Qubits r} {c c' : Qubits 1} {y y' : Qubits k} :
    label I J c y = label I' J' c' y' ↔ (I = I' ∧ J = J') ∧ c = c' ∧ y = y' := by
  simp only [label, DENSITY.append_inj]

/-- `|I⟩_X|J⟩_B|c⟩_f|y⟩_Y` is a product state. -/
lemma ket_label (I J : Qubits r) (c : Qubits 1) (y : Qubits k) :
    ket (label I J c y) = tensor (tensor (ket I) (ket J)) (tensor (ket c) (ket y)) := by
  rw [tensor_ket, tensor_ket, tensor_ket, label]

/-- The amplitude of a product state at a label. -/
lemma tensor_label (u v : State r) (a : State 1) (ψ : State k) (I J : Qubits r) (c : Qubits 1)
    (y : Qubits k) :
    tensor (tensor u v) (tensor a ψ) (label I J c y) = u I * v J * (a c * ψ y) := by
  rw [label, HALMOSDIL.tensor_at_append, HALMOSDIL.tensor_at_append, HALMOSDIL.tensor_at_append]

/-- An operator on register `X`. -/
lemma act_regX (A : Op r) (u v : State r) (φ : State (1 + k)) :
    act (embed (regX r k) A) (tensor (tensor u v) φ) = tensor (tensor (act A u) v) φ := by
  rw [regX, AE.embed_trans, embed_castAddEmb (n := 1 + k), act_reindex_kronecker,
    embed_castAddEmb, act_reindex_kronecker, act_one, act_one]
  rfl

/-- An operator on register `B`. -/
lemma act_regB (A : Op r) (u v : State r) (φ : State (1 + k)) :
    act (embed (regB r k) A) (tensor (tensor u v) φ) = tensor (tensor u (act A v)) φ := by
  rw [regB, AE.embed_trans, embed_castAddEmb (n := 1 + k), act_reindex_kronecker,
    embed_natAddEmb, act_reindex_kronecker, act_one, act_one]
  rfl

/-- **`SELECT` in action** (YZZ26 (48)): when `X` and `B` hold `I` and `J`, it applies
`Hal(C_{IJ})` to `f` and `Y`. -/
lemma act_selectOp (C : Qubits r → Qubits r → Op k) (I J : Qubits r) (φ : State (1 + k)) :
    act (selectOp C) (tensor (tensor (ket I) (ket J)) φ) =
      tensor (tensor (ket I) (ket J)) (act (HALMOSDIL.halOp (C I J)) φ) := by
  have h : ∀ I' J' : Qubits r,
      act (DENSITY.kron (DENSITY.kron (proj I') (proj J')) (HALMOSDIL.halOp (C I' J')))
          (tensor (tensor (ket I) (ket J)) φ) =
        if I' = I then if J' = J then
          tensor (tensor (ket I) (ket J)) (act (HALMOSDIL.halOp (C I J)) φ) else 0 else 0 := by
    intro I' J'
    rw [DENSITY.kron, act_reindex_kronecker, DENSITY.kron, act_reindex_kronecker, act_proj_ket,
      act_proj_ket]
    by_cases h1 : I' = I
    · by_cases h2 : J' = J
      · subst h1 h2
        simp
      · rw [ite_eq_right (Ne.symm h2), ite_eq_left h1, ite_eq_right h2]
        ext z
        simp [tensor_apply]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1]
      ext z
      simp [tensor_apply]
  simp only [selectOp, act_sum, _root_.sum_apply, h]
  simp

/-- `swapReg` exchanges the two halves of a state. -/
lemma act_swapReg_apply (φ : State (r + r)) (I J : Qubits r) :
    act (swapReg r) φ (Fin.append I J) = φ (Fin.append J I) := by
  rw [act_apply, Finset.sum_eq_single (Fin.append J I)]
  · rw [swapReg, of_apply, ite_eq_left, one_mul]
    simp only [Fin.append_left, Fin.append_right]
  · intro w _ hw
    rw [swapReg, of_apply, ite_eq_right, zero_mul]
    intro h
    apply hw
    rw [DENSITY.append_inj] at h
    rw [h.1, h.2]
    exact (DENSITY.append_split w).symm
  · simp

/-- `SWAP(X, B)` exchanges the contents of `X` and `B`. -/
lemma act_swap (u v : State r) (φ : State (1 + k)) :
    act (embed (regXB r k) (swapReg r)) (tensor (tensor u v) φ) = tensor (tensor v u) φ := by
  have h : act (swapReg r) (tensor u v) = tensor v u := by
    ext z
    rw [← DENSITY.append_split z, act_swapReg_apply, HALMOSDIL.tensor_at_append,
      HALMOSDIL.tensor_at_append, mul_comm]
  rw [regXB, embed_castAddEmb, act_reindex_kronecker, h, act_one]
  rfl

/-! ## The clean embedding -/

/-- **YZZ26 Eq. (49)** in coordinates. -/
lemma cleanEmb_apply (z : Qubits (r + r + (1 + k))) (J : Qubits r) (y : Qubits k) :
    cleanEmb r k z (Fin.append J y) = if z = label 0 J 0 y then 1 else 0 := by
  simp only [cleanEmb, of_apply, Fin.append_left, Fin.append_right]

/-- An entry of `J₀†MJ₀` is the entry of `M` at the labels with `X = 0^r` and `f = 0`. -/
lemma conj_mul_mul_cleanEmb_apply (M : Op (r + r + (1 + k))) (I J : Qubits r) (y y' : Qubits k) :
    ((cleanEmb r k)ᴴ * M * cleanEmb r k) (Fin.append I y) (Fin.append J y') =
      M (label 0 I 0 y) (label 0 J 0 y') := by
  have h1 : ∀ z, ((cleanEmb r k)ᴴ * M) (Fin.append I y) z = M (label 0 I 0 y) z := by
    intro z
    simp only [mul_apply, conjTranspose_apply, cleanEmb_apply]
    simp
  simp only [mul_apply (M := (cleanEmb r k)ᴴ * M), h1, cleanEmb_apply]
  simp

/-- `J₀` is an isometry: `J₀†J₀ = I`. -/
lemma cleanEmb_conj_mul_self (r k : ℕ) : (cleanEmb r k)ᴴ * cleanEmb r k = 1 := by
  refine DENSITY.op_ext_append fun I J y y' => ?_
  have h := conj_mul_mul_cleanEmb_apply (1 : Op (r + r + (1 + k))) I J y y'
  rw [Matrix.mul_one] at h
  rw [h, one_apply, one_apply]
  simp only [label_inj, DENSITY.append_inj]
  simp

end

end QAlgLib.BLOCKDIL
