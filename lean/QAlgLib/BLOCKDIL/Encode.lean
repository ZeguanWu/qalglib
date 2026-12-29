import QAlgLib.BLOCKDIL.Setup

/-!
# BLOCKDIL: the block that `W` encodes (YZZ26 Lemma IV.1, pp. 5–6)

The paper's proof, (51)–(60): follow the basis state `|0^r⟩_X|J⟩_B|0⟩_f|y⟩_Y` through the four steps
of `W`. The lemmas below allow any state `ψ` of `Y` in place of `|y⟩`.

* `step52`: after `H_D` on `X`.
* `step53`, `step54`: after `SELECT`; `perp` is the paper's `|⊥⟩` (55), where `f = 1`.
* `step56`, `step57`: after `H_D` on `B`; `perp'` is the paper's `|⊥′⟩` (58), where `f = 1` or
  `B ≠ 0^r`.
* `step59`: the swap of the first component. `swap_perp'_eq_zero`: the swapped `|⊥′⟩` has no
  amplitude where `X = 0^r` and `f = 0`, so `J₀†` annihilates it.
* `step60`: what is left is `(1/D) ∑_I |I⟩_B C_{IJ}|y⟩_Y`. `blockSum_normBlock`: this is
  `V/(Dg)` applied to `|J⟩_B|y⟩_Y`.
* `lemmaIV1`: Lemma IV.1.
-/

namespace QAlgLib.BLOCKDIL

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {r k : ℕ}

/-! ## Notation -/

/-- `1/√D`. -/
def invSqrtD (r : ℕ) : ℂ :=
  ((√((2 : ℝ) ^ r) : ℝ) : ℂ)⁻¹

/-- `(1/√D)(1/√D) = 1/D`. -/
lemma invSqrtD_mul_self (r : ℕ) : invSqrtD r * invSqrtD r = ((2 : ℂ) ^ r)⁻¹ := by
  rw [invSqrtD, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- The sign `σ_{JK} = (−1)^{J·K}` of (58). -/
def sgn (J K : Qubits r) : ℂ :=
  (-1) ^ ∑ i, (J i : ℕ) * (K i : ℕ)

lemma sgn_zero_right (J : Qubits r) : sgn J 0 = 1 := by
  simp [sgn]

/-- The state `|I⟩_X|J⟩_B|c⟩_f ψ_Y`. -/
def reg (I J : Qubits r) (c : Qubits 1) (ψ : State k) : State (r + r + (1 + k)) :=
  tensor (tensor (ket I) (ket J)) (tensor (ket c) ψ)

lemma tensor_add_right {m n : ℕ} (u : State m) (v v' : State n) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

lemma tensor_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι) (u : ι → State m) (v : State n) :
    tensor (∑ i ∈ s, u i) v = ∑ i ∈ s, tensor (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensor_add_left, ih]

/-- `H_D|J⟩ = (1/√D) (|0^r⟩ + ∑_{K ≠ 0} σ_{JK}|K⟩)`. The first term is the paper's
`⟨0^r|H_D|J⟩ = 1/√D` (before (56)). -/
lemma act_walsh_ket (J : Qubits r) :
    act (COUNT.walsh r) (ket J) =
      invSqrtD r • (ket 0 + ∑ K ∈ Finset.univ.erase (0 : Qubits r), sgn J K • ket K) := by
  have h : ket 0 + ∑ K ∈ Finset.univ.erase (0 : Qubits r), sgn J K • ket K =
      ∑ K : Qubits r, sgn J K • ket K := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Qubits r)), sgn_zero_right, one_smul]
  rw [h]
  ext K
  rw [act_ket, PiLp.smul_apply, QPE.sum_smul_ket_apply, smul_eq_mul]
  show COUNT.walsh r K J = _
  rw [BLOCKFLAT.walsh_apply, invSqrtD, sgn]
  simp only [mul_comm]

/-! ## The four steps of `W` -/

/-- **YZZ26 Eq. (52)**: after the first `H_D` on `X`. -/
lemma step52 (J : Qubits r) (ψ : State k) :
    act (embed (regX r k) (COUNT.walsh r)) (reg 0 J 0 ψ) =
      invSqrtD r • ∑ I : Qubits r, reg I J 0 ψ := by
  rw [reg, act_regX, COUNT.walsh, QPE.act_hadamards_zero, tensor_smul_left, tensor_smul_left,
    tensor_sum_left, tensor_sum_left]
  rfl

/-- **YZZ26 Eq. (53)**: after `SELECT`. -/
lemma step53 (C : Qubits r → Qubits r → Op k) (J : Qubits r) (ψ : State k) :
    act (selectOp C) (invSqrtD r • ∑ I : Qubits r, reg I J 0 ψ) =
      invSqrtD r • ∑ I : Qubits r,
        tensor (tensor (ket I) (ket J)) (act (HALMOSDIL.halOp (C I J)) (tensor (ket 0) ψ)) := by
  simp only [map_smul, map_sum, reg, act_selectOp]

/-- **YZZ26 Eq. (55)**: `|⊥⟩ = (1/√D) ∑_I |I⟩_X|J⟩_B|1⟩_f (I − C_{IJ}†C_{IJ})^{1/2}ψ_Y`. -/
def perp (C : Qubits r → Qubits r → Op k) (J : Qubits r) (ψ : State k) :
    State (r + r + (1 + k)) :=
  invSqrtD r • ∑ I : Qubits r, reg I J ![1] (act (cfc Real.sqrt (1 - (C I J)ᴴ * C I J)) ψ)

/-- **YZZ26 Eq. (54)**: the state after `SELECT`, split by the flag `f`. -/
lemma step54 {C : Qubits r → Qubits r → Op k} (hC : ∀ I J, ‖C I J‖ ≤ 1) (J : Qubits r)
    (ψ : State k) :
    invSqrtD r • ∑ I : Qubits r,
        tensor (tensor (ket I) (ket J)) (act (HALMOSDIL.halOp (C I J)) (tensor (ket 0) ψ)) =
      invSqrtD r • ∑ I : Qubits r, reg I J 0 (act (C I J) ψ) + perp C J ψ := by
  have h0 : (![0] : Qubits 1) = 0 := by
    ext i
    simp
  rw [perp, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  have h := HALMOSDIL.flagZeroAction_claim k (C I J) (hC I J) ψ
  rw [h0] at h
  rw [h, tensor_add_right, reg, reg]

/-- **YZZ26 Eq. (56)**: after `H_D` on `B`. -/
lemma step56 (C : Qubits r → Qubits r → Op k) (J : Qubits r) (ψ : State k) :
    act (embed (regB r k) (COUNT.walsh r))
        (invSqrtD r • ∑ I : Qubits r, reg I J 0 (act (C I J) ψ) + perp C J ψ) =
      invSqrtD r • ∑ I : Qubits r, tensor (tensor (ket I) (act (COUNT.walsh r) (ket J)))
          (tensor (ket 0) (act (C I J) ψ)) +
        act (embed (regB r k) (COUNT.walsh r)) (perp C J ψ) := by
  simp only [map_add, map_smul, map_sum, reg, act_regB]

/-- **YZZ26 Eq. (58)**:
`|⊥′⟩ = (H_D)_B|⊥⟩ + (1/D) ∑_I ∑_{K ≠ 0} |I⟩_X σ_{JK}|K⟩_B|0⟩_f C_{IJ}ψ_Y`. -/
def perp' (C : Qubits r → Qubits r → Op k) (J : Qubits r) (ψ : State k) :
    State (r + r + (1 + k)) :=
  act (embed (regB r k) (COUNT.walsh r)) (perp C J ψ) +
    ((2 : ℂ) ^ r)⁻¹ • ∑ I : Qubits r, ∑ K ∈ Finset.univ.erase (0 : Qubits r),
      sgn J K • reg I K 0 (act (C I J) ψ)

/-- **YZZ26 Eq. (57)**: the same state, split by the content of `B`. -/
lemma step57 (C : Qubits r → Qubits r → Op k) (J : Qubits r) (ψ : State k) :
    invSqrtD r • ∑ I : Qubits r, tensor (tensor (ket I) (act (COUNT.walsh r) (ket J)))
          (tensor (ket 0) (act (C I J) ψ)) +
        act (embed (regB r k) (COUNT.walsh r)) (perp C J ψ) =
      ((2 : ℂ) ^ r)⁻¹ • ∑ I : Qubits r, reg I 0 0 (act (C I J) ψ) + perp' C J ψ := by
  have h : ∀ I : Qubits r, tensor (tensor (ket I) (act (COUNT.walsh r) (ket J)))
      (tensor (ket 0) (act (C I J) ψ)) =
        invSqrtD r • (reg I 0 0 (act (C I J) ψ) +
          ∑ K ∈ Finset.univ.erase (0 : Qubits r), sgn J K • reg I K 0 (act (C I J) ψ)) := by
    intro I
    rw [act_walsh_ket, tensor_smul_right, tensor_smul_left, tensor_add_right, tensor_add_left,
      QPE.tensor_sum_smul_right, tensor_sum_left]
    simp only [tensor_smul_left, reg]
  simp only [h]
  rw [← Finset.smul_sum, smul_smul, invSqrtD_mul_self, Finset.sum_add_distrib, smul_add, perp']
  abel

/-- **YZZ26 Eq. (59)**: the final swap of the first component. -/
lemma step59 (C : Qubits r → Qubits r → Op k) (J : Qubits r) (ψ : State k) :
    act (embed (regXB r k) (swapReg r))
        (((2 : ℂ) ^ r)⁻¹ • ∑ I : Qubits r, reg I 0 0 (act (C I J) ψ)) =
      ((2 : ℂ) ^ r)⁻¹ • ∑ I : Qubits r, reg 0 I 0 (act (C I J) ψ) := by
  simp only [map_smul, map_sum, reg, act_swap]

/-- **"The image of `|⊥′⟩` under the swap has either `X ≠ 0^r` or `f = 1`, and is therefore
annihilated by `J₀†`"** (YZZ26 p. 6): it has no amplitude at the labels `|0^r⟩_X|I⟩_B|0⟩_f|y⟩_Y`. -/
lemma swap_perp'_eq_zero (C : Qubits r → Qubits r → Op k) (J : Qubits r) (ψ : State k)
    (I : Qubits r) (y : Qubits k) :
    act (embed (regXB r k) (swapReg r)) (perp' C J ψ) (label 0 I 0 y) = 0 := by
  have h1 : ket (![1] : Qubits 1) 0 = 0 := by
    rw [ket_apply, ite_eq_right]
    intro h
    simpa using congrFun h 0
  have h2 : ∀ K ∈ Finset.univ.erase (0 : Qubits r), ket K 0 = 0 := by
    intro K hK
    rw [ket_apply, ite_eq_right (Finset.ne_of_mem_erase hK).symm]
  simp only [perp', perp, map_add, map_smul, map_sum, reg, act_regB, act_swap]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, tensor_label, h1,
    zero_mul, mul_zero, Finset.sum_const_zero, smul_zero, zero_add]
  rw [Finset.sum_eq_zero, smul_zero]
  intro I' _
  refine Finset.sum_eq_zero fun K hK => ?_
  rw [h2 K hK, zero_mul, zero_mul, smul_zero]

/-! ## The encoded block -/

/-- **YZZ26 Eq. (60), first line**: `J₀†WJ₀(|J⟩_B|y⟩_Y) = (1/D) ∑_I |I⟩_B C_{IJ}|y⟩_Y`, read at
`|I⟩_B|y'⟩_Y`. -/
lemma step60 {V : Op (r + k)} (hV : IsBlockFlat V) (I J : Qubits r) (y' y : Qubits k) :
    ((cleanEmb r k)ᴴ * dilW V * cleanEmb r k) (Fin.append I y') (Fin.append J y) =
      ((2 : ℂ) ^ r)⁻¹ * normBlock V I J y' y := by
  have hW : act (dilW V) (ket (label 0 J 0 y)) =
      ((2 : ℂ) ^ r)⁻¹ • ∑ I' : Qubits r, reg 0 I' 0 (act (normBlock V I' J) (ket y)) +
        act (embed (regXB r k) (swapReg r)) (perp' (normBlock V) J (ket y)) := by
    have h0 : ket (label 0 J 0 y) = reg 0 J 0 (ket y) := ket_label _ _ _ _
    rw [dilW, act_mul, act_mul, act_mul, h0]
    simp only [mul_apply_eq_comp]
    rw [step52, step53, step54 (norm_normBlock_le hV), step56, step57, map_add, step59]
  have hz : ((cleanEmb r k)ᴴ * dilW V * cleanEmb r k) (Fin.append I y') (Fin.append J y) =
      act (dilW V) (ket (label 0 J 0 y)) (label 0 I 0 y') := by
    rw [conj_mul_mul_cleanEmb_apply, act_ket]
  rw [hz, hW, PiLp.add_apply, swap_perp'_eq_zero, add_zero, PiLp.smul_apply, smul_eq_mul]
  congr 1
  simp only [WithLp.ofLp_sum, Finset.sum_apply, reg, tensor_label]
  rw [Finset.sum_eq_single I]
  · simp [ket_apply, act_ket]
  · intro I' _ hI'
    rw [ket_apply I', ite_eq_right hI'.symm, mul_zero, zero_mul]
  · simp

/-- The entries of `(1/D) ∑_{I,J} |I⟩⟨J|_B ⊗ (C_{IJ})_Y`. -/
lemma blockSum_apply (C : Qubits r → Qubits r → Op k) (I J : Qubits r) (y y' : Qubits k) :
    blockSum C (Fin.append I y) (Fin.append J y') = ((2 : ℂ) ^ r)⁻¹ * C I J y y' := by
  rw [blockSum, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.sum_apply, DENSITY.kron_apply, single_apply]
  rw [Finset.sum_eq_single I, Finset.sum_eq_single J]
  · simp
  · intro J' _ hJ'
    simp [hJ']
  · simp
  · intro I' _ hI'
    simp [hI']
  · simp

/-- **YZZ26 Eq. (60), second line**: `(1/D) ∑_{I,J} |I⟩⟨J|_B ⊗ (C_{IJ})_Y = V/(Dg)`. -/
lemma blockSum_normBlock (V : Op (r + k)) :
    blockSum (normBlock V) = ((rho r k : ℝ) : ℂ)⁻¹ • V := by
  refine DENSITY.op_ext_append fun I J y y' => ?_
  rw [blockSum_apply, normBlock_apply, Matrix.smul_apply, smul_eq_mul, rho, ← mul_assoc, ← mul_inv]
  push_cast
  rfl

/-- **YZZ26 Lemma IV.1.** -/
theorem lemmaIV1 : LemmaIV1 := by
  intro r k _ V hV
  refine ⟨DENSITY.op_ext_append fun I J y y' => ?_, blockSum_normBlock V⟩
  rw [step60 hV, blockSum_apply]

end

end QAlgLib.BLOCKDIL
