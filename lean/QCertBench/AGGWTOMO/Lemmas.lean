import QCertBench.AGGWTOMO.Basic
import QCertBench.QUBSIM.Main
import QCertBench.JORDANGRAD.Lemma20

/-!
# AGGWTOMO: Lemma 6, Lemma 3 in the form used, the phase remark, footnote 3

* `lemma6`: AGGW22 Lemma 6, from `block_lemma6Op` (`Basic.lean`).
* `lemma3`: Lemma 3 for `y = (1/2, 1/2)` with a phase, from BELINCOMB's first equality
  (`BELINCOMB.block_encOp_select`).
* `phaseRemark`: §5.2's `i|ψ⟩` remark, as two operator identities.
* `footnote3`: footnote 3 on the inputs `|0⟩|ψ⟩`, by Pythagoras for the projection onto ancilla `0`.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {k s a : ℕ}

/-! ## Small facts -/

lemma block_conjTranspose' {n : ℕ} (U : Op (n + s)) : block Uᴴ = (block U)ᴴ := by
  simp only [block, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma norm_act_le' {n : ℕ} (M : Op n) (ψ : State n) : ‖act M ψ‖ ≤ ‖M‖ * ‖ψ‖ := by
  have := (act M).le_opNorm ψ
  rwa [act, Matrix.l2_opNorm_toEuclideanCLM] at this

lemma act_sub' {n : ℕ} (A B : Op n) (ψ : State n) : act (A - B) ψ = act A ψ - act B ψ := by
  rw [sub_eq_add_neg, act_add, ← neg_one_smul ℂ B, act_smul]
  simp [sub_eq_add_neg]

lemma isBlockEncoding_of_block_eq {n : ℕ} {A : Op s} {U : Op (n + s)}
    (hU : U ∈ unitaryGroup (Qubits (n + s)) ℂ) (h : block U = A) :
    IsBlockEncoding 1 n 0 A U :=
  ⟨hU, one_pos, le_rfl, by rw [h, Complex.ofReal_one, one_smul, sub_self, norm_zero]⟩

lemma block_eq_of_isBlockEncoding {n : ℕ} {A : Op s} {U : Op (n + s)}
    (h : IsBlockEncoding 1 n 0 A U) : block U = A := by
  have h0 := h.2.2.2
  rw [Complex.ofReal_one, one_smul] at h0
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm

/-! ## Lemma 6 -/

theorem lemma6 : Lemma6 := by
  intro a s FU FV hU hV
  refine isBlockEncoding_of_block_eq ?_ ?_
  · exact mul_mem (mul_mem (embed_mem_unitaryGroup _ (conjTranspose_mem_unitaryGroup
      (ctrlLast_mem_unitaryGroup hV))) (embed_mem_unitaryGroup _ (gates_unitary 2 Gate.SWAP).1))
      (embed_mem_unitaryGroup _ (ctrlLast_mem_unitaryGroup hU))
  · ext x y
    rw [block_lemma6Op, diagonal_apply]
    split_ifs with hxy
    · subst hxy
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [branch0, act_ket, Pi.star_apply]
      ring
    · rfl

/-! ## Lemma 3, in the form used -/

lemma qubits1_zero : (0 : Qubits 1) = ![0] := by
  funext i
  fin_cases i
  rfl

lemma toNat_vec1 (c : Fin 2) : toNat (![c] : Qubits 1) = c := by
  simp [CIRCUIT.toNat]

lemma inv_sqrt_two_mul_inv_sqrt_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 :=
  inv_sqrt_two_mul_self

lemma pairL_mem {ζ : ℂ} (hζ : ‖ζ‖ = 1) : pairL ζ ∈ unitaryGroup (Qubits 1) ℂ := by
  have hz : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ]
    norm_num
  have hz' : ζ * star ζ = 1 := by rw [mul_comm, hz]
  have hz2 : (starRingEnd ℂ) ζ * ζ = 1 := hz
  have hz2' : ζ * (starRingEnd ℂ) ζ = 1 := hz'
  refine op1_mem_unitaryGroup ?_
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc hadamardMat,
    hadamardMat_conjTranspose, hadamardMat_mul_self, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hz2, hz2']

lemma pairR_mem : pairR ∈ unitaryGroup (Qubits 1) ℂ :=
  (gates_unitary 1 Gate.H).1

lemma pairWeight_zero (ζ : ℂ) : BELINCOMB.pairWeight (pairL ζ) pairR ![0] = ζ / 2 := by
  rw [BELINCOMB.pairWeight, BELINCOMB.act_ket_zero_apply, BELINCOMB.act_ket_zero_apply,
    qubits1_zero, pairL, pairR, op1_apply, op1_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, zero_mul, add_zero, StarMul.star_mul, star_star]
  rw [mul_comm, ← mul_assoc]
  have hc : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hc, inv_sqrt_two_mul_self]
  ring

lemma pairWeight_one (ζ : ℂ) : BELINCOMB.pairWeight (pairL ζ) pairR ![1] = star ζ / 2 := by
  rw [BELINCOMB.pairWeight, BELINCOMB.act_ket_zero_apply, BELINCOMB.act_ket_zero_apply,
    qubits1_zero, pairL, pairR, op1_apply, op1_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, zero_mul, zero_add, StarMul.star_mul]
  rw [mul_comm, ← mul_assoc]
  have hc : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hc, inv_sqrt_two_mul_self]
  ring

lemma block_reOp (ζ : ℂ) (W : Op (a + s)) :
    block (reOp ζ W : Op ((1 + a) + s)) = (ζ / 2) • block W + (star ζ / 2) • block Wᴴ := by
  rw [reOp, BELINCOMB.block_encOp_select]
  · rw [← qubit1Equiv.sum_comp, Fin.sum_univ_two, qubit1Equiv_apply, qubit1Equiv_apply]
    rw [dif_pos (by rw [toNat_vec1]; decide), dif_pos (by rw [toNat_vec1]; decide),
      pairWeight_zero, pairWeight_one]
    congr 3
  · intro x hx
    have := toNat_lt x
    norm_num at this
    omega

theorem lemma3 : Lemma3 := by
  intro a s ζ A W hζ hW
  have hWu := hW.1
  refine isBlockEncoding_of_block_eq ?_ ?_
  · refine BELINCOMB.encOp_mem_unitaryGroup (pairL_mem hζ) pairR_mem
      (LCUEXACT.select_mem_unitaryGroup fun i => ?_)
    fin_cases i
    · exact hWu
    · exact conjTranspose_mem_unitaryGroup hWu
  · rw [block_reOp, block_conjTranspose', block_eq_of_isBlockEncoding hW]

/-! ## The phase remark (§5.2) -/

/-- `diag(ζ, ζ̄)` on the index qubit. -/
def phaseDiag (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ζ, 0; 0, star ζ]

lemma embed_castAdd_apply (X : Op 1) (x x' : Qubits 1) (y y' : Qubits (a + s)) :
    embed (Fin.castAddEmb (a + s)) X (Fin.append x y) (Fin.append x' y') =
      X x x' * (1 : Op (a + s)) y y' := by
  rw [embed_castAddEmb, reindex_apply, submatrix_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply, kroneckerMap_apply]
  have hx : (fun i => Fin.append x y (Fin.castAdd (a + s) i)) = x := funext fun i => Fin.append_left x y i
  have hy : (fun i => Fin.append x y (Fin.natAdd 1 i)) = y := funext fun i => Fin.append_right x y i
  have hx' : (fun i => Fin.append x' y' (Fin.castAdd (a + s) i)) = x' :=
    funext fun i => Fin.append_left x' y' i
  have hy' : (fun i => Fin.append x' y' (Fin.natAdd 1 i)) = y' :=
    funext fun i => Fin.append_right x' y' i
  dsimp only
  rw [hx, hy, hx', hy']

lemma sum_append' {m n : ℕ} {M : Type*} [AddCommMonoid M] (f : Qubits (m + n) → M) :
    ∑ z, f z = ∑ x, ∑ y, f (Fin.append x y) := by
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  rfl

lemma select_phase (ζ : ℂ) (W : Op (a + s)) :
    LCUEXACT.select 1 ![ζ • W, (ζ • W)ᴴ] =
      embed (Fin.castAddEmb (a + s)) (op1 (phaseDiag ζ)) * LCUEXACT.select 1 ![W, Wᴴ] := by
  ext z z'
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.append x y :=
    ⟨_, _, (eq_append_iff z _ _).2 ⟨rfl, rfl⟩⟩
  obtain ⟨x', y', rfl⟩ : ∃ x y, z' = Fin.append x y :=
    ⟨_, _, (eq_append_iff z' _ _).2 ⟨rfl, rfl⟩⟩
  rw [LCUEXACT.select_apply, Matrix.mul_apply, sum_append']
  simp only [embed_castAdd_apply, LCUEXACT.select_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x']
    · obtain ⟨c, rfl⟩ : ∃ c, x = ![c] := ⟨x 0, by funext i; fin_cases i; rfl⟩
      obtain ⟨c', rfl⟩ : ∃ c, x' = ![c] := ⟨x' 0, by funext i; fin_cases i; rfl⟩
      simp only [one_apply_eq, mul_one, op1_apply, ite_true]
      by_cases hcc : c = c'
      · subst hcc
        simp only [ite_true, LCUEXACT.selOp, toNat_vec1]
        fin_cases c
        · simp [phaseDiag]
        · simp [phaseDiag, conjTranspose_smul]
      · have h1 : (![c] : Qubits 1) ≠ ![c'] := fun h => hcc ((vec1_inj c c').1 h)
        simp only [h1, ite_false]
        fin_cases c <;> fin_cases c' <;> simp_all [phaseDiag]
    · intro x'' _ hx''
      simp [hx'']
    · simp
  · intro y'' _ hy''
    refine Finset.sum_eq_zero fun x'' _ => ?_
    simp [one_apply_ne (Ne.symm hy'')]
  · simp

lemma pairL_conjTranspose (ζ : ℂ) : (pairL ζ)ᴴ = op1 hadamardMat * op1 (phaseDiag ζ) := by
  rw [pairL, ← op1_conjTranspose, conjTranspose_mul, hadamardMat_conjTranspose, ← op1_mul]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseDiag]

lemma phaseDiag_one : phaseDiag 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseDiag]

lemma castAdd_trans_assoc :
    (Fin.castAddEmb (a + s)).trans (BELINCOMB.assocWires 1 a s) = BELINCOMB.indexWires 1 a s := by
  ext i
  simp [BELINCOMB.assocWires, BELINCOMB.indexWires]

theorem phaseRemark : PhaseRemark := by
  refine ⟨fun a s ζ FU FV => ?_, fun a s ζ W => ?_⟩
  · rw [lemma6Op, lemma6Op, ctrlLast_smul, embed_smul, Matrix.mul_smul]
  · rw [reOp, reOp, BELINCOMB.encOp, BELINCOMB.encOp, select_phase, embed_mul,
      JORDANGRAD.embed_embed, castAdd_trans_assoc, pairL_conjTranspose, pairL_conjTranspose,
      phaseDiag_one, op1_one, Matrix.mul_one, embed_mul]
    simp only [Matrix.mul_assoc]

/-! ## Footnote 3 -/

lemma norm_sq_eq_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have h0 : inner ℂ (P x) (x - P x) = 0 := by
    have hadj : (ContinuousLinearMap.adjoint P) x = P x := by rw [starProj_adjoint_eq hP]
    rw [show inner ℂ (P x) (x - P x) = inner ℂ ((ContinuousLinearMap.adjoint P) x) (x - P x) by
      rw [hadj], ContinuousLinearMap.adjoint_inner_left, map_sub, starProj_apply_apply hP,
      sub_self, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x) h0
  rw [add_sub_cancel] at h
  nlinarith [h]

theorem footnote3 : Footnote3 := by
  intro n s M E ε ψ hM hE hb hε hψ
  set P := measProj (Fin.castAddEmb s) (0 : Qubits n) with hPdef
  set v := act M (tensor (ket 0) ψ) with hv
  set w := tensor (ket (0 : Qubits n)) (act E ψ) with hw
  have hP := measProj_isStarProjection (Fin.castAddEmb s) (0 : Qubits n)
  have hPv : P v = tensor (ket 0) (act (block M) ψ) := QUBSIM.measProj_block M ψ
  have hPw : P w = w := by
    have h := QUBSIM.measProj_block (1 : Op (n + s)) (act E ψ)
    rwa [act_one, ContinuousLinearMap.one_apply, block_one, act_one,
      ContinuousLinearMap.one_apply] at h
  have hnv : ‖v‖ = 1 := (AA.norm_act_unitary hM _).trans (by rw [norm_tensor, norm_ket, hψ, one_mul])
  have hnE : ‖act E ψ‖ = 1 := (AA.norm_act_unitary hE _).trans hψ
  have hdiff : ‖act (block M - E) ψ‖ ≤ ε := by
    refine (norm_act_le' _ _).trans ?_
    rw [hψ, mul_one]
    exact hb
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hb
  have hPvw : P (v - w) = tensor (ket 0) (act (block M - E) ψ) := by
    rw [map_sub, hPv, hPw, hw, act_sub', KICKBACK.tensor_sub_right]
  have hrest : v - w - P (v - w) = v - P v := by
    rw [map_sub, hPw]
    abel
  have h1 := norm_sq_eq_proj (P := P) hP (v - w)
  have h2 := norm_sq_eq_proj (P := P) hP v
  rw [hrest, hPvw, norm_tensor, norm_ket, one_mul] at h1
  rw [hPv] at h1
  rw [hPv, norm_tensor, norm_ket, one_mul, hnv] at h2
  have hlow : 1 - ε ≤ ‖act (block M) ψ‖ := by
    have h3 : act E ψ = act (block M) ψ - act (block M - E) ψ := by
      rw [act_sub']
      abel
    have h4 := norm_sub_le (act (block M) ψ) (act (block M - E) ψ)
    rw [← h3, hnE] at h4
    linarith
  have hsq : ‖v - w‖ ^ 2 ≤ 2 * ε := by
    have h5 : (1 - ε) ^ 2 ≤ ‖act (block M) ψ‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlow 2
    have h6 : ‖act (block M - E) ψ‖ ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    nlinarith [h1, h2, h5, h6]
  rw [← Real.sqrt_sq (norm_nonneg (v - w))]
  exact Real.sqrt_le_sqrt hsq

end

end QCertBench.AGGWTOMO
