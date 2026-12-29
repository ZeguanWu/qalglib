import QAlgLib.BLOCKFLAT.Blocks

/-!
# BLOCKFLAT: simultaneous block flattening of a unitary (main theorem)

`statement : Statement` proves YZZ26 (arXiv:2608.17846v2) Lemma III.1, by the source's own proof:
`Entries.lean` is (16)–(25), the choice of `D₂`; `Blocks.lean` is (26)–(41), the choice of `D₁`; the
last lines of the proof are here.
-/

namespace QAlgLib.BLOCKFLAT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {r k : ℕ}

/-- YZZ26 p. 4, after (38): `P_I V P_J† = P_I H_d D₁ U D₂ H_d P_J† = P_I H_d D₁ Z_J`. -/
lemma blockIJ_flattened (D₁ U D₂ : Op (r + k)) (I J : Qubits r) :
    blockIJ (flattened D₁ U D₂) I J =
      blockSel k I * COUNT.walsh (r + k) * D₁ * slab (U * D₂ * COUNT.walsh (r + k)) J := by
  simp only [blockIJ, flattened, slab, Matrix.mul_assoc]

/-- `‖P_J†‖ ≤ 1`, from `P_J P_J† = I_b`. -/
lemma norm_blockSel_conjTranspose_le (J : Qubits r) : ‖(blockSel k J)ᴴ‖ ≤ 1 := by
  have h : ‖(blockSel k J)ᴴ‖ * ‖(blockSel k J)ᴴ‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose,
      blockSel_mul_conjTranspose_self]
    exact HYBRID.norm_one_le
  nlinarith [norm_nonneg (blockSel k J)ᴴ]

/-- YZZ26 p. 4, the last line of the proof: `‖P_I V P_J†‖ ≤ ‖P_I‖ ‖V‖ ‖P_J†‖ ≤ 1` for a unitary
`V`. -/
lemma norm_blockIJ_le_one {V : Op (r + k)} (hV : V ∈ unitaryGroup (Qubits (r + k)) ℂ)
    (I J : Qubits r) : ‖blockIJ V I J‖ ≤ 1 := by
  have hI : ‖blockSel k I‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose]
    exact norm_blockSel_conjTranspose_le I
  have hV1 := HYBRID.norm_le_one_of_mem_unitaryGroup hV
  calc ‖blockIJ V I J‖ ≤ ‖blockSel k I * V‖ * ‖(blockSel k J)ᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖blockSel k I‖ * ‖V‖ * ‖(blockSel k J)ᴴ‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 * 1 * 1 :=
        mul_le_mul (mul_le_mul hI hV1 (norm_nonneg _) zero_le_one)
          (norm_blockSel_conjTranspose_le J) (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-- **YZZ26 Lemma III.1.** -/
theorem lemmaIII1 : LemmaIII1 := by
  intro r k hk U hU
  obtain ⟨ω₂, h2⟩ := exists_signs_entries hU
  have hD₂ := isPhaseOracle_signDiag ω₂
  have hW : U * signDiag ω₂ * COUNT.walsh (r + k) ∈ unitaryGroup (Qubits (r + k)) ℂ :=
    mul_mem (mul_mem hU hD₂.mem_unitaryGroup) (walsh_unitary _)
  obtain ⟨ω₁, h1⟩ := exists_signs_blocks hk hW h2
  have hD₁ := isPhaseOracle_signDiag ω₁
  refine ⟨signDiag ω₁, signDiag ω₂, hD₁, hD₂, fun I J => ?_⟩
  rw [flatBound_eq]
  refine le_min (norm_blockIJ_le_one ?_ I J) ?_
  · exact mul_mem (mul_mem (mul_mem (mul_mem (walsh_unitary _) hD₁.mem_unitaryGroup) hU)
      hD₂.mem_unitaryGroup) (walsh_unitary _)
  · rw [blockIJ_flattened]
    exact (h1 I J).le

/-- **The target**: YZZ26 Lemma III.1 (block `blockflat`). -/
theorem statement : Statement :=
  lemmaIII1

end

end QAlgLib.BLOCKFLAT
