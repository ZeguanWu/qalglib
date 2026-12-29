import QAlgLib.LIUSELECT.Ctrl9
import QAlgLib.LIUSELECT.Lemma7

/-!
# LIUSELECT, part 2: Lemma 9 and the statement of part 2 (proof)

Liu26 Lemma 9 (p. 10, proof App. C3, pp. 18–19). The rule `K̃ = Kt K g B` (`Kt9`): the block
encoding `U_K̃ = F_S Π SELECT̃ F_S` with the slot listing of p. 18 (`exists_slotList2`) is exact
(`blockEnc9`); `K̃` is Hermitian (`kt_herm`) with the error of Eq. (15) (`kt_err`). The circuits:

* the singly controlled `U` (`Ctrl9.ctrl9`, Liu26 p. 19);
* the singly controlled `U†`: "Reversing the circuit and replacing each gate by its adjoint
  implements `U†`" (p. 19; `Exact9.exactOp_adjProg`), with `controlled U† = (controlled U)†`;
* `U` and `U†`: the controlled circuits with the control qubit set to `1` by an `X` gate before and
  after (`Exact9.exactOp_uncontrol`), one more ancilla.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

lemma costExactOp_mono {c c' bnd : ℝ} {n B : ℕ} {U : Op n} (hcc : c ≤ c') (hb : 0 ≤ bnd)
    (h : CostExactOp c bnd B U) : CostExactOp c' bnd B U := by
  obtain ⟨w, C, hT, hW, hE⟩ := h
  have h1 : c * bnd ≤ c' * bnd := mul_le_mul_of_nonneg_right hcc hb
  exact ⟨w, C, hT.trans h1, hW.trans h1, hE⟩

/-- **The adjoint**: the reversed program with each gate replaced by its adjoint. -/
lemma costExactOp_adj {c bnd : ℝ} {n B : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (h : CostExactOp c bnd B U) : CostExactOp c bnd B Uᴴ := by
  obtain ⟨w, C, hT, hW, hE⟩ := h
  exact ⟨w, adjProg C, by rwa [tCount_adjProg], hW, exactOp_adjProg hE hU⟩

/-- **Without the control**: the control qubit set to `1`, one more ancilla. -/
lemma costExactOp_uncontrol {c bnd : ℝ} {n B : ℕ} {U : Op n} (hb : 1 ≤ bnd)
    (h : CostExactOp c bnd B (controlled U)) : CostExactOp (c + 1) bnd B U := by
  obtain ⟨w, C, hT, hW, hE⟩ := h
  refine ⟨1 + w, _, ?_, ?_, exactOp_uncontrol hE⟩
  · rw [tCount_uncontrol]
    nlinarith
  · have e : ((1 + w + (B + 1) : ℕ) : ℝ) = ((w + (B + 1) : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [e]
    nlinarith

/-- **Liu26 Lemma 9** (proof of the frozen `Lemma9`). -/
theorem lemma9 : Lemma9 := by
  obtain ⟨c₁, hc₁, hctrl⟩ := ctrl9
  refine ⟨c₁ + 1, fun β τ => ⟨Kt, fun K g m₀ σ B hK hg hblk hcol hm _ hB => ?_⟩⟩
  have hB1 : 1 ≤ B := by omega
  have hcol' : ∀ J, colCount K J + 1 ≤ 2 ^ σ := by
    intro J
    have h1 := hcol J
    have h2 : ((colCount K J + 1 : ℕ) : ℝ) ≤ ((2 ^ σ : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  obtain ⟨row, hrow⟩ := exists_slotList2 K hcol'
  have hb14 := one_le_bound14 σ β τ B hB1
  have hUm : uK (vt9 K g B row) (addrMap2 row) ∈ unitaryGroup (Qubits ((σ + 1) + (β + τ))) ℂ :=
    uK_mem (vt9_mem K g B row) (addrMap2_involutive hK hrow)
  have hc := hctrl σ β τ B hB1 K g row hK hrow
  have hcA : CostExactOp c₁ (bound14 σ β τ B) B
      (controlled (uK (vt9 K g B row) (addrMap2 row))ᴴ) := by
    rw [← controlled_conjTranspose]
    exact costExactOp_adj (controlled_mem_unitaryGroup hUm) hc
  have hle : c₁ ≤ c₁ + 1 := by linarith
  have hb0 : (0 : ℝ) ≤ bound14 σ β τ B := by linarith
  exact ⟨kt_herm hK g B, kt_err hK hg hblk hcol hm B, uK (vt9 K g B row) (addrMap2 row),
    blockEnc9 hK hg B hrow, costExactOp_uncontrol hb14 hc, costExactOp_uncontrol hb14 hcA,
    costExactOp_mono hle hb0 hc, costExactOp_mono hle hb0 hcA⟩

/-- **The statement of part 2** (proof of the frozen `StatementPart2`). -/
theorem statementPart2 : StatementPart2 :=
  ⟨lemma7C, lemma9⟩

end

end QAlgLib.LIUSELECT
