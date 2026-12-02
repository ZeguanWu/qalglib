import QCertBench.HUBBARDMBQC.PanelV

/-!
# HUBBARDMBQC: the statement, proved

`statement : Statement` for item `HUBBARDMBQC` (`items/HUBBARDMBQC/ITEM.md`, block `hubbardmbqc`, part C1):
panel V realizes `U_Σ V_g^{(j)} f†` (`panelV_realizes`), and since that gate is unitary, every nonzero
input gives a nonzero output (item KITAEVCHAIN's `nonzeroOutput`, issue MBS-9).
-/

namespace QCertBench.HUBBARDMBQC

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.JORDANWIGNER QCertBench.EXACTUNIV
  QCertBench.KITAEVCHAIN QCertBench.KITAEVGEN

noncomputable section

/-! ## The gate (S58) is unitary -/

lemma onW_mem (n i : ℕ) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * Aᴴ = 1) :
    onW n i A ∈ unitaryGroup (Qubits n) ℂ := by
  unfold onW
  split_ifs
  · exact embed_mem_unitaryGroup _ (op1_mem_unitaryGroup hA)
  · exact Submonoid.one_mem _

lemma rxMat_unit (θ : ℝ) : rxMat θ * (rxMat θ)ᴴ = 1 := rxMat_mul_conjTranspose θ

lemma rzMat_unit (θ : ℝ) : rzMat θ * (rzMat θ)ᴴ = 1 := by
  have h := rzMat_mem θ
  rwa [mem_unitaryGroup_iff, star_eq_conjTranspose] at h

lemma rzzW_mem (n i : ℕ) (θ : ℝ) : rzzW n i θ ∈ unitaryGroup (Qubits n) ℂ := by
  unfold rzzW
  split_ifs
  · exact pauliRot_mem _ _
  · exact Submonoid.one_mem _

lemma rzzzW_mem (n i : ℕ) (θ : ℝ) : rzzzW n i θ ∈ unitaryGroup (Qubits n) ℂ := by
  unfold rzzzW
  split_ifs
  · exact pauliRot_mem _ _
  · exact Submonoid.one_mem _

lemma eulW_mem (n i : ℕ) (a b c : ℝ) : eulW n i a b c ∈ unitaryGroup (Qubits n) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (onW_mem n i (rxMat_unit c)) (onW_mem n i (rzMat_unit b)))
    (onW_mem n i (rxMat_unit a))

/-- The four factors of (S58) after its `R_zz` are unitary: fourteen factors, in the order of `hopPart`. -/
lemma hopPart_mem (n i : ℕ) (φ : ℝ) : hopPart n i φ ∈ unitaryGroup (Qubits n) ℂ := by
  have R := rzzzW_mem n
  have E := eulW_mem n
  have O : ∀ j θ, onW n j (rxMat θ) ∈ unitaryGroup (Qubits n) ℂ := fun j θ => onW_mem n j (rxMat_unit θ)
  have M : ∀ {A B : Op n}, A ∈ unitaryGroup (Qubits n) ℂ → B ∈ unitaryGroup (Qubits n) ℂ →
      A * B ∈ unitaryGroup (Qubits n) ℂ := fun hA hB => Submonoid.mul_mem _ hA hB
  exact M (M (M (M (M (M (M (M (M (M (M (M (M (R _ _) (E _ _ _ _)) (E _ _ _ _)) (R _ _)) (O _ _)) (O _ _))
    (O _ _)) (O _ _)) (R _ _)) (E _ _ _ _)) (E _ _ _ _)) (R _ _)) (E _ _ _ _)) (E _ _ _ _)

/-- **(S58) is unitary.** -/
lemma vGate_mem (n i : ℕ) (φ g : ℝ) : vGate n i φ g ∈ unitaryGroup (Qubits n) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (rzzW_mem n i _)
    (onW_mem n i (rzMat_unit _))) (eulW_mem n _ _ _ _)) (eulW_mem n _ _ _ _)) (hopPart_mem n i φ)

/-! ## The statement -/

/-- **Panel V** (Fig. S5(a)): it realizes `U_Σ V_g^{(j)} f†`, and nonzero inputs give nonzero outputs. -/
theorem panelV : PanelV := by
  intro φ g f s
  have hR := panelV_realizes φ g f s
  refine ⟨hR, fun ψ hψ => nonzeroOutput (Site 2) 4 (panelPat false) _ s _ ?_ hR ψ hψ⟩
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (uSigmaN_mem 4 _) (vGate_mem 4 0 φ g))
    (Unitary.star_mem (uSigmaN_mem 4 f))

/-- **The statement of item `HUBBARDMBQC`.** -/
theorem statement : Statement :=
  panelV

end

end QCertBench.HUBBARDMBQC
