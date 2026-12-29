import QAlgLib.LIUUSYN.StatementPart1

/-!
# LIUUSYN, part 1: the residual update, (E10) and (E11)

`residualUpdate : ResidualUpdate` (App. E2, p. 24).

* A real orthogonal `Q` (`QᵀQ = I`) gives a unitary `P = Q` over `ℂ` with `P† = Pᵀ`, `PᵀP = I` and
  `PPᵀ = I` (`realOp_conjTranspose`, `realOp_transpose_mul`, `realOp_mul_transpose`).
* `|e^{iφ}| = 1`, so `W′ = e^{iφ}PᵀVPW` is unitary; substituting `UW† = e^{iφ}PᵀEP` gives
  `UW′† = PᵀEV†P`; and `‖U − W′‖ = ‖(UW′† − I)W′‖ = ‖UW′† − I‖ = ‖Pᵀ((E − V)V†)P‖ = ‖E − V‖` by
  unitary invariance of the norm.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-! ## Real orthogonal matrices -/

lemma realOp_transpose (Q : Matrix (Qubits n) (Qubits n) ℝ) : (realOp Q)ᵀ = realOp Qᵀ := by
  ext i j
  simp [realOp]

lemma realOp_conjTranspose (Q : Matrix (Qubits n) (Qubits n) ℝ) : (realOp Q)ᴴ = (realOp Q)ᵀ := by
  ext i j
  simp [realOp, Matrix.conjTranspose_apply]

lemma realOp_transpose_conjTranspose (Q : Matrix (Qubits n) (Qubits n) ℝ) :
    ((realOp Q)ᵀ)ᴴ = realOp Q := by
  ext i j
  simp [realOp, Matrix.conjTranspose_apply]

lemma realOp_mul (Q Q' : Matrix (Qubits n) (Qubits n) ℝ) :
    realOp (Q * Q') = realOp Q * realOp Q' := by
  ext i j
  simp [realOp, Matrix.mul_apply]

lemma realOp_one_eq : realOp (1 : Matrix (Qubits n) (Qubits n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [realOp]
  · simp [realOp, h]

lemma realOp_transpose_mul {Q : Matrix (Qubits n) (Qubits n) ℝ} (hQ : Qᵀ * Q = 1) :
    (realOp Q)ᵀ * realOp Q = 1 := by
  rw [realOp_transpose, ← realOp_mul, hQ, realOp_one_eq]

lemma realOp_mul_transpose {Q : Matrix (Qubits n) (Qubits n) ℝ} (hQ : Qᵀ * Q = 1) :
    realOp Q * (realOp Q)ᵀ = 1 := by
  rw [realOp_transpose, ← realOp_mul, mul_eq_one_comm.1 hQ, realOp_one_eq]

lemma realOp_mem_unitaryGroup {Q : Matrix (Qubits n) (Qubits n) ℝ} (hQ : Qᵀ * Q = 1) :
    realOp Q ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, realOp_conjTranspose]
  exact realOp_mul_transpose hQ

lemma realOp_transpose_mem_unitaryGroup {Q : Matrix (Qubits n) (Qubits n) ℝ} (hQ : Qᵀ * Q = 1) :
    (realOp Q)ᵀ ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, realOp_transpose_conjTranspose]
  exact realOp_transpose_mul hQ

/-! ## The phase -/

lemma conj_eI_mul_eI (φ : ℝ) : star (eI φ) * eI φ = 1 := by
  unfold eI
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

lemma eI_mul_conj_eI (φ : ℝ) : eI φ * star (eI φ) = 1 := by
  rw [mul_comm]
  exact conj_eI_mul_eI φ

/-- `c • M` is unitary for unitary `M` and `|c| = 1`. -/
lemma smul_mem_unitaryGroup {M : Op n} (hM : M ∈ unitaryGroup (Qubits n) ℂ) (φ : ℝ) :
    eI φ • M ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM, eI_mul_conj_eI, one_smul]

/-! ## (E10) and (E11) -/

/-- **(E10) and (E11)** (App. E2, p. 24). -/
theorem residualUpdate : ResidualUpdate := by
  intro n U W E V Q φ hU hW hE hV hQ hres
  have hPu : realOp Q ∈ unitaryGroup (Qubits n) ℂ := realOp_mem_unitaryGroup hQ
  have hPTu : (realOp Q)ᵀ ∈ unitaryGroup (Qubits n) ℂ := realOp_transpose_mem_unitaryGroup hQ
  have hPTP : (realOp Q)ᵀ * realOp Q = 1 := realOp_transpose_mul hQ
  have hPPT : realOp Q * (realOp Q)ᵀ = 1 := realOp_mul_transpose hQ
  have hPH : (realOp Q)ᴴ = (realOp Q)ᵀ := realOp_conjTranspose Q
  have hPTH : ((realOp Q)ᵀ)ᴴ = realOp Q := realOp_transpose_conjTranspose Q
  set P := realOp Q with hPdef
  -- the update is unitary
  have hM : Pᵀ * V * P * W ∈ unitaryGroup (Qubits n) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hPTu hV) hPu) hW
  have hWu : nextProd φ Q V W ∈ unitaryGroup (Qubits n) ℂ := by
    unfold nextProd
    exact smul_mem_unitaryGroup hM φ
  -- the new residual
  have hWH : (nextProd φ Q V W)ᴴ = star (eI φ) • (Wᴴ * (Pᵀ * (Vᴴ * P))) := by
    unfold nextProd
    rw [Matrix.conjTranspose_smul]
    congr 1
    rw [← hPdef]
    simp only [Matrix.conjTranspose_mul, hPH, hPTH, mul_assoc]
  have key : U * (nextProd φ Q V W)ᴴ = Pᵀ * E * Vᴴ * P := by
    rw [hWH, Matrix.mul_smul, ← mul_assoc U Wᴴ, hres, Matrix.smul_mul, smul_smul,
      conj_eI_mul_eI, one_smul]
    simp only [mul_assoc]
    rw [← mul_assoc P Pᵀ, hPPT, one_mul]
  -- the norms
  have hWW : (nextProd φ Q V W)ᴴ * nextProd φ Q V W = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hWu
  have hVV : V * Vᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hV
  have hVHu : Vᴴ ∈ unitaryGroup (Qubits n) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hV
  have hn1 : ‖U - nextProd φ Q V W‖ = ‖U * (nextProd φ Q V W)ᴴ - 1‖ := by
    have h : U - nextProd φ Q V W = (U * (nextProd φ Q V W)ᴴ - 1) * nextProd φ Q V W := by
      rw [sub_mul, mul_assoc, hWW, mul_one, one_mul]
    rw [h, CStarRing.norm_mul_mem_unitary _ hWu]
  have hn2 : ‖U * (nextProd φ Q V W)ᴴ - 1‖ = ‖E - V‖ := by
    have h : U * (nextProd φ Q V W)ᴴ - 1 = Pᵀ * ((E - V) * Vᴴ) * P := by
      rw [key]
      have h' : Pᵀ * ((E - V) * Vᴴ) * P = Pᵀ * E * Vᴴ * P - Pᵀ * (V * Vᴴ) * P := by
        noncomm_ring
      rw [h', hVV, mul_one, hPTP]
    rw [h, CStarRing.norm_mul_mem_unitary _ hPu, CStarRing.norm_mem_unitary_mul _ hPTu,
      CStarRing.norm_mul_mem_unitary _ hVHu]
  exact ⟨hWu, key, hn1, hn2⟩

end

end QAlgLib.LIUUSYN
