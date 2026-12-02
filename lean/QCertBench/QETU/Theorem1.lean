import QCertBench.QETU.Spectral
import QCertBench.LCUEXACT.Basic

/-!
# QETU: Theorem 1 and Corollary 17

* `qetu_eigen`: for even `d` and phases with (B4), on an eigenvector `v` of `H` (eigenvalue `μ`):
  `𝒰|0⟩|v⟩ = F(cos(μ/2))|0⟩|v⟩ + (Q(cos(μ/2)) sin(μ/2) + iG(cos(μ/2)))|1⟩|v⟩`. Controlled `U` and
  `U†` act as `e^{∓iμ/2} S(±μ/2)`; the phases cancel in pairs (`d` even), and `col0` gives the
  column for either sign of `sin(μ/2)`.
* `qetuV_eigen`: the same for Fig. 7 at `cos μ` (no phases).
* the block is `F(cos(H/2))` (resp. `F(cos H)`): both sides agree on an eigenbasis.
* `theorem1_of`, `corollary17_of`: from item QSPSYM's Theorem 16.
-/

namespace QCertBench.QETU

open Matrix Complex QCertBench.QSPSYM QCertBench.QSPCHAR QCertBench.CIRCUIT QCertBench.Query
  Polynomial Set

noncomputable section

variable {n : ℕ}

/-! ## The calls on one eigenvector -/

lemma act_one_eq (v : State n) : act (1 : Op n) v = (1 : ℂ) • v := by
  rw [act_one, ContinuousLinearMap.one_apply, one_smul]

lemma diag_odd (μ : ℝ) :
    !![1, 0; 0, cexp (↑μ * I)] = cexp (((μ / 2 : ℝ) : ℂ) * I) • sMat (-(μ / 2)) := by
  have e1 : cexp (((μ / 2 : ℝ) : ℂ) * I) * cexp (((-(μ / 2) : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have e2 : cexp (((μ / 2 : ℝ) : ℂ) * I) * cexp (-(((-(μ / 2) : ℝ) : ℂ) * I)) = cexp (↑μ * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · exact e1.symm.trans (by simp [sMat])
  · simp [sMat]
  · simp [sMat]
  · exact e2.symm.trans (by simp [sMat])

lemma diag_even (μ : ℝ) :
    !![1, 0; 0, cexp (-(↑μ * I))] = (cexp (((μ / 2 : ℝ) : ℂ) * I))⁻¹ • sMat (μ / 2) := by
  rw [← Complex.exp_neg]
  have e1 : cexp (-(((μ / 2 : ℝ) : ℂ) * I)) * cexp (((μ / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have e2 : cexp (-(((μ / 2 : ℝ) : ℂ) * I)) * cexp (-(((μ / 2 : ℝ) : ℂ) * I)) = cexp (-(↑μ * I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · exact e1.symm.trans (by simp [sMat])
  · simp [sMat]
  · simp [sMat]
  · exact e2.symm.trans (by simp [sMat])

lemma sMat_neg_eq (μ : ℝ) : sMat (-μ) = !![cexp (-(↑μ * I)), 0; 0, cexp (↑μ * I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sMat]

/-- **Fig. 1(c) on one eigenvector**: the `j`-th call acts as `diag(1, e^{iμ})` (controlled `U†`,
odd `j`) or `diag(1, e^{−iμ})` (controlled `U`, even `j`). -/
theorem qetu_acts {H : Op n} (hH : H.IsHermitian) {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v)
    {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    Acts (fun _ => evolution H) v (qetu n Φ)
      (prodGen (fun j => if Odd j then !![1, 0; 0, cexp (↑μ * I)] else !![1, 0; 0, cexp (-(↑μ * I))])
        Φ) := by
  apply acts_shape
  intro j u
  by_cases hj : Odd j
  · rw [eval_callU_odd _ hj, controlled_eq_twoBlock,
      act_twoBlock_tensor 1 _ (act_one_eq v) (act_evolution_conjTranspose hH hv), if_pos hj]
  · rw [eval_callU_even _ hj, controlled_eq_twoBlock,
      act_twoBlock_tensor 1 _ (act_one_eq v) (act_evolution hH hv), if_neg hj]

/-- **Fig. 7 on one eigenvector**: the `j`-th call acts as `S(−μ)` (`V†`, odd `j`) or `S(μ)` (`V`,
even `j`). -/
theorem qetuV_acts {H : Op n} (hH : H.IsHermitian) {μ : ℝ} {v : State n}
    (hv : act H v = (μ : ℂ) • v) {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    Acts (fun _ => vOracle H) v (qetuV n Φ) (prodGen (sPattern μ) Φ) := by
  apply acts_shape
  intro j u
  by_cases hj : Odd j
  · rw [eval_callV_odd _ hj, vOracle_eq_twoBlock, twoBlock_conjTranspose,
      act_twoBlock_tensor (NormedSpace.exp (I • H))ᴴ (NormedSpace.exp (-(I • H)))ᴴ
        (act_expI_conjTranspose hH hv) (act_evolution_conjTranspose hH hv),
      sPattern, if_pos hj, sMat_neg_eq]
  · rw [eval_callV_even _ hj, vOracle_eq_twoBlock,
      act_twoBlock_tensor (NormedSpace.exp (I • H)) (NormedSpace.exp (-(I • H))) (act_expI hH hv)
        (act_evolution hH hv), sPattern, if_neg hj]
    rfl

/-! ## The state form (B11)–(B12) and (B17) -/

lemma prodGen_qetu {d : ℕ} (hd : Even d) (μ : ℝ) (Φ : Fin (d + 1) → ℝ) :
    prodGen (fun j => if Odd j then !![1, 0; 0, cexp (↑μ * I)] else !![1, 0; 0, cexp (-(↑μ * I))]) Φ =
      prodGen (sPattern (μ / 2)) Φ := by
  set c := cexp (((μ / 2 : ℝ) : ℂ) * I)
  have hD : (fun j => if Odd j then !![1, 0; 0, cexp (↑μ * I)] else !![1, 0; 0, cexp (-(↑μ * I))]) =
      fun j => (if Odd j then c else c⁻¹) • sPattern (μ / 2) j := by
    funext j
    by_cases hj : Odd j
    · rw [if_pos hj, if_pos hj, sPattern, if_pos hj, diag_odd]
    · rw [if_neg hj, if_neg hj, sPattern, if_neg hj, diag_even]
  rw [hD, prodGen_smul, phase_prod_even c (Complex.exp_ne_zero _) hd, one_smul]

/-- **(B11)–(B12)** for even `d`. -/
theorem qetu_eigen {d : ℕ} (hd : Even d) (Φ : Fin (d + 1) → ℝ) (F G Q : ℝ[X])
    (hB4 : ∀ x ∈ Icc (-1 : ℝ) 1, uzProd Φ x = zMat F G Q x) {H : Op n} (hH : H.IsHermitian)
    {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v) :
    act (Program.eval (fun _ => evolution H) (qetu n Φ)) (tensor (ket (0 : Qubits 1)) v) =
      tensor (ket (0 : Qubits 1)) (((F.eval (Real.cos (μ / 2)) : ℝ) : ℂ) • v) +
        tensor (ket (1 : Qubits 1))
          ((((Q.eval (Real.cos (μ / 2)) * Real.sin (μ / 2) : ℝ) : ℂ) +
            I * ((G.eval (Real.cos (μ / 2)) : ℝ) : ℂ)) • v) := by
  rw [qetu_acts hH hv Φ (ket 0), prodGen_qetu hd, tensor_col0]
  obtain ⟨h0, h1⟩ := col0 Φ F G Q hB4 (μ / 2)
  rw [h0, h1]

/-- **(B17)**. -/
theorem qetuV_eigen {d : ℕ} (Φ : Fin (d + 1) → ℝ) (F G Q : ℝ[X])
    (hB4 : ∀ x ∈ Icc (-1 : ℝ) 1, uzProd Φ x = zMat F G Q x) {H : Op n} (hH : H.IsHermitian)
    {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v) :
    act (Program.eval (fun _ => vOracle H) (qetuV n Φ)) (tensor (ket (0 : Qubits 1)) v) =
      tensor (ket (0 : Qubits 1)) (((F.eval (Real.cos μ) : ℝ) : ℂ) • v) +
        tensor (ket (1 : Qubits 1))
          ((((Q.eval (Real.cos μ) * Real.sin μ : ℝ) : ℂ) + I * ((G.eval (Real.cos μ) : ℝ) : ℂ)) • v) := by
  rw [qetuV_acts hH hv Φ (ket 0), tensor_col0]
  obtain ⟨h0, h1⟩ := col0 Φ F G Q hB4 μ
  rw [h0, h1]

/-! ## The block -/

lemma qubit1_one_ne_zero' : (1 : Qubits 1) ≠ 0 := by
  rw [LCU2.qubit1_zero, LCU2.qubit1_one]
  simp [vec1_inj]

/-- If `M|0⟩|y⟩ = |0⟩(cy) + |1⟩r`, then the block of `M` maps `y` to `cy`. -/
lemma act_block_of {M : Op (1 + n)} {y : State n} {c : ℂ} {r : State n}
    (h : act M (tensor (ket (0 : Qubits 1)) y) = tensor (ket (0 : Qubits 1)) (c • y) +
      tensor (ket (1 : Qubits 1)) r) :
    act (BLOCKENC.block (a := 1) M) y = c • y := by
  have hb := LCUEXACT.measProj_act_tensor_zero (b := 1) (s := n) M y
  rw [h, map_add, CIRCUIT.measProj_tensor_ket, CIRCUIT.measProj_tensor_ket, if_pos rfl,
    if_neg qubit1_one_ne_zero', add_zero, LCU2.qubit1_zero] at hb
  exact (LCU2.tensor_ket_zero_inj hb).symm

lemma act_eigenvectorBasis {H : Op n} (hH : H.IsHermitian) (j : Qubits n) :
    act H (hH.eigenvectorBasis j) = ((hH.eigenvalues j : ℝ) : ℂ) • hH.eigenvectorBasis j := by
  apply act_of_mulVec
  rw [hH.mulVec_eigenvectorBasis j]
  funext x
  simp [Complex.real_smul]

lemma op_eq_of_eigenbasis {H : Op n} (hH : H.IsHermitian) {A B : Op n}
    (h : ∀ j, act A (hH.eigenvectorBasis j) = act B (hH.eigenvectorBasis j)) : A = B := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)).injective
  apply ContinuousLinearMap.coe_injective
  exact hH.eigenvectorBasis.toBasis.ext fun j => by
    simp only [OrthonormalBasis.coe_toBasis]
    exact h j

/-! ## Unitarity of programs -/

lemma interp_mem {ι : Type} {size : ι → ℕ} {acc : ι → Access} (U : ∀ i, Op (size i))
    (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) :
    ∀ (k : ℕ) (g : QSym ι size acc k), interp U k g ∈ unitaryGroup (Qubits k) ℂ := by
  intro k g
  rcases g with g | ⟨i, s⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · have hUs : (U i)ᴴ ∈ unitaryGroup (Qubits (size i)) ℂ := by
      rw [← star_eq_conjTranspose]
      exact Unitary.star_mem (hU i)
    cases s with
    | fwd => exact hU i
    | inv _ => exact hUs
    | ctrl _ => exact controlled_mem_unitaryGroup (hU i)
    | ctrlInv _ _ => exact controlled_mem_unitaryGroup hUs

lemma program_mem {ι : Type} {size : ι → ℕ} {acc : ι → Access} {m : ℕ} (U : ∀ i, Op (size i))
    (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (P : Program ι size acc m) :
    Program.eval U P ∈ unitaryGroup (Qubits m) ℂ :=
  Circuit.eval_mem_unitaryGroup (interp U) (interp_mem U hU) P

lemma vOracle_mem_unitaryGroup {H : Op n} (hH : H.IsHermitian) :
    vOracle H ∈ unitaryGroup (Qubits (1 + n)) ℂ :=
  twoBlock_mem_unitaryGroup (expI_mem_unitaryGroup hH) (evolution_mem_unitaryGroup hH)

/-! ## The theorems -/

lemma even_of_degree {d : ℕ} {F : ℝ[X]} (hdeg : F.degree = d) (heven : IsEvenPoly F) : Even d := by
  have hc : F.coeff d ≠ 0 := coeff_ne_zero_of_eq_degree hdeg
  exact Nat.not_odd_iff_even.1 fun ho => hc (heven d ho)

/-- **DLT22 Theorem 1** from item QSPSYM's Theorem 16. -/
theorem theorem1_of (h16 : Theorem16) : Theorem1 := by
  intro d F hdeg heven hbd
  obtain ⟨G, Q, Φ, hsym, hB4⟩ := h16 d F hdeg heven hbd
  have hd := even_of_degree hdeg heven
  refine ⟨Φ, G, Q, hsym, hB4, fun n H hH => ⟨evolution_mem_unitaryGroup hH,
    program_mem _ (fun _ => evolution_mem_unitaryGroup hH) _, ?_,
    fun μ v hv => qetu_eigen hd Φ F G Q hB4 hH hv⟩⟩
  apply op_eq_of_eigenbasis hH
  intro j
  have hvj := act_eigenvectorBasis hH j
  rw [act_block_of (qetu_eigen hd Φ F G Q hB4 hH hvj), fCosHalf, act_cfc hH _ hvj]

/-- **DLT22 Corollary 17** from item QSPSYM's Theorem 16. -/
theorem corollary17_of (h16 : Theorem16) : Corollary17 := by
  intro d F hdeg heven hbd
  obtain ⟨G, Q, Φ, hsym, hB4⟩ := h16 d F hdeg heven hbd
  refine ⟨Φ, G, Q, hsym, hB4, fun n H hH => ⟨vOracle_mem_unitaryGroup hH,
    program_mem _ (fun _ => vOracle_mem_unitaryGroup hH) _, ?_,
    fun μ v hv => qetuV_eigen Φ F G Q hB4 hH hv⟩⟩
  apply op_eq_of_eigenbasis hH
  intro j
  have hvj := act_eigenvectorBasis hH j
  rw [act_block_of (qetuV_eigen Φ F G Q hB4 hH hvj), fCos, act_cfc hH _ hvj]

end

end QCertBench.QETU
