import QCertBench.CLUSTERGATES.Gadget

/-!
# CLUSTERGATES: the Hadamard and `π/2`-phase gadgets (RBB03 §II G 6)

Both by item GADGETTHM's Theorem 1, as RBB03 proves them (Eqs. (128)–(133)):

* **The measured observables** of Procedure 3: `σ_y` on qubits `2, 3, 4` for `H`; `σ_x, σ_y, σ_x` for
  `U_z[π/2]`.
* **Every outcome occurs** (`measProj_graphState_ne_zero`): one flipping stabilizer per measured qubit.
* **The correlations** of Eqs. (130)–(133), each from a stabilizer product (the lists below): for `H`,
  `σ_x^{(1)} σ_z^{(5)} = K^{(1)}K^{(3)}K^{(4)} σ_y^{(3)}σ_y^{(4)}` and `σ_z^{(1)} σ_x^{(5)} =
  K^{(2)}K^{(3)}K^{(5)} σ_y^{(2)}σ_y^{(3)}`; for `U_z[π/2]`, `σ_x^{(1)} σ_y^{(5)} = −K^{(1)}K^{(3)}K^{(4)}K^{(5)}
  σ_y^{(3)}σ_x^{(4)}` and `σ_z^{(1)} σ_z^{(5)} = K^{(2)}K^{(4)} σ_x^{(2)}σ_x^{(4)}`, giving
  `λ_x = s_3 + s_4`, `λ_z = s_2 + s_3` (`H`) and `λ_x = s_3 + s_4 + 1`, `λ_z = s_2 + s_4` (`U_z[π/2]`).
* **The byproducts**: `H σ_z^a σ_x^b = σ_x^a σ_z^b H` and `U_z[π/2] σ_z^a σ_x^b = c σ_x^b σ_z^{a+b} U_z[π/2]`,
  which turn Eq. (84)'s `U_Σ` into Eq. (31)'s.

`chainQ k` is the printed qubit `k + 1`.
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.GADGETTHM QCertBench.CLUSTER

noncomputable section

/-! ## Measured directions -/

lemma blochOp_yDir_eq : blochOp yDir = pauliMat 2 := by
  rw [pauliMat_two]
  simp [blochOp, yDir]

lemma blochOp_dir (P : Prop) [Decidable P] :
    blochOp (if P then yDir else xDir) = pauliMat (if P then 2 else 1) := by
  split_ifs
  · exact blochOp_yDir_eq
  · rw [pauliMat_one]
    exact blochOp_xDir'

lemma norm_dir (P : Prop) [Decidable P] : ‖(if P then yDir else xDir)‖ = 1 := by
  split_ifs
  · simp [yDir]
  · simp [xDir]

/-! ## The chain -/

lemma chain_CM : gChain.CM = {chainQ 1, chainQ 2, chainQ 3} := by
  decide

lemma byproduct_chain (s : chain5 → Fin 2) (lx lz : Fin 1 → Fin 2) :
    byproduct gChain s lx lz =
      op1 (pauliZMat ^ ((s (chainQ 0) + lx 0 : Fin 2) : ℕ) * pauliXMat ^ ((lz 0 : Fin 2) : ℕ)) := by
  rw [byproduct, siteProd_fin1]
  rfl

/-! ## The Hadamard gadget -/

/-- The measured Pauli labels of the `H` gadget: `σ_y` on qubits `2, 3, 4`. -/
def mH (a : chain5) : Fin 4 :=
  if a = chainQ 1 ∨ a = chainQ 2 ∨ a = chainQ 3 then 2 else 1

lemma blochOp_rH (a : chain5) : blochOp (rH a) = pauliMat (mH a) := by
  unfold rH mH
  exact blochOp_dir _

lemma flipH : ∀ k ∈ gChain.CM, ∃ L : List chain5,
    Anticommuting (stabLabel (clusterGraph chain5) L k) (mH k) ∧
      ∀ j ∈ gChain.CM, j ≠ k → ¬ Anticommuting (stabLabel (clusterGraph chain5) L j) (mH j) := by
  intro k hk
  rw [chain_CM] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact ⟨[chainQ 0], by decide⟩
  · exact ⟨[chainQ 0, chainQ 2, chainQ 4], by decide⟩
  · exact ⟨[chainQ 4], by decide⟩

/-- `σ_x^{(1)} σ_z^{(5)}`. -/
def oHX (a : chain5) : Fin 4 :=
  if a = chainQ 0 then 1 else if a = chainQ 4 then 3 else 0

/-- `σ_y^{(3)} σ_y^{(4)}`. -/
def mHX (a : chain5) : Fin 4 :=
  if a = chainQ 2 ∨ a = chainQ 3 then 2 else 0

/-- `σ_z^{(1)} σ_x^{(5)}`. -/
def oHZ (a : chain5) : Fin 4 :=
  if a = chainQ 0 then 3 else if a = chainQ 4 then 1 else 0

/-- `σ_y^{(2)} σ_y^{(3)}`. -/
def mHZ (a : chain5) : Fin 4 :=
  if a = chainQ 1 ∨ a = chainQ 2 then 2 else 0

lemma hadamard_zx (a b : Fin 2) :
    hadamardMat * (pauliZMat ^ (a : ℕ) * pauliXMat ^ (b : ℕ)) =
      pauliXMat ^ (a : ℕ) * pauliZMat ^ (b : ℕ) * hadamardMat := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Hadamard gadget** (RBB03 Procedure 3, Eq. (31); proof Eqs. (128), (130)–(131)). -/
theorem hadamardGadget : HadamardGadget := by
  intro s
  have hP := measProj_graphState_ne_zero (clusterGraph chain5) gChain.CM rH mH
    (fun a _ => blochOp_rH a) flipH s
  refine gadget_of_theorem1 gChain (op1 hadamardMat) rH s (fun _ => s (chainQ 2) + s (chainQ 3))
    (fun _ => s (chainQ 1) + s (chainQ 2)) (byprodH s * op1 hadamardMat) 1
    (op1_mem_unitaryGroup (by rw [hadamardMat_conjTranspose, hadamardMat_mul_self]))
    (fun a _ => by unfold rH; exact norm_dir _) hP ?_ ?_ one_ne_zero ?_
  · intro i
    rw [Fin.fin_one_eq_zero i]
    exact corr_of_labels gChain rH s mH (fun a _ => blochOp_rH a) (op1 hadamardMat) 0 1 (hSign 1)
      (fun _ => hIdx 1) (conj_op1 hadamardMat 1 (hIdx 1) (hSign 1) (hadamard_table 1)) oHX mHX
      [chainQ 0, chainQ 2, chainQ 3] (by decide) (by decide) (by decide) (by decide) 0 (by decide)
      {chainQ 2, chainQ 3} (by decide) (s (chainQ 2) + s (chainQ 3))
      (by rw [Finset.sum_pair (by decide)]; simp [hSign])
  · intro i
    rw [Fin.fin_one_eq_zero i]
    exact corr_of_labels gChain rH s mH (fun a _ => blochOp_rH a) (op1 hadamardMat) 0 3 (hSign 3)
      (fun _ => hIdx 3) (conj_op1 hadamardMat 3 (hIdx 3) (hSign 3) (hadamard_table 3)) oHZ mHZ
      [chainQ 1, chainQ 2, chainQ 4] (by decide) (by decide) (by decide) (by decide) 0 (by decide)
      {chainQ 1, chainQ 2} (by decide) (s (chainQ 1) + s (chainQ 2))
      (by rw [Finset.sum_pair (by decide)]; simp [hSign])
  · rw [one_smul, byproduct_chain, byprodH, ← op1_mul, ← op1_mul]
    simp only [hadamard_zx, add_assoc]

/-! ## The `π/2`-phase gadget -/

/-- The phase gate `P = diag(1, i)` of item PAULI. -/
def phaseP : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.I]

/-- `e^{−iπ/4} = (√2/2)(1 − i)`. -/
def omega4 : ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)

lemma uzMat_pi_div_two : uzMat (Real.pi / 2) = omega4 • phaseP := by
  have hc : Real.cos (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hs : Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have h1 : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) / 2) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    ring
  have h2 : Complex.exp ((((Real.pi / 2 : ℝ) : ℂ) / 2) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hc, hs]
    linear_combination ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I_sq
  rw [uzMat, h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omega4, phaseP]

lemma omega4_mul_star : omega4 * star omega4 = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [omega4, Complex.star_def, map_mul, map_sub, map_one, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  linear_combination (1 / 4 : ℂ) * (1 + Complex.I) * (1 - Complex.I) * h2 -
    (1 / 2 : ℂ) * Complex.I_sq

lemma uzMat_pi_div_two_table (p : Fin 4) :
    uzMat (Real.pi / 2) * pauliMat p * (uzMat (Real.pi / 2))ᴴ = pSign p • pauliMat (pIdx p) := by
  rw [uzMat_pi_div_two, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, omega4_mul_star, one_smul]
  exact phase_table p

lemma uzMat_pi_div_two_unitary : uzMat (Real.pi / 2) * (uzMat (Real.pi / 2))ᴴ = 1 := by
  have h := uzMat_pi_div_two_table 0
  rw [pauliMat_zero, Matrix.mul_one] at h
  rw [h]
  simp [pIdx, pSign, pauliMat_zero]

lemma phaseP_zx (a b : Fin 2) : ∃ c : ℂ, c ≠ 0 ∧
    phaseP * (pauliZMat ^ (a : ℕ) * pauliXMat ^ (b : ℕ)) =
      c • (pauliXMat ^ (b : ℕ) * pauliZMat ^ ((a + b : Fin 2) : ℕ) * phaseP) := by
  fin_cases a <;> fin_cases b
  · refine ⟨1, one_ne_zero, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseP]
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseP, pauliXMat, pauliZMat, Matrix.mul_apply]
  · refine ⟨1, one_ne_zero, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseP, pauliXMat, pauliZMat, Matrix.mul_apply]
  · refine ⟨-Complex.I, neg_ne_zero.2 Complex.I_ne_zero, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseP, pauliXMat, pauliZMat, Matrix.mul_apply]

/-- `U_z[π/2] σ_z^a σ_x^b = c σ_x^b σ_z^{a+b} U_z[π/2]` with `c ≠ 0`. -/
lemma uzMat_pi_div_two_zx (a b : Fin 2) : ∃ c : ℂ, c ≠ 0 ∧
    uzMat (Real.pi / 2) * (pauliZMat ^ (a : ℕ) * pauliXMat ^ (b : ℕ)) =
      c • (pauliXMat ^ (b : ℕ) * pauliZMat ^ ((a + b : Fin 2) : ℕ) * uzMat (Real.pi / 2)) := by
  obtain ⟨c, hc, h⟩ := phaseP_zx a b
  refine ⟨c, hc, ?_⟩
  rw [uzMat_pi_div_two, Matrix.smul_mul, h, Matrix.mul_smul, smul_comm]

/-- The measured Pauli labels of the `U_z[π/2]` gadget: `σ_x, σ_y, σ_x` on qubits `2, 3, 4`. -/
def mS (a : chain5) : Fin 4 :=
  if a = chainQ 2 then 2 else 1

lemma blochOp_rS (a : chain5) : blochOp (rS a) = pauliMat (mS a) := by
  unfold rS mS
  exact blochOp_dir _

lemma flipS : ∀ k ∈ gChain.CM, ∃ L : List chain5,
    Anticommuting (stabLabel (clusterGraph chain5) L k) (mS k) ∧
      ∀ j ∈ gChain.CM, j ≠ k → ¬ Anticommuting (stabLabel (clusterGraph chain5) L j) (mS j) := by
  intro k hk
  rw [chain_CM] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact ⟨[chainQ 0], by decide⟩
  · exact ⟨[chainQ 1], by decide⟩
  · exact ⟨[chainQ 4], by decide⟩

/-- `σ_x^{(1)} σ_y^{(5)}`. -/
def oSX (a : chain5) : Fin 4 :=
  if a = chainQ 0 then 1 else if a = chainQ 4 then 2 else 0

/-- `σ_y^{(3)} σ_x^{(4)}`. -/
def mSX (a : chain5) : Fin 4 :=
  if a = chainQ 2 then 2 else if a = chainQ 3 then 1 else 0

/-- `σ_z^{(1)} σ_z^{(5)}`. -/
def oSZ (a : chain5) : Fin 4 :=
  if a = chainQ 0 ∨ a = chainQ 4 then 3 else 0

/-- `σ_x^{(2)} σ_x^{(4)}`. -/
def mSZ (a : chain5) : Fin 4 :=
  if a = chainQ 1 ∨ a = chainQ 3 then 1 else 0

/-- **The `π/2`-phase gadget** (RBB03 Procedure 3, Eq. (31); proof Eqs. (129), (132)–(133)). -/
theorem phaseGadget : PhaseGadget := by
  intro s
  obtain ⟨c, hc, hcU⟩ := uzMat_pi_div_two_zx (s (chainQ 0) + (s (chainQ 2) + s (chainQ 3) + 1))
    (s (chainQ 1) + s (chainQ 3))
  have hP := measProj_graphState_ne_zero (clusterGraph chain5) gChain.CM rS mS
    (fun a _ => blochOp_rS a) flipS s
  refine gadget_of_theorem1 gChain (op1 (uzMat (Real.pi / 2))) rS s
    (fun _ => s (chainQ 2) + s (chainQ 3) + 1) (fun _ => s (chainQ 1) + s (chainQ 3))
    (byprodS s * op1 (uzMat (Real.pi / 2))) c (op1_mem_unitaryGroup uzMat_pi_div_two_unitary)
    (fun a _ => by unfold rS; exact norm_dir _) hP ?_ ?_ hc ?_
  · intro i
    rw [Fin.fin_one_eq_zero i]
    exact corr_of_labels gChain rS s mS (fun a _ => blochOp_rS a) (op1 (uzMat (Real.pi / 2))) 0 1
      (pSign 1) (fun _ => pIdx 1)
      (conj_op1 (uzMat (Real.pi / 2)) 1 (pIdx 1) (pSign 1) (uzMat_pi_div_two_table 1)) oSX mSX
      [chainQ 0, chainQ 2, chainQ 3, chainQ 4] (by decide) (by decide) (by decide) (by decide) 2
      (by decide) {chainQ 2, chainQ 3} (by decide) (s (chainQ 2) + s (chainQ 3) + 1)
      (by rw [Finset.sum_pair (by decide), neg_one_pow_add _ 1, Complex.I_sq]; simp [pSign])
  · intro i
    rw [Fin.fin_one_eq_zero i]
    exact corr_of_labels gChain rS s mS (fun a _ => blochOp_rS a) (op1 (uzMat (Real.pi / 2))) 0 3
      (pSign 3) (fun _ => pIdx 3)
      (conj_op1 (uzMat (Real.pi / 2)) 3 (pIdx 3) (pSign 3) (uzMat_pi_div_two_table 3)) oSZ mSZ
      [chainQ 1, chainQ 3] (by decide) (by decide) (by decide) (by decide) 0 (by decide)
      {chainQ 1, chainQ 3} (by decide) (s (chainQ 1) + s (chainQ 3))
      (by rw [Finset.sum_pair (by decide)]; simp [pSign])
  · have key : ∀ a b c d : Fin 2, a + (c + d + 1) + (b + d) = a + b + c + 1 := by decide
    rw [byproduct_chain, byprodS, ← op1_mul, ← op1_mul, op1_smul]
    congr 1
    rw [hcU, key]

end

end QCertBench.CLUSTERGATES
