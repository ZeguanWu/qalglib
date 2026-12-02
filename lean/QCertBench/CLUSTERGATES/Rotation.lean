import QCertBench.CLUSTERGATES.RotAlg

/-!
# CLUSTERGATES: the general rotation gadget (RBB03 Procedure 2; route of `ITEM.md` R12)

A direct derivation on the five-qubit chain, branch by branch (no item GADGETTHM Theorem 1; the
source's route through §II D is not available in the library's order, `ITEM.md` R12):

* **The output in coordinates** (`rot_formula`): `gadgetOut` is a sum over the labels of the chain.
  The entangler is `(−1)^{y_1y_2 + y_2y_3 + y_3y_4 + y_4y_5}`, each projector `|b⟩⟨b|` of a measured
  qubit gives `b(x_j) \bar b(y_j)`, and the input is read in on qubit `1`. Summing qubit by qubit gives
  `μ(x) · (T_4 T_3 T_2 T_1 ψ)(x_5)`, `T_j` of `QCertBench.CLUSTERGATES.RotAlg`.
* **The chain identity** (`chain_identity`) turns `T_4 T_3 T_2 T_1` into
  `κ σ_x^{s_2+s_4} σ_z^{s_1+s_3} U_Rot[ξ, η, ζ]`, Eqs. (29)–(30).
* **Every outcome occurs and the factor never vanishes**: each `b(x_j)` is `1` or a phase, so no
  hypothesis `P^{(C_M)}|φ⟩ ≠ 0` is needed (issue MBU-1); the output is nonzero for a nonzero input
  because `U_{Σ,Rot} U_Rot` is unitary.

`chainQ k` is the printed qubit `k + 1`.
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GADGETTHM QCertBench.CLUSTER

noncomputable section

/-! ## Labels of the chain -/

/-- The label of the chain with the values `y_0, …, y_4` on the qubits `1, …, 5`. -/
def chainLab (y0 y1 y2 y3 y4 : Fin 2) : VQubits chain5 := fun a =>
  if a = chainQ 0 then y0 else if a = chainQ 1 then y1 else if a = chainQ 2 then y2
  else if a = chainQ 3 then y3 else y4

lemma chainLab_0 (y0 y1 y2 y3 y4 : Fin 2) : chainLab y0 y1 y2 y3 y4 (chainQ 0) = y0 := by
  revert y0 y1 y2 y3 y4; decide +kernel

lemma chainLab_1 (y0 y1 y2 y3 y4 : Fin 2) : chainLab y0 y1 y2 y3 y4 (chainQ 1) = y1 := by
  revert y0 y1 y2 y3 y4; decide +kernel

lemma chainLab_2 (y0 y1 y2 y3 y4 : Fin 2) : chainLab y0 y1 y2 y3 y4 (chainQ 2) = y2 := by
  revert y0 y1 y2 y3 y4; decide +kernel

lemma chainLab_3 (y0 y1 y2 y3 y4 : Fin 2) : chainLab y0 y1 y2 y3 y4 (chainQ 3) = y3 := by
  revert y0 y1 y2 y3 y4; decide +kernel

lemma chainLab_4 (y0 y1 y2 y3 y4 : Fin 2) : chainLab y0 y1 y2 y3 y4 (chainQ 4) = y4 := by
  revert y0 y1 y2 y3 y4; decide +kernel

lemma chainQ_cases (a : chain5) :
    a = chainQ 0 ∨ a = chainQ 1 ∨ a = chainQ 2 ∨ a = chainQ 3 ∨ a = chainQ 4 := by
  revert a; decide +kernel

/-- The labels of the chain as five bits. -/
def chainLabEquiv : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ VQubits chain5 where
  toFun p := chainLab p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  invFun y := (y (chainQ 0), y (chainQ 1), y (chainQ 2), y (chainQ 3), y (chainQ 4))
  left_inv p := by
    obtain ⟨a, b, c, d, e⟩ := p
    simp only [chainLab_0, chainLab_1, chainLab_2, chainLab_3, chainLab_4]
  right_inv y := by
    funext a
    rcases chainQ_cases a with rfl | rfl | rfl | rfl | rfl <;>
      simp only [chainLab_0, chainLab_1, chainLab_2, chainLab_3, chainLab_4]

lemma sum_chainLab (F : VQubits chain5 → ℂ) :
    ∑ y, F y = ∑ y0, ∑ y1, ∑ y2, ∑ y3, ∑ y4, F (chainLab y0 y1 y2 y3 y4) := by
  rw [← chainLabEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, chainLabEquiv, Equiv.coe_fn_mk]

lemma prod_chainQ (g : chain5 → ℂ) :
    ∏ a, g a = g (chainQ 0) * g (chainQ 1) * g (chainQ 2) * g (chainQ 3) * g (chainQ 4) := by
  have hb : Function.Bijective chainQ := by
    refine ⟨?_, ?_⟩
    · unfold Function.Injective; decide +kernel
    · unfold Function.Surjective; decide +kernel
  rw [← Fintype.prod_bijective chainQ hb (fun k => g (chainQ k)) g (fun _ => rfl),
    Fin.prod_univ_five]

lemma chain_edges : (clusterGraph chain5).edgeFinset =
    {s(chainQ 0, chainQ 1), s(chainQ 1, chainQ 2), s(chainQ 2, chainQ 3), s(chainQ 3, chainQ 4)} := by
  decide +kernel

lemma inpLab_chainLab (y0 y1 y2 y3 y4 : Fin 2) : gChain.inpLab (chainLab y0 y1 y2 y3 y4) = ![y0] := by
  funext i
  fin_cases i
  exact chainLab_0 y0 y1 y2 y3 y4

/-! ## The measured qubits -/

lemma blochOp_xyDir_eq (φ : ℝ) :
    blochOp (xyDir φ) = ((Real.cos φ : ℝ) : ℂ) • pauliXMat + ((Real.sin φ : ℝ) : ℂ) • pauliYMat := by
  simp [blochOp, xyDir]

lemma xyDir_zero_eq : xyDir 0 = xDir := by
  ext i
  fin_cases i <;> simp [xyDir, xDir]

/-- **The projector of the outcome `s` of `𝓑(φ)`** is `|b⟩⟨b| = b(x) \bar b(y) / 2`. -/
lemma blochProj_xyDir_apply (φ : ℝ) (s x y : Fin 2) :
    blochProj (xyDir φ) s x y = (1 / 2 : ℂ) * (rotB φ s x * rotCB φ s y) := by
  have hP : Complex.exp ((φ : ℂ) * Complex.I) =
      ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hM : Complex.exp (-(φ : ℂ) * Complex.I) =
      ((Real.cos φ : ℝ) : ℂ) - ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  have hPM : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have hσ := neg_one_pow_mul_self s
  rw [blochProj, blochOp_xyDir_eq]
  unfold rotB rotCB
  generalize Complex.exp ((φ : ℂ) * Complex.I) = P at hP hPM ⊢
  generalize Complex.exp (-(φ : ℂ) * Complex.I) = M at hM hPM ⊢
  generalize (-1 : ℂ) ^ (s : ℕ) = σ at hσ ⊢
  generalize ((Real.cos φ : ℝ) : ℂ) = c at hP hM ⊢
  generalize ((Real.sin φ : ℝ) : ℂ) = t at hP hM ⊢
  fin_cases x <;> fin_cases y <;> simp [pauliXMat, pauliYMat] <;> grind

lemma blochProj_xDir_apply (s x y : Fin 2) :
    blochProj xDir s x y = (1 / 2 : ℂ) * (rotB 0 s x * rotCB 0 s y) := by
  rw [← xyDir_zero_eq]
  exact blochProj_xyDir_apply 0 s x y

lemma rRot_q1 (ξ η ζ : ℝ) (s : chain5 → Fin 2) :
    rRot ξ η ζ s (chainQ 1) = xyDir (-ξ * (-1) ^ ((s (chainQ 0) : Fin 2) : ℕ)) := by
  unfold rRot
  exact ite_of_pos rfl

lemma rRot_q2 (ξ η ζ : ℝ) (s : chain5 → Fin 2) :
    rRot ξ η ζ s (chainQ 2) = xyDir (-η * (-1) ^ ((s (chainQ 1) : Fin 2) : ℕ)) := by
  unfold rRot
  exact (ite_of_neg (by decide)).trans (ite_of_pos rfl)

lemma rRot_q3 (ξ η ζ : ℝ) (s : chain5 → Fin 2) :
    rRot ξ η ζ s (chainQ 3) =
      xyDir (-ζ * (-1) ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ)) := by
  unfold rRot
  exact (ite_of_neg (by decide)).trans ((ite_of_neg (by decide)).trans (ite_of_pos rfl))

/-! ## The output in coordinates -/

/-- An entry of `P^{(C_I)} P^{(C_M)} S^{(C)}` on the chain. -/
lemma rot_entry (ξ η ζ : ℝ) (s : chain5 → Fin 2) (x y : VQubits chain5) :
    (measProj gChain.CI (fun _ => xDir) s * measProj gChain.CM (rRot ξ η ζ s) s *
        entangler chain5) x y =
      (if x (chainQ 4) = y (chainQ 4) then 1 else 0) *
        (blochProj xDir (s (chainQ 0)) (x (chainQ 0)) (y (chainQ 0)) *
          blochProj (xyDir (-ξ * (-1) ^ ((s (chainQ 0) : Fin 2) : ℕ))) (s (chainQ 1))
            (x (chainQ 1)) (y (chainQ 1)) *
          blochProj (xyDir (-η * (-1) ^ ((s (chainQ 1) : Fin 2) : ℕ))) (s (chainQ 2))
            (x (chainQ 2)) (y (chainQ 2)) *
          blochProj (xyDir (-ζ * (-1) ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ))) (s (chainQ 3))
            (x (chainQ 3)) (y (chainQ 3)) *
          (czSign (chainQ 0) (chainQ 1) y * czSign (chainQ 1) (chainQ 2) y *
            czSign (chainQ 2) (chainQ 3) y * czSign (chainQ 3) (chainQ 4) y)) := by
  have hI0 : chainQ 0 ∈ gChain.CI := by decide +kernel
  have hI1 : chainQ 1 ∉ gChain.CI := by decide +kernel
  have hI2 : chainQ 2 ∉ gChain.CI := by decide +kernel
  have hI3 : chainQ 3 ∉ gChain.CI := by decide +kernel
  have hI4 : chainQ 4 ∉ gChain.CI := by decide +kernel
  have hM0 : chainQ 0 ∉ gChain.CM := by decide +kernel
  have hM1 : chainQ 1 ∈ gChain.CM := by decide +kernel
  have hM2 : chainQ 2 ∈ gChain.CM := by decide +kernel
  have hM3 : chainQ 3 ∈ gChain.CM := by decide +kernel
  have hM4 : chainQ 4 ∉ gChain.CM := by decide +kernel
  have hn1 : s(chainQ 0, chainQ 1) ∉
      ({s(chainQ 1, chainQ 2), s(chainQ 2, chainQ 3), s(chainQ 3, chainQ 4)} :
        Finset (Sym2 chain5)) := by decide +kernel
  have hn2 : s(chainQ 1, chainQ 2) ∉
      ({s(chainQ 2, chainQ 3), s(chainQ 3, chainQ 4)} : Finset (Sym2 chain5)) := by decide +kernel
  have hn3 : s(chainQ 2, chainQ 3) ∉ ({s(chainQ 3, chainQ 4)} : Finset (Sym2 chain5)) := by
    decide +kernel
  rw [entangler_eq_czProd, czProd_eq_diag]
  simp only [Matrix.mul_diagonal]
  rw [chain_edges, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
    Finset.prod_singleton, GADGETTHM.measProj, GADGETTHM.measProj, siteProd_mul]
  simp only [siteProd_apply, prod_chainQ]
  rw [ite_of_pos hI0, ite_of_neg hM0, ite_of_neg hI1, ite_of_pos hM1, ite_of_neg hI2, ite_of_pos hM2,
    ite_of_neg hI3, ite_of_pos hM3, ite_of_neg hI4, ite_of_neg hM4, rRot_q1, rRot_q2, rRot_q3]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.one_apply, edgeSign, Sym2.lift_mk]
  ring

lemma sum_delta (a : Fin 2) (f : Fin 2 → ℂ) : ∑ b, (if a = b then (1 : ℂ) else 0) * f b = f a := by
  fin_cases a <;> simp

lemma chain_sum (T1 T2 T3 T4 : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (z : Fin 2) :
    ((T4 * T3 * T2 * T1) *ᵥ v) z =
      ∑ y0, ∑ y1, ∑ y2, ∑ y3, T4 z y3 * T3 y3 y2 * T2 y2 y1 * T1 y1 y0 * v y0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **The output of Procedure 2 in coordinates**:
`|Ψ_out⟩(x) = 2^{−2} 2^{−4} ∏_{j≤4} b_j(x_j) · (T_4 T_3 T_2 T_1 ψ_in)(x_5)`. -/
lemma rot_formula (ξ η ζ : ℝ) (s : chain5 → Fin 2) (ψ : State 1) (x : VQubits chain5) :
    gadgetOut chain5 gChain (rRot ξ η ζ s) s ψ x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (Fintype.card chain5 - 1) * ((1 / 2 : ℂ) ^ 4 *
        (rotB 0 (s (chainQ 0)) (x (chainQ 0)) *
          rotB (-ξ * (-1) ^ ((s (chainQ 0) : Fin 2) : ℕ)) (s (chainQ 1)) (x (chainQ 1)) *
          rotB (-η * (-1) ^ ((s (chainQ 1) : Fin 2) : ℕ)) (s (chainQ 2)) (x (chainQ 2)) *
          rotB (-ζ * (-1) ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ)) (s (chainQ 3))
            (x (chainQ 3)))) *
      ((rotT (-ζ * (-1) ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ)) (s (chainQ 3)) *
          rotT (-η * (-1) ^ ((s (chainQ 1) : Fin 2) : ℕ)) (s (chainQ 2)) *
          rotT (-ξ * (-1) ^ ((s (chainQ 0) : Fin 2) : ℕ)) (s (chainQ 1)) *
          rotT 0 (s (chainQ 0))) *ᵥ fun b => ψ ![b]) (x (chainQ 4)) := by
  rw [gadgetOut, vact_apply, sum_chainLab, chain_sum]
  simp only [rot_entry, GateCluster.readIn_apply, chainLab_0, chainLab_1, chainLab_2, chainLab_3,
    chainLab_4, inpLab_chainLab, czSign]
  simp only [mul_assoc, sum_delta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
    Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun y3 _ => ?_
  simp only [rotT_apply, blochProj_xyDir_apply, blochProj_xDir_apply]
  ring

/-! ## Unitarity of the realized operator -/

lemma pauliX_mem : pauliXMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mem : pauliZMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma uRot_byprod_mem (ξ η ζ : ℝ) (s : chain5 → Fin 2) :
    byprodRot s * op1 (uRot ξ η ζ) ∈ unitaryGroup (Qubits 1) ℂ := by
  have hux : ∀ α, uxMat α ∈ unitaryGroup (Fin 2) ℂ := fun α => by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    exact uxMat_mul_conjTranspose α
  have huz : ∀ α, uzMat α ∈ unitaryGroup (Fin 2) ℂ := fun α => by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    exact uzMat_mul_conjTranspose α
  have hA : pauliXMat ^ ((s (chainQ 1) + s (chainQ 3) : Fin 2) : ℕ) *
      pauliZMat ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ) * uRot ξ η ζ ∈
        unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.pow_mem _ pauliX_mem _)
      (Submonoid.pow_mem _ pauliZ_mem _))
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (hux ζ) (huz η)) (hux ξ))
  rw [byprodRot, ← op1_mul]
  refine op1_mem_unitaryGroup ?_
  rw [← star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.1 hA

lemma act_op1_vec (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State 1) (w : Qubits 1) :
    act (op1 A) ψ w = (A *ᵥ fun b => ψ ![b]) (w 0) := by
  rw [act_apply, ← qubit1Equiv.sum_comp]
  simp only [qubit1Equiv_apply, Matrix.mulVec, dotProduct]
  rfl

lemma rotB_ne_zero (φ : ℝ) (s x : Fin 2) : rotB φ s x ≠ 0 := by
  unfold rotB
  split_ifs
  · exact one_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

/-! ## The gadget -/

lemma chainQ0_notCO : chainQ 0 ∉ gChain.CO := by decide +kernel
lemma chainQ1_notCO : chainQ 1 ∉ gChain.CO := by decide +kernel
lemma chainQ2_notCO : chainQ 2 ∉ gChain.CO := by decide +kernel
lemma chainQ3_notCO : chainQ 3 ∉ gChain.CO := by decide +kernel

/-- The factor `μ` of the rotation gadget on the branch `s`: `2^{−2} 2^{−4} ∏_{j≤4} b_j(x_j) κ`. -/
def rotMu (ξ η ζ : ℝ) (s : chain5 → Fin 2) (κ : ℂ) (y : {a // a ∉ gChain.CO} → Fin 2) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (Fintype.card chain5 - 1) * ((1 / 2 : ℂ) ^ 4 *
    (rotB 0 (s (chainQ 0)) (y ⟨chainQ 0, chainQ0_notCO⟩) *
      rotB (-ξ * (-1) ^ ((s (chainQ 0) : Fin 2) : ℕ)) (s (chainQ 1)) (y ⟨chainQ 1, chainQ1_notCO⟩) *
      rotB (-η * (-1) ^ ((s (chainQ 1) : Fin 2) : ℕ)) (s (chainQ 2)) (y ⟨chainQ 2, chainQ2_notCO⟩) *
      rotB (-ζ * (-1) ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ)) (s (chainQ 3))
        (y ⟨chainQ 3, chainQ3_notCO⟩))) * κ

lemma rotMu_ne_zero (ξ η ζ : ℝ) (s : chain5 → Fin 2) (κ : ℂ) (hκ : κ ≠ 0)
    (y : {a // a ∉ gChain.CO} → Fin 2) : rotMu ξ η ζ s κ y ≠ 0 := by
  have hc0 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (Fintype.card chain5 - 1) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))))
  unfold rotMu
  exact mul_ne_zero (mul_ne_zero hc0 (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (rotB_ne_zero _ _ _) (rotB_ne_zero _ _ _)) (rotB_ne_zero _ _ _))
      (rotB_ne_zero _ _ _)))) hκ

/-- **The output of the rotation gadget** on the branch `s`, given the chain identity. -/
lemma rot_out (ξ η ζ : ℝ) (s : chain5 → Fin 2) (κ : ℂ)
    (hT : rotT (-ζ * (-1) ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ)) (s (chainQ 3)) *
        rotT (-η * (-1) ^ ((s (chainQ 1) : Fin 2) : ℕ)) (s (chainQ 2)) *
        rotT (-ξ * (-1) ^ ((s (chainQ 0) : Fin 2) : ℕ)) (s (chainQ 1)) * rotT 0 (s (chainQ 0)) =
      κ • (pauliXMat ^ ((s (chainQ 1) + s (chainQ 3) : Fin 2) : ℕ) *
        pauliZMat ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ) * uRot ξ η ζ))
    (ψ : State 1) (x : VQubits chain5) :
    gadgetOut chain5 gChain (rRot ξ η ζ s) s ψ x =
      rotMu ξ η ζ s κ (fun a => x a.1) *
        act (byprodRot s * op1 (uRot ξ η ζ)) ψ (fun i => x (gChain.out i)) := by
  have hw : gChain.out 0 = chainQ 4 := rfl
  rw [rot_formula, hT, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, byprodRot, ← op1_mul,
    act_op1_vec, hw]
  unfold rotMu
  ring

/-- **The general rotation gadget** (RBB03 Procedure 2, Eqs. (28)–(30)), for all Euler angles and on
every branch, by the direct derivation of `ITEM.md` R12. -/
theorem rotationGadget : RotationGadget := by
  intro ξ η ζ s
  obtain ⟨κ, hκ, hT⟩ := chain_identity ξ η ζ (s (chainQ 0)) (s (chainQ 1)) (s (chainQ 2))
    (s (chainQ 3))
  have hμ := rotMu_ne_zero ξ η ζ s κ hκ
  have hB := uRot_byprod_mem ξ η ζ s
  have hout := rot_out ξ η ζ s κ hT
  refine ⟨rotMu ξ η ζ s κ, fun h => hμ (fun _ => 0) (congrFun h _), hout, fun ψ hψ0 hzero => ?_⟩
  have hTψ : act (byprodRot s * op1 (uRot ξ η ζ)) ψ ≠ 0 := fun h =>
    hψ0 (by rw [← act_conjTranspose_act hB ψ, h, map_zero])
  obtain ⟨w, hw⟩ : ∃ w, act (byprodRot s * op1 (uRot ξ η ζ)) ψ w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hTψ (by ext w; exact hc w)
  have hx := hout ψ (gChain.combine w (fun _ => 0))
  have hr : (fun a : {a // a ∉ gChain.CO} => gChain.combine w (fun _ => 0) a.1) = fun _ => 0 :=
    gChain.restLab_combine w _
  have hl : (fun i => gChain.combine w (fun _ => 0) (gChain.out i)) = w :=
    gChain.outLab_combine w _
  rw [hr, hl, hzero] at hx
  exact mul_ne_zero (hμ _) hw (by simpa using hx.symm)

end

end QCertBench.CLUSTERGATES
