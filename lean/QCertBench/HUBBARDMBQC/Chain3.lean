import QCertBench.HUBBARDMBQC.Statement
import QCertBench.KITAEVGEN.Main

/-!
# HUBBARDMBQC: the chain of three qubits

The boxes `ψ̄^{±4}` of Fig. S5 (columns 21–23 of rows 1, 3, 5, 7) are chains of three qubits: the input
`(21, r)` measured along `x̂`, `(22, r)` in the `x`–`y` plane, the output `(23, r)`. RBB03's chain rule (the
computation of item CLUSTERGATES' `Rotation.lean`, with two measured qubits) gives
`X^{s_2} Z^{s_1} R_x(ξ)` when `(22, r)` is measured at `−ξ(−1)^{s_1}` (`chain3_realizes`), a local
derivation. `c3Q k` is the qubit `k + 1` of the chain.
-/

namespace QCertBench.HUBBARDMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GADGETTHM QCertBench.CLUSTER QCertBench.CLUSTERGATES QCertBench.CLUSTER2DUNIV
  QCertBench.EXACTUNIV QCertBench.CLUSTERLAYOUT QCertBench.KITAEVMBQC

noncomputable section

/-- The sites `1, 2, 3` of `ℤ`. -/
def chain3 : Finset (Site 1) :=
  {![1], ![2], ![3]}

/-- Qubit `k + 1` of the chain. -/
def c3Q (k : Fin 3) : chain3 :=
  ⟨![(k : ℤ) + 1], by fin_cases k <;> decide⟩

/-- The gate cluster of the chain: input qubit `1`, output qubit `3`. -/
def g3c : GateCluster chain3 1 :=
  ⟨site (c3Q 0), site (c3Q 2), fun _ _ h => by
    have := congrArg (fun a : chain3 => (a : Site 1) 0) h
    simp [site, c3Q] at this⟩

/-- The directions: qubit `2` in `𝓑(−ξ(−1)^{s_1})`, the others along `x̂` (the input, by `gadgetOut`). -/
def r3c (ξ : ℝ) (s : chain3 → Fin 2) (a : chain3) : EuclideanSpace ℝ (Fin 3) :=
  if a = c3Q 1 then xyDir (-ξ * (-1) ^ ((s (c3Q 0) : Fin 2) : ℕ)) else xDir

/-! ## Labels of the chain -/

/-- The label with the values `y_0, y_1, y_2` on the qubits `1, 2, 3`. -/
def c3Lab (y0 y1 y2 : Fin 2) : VQubits chain3 := fun a =>
  if a = c3Q 0 then y0 else if a = c3Q 1 then y1 else y2

lemma c3Lab_0 (y0 y1 y2 : Fin 2) : c3Lab y0 y1 y2 (c3Q 0) = y0 := by
  revert y0 y1 y2; decide +kernel

lemma c3Lab_1 (y0 y1 y2 : Fin 2) : c3Lab y0 y1 y2 (c3Q 1) = y1 := by
  revert y0 y1 y2; decide +kernel

lemma c3Lab_2 (y0 y1 y2 : Fin 2) : c3Lab y0 y1 y2 (c3Q 2) = y2 := by
  revert y0 y1 y2; decide +kernel

lemma c3Q_cases (a : chain3) : a = c3Q 0 ∨ a = c3Q 1 ∨ a = c3Q 2 := by
  revert a; decide +kernel

/-- The labels of the chain as three bits. -/
def c3LabEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ VQubits chain3 where
  toFun p := c3Lab p.1 p.2.1 p.2.2
  invFun y := (y (c3Q 0), y (c3Q 1), y (c3Q 2))
  left_inv p := by
    obtain ⟨a, b, c⟩ := p
    simp only [c3Lab_0, c3Lab_1, c3Lab_2]
  right_inv y := by
    funext a
    rcases c3Q_cases a with rfl | rfl | rfl <;> simp only [c3Lab_0, c3Lab_1, c3Lab_2]

lemma sum_c3Lab (F : VQubits chain3 → ℂ) : ∑ y, F y = ∑ y0, ∑ y1, ∑ y2, F (c3Lab y0 y1 y2) := by
  rw [← c3LabEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, c3LabEquiv, Equiv.coe_fn_mk]

lemma prod_c3Q (g : chain3 → ℂ) : ∏ a, g a = g (c3Q 0) * g (c3Q 1) * g (c3Q 2) := by
  have hb : Function.Bijective c3Q := by
    refine ⟨?_, ?_⟩
    · unfold Function.Injective; decide +kernel
    · unfold Function.Surjective; decide +kernel
  rw [← Fintype.prod_bijective c3Q hb (fun k => g (c3Q k)) g (fun _ => rfl), Fin.prod_univ_three]

lemma c3_edges : (clusterGraph chain3).edgeFinset = {s(c3Q 0, c3Q 1), s(c3Q 1, c3Q 2)} := by
  decide +kernel

lemma inpLab_c3Lab (y0 y1 y2 : Fin 2) : g3c.inpLab (c3Lab y0 y1 y2) = ![y0] := by
  funext i
  fin_cases i
  exact c3Lab_0 y0 y1 y2

/-! ## The output in coordinates -/

lemma r3c_q1 (ξ : ℝ) (s : chain3 → Fin 2) :
    r3c ξ s (c3Q 1) = xyDir (-ξ * (-1) ^ ((s (c3Q 0) : Fin 2) : ℕ)) := by
  unfold r3c
  exact ite_of_pos rfl

/-- An entry of `P^{(C_I)} P^{(C_M)} S^{(C)}` on the chain. -/
lemma c3_entry (ξ : ℝ) (s : chain3 → Fin 2) (x y : VQubits chain3) :
    (measProj g3c.CI (fun _ => xDir) s * measProj g3c.CM (r3c ξ s) s * entangler chain3) x y =
      (if x (c3Q 2) = y (c3Q 2) then 1 else 0) *
        (blochProj xDir (s (c3Q 0)) (x (c3Q 0)) (y (c3Q 0)) *
          blochProj (xyDir (-ξ * (-1) ^ ((s (c3Q 0) : Fin 2) : ℕ))) (s (c3Q 1))
            (x (c3Q 1)) (y (c3Q 1)) *
          (czSign (c3Q 0) (c3Q 1) y * czSign (c3Q 1) (c3Q 2) y)) := by
  have hI0 : c3Q 0 ∈ g3c.CI := by decide +kernel
  have hI1 : c3Q 1 ∉ g3c.CI := by decide +kernel
  have hI2 : c3Q 2 ∉ g3c.CI := by decide +kernel
  have hM0 : c3Q 0 ∉ g3c.CM := by decide +kernel
  have hM1 : c3Q 1 ∈ g3c.CM := by decide +kernel
  have hM2 : c3Q 2 ∉ g3c.CM := by decide +kernel
  have hn1 : s(c3Q 0, c3Q 1) ∉ ({s(c3Q 1, c3Q 2)} : Finset (Sym2 chain3)) := by decide +kernel
  rw [entangler_eq_czProd, czProd_eq_diag]
  simp only [Matrix.mul_diagonal]
  rw [c3_edges, Finset.prod_insert hn1, Finset.prod_singleton, GADGETTHM.measProj,
    GADGETTHM.measProj, siteProd_mul]
  simp only [siteProd_apply, prod_c3Q]
  rw [ite_of_pos hI0, ite_of_neg hM0, ite_of_neg hI1, ite_of_pos hM1, ite_of_neg hI2, ite_of_neg hM2,
    r3c_q1]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.one_apply, edgeSign, Sym2.lift_mk]
  ring

lemma c3_sum (T1 T2 : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (z : Fin 2) :
    ((T2 * T1) *ᵥ v) z = ∑ y0, ∑ y1, T2 z y1 * T1 y1 y0 * v y0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **The output of the chain in coordinates**: `2^{−1} 2^{−2} b_1(x_1) b_2(x_2) (T_2 T_1 ψ)(x_3)`. -/
lemma c3_formula (ξ : ℝ) (s : chain3 → Fin 2) (ψ : State 1) (x : VQubits chain3) :
    gadgetOut chain3 g3c (r3c ξ s) s ψ x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (Fintype.card chain3 - 1) * ((1 / 2 : ℂ) ^ 2 *
        (rotB 0 (s (c3Q 0)) (x (c3Q 0)) *
          rotB (-ξ * (-1) ^ ((s (c3Q 0) : Fin 2) : ℕ)) (s (c3Q 1)) (x (c3Q 1)))) *
      ((rotT (-ξ * (-1) ^ ((s (c3Q 0) : Fin 2) : ℕ)) (s (c3Q 1)) * rotT 0 (s (c3Q 0))) *ᵥ
        fun b => ψ ![b]) (x (c3Q 2)) := by
  rw [gadgetOut, vact_apply, sum_c3Lab, c3_sum]
  simp only [c3_entry, GateCluster.readIn_apply, c3Lab_0, c3Lab_1, c3Lab_2, inpLab_c3Lab, czSign]
  simp only [mul_assoc, sum_delta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ => ?_
  simp only [rotT_apply, blochProj_xyDir_apply, blochProj_xDir_apply]
  ring

/-- **The chain identity for two measured qubits**: `T_2 T_1 = κ · σ_x^{b} σ_z^{a} U_x[ξ]`. -/
lemma c3_identity (ξ : ℝ) (a b : Fin 2) : ∃ κ : ℂ, κ ≠ 0 ∧
    rotT (-ξ * (-1) ^ (a : ℕ)) b * rotT 0 a =
      κ • (pauliXMat ^ (b : ℕ) * pauliZMat ^ (a : ℕ) * uxMat ξ) := by
  obtain ⟨k2, hk2, h2⟩ := rotT_eq (-ξ * (-1) ^ (a : ℕ)) b
  obtain ⟨k1, hk1, h1⟩ := rotT_eq 0 a
  have e2 : (-1 : ℝ) ^ (a : ℕ) * -(-ξ * (-1) ^ (a : ℕ)) = ξ := by
    fin_cases a <;> norm_num
  refine ⟨k2 * k1, mul_ne_zero hk2 hk1, ?_⟩
  rw [h2, h1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  simp only [had_zpow, had_xpow, uz_xpow, had_uz_had]
  rw [e2, neg_zero, uzMat_zero, Matrix.mul_one, mul_comm k1 k2]

lemma c3Q0_notCO : c3Q 0 ∉ g3c.CO := by decide +kernel
lemma c3Q1_notCO : c3Q 1 ∉ g3c.CO := by decide +kernel

/-- **The chain of three qubits** (RBB03's chain rule): for every `ξ` and every outcome string, it
realizes `σ_z^{s_1} σ_x^{s_2} R_x(ξ)` (CLUSTER2DUNIV's `Realizes`). -/
theorem chain3Gadget (ξ : ℝ) (s : chain3 → Fin 2) :
    Realizes chain3 g3c (r3c ξ s) s
      (op1 (pauliZMat ^ ((s (c3Q 0) : Fin 2) : ℕ) * pauliXMat ^ ((s (c3Q 1) : Fin 2) : ℕ) * rxMat ξ)) := by
  obtain ⟨κ, hκ, hT⟩ := c3_identity ξ (s (c3Q 0)) (s (c3Q 1))
  have hzx := zx_comm (s (c3Q 0)) (s (c3Q 1))
  set σ : ℂ := (-1 : ℂ) ^ (((s (c3Q 1)) * (s (c3Q 0)) : Fin 2) : ℕ)
  have hσ : σ * σ = 1 := GADGETTHM.neg_one_pow_mul_self _
  have hσ0 : σ ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc0 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (Fintype.card chain3 - 1) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))))
  refine ⟨fun y => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (Fintype.card chain3 - 1) * ((1 / 2 : ℂ) ^ 2 *
      (rotB 0 (s (c3Q 0)) (y ⟨c3Q 0, c3Q0_notCO⟩) *
        rotB (-ξ * (-1) ^ ((s (c3Q 0) : Fin 2) : ℕ)) (s (c3Q 1)) (y ⟨c3Q 1, c3Q1_notCO⟩))) * (κ * σ),
    fun h => ?_, fun ψ x => ?_⟩
  · have hy := congrFun h fun _ => 0
    simp only [Pi.zero_apply] at hy
    exact mul_ne_zero (mul_ne_zero hc0 (mul_ne_zero (by norm_num)
      (mul_ne_zero (rotB_ne_zero _ _ _) (rotB_ne_zero _ _ _)))) (mul_ne_zero hκ hσ0) hy
  · have hw : g3c.out 0 = c3Q 2 := rfl
    have hop : pauliXMat ^ ((s (c3Q 1) : Fin 2) : ℕ) * pauliZMat ^ ((s (c3Q 0) : Fin 2) : ℕ) * uxMat ξ =
        σ • (pauliZMat ^ ((s (c3Q 0) : Fin 2) : ℕ) * pauliXMat ^ ((s (c3Q 1) : Fin 2) : ℕ) * rxMat ξ) := by
      rw [hzx, smul_mul_assoc, smul_smul, hσ, one_smul]
      rfl
    rw [c3_formula, hT, hop, smul_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, act_op1_vec, hw]
    ring

end

end QCertBench.HUBBARDMBQC
