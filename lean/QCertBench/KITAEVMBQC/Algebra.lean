import QCertBench.KITAEVMBQC.Statement
import QCertBench.JORDANWIGNER.Main
import QCertBench.DENSITY.Basic

/-!
# KITAEVMBQC: operator algebra

Local derivation steps for item KITAEVMBQC:
* one-qubit Paulis `Z^a X^b` (`pz`): products, and how they pass through `R_x`, `R_z` and the Euler
  rotation (`euler_pz`: the angles of a leg adapted to a byproduct before it);
* two-qubit tensor products `A ⊗ B` (`pp`): products, `kron`, `onWire`, `uSigma`, SWAP, and how `R_zz`
  passes a Pauli tensor product (`rzz_pp`: the sign of its angle flips with the `X` exponents);
* the claims `MBQCForm` (Eq. (S32)) and `TrotterProduct`.
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN

noncomputable section

/-! ## Signs -/

lemma psign_add (a b : Fin 2) : psign (a + b) = psign a * psign b := by
  fin_cases a <;> fin_cases b <;> norm_num [psign]

lemma psign_mul_self (a : Fin 2) : psign a * psign a = 1 := by
  fin_cases a <;> norm_num [psign]

lemma psign_ne_zero (a : Fin 2) : psign a ≠ 0 := by
  fin_cases a <;> norm_num [psign]

lemma neg_one_pow_fin (a : Fin 2) : (-1 : ℝ) ^ (a : ℕ) = psign a :=
  rfl

/-! ## One-qubit Paulis -/

/-- `Z^a X^b` on one qubit. -/
def pz (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat ^ (a : ℕ) * pauliXMat ^ (b : ℕ)

/-- `Z^a X^b Z^c X^d = (−1)^{bc} Z^{a+c} X^{b+d}`. -/
lemma pz_mul (a b c d : Fin 2) :
    pz a b * pz c d = ((-1 : ℂ) ^ ((b : ℕ) * (c : ℕ))) • pz (a + c) (b + d) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp [pz, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma pz_zero : pz 0 0 = 1 := by
  simp [pz]

lemma Z_mul_pz (a b : Fin 2) : pauliZMat * pz a b = ((-1 : ℂ) ^ (b : ℕ)) • (pz a b * pauliZMat) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pz, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma pz_conjTranspose_mul (a b : Fin 2) : (pz a b)ᴴ * pz a b = 1 := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pz, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ,
      Matrix.conjTranspose_apply]

lemma pz_mul_conjTranspose (a b : Fin 2) : pz a b * (pz a b)ᴴ = 1 := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pz, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ,
      Matrix.conjTranspose_apply]

lemma rx_Z (θ : ℝ) : rxMat θ * pauliZMat = pauliZMat * rxMat (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rxMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, neg_div, Real.cos_neg, Real.sin_neg]

lemma rx_X (θ : ℝ) : rxMat θ * pauliXMat = pauliXMat * rxMat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rxMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma rz_X (θ : ℝ) : rzMat θ * pauliXMat = pauliXMat * rzMat (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

lemma rz_Z (θ : ℝ) : rzMat θ * pauliZMat = pauliZMat * rzMat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rzMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `R_x((−1)^a θ) Z^a X^b = Z^a X^b R_x(θ)`. -/
lemma rx_pz (θ : ℝ) (a b : Fin 2) : rxMat (psign a * θ) * pz a b = pz a b * rxMat θ := by
  have hZ : rxMat (psign a * θ) * pauliZMat ^ (a : ℕ) = pauliZMat ^ (a : ℕ) * rxMat θ := by
    fin_cases a
    · simp [psign]
    · simpa [psign] using rx_Z (-θ)
  have hX : rxMat θ * pauliXMat ^ (b : ℕ) = pauliXMat ^ (b : ℕ) * rxMat θ := by
    fin_cases b
    · simp
    · simpa using rx_X θ
  rw [pz, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc, hX, ← Matrix.mul_assoc]

/-- `R_z((−1)^b θ) Z^a X^b = Z^a X^b R_z(θ)`. -/
lemma rz_pz (θ : ℝ) (a b : Fin 2) : rzMat (psign b * θ) * pz a b = pz a b * rzMat θ := by
  have hZ : ∀ φ : ℝ, rzMat φ * pauliZMat ^ (a : ℕ) = pauliZMat ^ (a : ℕ) * rzMat φ := by
    intro φ
    fin_cases a
    · simp
    · simpa using rz_Z φ
  have hX : rzMat (psign b * θ) * pauliXMat ^ (b : ℕ) = pauliXMat ^ (b : ℕ) * rzMat θ := by
    fin_cases b
    · simp [psign]
    · simpa [psign] using rz_X (-θ)
  rw [pz, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc, hX, ← Matrix.mul_assoc]

/-- **An Euler leg after a byproduct** (the adaptation of RBB03's angles, Eq. (S38)):
`U_rot((−1)^a ξ, (−1)^b η, (−1)^a ζ) Z^a X^b = Z^a X^b U_rot(ξ, η, ζ)`. -/
lemma euler_pz (ξ η ζ : ℝ) (a b : Fin 2) :
    eulerMat (psign a * ξ) (psign b * η) (psign a * ζ) * pz a b = pz a b * eulerMat ξ η ζ := by
  simp only [eulerMat, Matrix.mul_assoc]
  rw [rx_pz, ← Matrix.mul_assoc (rzMat _) (pz a b), rz_pz, Matrix.mul_assoc (pz a b),
    ← Matrix.mul_assoc (rxMat _) (pz a b), rx_pz, Matrix.mul_assoc]

/-! ## Two-qubit tensor products -/

/-- `A ⊗ B` on two qubits (item PAULI's `prodOp`). -/
def pp (A B : Matrix (Fin 2) (Fin 2) ℂ) : Op 2 :=
  prodOp ![A, B]

lemma pp_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : pp A B * pp C D = pp (A * C) (B * D) := by
  rw [pp, pp, prodOp_mul, pp]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma pp_one : pp 1 1 = 1 := by
  rw [pp, ← prodOp_one]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma pp_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) : pp (c • A) B = c • pp A B := by
  have h := prodOp_smul_factor (![c, 1] : Fin 2 → ℂ) ![A, B]
  rw [Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h
  rw [pp, pp, ← h]
  congr 1
  funext j
  fin_cases j <;> simp

lemma pp_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) : pp A (c • B) = c • pp A B := by
  have h := prodOp_smul_factor (![1, c] : Fin 2 → ℂ) ![A, B]
  rw [Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h
  rw [pp, pp, ← h]
  congr 1
  funext j
  fin_cases j <;> simp

lemma pp_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) : (pp A B)ᴴ = pp Aᴴ Bᴴ := by
  rw [pp, prodOp_conjTranspose, pp]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma kron_op1 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    QCertBench.DENSITY.kron (op1 A) (op1 B) = pp A B := by
  ext x y
  rw [QCertBench.DENSITY.kron, reindex_apply, submatrix_apply, kroneckerMap_apply]
  simp [pp, prodOp_apply, op1, Fin.prod_univ_two, Fin.appendEquiv]

lemma onWire_zero (A : Matrix (Fin 2) (Fin 2) ℂ) : onWire (0 : Fin 2) A = pp A 1 := by
  rw [onWire_eq_prodOp, pp]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma onWire_one (A : Matrix (Fin 2) (Fin 2) ℂ) : onWire (1 : Fin 2) A = pp 1 A := by
  rw [onWire_eq_prodOp, pp]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma uSigma_eq (e : Exps) : uSigma e = pp (pz (e.z 0) (e.x 0)) (pz (e.z 1) (e.x 1)) := by
  rw [uSigma, pp]
  change prodOp _ = _
  congr 1
  funext j
  fin_cases j <;> rfl

lemma uSigma_zero : uSigma 0 = 1 := by
  rw [uSigma_eq]
  exact (congrArg₂ pp pz_zero pz_zero).trans pp_one

lemma uSigma_conjTranspose_mul (e : Exps) : (uSigma e)ᴴ * uSigma e = 1 := by
  rw [uSigma_eq, pp_conjTranspose, pp_mul, pz_conjTranspose_mul, pz_conjTranspose_mul, pp_one]

lemma uSigma_mul_conjTranspose (e : Exps) : uSigma e * (uSigma e)ᴴ = 1 := by
  rw [uSigma_eq, pp_conjTranspose, pp_mul, pz_mul_conjTranspose, pz_mul_conjTranspose, pp_one]

lemma byprodOut₂_eq (s : sites₂ → Fin 2) :
    byprodOut₂ s = pp (pz (s (q2 1 3) + s (q2 2 2) + s (q2 3 1)) (s (q2 2 3) + s (q2 3 2) + s (q2 4 1)))
      (pz (s (q2 1 1) + s (q2 2 2) + s (q2 3 3)) (s (q2 2 1) + s (q2 3 2) + s (q2 4 3))) := by
  rw [byprodOut₂, pp]
  change prodOp _ = _
  congr 1
  funext j
  fin_cases j <;> rfl

/-! ## SWAP -/

lemma swap_mul_apply (A : Op 2) (x y : Qubits 2) : (swapMat * A) x y = A (swapLabel x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapLabel x)]
  · rw [swapMat_apply, ite_eq_left (swapLabel_swapLabel x).symm, one_mul]
  · intro z _ hz
    rw [swapMat_apply, ite_eq_right (fun h => hz (by rw [h, swapLabel_swapLabel])), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_swap_apply (A : Op 2) (x y : Qubits 2) : (A * swapMat) x y = A x (swapLabel y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapLabel y)]
  · rw [swapMat_apply, ite_eq_left rfl, mul_one]
  · intro z _ hz
    rw [swapMat_apply, ite_eq_right hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma swap_pp (A B : Matrix (Fin 2) (Fin 2) ℂ) : swapMat * pp A B = pp B A * swapMat := by
  ext x y
  rw [swap_mul_apply, mul_swap_apply]
  simp only [pp, prodOp_apply, Fin.prod_univ_two, swapLabel, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma swap_pp_swap (A B : Matrix (Fin 2) (Fin 2) ℂ) : swapMat * pp A B * swapMat = pp B A := by
  rw [swap_pp, Matrix.mul_assoc, swapMat_mul_self, Matrix.mul_one]

/-! ## `R_zz` -/

lemma pauliString_zz : pauliString (str2 (0 : Fin 2) 1 3 3) = pp pauliZMat pauliZMat := by
  rw [pauliString_eq, pp]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma rzz_eq (θ : ℝ) :
    rzz θ = (Real.cos (θ / 2) : ℂ) • (1 : Op 2) -
      (Complex.I * Real.sin (θ / 2)) • pp pauliZMat pauliZMat := by
  rw [rzz, pauliRot_closedForm, pauliString_zz]

/-- **`R_zz` after a Pauli tensor product**: `R_zz(θ) (P ⊗ Q) = (P ⊗ Q) R_zz((−1)^{b+d} θ)` for
`P = Z^a X^b`, `Q = Z^c X^d`. -/
lemma rzz_pp (θ : ℝ) (a b c d : Fin 2) :
    rzz θ * pp (pz a b) (pz c d) = pp (pz a b) (pz c d) * rzz (psign (b + d) * θ) := by
  have hZ : pp pauliZMat pauliZMat * pp (pz a b) (pz c d) =
      ((psign (b + d) : ℝ) : ℂ) • (pp (pz a b) (pz c d) * pp pauliZMat pauliZMat) := by
    rw [pp_mul, Z_mul_pz, Z_mul_pz, pp_smul_left, pp_smul_right, smul_smul, pp_mul, psign_add]
    simp [psign]
  rw [rzz_eq, rzz_eq, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hZ, smul_smul]
  have hs : ∀ k : Fin 2, psign k = 1 ∨ psign k = -1 := fun k => by
    fin_cases k <;> norm_num [psign]
  rcases hs (b + d) with h | h <;> rw [h]
  · simp
  · have hc : Real.cos (-1 * θ / 2) = Real.cos (θ / 2) := by
      rw [show -1 * θ / 2 = -(θ / 2) by ring, Real.cos_neg]
    have hsn : Real.sin (-1 * θ / 2) = -Real.sin (θ / 2) := by
      rw [show -1 * θ / 2 = -(θ / 2) by ring, Real.sin_neg]
    rw [hc, hsn]
    congr 1
    congr 1
    push_cast
    ring

lemma swap_rzz (θ : ℝ) : swapMat * rzz θ = rzz θ * swapMat := by
  simp only [rzz_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, smul_mul_assoc, swap_pp,
    Matrix.mul_one, Matrix.one_mul]

/-! ## Eq. (S32) and the Trotter product -/

lemma xxLayer_two (θ : ℝ) : xxLayer 2 θ = pauliRot (str2 (0 : Fin 2) 1 1 1) θ := by
  simp [xxLayer, List.finRange_succ]

lemma zLayer_two (θ : ℝ) : zLayer 2 θ = pp (rzMat θ) (rzMat θ) := by
  have h := oneQubitRotations 2
  simp [zLayer, List.finRange_succ, (h 0 θ).2.2, (h 1 θ).2.2, onWire_zero, onWire_one, pp_mul]

lemma ryMat_neg_eq : ryMat (Real.pi / 2) = rxMat (-αE) * rzMat (-βE) * rxMat (-γE) := by
  have h := congrArg Matrix.conjTranspose ry_euler
  rw [ryMat_conjTranspose, neg_neg, eulerMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    rxMat_conjTranspose, rxMat_conjTranspose, rzMat_conjTranspose] at h
  rw [h, αE, βE, γE, neg_neg, Matrix.mul_assoc]

/-- **Eq. (S32)**, as `(U⁻ ⊗ U⁻) R_zz(−2φ_M) (U⁺ ⊗ U⁺)`. -/
lemma trotterStep_two (w μ t : ℝ) (M : ℕ) :
    trotterStep 2 w μ t M =
      pp (eulerMat (-γE) (-βE) (-αE)) (eulerMat (-γE) (-βE) (-αE)) * rzz (-2 * phiM w t M) *
        pp (eulerMat αE βE (2 * gMu w μ * phiM w t M + γE))
          (eulerMat αE βE (2 * gMu w μ * phiM w t M + γE)) := by
  obtain ⟨hry, hxx⟩ := rxxIdentity
  have hx := hxx 2 0 1 (by decide) (-2 * phiM w t M)
  have hm := (eulerMerges (2 * gMu w μ * phiM w t M)).1
  have he : ryMat (-(Real.pi / 2)) * rzMat (-2 * gMu w μ * phiM w t M) =
      eulerMat αE βE (2 * gMu w μ * phiM w t M + γE) := by
    rw [hry, show -2 * gMu w μ * phiM w t M = -(2 * gMu w μ * phiM w t M) by ring, eulerMat, eulerMat,
      hm, αE, βE, γE]
  have hn : ryMat (-(-(Real.pi / 2))) = eulerMat (-γE) (-βE) (-αE) := by
    rw [neg_neg, ryMat_neg_eq, eulerMat]
  rw [trotterStep, xxLayer_two, zLayer_two, hx]
  simp only [Matrix.mul_assoc, onWire_zero, onWire_one]
  rw [pp_mul, pp_mul, ← Matrix.mul_assoc (pp _ 1), pp_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [he, hn]
  rfl

theorem mbqcForm : MBQCForm := by
  intro w μ t M
  have hL : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ,
      pp (x * y * z) (x * y * z) =
        onWire 0 x * onWire 0 y * onWire 0 z * onWire 1 x * onWire 1 y * onWire 1 z := by
    intro x y z
    simp only [onWire_zero, onWire_one, pp_mul, Matrix.mul_one, Matrix.one_mul]
  rw [trotterStep_two, eulerMat, eulerMat, hL, hL]
  simp only [Matrix.mul_assoc]

theorem trotterProduct : TrotterProduct := by
  intro N w μ t M hw hM
  obtain ⟨h1, h2, -⟩ := trotterFactors N w μ 0 t M hw hM
  refine ⟨?_, ?_⟩
  · rw [kitaevQubit, sub_eq_add_neg, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h⟩]
        · simp
        · intro k _ hk
          rw [ite_eq_right_iff.2 (fun h' => absurd (Fin.ext h') hk), smul_zero]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right_iff.2 (fun h' => absurd (by have := k.isLt; omega) h), smul_zero]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← neg_smul]
  · rw [trotterStep, xxLayer, zLayer]
    congr 2
    · refine List.map_congr_left fun j _ => ?_
      split_ifs with h
      · exact (h1 j ⟨(j : ℕ) + 1, h⟩).symm
      · rfl
    · refine List.map_congr_left fun k _ => ?_
      exact (h2 k).symm

end

end QCertBench.KITAEVMBQC
