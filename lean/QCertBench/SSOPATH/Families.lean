import QCertBench.SSOPATH.Bound

/-!
# SSOPATH: the two families (`GeneralPath`, `PosPath`)

* `hasDerivAt_affine`: `∂_s((1 − s)K₀ + sK₁) = K₁ − K₀` in the matrix space with the `L2` operator norm; hence
  `∂_s A(s) = −Z ⊗ 1 + X ⊗ A = −G` (Supp. p. 6) and `∂_s((1 − s)1 + sA) = A − 1` (Supp. p. 8);
* `Gmat_sq`: `(Z ⊗ 1 − X ⊗ A)² = 1 + 1 ⊗ A²` from `Z² = X² = 1` and `ZX + XZ = 0` (SSOHAM's lemmas);
* `norm_Gmat_le`: `‖G‖ ≤ √2`, since `‖Gψ‖² = ‖ψ‖² + ‖(1 ⊗ A)ψ‖² ≤ 2‖ψ‖²` for Hermitian `G` and `‖A‖ ≤ 1`;
* `norm_Gpos_le`: `‖1 − A‖ ≤ 1` for eigenvalues of `A` in `[1/κ, 1]` (items `CAUCHY`'s `hermFun_sub_id` and
  `ADIABATIC`'s `norm_hermFun_le`; issue SSO-14);
* `generalPath`, `posPath`: `pathFacts_of` with SSOHAM's `AFacts` and `PosFamily` (invertibility and
  `‖A(s)⁻¹‖ ≤ 1/√Δ*(s)`).
-/

namespace QCertBench.SSOPATH

open Matrix Set QCertBench.CIRCUIT QCertBench.SSOHAM
open QCertBench.DENSITY (kron kron_mul_kron kron_conjTranspose kron_one_one)
open QCertBench.LTQLSP (Qb Af IsPDQLSPMatrix kron_add_left top bot)
open QCertBench.QLSP (IsQLSPMatrix solState)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {n N : ℕ}

/-- `∂_s (s • K) = K` for the complex scalar `s`, in the matrix space with the `L2` operator norm. -/
theorem hasDerivAt_ofReal_smul (K : Op N) (s : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ) • K) K s := by
  have h := (hasDerivAt_id s).smul_const K
  simp only [one_smul, id] at h
  convert h using 1

/-- `∂_s ((1 − s)K₀ + sK₁) = K₁ − K₀`. -/
theorem hasDerivAt_affine (K₀ K₁ : Op N) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ) • K₀ + (u : ℂ) • K₁) (K₁ - K₀) s := by
  have e : (fun u : ℝ => ((1 - u : ℝ) : ℂ) • K₀ + (u : ℂ) • K₁) =
      fun u : ℝ => K₀ + (u : ℂ) • (K₁ - K₀) := by
    funext u
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  rw [e]
  exact (hasDerivAt_ofReal_smul (K₁ - K₀) s).const_add K₀

/-- **`∂_s A(s) = −Z ⊗ 1 + X ⊗ A = −G`** (Supp. p. 6). -/
theorem hasDerivAt_Amat (A : Op n) (s : ℝ) : HasDerivAt (Amat A) (-Gmat A) s := by
  rw [Gmat, neg_sub]
  exact hasDerivAt_affine _ _ s

/-- **`∂_s A(s) = A − 1 = −G`** for `A(s) = (1 − s)1 + sA` (Supp. p. 8). -/
theorem hasDerivAt_Af (A : Op n) (s : ℝ) : HasDerivAt (Af A) (-Gpos A) s := by
  rw [Gpos, neg_sub]
  exact hasDerivAt_affine _ _ s

theorem Gmat_isHermitian {A : Op n} (hA : A.IsHermitian) : (Gmat A).IsHermitian := by
  rw [IsHermitian, Gmat, conjTranspose_sub, kron_conjTranspose, kron_conjTranspose, ← op1_conjTranspose,
    ← op1_conjTranspose, Z_conj, X_conj, conjTranspose_one, hA.eq]

/-- **`G² = 1 + 1 ⊗ A²`** for `G = Z ⊗ 1 − X ⊗ A`. -/
theorem Gmat_sq (A : Op n) : Gmat A * Gmat A = 1 + kron (1 : Op 1) (A * A) := by
  have hPP : kron (op1 PAULI.pauliZMat) (1 : Op n) * kron (op1 PAULI.pauliZMat) 1 = 1 := by
    rw [kron_mul_kron, ← op1_mul, Z_mul_Z, op1_one, one_mul, kron_one_one]
  have hQQ : kron (op1 pauliXMat) A * kron (op1 pauliXMat) A = kron 1 (A * A) := by
    rw [kron_mul_kron, ← op1_mul, X_mul_X, op1_one]
  have hPQ : kron (op1 PAULI.pauliZMat) (1 : Op n) * kron (op1 pauliXMat) A +
      kron (op1 pauliXMat) A * kron (op1 PAULI.pauliZMat) 1 = 0 := by
    rw [kron_mul_kron, kron_mul_kron, one_mul, mul_one, ← op1_mul, ← op1_mul, ← kron_add_left, ← op1_add',
      ZX_add_XZ, op1_zero', kron_zero_left']
  have hQP : kron (op1 PAULI.pauliZMat) (1 : Op n) * kron (op1 pauliXMat) A =
      -(kron (op1 pauliXMat) A * kron (op1 PAULI.pauliZMat) 1) := eq_neg_of_add_eq_zero_left hPQ
  rw [Gmat, sub_mul, mul_sub, mul_sub, hPP, hQQ, hQP]
  abel

/-- **`‖G‖ ≤ √2`** for `G = Z ⊗ 1 − X ⊗ A` under the QLSP promise ("simple norm properties", Supp. p. 6). -/
theorem norm_Gmat_le {κ : ℝ} {A : Op n} (hA : IsQLSPMatrix κ A) : ‖Gmat A‖ ≤ Real.sqrt 2 := by
  have hA1 : ‖A‖ ≤ 1 := ((QLSP.conditionNorm n κ A hA.1 hA.2.1).1 hA).2.1
  have hKh : (kron (1 : Op 1) A).IsHermitian := by
    rw [IsHermitian, kron_conjTranspose, conjTranspose_one, hA.2.1.eq]
  refine ADIABATIC.norm_le_of_forall_apply (Real.sqrt_nonneg 2) fun ψ => ?_
  change ‖act (Gmat A) ψ‖ ≤ Real.sqrt 2 * ‖ψ‖
  have e1 := pow_le_pow_left₀ (norm_nonneg _) (norm_act_le_of_le hA1 (top ψ)) 2
  have e2 := pow_le_pow_left₀ (norm_nonneg _) (norm_act_le_of_le hA1 (bot ψ)) 2
  have hsq : ‖act (Gmat A) ψ‖ ^ 2 ≤ (Real.sqrt 2 * ‖ψ‖) ^ 2 := by
    rw [norm_sq_act_herm (Gmat_isHermitian hA.2.1), Gmat_sq, act_add, _root_.add_apply, act_one,
      one_apply_eq_self, inner_add_right, Complex.add_re, re_inner_self,
      show kron (1 : Op 1) (A * A) = kron 1 A * kron 1 A by rw [kron_mul_kron, one_mul],
      ← norm_sq_act_herm hKh, act_kron1, norm_sq_parts, mul_pow, Real.sq_sqrt zero_le_two, norm_sq_top_bot ψ]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **`‖1 − A‖ ≤ 1`** for `A` with eigenvalues in `[1/κ, 1]` (issue SSO-14). -/
theorem norm_Gpos_le {κ : ℝ} {A : Op n} (hA : IsPDQLSPMatrix κ A) : ‖Gpos A‖ ≤ 1 := by
  have hAh : A.IsHermitian := hA.1.2.1
  have hκ0 : 0 < κ := by linarith [hA.1.1]
  have hmem : ∀ j, hAh.eigenvalues j ∈ Icc κ⁻¹ 1 := fun j => hA.2 (LTQLSP.eigenvalues_mem_spectrum hAh j)
  have e : Gpos A = CAUCHY.hermFun hAh fun u => 1 - u := by
    rw [Gpos, ← CAUCHY.hermFun_sub_id hAh 1, one_smul]
  rw [e]
  refine ADIABATIC.norm_hermFun_le hAh _ zero_le_one fun j => ?_
  have hval : (1 : ℂ) - (hAh.eigenvalues j : ℂ) = ((1 - hAh.eigenvalues j : ℝ) : ℂ) := by push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 := hmem j
  have h2 : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ0.le
  constructor <;> linarith [h1.1, h1.2]

/-- **`GeneralPath`**. -/
theorem generalPath : GeneralPath := by
  intro n κ A b hA hb
  have hF := fun s (hs : s ∈ Icc (0 : ℝ) 1) => aFacts n κ s A hA hs
  exact ⟨fun s => hasDerivAt_Amat A s, Gmat_sq A, norm_Gmat_le hA,
    pathFacts_of hA.1 (fun s _ => hasDerivAt_Amat A s) (fun s hs => (hF s hs).2.2.2.1)
      (fun s hs => (hF s hs).2.2.2.2.1) (norm_Gmat_le hA) (norm_bbar hb)⟩

/-- **`PosPath`** (issue SSO-14). -/
theorem posPath : PosPath := by
  intro n κ A b hA hb
  have hF := (posFamily n κ A b hA hb).1
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt one_le_two
  exact ⟨fun s => hasDerivAt_Af A s, norm_Gpos_le hA,
    pathFacts_of hA.1.1 (fun s _ => hasDerivAt_Af A s) (fun s hs => (hF s hs).2.2.2.2.1)
      (fun s hs => (hF s hs).2.2.2.2.2.1) ((norm_Gpos_le hA).trans h2) hb⟩

end

end QCertBench.SSOPATH
