import QCertBench.HELSTROM.Statement
import QCertBench.TRACEDIST.Basic
import QCertBench.SVD.Eigen

/-!
# HELSTROM: the route lemmas

Lemmas that later items can reuse, on the way to TQI Theorem 3.4:
* `norm_sum_smul_le`: **TQI Lemma 3.3**, `‖∑ u(a)P_a‖ ≤ ‖u‖_∞ ‖∑ P_a‖`;
* `norm_hsInner_le`: **the Hölder inequality** TQI (1.174) for the spectral and trace norms,
  `|⟨B, A⟩| ≤ ‖B‖ ‖A‖₁`, from the singular value decomposition;
* `traceNorm_real_smul`: `‖cA‖₁ = |c| ‖A‖₁` for real `c`;
* `traceNorm_nonneg`;
* `hsInner_nonneg`: `⟨P, ρ⟩ ≥ 0` for positive semidefinite `P`, `ρ`.
-/

namespace QCertBench.HELSTROM

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.SVD
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

section Lemma33

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **TQI Lemma 3.3**, by TQI's proof: `A = ∑_a B_a ⊗ e_a` (TQI (3.8), where `B_a = √P_a`; any `B_a`
with `B_a*B_a = P_a` will do) has `A*A = ∑ P_a` and `A*(1 ⊗ ∑ u(a)E_{a,a})A = ∑ u(a)P_a`. -/
theorem norm_sum_smul_le (P : α → Matrix ι ι ℂ) (hP : ∀ a, (P a).PosSemidef) (u : α → ℂ) :
    ‖∑ a, u a • P a‖ ≤ ‖u‖ * ‖∑ a, P a‖ := by
  have hB : ∀ a, ∃ B : Matrix ι ι ℂ, P a = star B * B := fun a =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hP a).nonneg
  choose B hB using hB
  let A : Matrix (ι × α) ι ℂ := Matrix.of fun p j => B p.2 p.1 j
  let D : Matrix (ι × α) (ι × α) ℂ := diagonal fun p => u p.2
  have hAA : Aᴴ * A = ∑ a, P a := by
    ext j k
    simp only [mul_apply, conjTranspose_apply, Matrix.sum_apply, hB, star_eq_conjTranspose, A, of_apply,
      Fintype.sum_prod_type_right]
  have hAD : ∀ j p, (Aᴴ * D) j p = star (B p.2 p.1 j) * u p.2 := fun j p => by
    simp only [D, mul_diagonal, conjTranspose_apply, A, of_apply]
  have hADA : Aᴴ * D * A = ∑ a, u a • P a := by
    ext j k
    rw [mul_apply]
    simp only [hAD, Matrix.sum_apply, Matrix.smul_apply, hB, star_eq_conjTranspose, smul_eq_mul, mul_apply,
      conjTranspose_apply, A, of_apply, Finset.mul_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hD : ‖D‖ ≤ ‖u‖ := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm u p.2
  calc ‖∑ a, u a • P a‖ = ‖Aᴴ * D * A‖ := by rw [hADA]
    _ ≤ ‖Aᴴ * D‖ * ‖A‖ := l2_opNorm_mul _ _
    _ ≤ ‖Aᴴ‖ * ‖D‖ * ‖A‖ := by gcongr; exact l2_opNorm_mul _ _
    _ = ‖D‖ * (‖A‖ * ‖A‖) := by rw [l2_opNorm_conjTranspose]; ring
    _ = ‖D‖ * ‖∑ a, P a‖ := by rw [← l2_opNorm_conjTranspose_mul_self, hAA]
    _ ≤ ‖u‖ * ‖∑ a, P a‖ := by gcongr

end Lemma33

section Holder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- `‖A‖₁` is nonnegative. -/
lemma traceNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ traceNorm A := by
  rw [traceNorm_eq_sum_sqrt]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- If `A = ∑_j σ_j |v_j⟩⟨w_j|` with `σ_j ≥ 0` and orthonormal families, `‖A‖₁ = ∑_j σ_j`. -/
lemma traceNorm_eq_sum_of_outer {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix m n ℂ)
    (σ : κ → ℝ) (v : κ → EuclideanSpace ℂ m) (w : κ → EuclideanSpace ℂ n) (hσ : ∀ j, 0 ≤ σ j)
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (hA : A = ∑ j, (σ j : ℂ) • outer (v j) (w j)) :
    traceNorm A = ∑ j, σ j := by
  have h := (eigenvalues_of_outer A σ v w hσ hv hw hA).1
  rw [traceNorm_eq_sum_sqrt]
  calc ∑ j, √((isHermitian_conjTranspose_mul_self A).eigenvalues j)
      = ((Finset.univ.val.map (isHermitian_conjTranspose_mul_self A).eigenvalues).map
          Real.sqrt).sum := by
        rw [Multiset.map_map]
        rfl
    _ = ((Finset.univ.val.map (fun j => σ j ^ 2) +
          Multiset.replicate (Fintype.card n - Fintype.card κ) 0).map Real.sqrt).sum := by rw [h]
    _ = ∑ j, σ j := by
        rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_replicate,
          Real.sqrt_zero, Multiset.sum_replicate, smul_zero, add_zero]
        show ∑ j, √(σ j ^ 2) = _
        exact Finset.sum_congr rfl fun j _ => Real.sqrt_sq (hσ j)

omit [DecidableEq m] [DecidableEq n] in
/-- `Tr(C |v⟩⟨w|) = ⟨w, Cv⟩`. -/
lemma trace_mul_outer (C : Matrix n m ℂ) (v : EuclideanSpace ℂ m) (w : EuclideanSpace ℂ n) :
    trace (C * outer v w) = ⟪w, (EuclideanSpace.equiv n ℂ).symm (C *ᵥ v.ofLp)⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [diag_apply, mul_apply, outer, of_apply, Pi.star_apply]
  show _ = (C *ᵥ v.ofLp) y * star (w.ofLp y)
  rw [mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **The Hölder inequality for Schatten norms** (TQI (1.174), `p = 1`, dual exponent `∞`):
`|⟨B, A⟩| ≤ ‖B‖ ‖A‖₁`, for matrices of any shape. TQI gets it from (1.173), which it lists without
proof; here it comes from the singular value decomposition. -/
theorem norm_hsInner_le (B A : Matrix m n ℂ) : ‖hsInner B A‖ ≤ ‖B‖ * traceNorm A := by
  obtain ⟨k, σ, v, w, hσ, hv, hw, hA⟩ := exists_outer_pos A
  have hnorm : traceNorm A = ∑ j, σ j :=
    traceNorm_eq_sum_of_outer A σ v w (fun j => (hσ j).le) hv hw hA
  have hsum : hsInner B A = ∑ j, (σ j : ℂ) * trace (Bᴴ * outer (v j) (w j)) := by
    rw [hsInner]
    conv_lhs => rw [hA]
    simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [hsum, hnorm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ j).le, mul_comm]
  have hle : ‖trace (Bᴴ * outer (v j) (w j))‖ ≤ ‖B‖ := by
    rw [trace_mul_outer]
    calc _ ≤ ‖w j‖ * ‖(EuclideanSpace.equiv n ℂ).symm (Bᴴ *ᵥ (v j).ofLp)‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (‖Bᴴ‖ * ‖v j‖) := by
          gcongr
          · exact (hw.1 j).le
          · exact l2_opNorm_mulVec _ _
      _ = ‖B‖ := by rw [hv.1 j, l2_opNorm_conjTranspose]; ring
  exact mul_le_mul_of_nonneg_right hle (hσ j).le

omit [DecidableEq m] in
/-- `‖cA‖₁ = |c| ‖A‖₁` for real `c`. -/
lemma traceNorm_real_smul (c : ℝ) (A : Matrix m n ℂ) :
    traceNorm ((c : ℂ) • A) = |c| * traceNorm A := by
  have h1 : ((c : ℂ) • A)ᴴ * ((c : ℂ) • A) = (c ^ 2 : ℝ) • (Aᴴ * A) := by
    ext i j
    simp [conjTranspose_smul, sq, mul_assoc]
  have hH := isHermitian_conjTranspose_mul_self A
  have h2 : cfc Real.sqrt ((c ^ 2 : ℝ) • (Aᴴ * A)) = |c| • cfc Real.sqrt (Aᴴ * A) := by
    rw [← cfc_comp_smul (c ^ 2 : ℝ) Real.sqrt (Aᴴ * A) (by fun_prop) hH.isSelfAdjoint,
      ← cfc_const_mul |c| Real.sqrt (Aᴴ * A) (by fun_prop)]
    congr 1
    funext x
    rw [smul_eq_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rw [traceNorm, h1, h2, trace_smul, traceNorm]
  simp

end Holder

section Positive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `⟨P, ρ⟩ ≥ 0` for positive semidefinite `P`, `ρ`: with `ρ = C*C`, `Tr(Pρ) = Tr(CPC*)`. -/
lemma hsInner_nonneg {P ρ : Matrix ι ι ℂ} (hP : P.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ hsInner P ρ := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [hsInner, hP.isHermitian.eq, star_eq_conjTranspose, ← mul_assoc, trace_mul_comm, ← mul_assoc]
  exact (hP.mul_mul_conjTranspose_same C).trace_nonneg

end Positive

end

end QCertBench.HELSTROM
