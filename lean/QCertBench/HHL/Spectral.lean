import QCertBench.HHL.Lipschitz
import QCertBench.CIRCUIT.Basic

/-!
# HHL: the spectral decomposition in coordinates

`|u_j⟩` is Mathlib's `eigenvectorBasis`; `β_j = ⟨u_j|v⟩ = ∑_y conj(u_j(y)) v(y)` (`coef`).
* `eig_orth`: `∑_x conj(u_j(x)) u_{j'}(x) = δ_{jj'}`; `expand`: `v = ∑_j β_j u_j`.
* `conj_diag_mulVec`: `U diag(φ) U† v = ∑_j φ_j β_j u_j`, which gives `evolOp_mulVec` (`e^{iAs}`),
  `cfc_mulVec` (`f(A)`), and with `inv_eq`, `A⁻¹`.
* `adjoint_swap`: `∑_i conj((Mᴴ y)_i) z_i = ∑_i conj(y_i) (M z)_i`.
-/

namespace QCertBench.HHL

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {n : ℕ}

/-- `⟨u_j|v⟩` for a coordinate vector `v`. -/
def coef {A : Op n} (hA : A.IsHermitian) (v : Qubits n → ℂ) (j : Qubits n) : ℂ :=
  ∑ y, star (hA.eigenvectorBasis j y) * v y

lemma beta_eq_coef {A : Op n} (hA : A.IsHermitian) (b : State n) (j : Qubits n) :
    beta hA b j = coef hA b.ofLp j := by
  rw [beta, coef, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma eig_orth {A : Op n} (hA : A.IsHermitian) (j j' : Qubits n) :
    ∑ x, star (hA.eigenvectorBasis j x) * hA.eigenvectorBasis j' x = if j = j' then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal) j j'
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `v = ∑_j ⟨u_j|v⟩ u_j` in coordinates. -/
lemma expand {A : Op n} (hA : A.IsHermitian) (v : Qubits n → ℂ) (x : Qubits n) :
    v x = ∑ j, coef hA v j * hA.eigenvectorBasis j x := by
  have h := hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
  have hx := congrArg (fun w : EuclideanSpace ℂ (Qubits n) => w x) h
  simp only [OrthonormalBasis.repr_apply_apply] at hx
  rw [← hx]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, coef]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `coef` of an eigen-combination: `⟨u_j|∑_{j'} c_{j'} u_{j'}⟩ = c_j`. -/
lemma coef_comb {A : Op n} (hA : A.IsHermitian) (c : Qubits n → ℂ) (j : Qubits n) :
    coef hA (fun x => ∑ j', c j' * hA.eigenvectorBasis j' x) j = c j := by
  simp only [coef, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ j' x, star (hA.eigenvectorBasis j x) * (c j' * hA.eigenvectorBasis j' x) =
    c j' * (star (hA.eigenvectorBasis j x) * hA.eigenvectorBasis j' x) from fun _ _ => by ring]
  simp_rw [← Finset.mul_sum, eig_orth]
  simp

/-- Parseval: `∑_j |⟨u_j|b⟩|² = ‖b‖²`. -/
lemma sum_norm_beta {A : Op n} (hA : A.IsHermitian) (b : State n) :
    ∑ j, ‖beta hA b j‖ ^ 2 = ‖b‖ ^ 2 :=
  hA.eigenvectorBasis.sum_sq_norm_inner_right b

/-- `U diag(φ) U†` acting on a vector: `∑_j φ_j ⟨u_j|v⟩ u_j`. -/
lemma conj_diag_mulVec {A : Op n} (hA : A.IsHermitian) (φ : Qubits n → ℂ) (v : Qubits n → ℂ)
    (x : Qubits n) :
    (((hA.eigenvectorUnitary : Op n) * diagonal φ * star (hA.eigenvectorUnitary : Op n)) *ᵥ v) x =
      ∑ j, φ j * coef hA v j * hA.eigenvectorBasis j x := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [diagonal_apply, star_apply, IsHermitian.eigenvectorUnitary_apply, coef]
  rw [Finset.sum_eq_single j (fun j' _ hj' => by rw [ite_eq_right (Ne.symm hj'), zero_mul])
    (by simp)]
  simp only [ite_true]
  ring

lemma evolOp_mulVec {A : Op n} (hA : A.IsHermitian) (s : ℝ) (v : Qubits n → ℂ) (x : Qubits n) :
    (evolOp hA s *ᵥ v) x =
      ∑ j, Complex.exp (Complex.I * ((hA.eigenvalues j * s : ℝ) : ℂ)) * coef hA v j *
        hA.eigenvectorBasis j x :=
  conj_diag_mulVec hA _ v x

lemma cfc_mulVec {A : Op n} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : Qubits n → ℂ) (x : Qubits n) :
    (hA.cfc f *ᵥ v) x = ∑ j, ((f (hA.eigenvalues j) : ℝ) : ℂ) * coef hA v j * hA.eigenvectorBasis j x := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  exact conj_diag_mulVec hA _ v x

lemma eigenvectorUnitary_star_mul {A : Op n} (hA : A.IsHermitian) :
    star (hA.eigenvectorUnitary : Op n) * (hA.eigenvectorUnitary : Op n) = 1 :=
  (mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2)

lemma eigenvectorUnitary_mul_star {A : Op n} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Op n) * star (hA.eigenvectorUnitary : Op n) = 1 :=
  (mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2)

lemma eigenvalues_ne_zero {A : Op n} (hA : A.IsHermitian) (hdet : IsUnit A.det) (j : Qubits n) :
    hA.eigenvalues j ≠ 0 := by
  have h := hA.det_eq_prod_eigenvalues
  have hne : A.det ≠ 0 := hdet.ne_zero
  rw [h] at hne
  intro h0
  apply hne
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0]; simp)

/-- `A⁻¹ = U diag(1/λ) U†` for invertible Hermitian `A`. -/
lemma inv_eq {A : Op n} (hA : A.IsHermitian) (hdet : IsUnit A.det) :
    A⁻¹ = (hA.eigenvectorUnitary : Op n) *
      diagonal (fun j => (((hA.eigenvalues j)⁻¹ : ℝ) : ℂ)) * star (hA.eigenvectorUnitary : Op n) := by
  apply Matrix.inv_eq_right_inv
  have hspec : (hA.eigenvectorUnitary : Op n) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      star (hA.eigenvectorUnitary : Op n) = A := by
    rw [← Unitary.conjStarAlgAut_apply (S := ℂ)]
    exact hA.spectral_theorem.symm
  have hd : diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      diagonal (fun j => (((hA.eigenvalues j)⁻¹ : ℝ) : ℂ)) = (1 : Op n) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    simp only [Function.comp_apply]
    rw [Complex.ofReal_inv]
    exact mul_inv_cancel₀ (by simpa using eigenvalues_ne_zero hA hdet j)
  calc A * ((hA.eigenvectorUnitary : Op n) * diagonal (fun j => (((hA.eigenvalues j)⁻¹ : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Op n))
      = (hA.eigenvectorUnitary : Op n) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          star (hA.eigenvectorUnitary : Op n) *
          ((hA.eigenvectorUnitary : Op n) * diagonal (fun j => (((hA.eigenvalues j)⁻¹ : ℝ) : ℂ)) *
            star (hA.eigenvectorUnitary : Op n)) := by rw [hspec]
    _ = (hA.eigenvectorUnitary : Op n) * (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star (hA.eigenvectorUnitary : Op n) * (hA.eigenvectorUnitary : Op n)) *
          diagonal (fun j => (((hA.eigenvalues j)⁻¹ : ℝ) : ℂ))) *
          star (hA.eigenvectorUnitary : Op n) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [eigenvectorUnitary_star_mul, Matrix.mul_one, hd, Matrix.mul_one,
        eigenvectorUnitary_mul_star]

/-- `∑_i conj((Mᴴ y)_i) z_i = ∑_i conj(y_i)(M z)_i`. -/
lemma adjoint_swap {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (y z : ι → ℂ) :
    ∑ i, star ((Mᴴ *ᵥ y) i) * z i = ∑ i, star (y i) * (M *ᵥ z) i := by
  simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `‖v‖² = ∑_i conj(v_i) v_i` as complex numbers. -/
lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ i, star (v i) * v i := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma inner_eq_sum {ι : Type*} [Fintype ι] (v w : EuclideanSpace ℂ ι) :
    inner ℂ v w = ∑ i, star (v i) * w i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

end QCertBench.HHL
