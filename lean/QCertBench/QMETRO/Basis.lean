import QCertBench.QMETRO.Statement

/-!
# QMETRO: matrix elements in the eigenbasis

For an orthonormal eigenbasis `ψ` with energies `E`:
* `⟨ψ_i|ψ_j⟩ = δ_{ij}` as a dot product (`dot_basis`);
* `Π_e|ψ_n⟩ = [E_n = e]|ψ_n⟩` and `⟨ψ_i|Π_e = [E_i = e]⟨ψ_i|` (`energyProj_mulVec`, `vecMul_energyProj`);
* `⟨x|A|u⟩⟨v|B|y⟩ = ⟨x|A |u⟩⟨v| B|y⟩` (`braket_sandwich_outer`);
* `⟨ψ_i|Π_{e₂} M Π_{e₁}|ψ_n⟩ = [E_i = e₂][E_n = e₁]⟨ψ_i|M|ψ_n⟩` (`braket_proj_proj`);
* `⟨u|M†|v⟩ = conj⟨v|M|u⟩` (`braket_conjTranspose`), and `braket` is linear in the matrix.
-/

namespace QCertBench.QMETRO

open Matrix QCertBench.QDETBAL QCertBench.DENSITY

noncomputable section

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- The vector of `u : EuclideanSpace ℂ X` as a function. -/
abbrev vecOf (u : EuclideanSpace ℂ X) : X → ℂ := fun x => u x

lemma braket_def (u : EuclideanSpace ℂ X) (M : Matrix X X ℂ) (v : EuclideanSpace ℂ X) :
    braket u M v = star (vecOf u) ⬝ᵥ (M *ᵥ vecOf v) := rfl

/-- Orthonormality: `⟨ψ_i|ψ_j⟩ = δ_{ij}`. -/
lemma dot_basis (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (i j : ι) :
    star (vecOf (ψ i)) ⬝ᵥ vecOf (ψ j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 ψ.orthonormal i j
  rw [← h, PiLp.inner_apply]
  simp only [dotProduct, Pi.star_apply, RCLike.inner_apply, vecOf]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]
  rfl

/-- `|u⟩⟨v| |w⟩ = ⟨v|w⟩ |u⟩`. -/
lemma outer_mulVec (u v : EuclideanSpace ℂ X) (w : X → ℂ) :
    outer u v *ᵥ w = (star (vecOf v) ⬝ᵥ w) • vecOf u := by
  funext x
  simp only [outer, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    vecOf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

omit [Fintype X] in
/-- `|u⟩⟨u|` is Hermitian. -/
lemma outer_self_conjTranspose (u : EuclideanSpace ℂ X) : (outer u u)ᴴ = outer u u := by
  ext x y
  simp [outer, conjTranspose_apply, mul_comm]

omit [Fintype X] [DecidableEq ι] in
/-- `Π_e` is Hermitian. -/
lemma energyProj_conjTranspose (ψ : ι → EuclideanSpace ℂ X) (E : ι → ℝ) (e : ℝ) :
    (energyProj ψ E e)ᴴ = energyProj ψ E e := by
  rw [energyProj, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => outer_self_conjTranspose _

/-- `Π_e|ψ_n⟩ = [E_n = e]|ψ_n⟩`. -/
lemma energyProj_mulVec (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ) (e : ℝ)
    (n : ι) : energyProj ψ E e *ᵥ vecOf (ψ n) = if E n = e then vecOf (ψ n) else 0 := by
  rw [energyProj, sum_mulVec]
  simp_rw [outer_mulVec, dot_basis, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_filter]

/-- `⟨ψ_i|Π_e = [E_i = e]⟨ψ_i|`. -/
lemma vecMul_energyProj (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ) (e : ℝ)
    (i : ι) :
    star (vecOf (ψ i)) ᵥ* energyProj ψ E e = if E i = e then star (vecOf (ψ i)) else 0 := by
  have h := congrArg star (energyProj_mulVec ψ E e i)
  rw [star_mulVec, energyProj_conjTranspose] at h
  rw [h]
  split_ifs <;> simp

/-- `⟨x| A|u⟩⟨v| B |y⟩ = ⟨x|A|u⟩ ⟨v|B|y⟩`. -/
lemma braket_sandwich_outer (x u v y : EuclideanSpace ℂ X) (A B : Matrix X X ℂ) :
    braket x (sandwich A B (outer u v)) y = braket x A u * braket v B y := by
  simp only [braket_def, sandwich, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mulVec_mulVec, ← mulVec_mulVec, outer_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul,
    mul_comm]

/-- `⟨ψ_i|Π_{e₂} M Π_{e₁}|ψ_n⟩ = [E_i = e₂][E_n = e₁]⟨ψ_i|M|ψ_n⟩`. -/
lemma braket_proj_proj (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ)
    (e₁ e₂ : ℝ) (M : Matrix X X ℂ) (i n : ι) :
    braket (ψ i) (energyProj ψ E e₂ * M * energyProj ψ E e₁) (ψ n) =
      if E i = e₂ ∧ E n = e₁ then braket (ψ i) M (ψ n) else 0 := by
  rw [braket_def, ← mulVec_mulVec, ← mulVec_mulVec, energyProj_mulVec, dotProduct_mulVec,
    vecMul_energyProj]
  by_cases h2 : E i = e₂ <;> by_cases h1 : E n = e₁ <;> simp [h1, h2, braket_def]

/-- `⟨u|M†|v⟩ = conj⟨v|M|u⟩`. -/
lemma braket_conjTranspose (u v : EuclideanSpace ℂ X) (M : Matrix X X ℂ) :
    braket u Mᴴ v = star (braket v M u) := by
  simp only [braket_def, dotProduct, mulVec, star_sum, star_mul', star_star, Pi.star_apply,
    conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- `braket` of a sum of linear maps applied to a matrix. -/
lemma braket_sum_apply {κ : Type} (s : Finset κ) (f : κ → Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
    (u v : EuclideanSpace ℂ X) (M : Matrix X X ℂ) :
    braket u ((∑ k ∈ s, f k) M) v = ∑ k ∈ s, braket u (f k M) v := by
  rw [LinearMap.sum_apply, braket_def, sum_mulVec, dotProduct_sum]
  rfl

/-- `braket` of a scalar multiple of a linear map applied to a matrix. -/
lemma braket_smul_apply (c : ℂ) (f : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
    (u v : EuclideanSpace ℂ X) (M : Matrix X X ℂ) :
    braket u ((c • f) M) v = c * braket u (f M) v := by
  rw [LinearMap.smul_apply, braket_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

end

end QCertBench.QMETRO
