import QCertBench.CASQLSP.WalkSym

/-!
# CASQLSP: walks of Hermitian involutions with the symmetry `Z`

`WalkData R Z U`; the walk `walk R U j = R U_j`; the split `sigI j = {i}`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The algebraic hypotheses on the walk. -/
structure WalkData (R Z : Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) : Prop where
  hR : Rᴴ = R
  hRR : R * R = 1
  hZ : Zᴴ = Z
  hZZ : Z * Z = 1
  hRZ : R * Z = Z * R
  hU : ∀ j, (U j)ᴴ = U j
  hUU : ∀ j, U j * U j = 1
  hZU : ∀ j, Z * U j * Z = -U j

/-- The walk `W_j = R U_j` (CAS22 §IV.A: "A reflection on the ancillas yields the walk operator"). -/
def walk (R : Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (j : ℕ) : Matrix ι ι ℂ :=
  R * U j

/-- The eigenvalue of interest of the walk, `i` (for the zero eigenvalue of `H`), at every step. -/
def sigI : ℕ → Set ℂ := fun _ => {Complex.I}

namespace WalkData

variable {R Z : Matrix ι ι ℂ} {U : ℕ → Matrix ι ι ℂ} (D : WalkData R Z U)
include D

lemma R_mem : R ∈ unitary (Matrix ι ι ℂ) := mem_unitary_of_inv D.hR D.hRR
lemma Z_mem : Z ∈ unitary (Matrix ι ι ℂ) := mem_unitary_of_inv D.hZ D.hZZ
lemma U_mem (j : ℕ) : U j ∈ unitary (Matrix ι ι ℂ) := mem_unitary_of_inv (D.hU j) (D.hUU j)
lemma walk_mem (j : ℕ) : walk R U j ∈ unitary (Matrix ι ι ℂ) := mul_mem D.R_mem (D.U_mem j)

lemma walk_normal (j : ℕ) : IsStarNormal (walk R U j) := by
  rw [isStarNormal_iff]
  have h := D.walk_mem j
  unfold Commute SemiconjBy
  rw [Unitary.star_mul_self_of_mem h, Unitary.mul_star_self_of_mem h]

lemma star_walk (j : ℕ) : star (walk R U j) = U j * R := by
  rw [walk, star_mul, star_eq_conjTranspose, star_eq_conjTranspose, D.hU, D.hR]

lemma Z_walk_Z (j : ℕ) : Z * walk R U j * Z = -walk R U j := by
  have h : Z * (R * U j) * Z = R * (Z * U j * Z) := by
    rw [← mul_assoc Z R, ← D.hRZ]; simp only [mul_assoc]
  rw [walk, h, D.hZU, mul_neg]

lemma J_ct : (Z * R)ᴴ = Z * R := by
  rw [conjTranspose_mul, D.hR, D.hZ, D.hRZ]

lemma J_sq : (Z * R) * (Z * R) = 1 := by
  calc (Z * R) * (Z * R) = Z * (R * Z) * R := by simp only [mul_assoc]
    _ = Z * Z * (R * R) := by rw [D.hRZ]; simp only [mul_assoc]
    _ = 1 := by rw [D.hZZ, D.hRR, one_mul]

lemma J_walk_J (j : ℕ) : (Z * R) * walk R U j * (Z * R) = -star (walk R U j) := by
  have h1 : (Z * R) * (R * U j) * (Z * R) = (Z * U j * Z) * R := by
    calc (Z * R) * (R * U j) * (Z * R) = Z * (R * R) * U j * Z * R := by simp only [mul_assoc]
      _ = (Z * U j * Z) * R := by rw [D.hRR, mul_one]
  rw [D.star_walk]; unfold walk; rw [h1, D.hZU, neg_mul]

/-- **`J` commutes with the spectral projection onto `i`.** -/
lemma J_proj (j : ℕ) :
    (Z * R) * specProj {Complex.I} (walk R U j) = specProj {Complex.I} (walk R U j) * (Z * R) := by
  have := D.walk_normal j
  have h := cfc_conj_inv D.J_ct D.J_sq (D.walk_normal j) (Set.indicator {Complex.I} (fun _ => (1 : ℂ)))
  rw [D.J_walk_J] at h
  have h2 : specProj {Complex.I} (walk R U j) =
      (Z * R) * specProj {Complex.I} (walk R U j) * (Z * R) := by
    have h3 := specProj_neg_star (walk R U j)
    unfold specProj at h3 ⊢
    exact h3.symm.trans h
  calc (Z * R) * specProj {Complex.I} (walk R U j)
      = (Z * R) * ((Z * R) * specProj {Complex.I} (walk R U j) * (Z * R)) := by rw [← h2]
    _ = ((Z * R) * (Z * R)) * specProj {Complex.I} (walk R U j) * (Z * R) := by
        simp only [mul_assoc]
    _ = specProj {Complex.I} (walk R U j) * (Z * R) := by rw [D.J_sq, one_mul]

/-- **`Z` exchanges the spectral projections onto `i` and `−i`.** -/
lemma Z_proj_Z (j : ℕ) :
    Z * specProj {Complex.I} (walk R U j) * Z = specProj {-Complex.I} (walk R U j) := by
  have := D.walk_normal j
  have h := cfc_conj_inv D.hZ D.hZZ (D.walk_normal j) (Set.indicator {Complex.I} (fun _ => (1 : ℂ)))
  rw [D.Z_walk_Z] at h
  rw [← specProj_neg]
  exact h.symm

/-- **An even number of walk steps commutes with `Z`.** -/
lemma Z_evolution (k : ℕ) :
    Z * evolution (walk R U) (2 * k) = evolution (walk R U) (2 * k) * Z := by
  induction k with
  | zero => simp [evolution]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e, evolution, evolution]
    have hw : ∀ j, Z * walk R U j = -(walk R U j * Z) := fun j => by
      calc Z * walk R U j = (Z * walk R U j * Z) * Z := by rw [mul_assoc _ Z Z, D.hZZ, mul_one]
        _ = -(walk R U j * Z) := by rw [D.Z_walk_Z, neg_mul]
    calc Z * (walk R U (2 * k + 1) * (walk R U (2 * k) * evolution (walk R U) (2 * k)))
        = -(walk R U (2 * k + 1) * (Z * walk R U (2 * k)) * evolution (walk R U) (2 * k)) := by
          rw [← mul_assoc Z, hw]; simp only [neg_mul, mul_assoc]
      _ = walk R U (2 * k + 1) * walk R U (2 * k) * (Z * evolution (walk R U) (2 * k)) := by
          rw [hw]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = _ := by rw [ih]; simp only [mul_assoc]

end WalkData

end

end QCertBench.CASQLSP
