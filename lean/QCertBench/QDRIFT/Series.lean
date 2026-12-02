import QCertBench.QDRIFT.Basic

/-!
# QDRIFT: the Liouvillian series (claim `Liouville`, (B1))

`e^{isK} ρ e^{−isK} = e^{sℒ_K}(ρ) = ∑_n sⁿ ℒ_Kⁿ(ρ)/n!`. In the Banach algebra of continuous linear
maps on matrices (spectral norm), `sℒ_K = L_{isK} + R_{−isK}` with left and right multiplication,
which commute; so `e^{sℒ_K} = e^{L_{isK}} e^{R_{−isK}} = L_{e^{isK}} R_{e^{−isK}}`: left
multiplication is a ring homomorphism, and `R(bⁿ) = (R_b)ⁿ` makes the series of `e^{R_b}` that of `R_{e^b}`. The
exponential series of `sℒ_K`, evaluated at `ρ`, is the claimed series.
-/

namespace QCertBench.QDRIFT

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Left multiplication `a ↦ (x ↦ a x)`, a ring homomorphism. -/
def lmulHom : Matrix X X ℂ →+* (Matrix X X ℂ →L[ℂ] Matrix X X ℂ) where
  toFun a := ContinuousLinearMap.mul ℂ (Matrix X X ℂ) a
  map_one' := by ext x : 1; simp
  map_mul' a b := by ext x : 1; simp [Matrix.mul_assoc]
  map_zero' := by ext x : 1; simp
  map_add' a b := by ext x : 1; simp

/-- Right multiplication `b ↦ (x ↦ x b)`, a continuous linear map. -/
def rmulL : Matrix X X ℂ →L[ℂ] (Matrix X X ℂ →L[ℂ] Matrix X X ℂ) :=
  (ContinuousLinearMap.mul ℂ (Matrix X X ℂ)).flip

lemma lmulHom_apply (a x : Matrix X X ℂ) : lmulHom a x = a * x := rfl

lemma rmulL_apply (b x : Matrix X X ℂ) : rmulL b x = x * b := rfl

/-- `R(bⁿ) = (R_b)ⁿ`. -/
lemma rmulL_pow (b : Matrix X X ℂ) : ∀ n : ℕ, rmulL (b ^ n) = rmulL b ^ n := by
  have key : ∀ (n : ℕ) (x : Matrix X X ℂ), (rmulL b ^ n) x = x * b ^ n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, ContinuousLinearMap.mul_apply, ih, rmulL_apply, pow_succ', Matrix.mul_assoc]
  intro n
  ext x : 1
  rw [key, rmulL_apply]

lemma exp_lmulHom (a : Matrix X X ℂ) :
    NormedSpace.exp (lmulHom a) = lmulHom (NormedSpace.exp a) := by
  letI : NormedAlgebra ℚ (Matrix X X ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix X X ℂ →L[ℂ] Matrix X X ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp lmulHom (ContinuousLinearMap.mul ℂ (Matrix X X ℂ)).continuous a).symm

/-- `e^{R_b} = R_{e^b}`: the two exponential series agree term by term. -/
lemma exp_rmulL (b : Matrix X X ℂ) : NormedSpace.exp (rmulL b) = rmulL (NormedSpace.exp b) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (rmulL b)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) b).mapL rmulL
  simp only [map_smul, rmulL_pow] at h2
  exact h1.unique h2

lemma commute_lmul_rmul (a b : Matrix X X ℂ) :
    Commute (lmulHom a) (rmulL b) :=
  ContinuousLinearMap.ext fun x => by
    show lmulHom a (rmulL b x) = rmulL b (lmulHom a x)
    simp only [lmulHom_apply, rmulL_apply, Matrix.mul_assoc]

/-- `sℒ_K = L_{isK} + R_{−isK}`. -/
def gen (K : Matrix X X ℂ) (s : ℝ) : Matrix X X ℂ →L[ℂ] Matrix X X ℂ :=
  lmulHom ((Complex.I * s) • K) + rmulL (-((Complex.I * s) • K))

lemma gen_apply (K : Matrix X X ℂ) (s : ℝ) (x : Matrix X X ℂ) :
    gen K s x = (s : ℂ) • liou K x := by
  simp only [gen, ContinuousLinearMap.add_apply, lmulHom_apply, rmulL_apply, liou_apply, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, smul_sub,
    smul_smul, ← sub_eq_add_neg]
  rw [mul_comm (s : ℂ) Complex.I]

lemma gen_pow_apply (K : Matrix X X ℂ) (s : ℝ) :
    ∀ (n : ℕ) (x : Matrix X X ℂ), (gen K s ^ n) x = (s : ℂ) ^ n • (liou K ^ n) x
  | 0, x => by simp
  | n + 1, x => by
    rw [pow_succ', ContinuousLinearMap.mul_apply, gen_pow_apply K s n, gen_apply, map_smul,
      smul_smul, pow_succ' (liou K), Module.End.mul_apply, pow_succ' (s : ℂ)]

/-- `e^{sℒ_K}(ρ) = e^{isK} ρ e^{−isK}` for Hermitian `K`. -/
lemma exp_gen_apply {K : Matrix X X ℂ} (hK : K.IsHermitian) (s : ℝ) (ρ : Matrix X X ℂ) :
    NormedSpace.exp (gen K s) ρ = conjMap (expI K s) ρ := by
  letI : NormedAlgebra ℚ (Matrix X X ℂ →L[ℂ] Matrix X X ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [gen, NormedSpace.exp_add_of_commute (𝔸 := Matrix X X ℂ →L[ℂ] Matrix X X ℂ)
    (commute_lmul_rmul _ _), exp_lmulHom, exp_rmulL, ContinuousLinearMap.mul_apply,
    lmulHom_apply, rmulL_apply, conjMap_apply, expI_conjTranspose hK,
    ← Matrix.mul_assoc]
  have e : expI K (-s) = NormedSpace.exp (-((Complex.I * (s : ℂ)) • K)) := by
    rw [expI]
    congr 1
    push_cast
    rw [mul_neg, neg_smul]
  rw [e]
  rfl

/-- **The claim `Liouville`** ((B1)–(B2)). -/
theorem liouville : Liouville := by
  intro X _ _ K hK s ρ
  have hD := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (gen K s)).mapL
    (ContinuousLinearMap.apply ℂ (Matrix X X ℂ) ρ)
  rw [ContinuousLinearMap.apply_apply, exp_gen_apply hK] at hD
  convert hD using 1
  funext n
  rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, gen_pow_apply, smul_smul]
  congr 1
  push_cast
  ring

end

end QCertBench.QDRIFT
