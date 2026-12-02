import QCertBench.DME.Statement
import QCertBench.QDRIFT.Series
import QCertBench.QDRIFT.Basic

/-!
# DME: the expansion (94) (claim `Eq94`)

* `exp_kron_one`: `e^Y ⊗ 𝟙 = e^{Y ⊗ 𝟙}` (KLLR17 p. 26, "`e^{−iρ_Aε} ⊗ 𝟙_B = e^{−i(ρ_A⊗𝟙_B)ε}`"): the map
  `X ↦ X ⊗ 𝟙` is linear, continuous and multiplicative, so it carries the exponential series of `Y` to
  that of `Y ⊗ 𝟙`.
* (94) is then QDRIFT's `liouville` (Cam18 (B1)–(B2), the Hadamard series written with the Liouvillian)
  for the Hermitian `ρ ⊗ 𝟙` and `s = −ε`.
-/

namespace QCertBench.DME

open Matrix Complex QCertBench.DENSITY QCertBench.QDRIFT
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `X ↦ X ⊗ 𝟙_B` as a linear map. -/
def kronOne : Matrix A A ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix B B ℂ)
  map_add' X Y := Matrix.add_kronecker X Y 1
  map_smul' c X := Matrix.smul_kronecker c X 1

theorem kron_one_pow (X : Matrix A A ℂ) :
    ∀ n : ℕ, (X ⊗ₖ (1 : Matrix B B ℂ)) ^ n = (X ^ n) ⊗ₖ (1 : Matrix B B ℂ)
  | 0 => by rw [pow_zero, pow_zero, one_kronecker_one]
  | n + 1 => by
    rw [pow_succ, kron_one_pow X n, ← mul_kronecker_mul, Matrix.one_mul, pow_succ]

/-- `e^Y ⊗ 𝟙 = e^{Y ⊗ 𝟙}`. -/
theorem exp_kron_one (Y : Matrix A A ℂ) :
    NormedSpace.exp Y ⊗ₖ (1 : Matrix B B ℂ) = NormedSpace.exp (Y ⊗ₖ (1 : Matrix B B ℂ)) := by
  let L : Matrix A A ℂ →L[ℂ] Matrix (A × B) (A × B) ℂ :=
    LinearMap.toContinuousLinearMap (kronOne (A := A) (B := B))
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Y).mapL L
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Y ⊗ₖ (1 : Matrix B B ℂ))
  have e : (fun n : ℕ => L (((n.factorial : ℂ)⁻¹) • Y ^ n)) =
      fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Y ⊗ₖ (1 : Matrix B B ℂ)) ^ n := by
    funext n
    rw [map_smul, kron_one_pow]
    rfl
  rw [e] at h1
  exact h1.unique h2

/-- `e^{isX} ⊗ 𝟙 = e^{is(X ⊗ 𝟙)}`. -/
theorem expI_kron_one (X : Matrix A A ℂ) (s : ℝ) :
    expI X s ⊗ₖ (1 : Matrix B B ℂ) = expI (X ⊗ₖ (1 : Matrix B B ℂ)) s := by
  rw [expI, expI, exp_kron_one, Matrix.smul_kronecker]

theorem isHermitian_kron_one {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    (X ⊗ₖ (1 : Matrix B B ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hX.eq, conjTranspose_one]

/-- **The claim `Eq94`**. -/
theorem eq94 : Eq94 := by
  intro A B _ _ _ _ ρ hρ ε σ
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hK := isHermitian_kron_one (B := B) hH
  refine ⟨expI_kron_one ρ (-ε), ?_⟩
  have h := liouville (A × B) (ρ ⊗ₖ (1 : Matrix B B ℂ)) hK (-ε) σ
  convert h using 1
  rw [conjMap_apply, ← expI_kron_one, conjTranspose_kronecker, expI_conjTranspose hH, neg_neg,
    conjTranspose_one]

end

end QCertBench.DME
