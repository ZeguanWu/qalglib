import QCertBench.GENTLEMEAS.Pure
import QCertBench.FVDG.Main
import QCertBench.DIAMOND.Channel

/-!
# GENTLEMEAS: Lemma 8 (mixed state)

For `ρ = P = uu*` pure and a state `σ`:

* `D² ≤ 1 − F`: item FVDG's `D ≤ √(1 − F_root²)` with `F_root² = F` (`fidelityConvention`).
* `D ≥ 1 − F`: Winter's argument.
  - The pinching `κ_*(A) = PAP + (1 − P)A(1 − P)` is a trace-preserving Kraus map, so
    `‖κ_*(P − σ)‖₁ ≤ ‖P − σ‖₁` (item DIAMOND's `traceNorm_kraus_le`, Winter's "monotonicity of `‖·‖₁`
    under quantum operations").
  - `B = 2P − 1` is unitary, so `|Tr(Bκ_*(A))| ≤ ‖κ_*(A)‖₁` (DIAMOND's `norm_hsInner_le_of_norm_le_one`).
  - The pinching leaves `B` fixed: `PBP + (1 − P)B(1 − P) = B`. So `Tr(Bκ_*(A)) = Tr(BA)`.
  - For `A = P − σ`, `Tr(BA) = 2 − 2F`. Hence `2(1 − F) ≤ ‖P − σ‖₁ = 2D`.
-/

namespace QCertBench.GENTLEMEAS

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY QCertBench.HELSTROM
  QCertBench.DIAMOND
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **`D ≥ 1 − F`** for a pure `ρ` and a state `σ`, by Winter's pinching argument. -/
theorem one_sub_le_traceDist {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) {σ : Matrix ι ι ℂ}
    (hσ : IsDensity σ) : 1 - winterF (ketbra u) σ ≤ traceDist (ketbra u) σ := by
  set P := ketbra u with hPdef
  have hPH : Pᴴ = P := (posSemidef_ketbra u).isHermitian.eq
  have hPP : P * P = P := by
    rw [hPdef, ketbra_eq_vecMulVec, vecMulVec_mul_vecMulVec]
    have h1 : (inner ℂ u u : ℂ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    have h2 : star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp u = 1 := by
      first
        | exact h1
        | (rw [dotProduct_comm]; exact h1)
    rw [h2, one_smul]
  have htrP : trace P = 1 := (isDensity_ketbra hu).2
  -- the pinching, as a Kraus map with operators `P` and `1 − P`
  let K : Fin 2 → Matrix ι ι ℂ := ![P, 1 - P]
  have hK : ∑ s, (K s)ᴴ * K s = 1 := by
    simp only [Fin.sum_univ_two, K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      conjTranspose_sub, conjTranspose_one, hPH]
    rw [hPP, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  set A := P - σ with hA
  have hcontr := traceNorm_kraus_le K hK A
  -- the unitary `B = 2P − 1`
  set B : Matrix ι ι ℂ := (2 : ℂ) • P - 1 with hB
  have hBH : Bᴴ = B := by
    rw [hB, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hPH, star_ofNat]
  have hBB : Bᴴ * B = 1 := by
    rw [hBH, hB]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, Matrix.one_mul,
      Matrix.mul_one]
    module
  have hBnorm : ‖B‖ ≤ 1 := norm_le_one_of_isometry hBB
  -- the pinching fixes `B`
  have hfix : P * B * P + (1 - P) * B * (1 - P) = B := by
    rw [hB]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      hPP]
    module
  have htrace : hsInner B (∑ s, K s * A * (K s)ᴴ) = trace (B * A) := by
    rw [hsInner, hBH, Matrix.mul_sum, trace_sum]
    have hterm : ∀ s, trace (B * (K s * A * (K s)ᴴ)) = trace ((K s)ᴴ * B * K s * A) := by
      intro s
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    simp only [hterm, ← trace_add, ← Matrix.add_mul, Fin.sum_univ_two, K, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, conjTranspose_sub, conjTranspose_one, hPH]
    rw [hfix]
  have hBA : trace (B * A) = 2 - 2 * trace (P * σ) := by
    rw [hA, hB, mul_sub, sub_mul, sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.one_mul, hPP, trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, htrP, hσ.2]
    simp only [smul_eq_mul]
    ring
  have hlow : 2 - 2 * winterF P σ ≤ traceNorm A := by
    have h1 := norm_hsInner_le_of_norm_le_one (A := ∑ s, K s * A * (K s)ᴴ) hBnorm
    rw [htrace, hBA] at h1
    have h2 : (2 - 2 * trace (P * σ)).re ≤ ‖2 - 2 * trace (P * σ)‖ := Complex.re_le_norm _
    have h3 : (2 - 2 * trace (P * σ)).re = 2 - 2 * winterF P σ := by
      simp [winterF]
    linarith
  rw [traceDist]
  linarith

/-- **`D² ≤ 1 − F`** for a pure `ρ` and a state `σ`, from item FVDG. -/
theorem traceDist_sq_le {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) {σ : Matrix ι ι ℂ}
    (hσ : IsDensity σ) : traceDist (ketbra u) σ ^ 2 ≤ 1 - winterF (ketbra u) σ := by
  have h := (FVDG.block_claim ι (ketbra u) σ (isDensity_ketbra hu) hσ).2
  rw [fidelityConvention ι u σ hu hσ]
  have hD : 0 ≤ traceDist (ketbra u) σ := by
    rw [traceDist]
    exact div_nonneg (HELSTROM.traceNorm_nonneg _) (by norm_num)
  have hF := ((FIDELITY.statement.2.2.1 ι).2 (ketbra u) σ (isDensity_ketbra hu) hσ)
  have hy : 0 ≤ 1 - fidelity (ketbra u) σ ^ 2 := by nlinarith [hF.1, hF.2.1]
  calc traceDist (ketbra u) σ ^ 2 ≤ √(1 - fidelity (ketbra u) σ ^ 2) ^ 2 :=
        pow_le_pow_left₀ hD h 2
    _ = 1 - fidelity (ketbra u) σ ^ 2 := Real.sq_sqrt hy

/-- **`Lemma8`**: `D ≥ 1 − F ≥ D²`. -/
theorem lemma8 : Lemma8 := fun _ _ _ _ _ hu hσ => ⟨one_sub_le_traceDist hu hσ, traceDist_sq_le hu hσ⟩

end QCertBench.GENTLEMEAS
