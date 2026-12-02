import QCertBench.QUNIONBOUND.Statement
import QCertBench.DENSITY.Basic

/-!
# QUNIONBOUND: sanity checks

Checks of the definitions in `QCertBench.QUNIONBOUND.Statement` and of the non-vacuity of its
claims. Not used by the proof.

* All `ε_i = 0`, any `N`: for every density operator `ρ` and `P_i = I`, the hypotheses hold with
  `ε = 0`, `ρ_N = ρ` and probability `1` (`allZero_hyps`, `allZero_post`).
* `N = 1` with `ε_1 > 0`: `ρ = I/2` on a qubit and `P_1 = |0⟩⟨0|` give `ε_1 = 1/2`, probability
  `1/2` and `ρ_1 = |0⟩⟨0|` (`one_hyps`, `one_post`).
* Gao's `D(ρ, σ) = tr √((ρ − σ)(ρ − σ)†)` is TRACEDIST's `traceNorm (ρ − σ)` for Hermitian
  `ρ − σ` (`gaoD_eq`), and `traceDist = traceNorm / 2` (`traceDist_eq`).
-/

namespace QCertBench.QUNIONBOUND.Sanity

open Matrix QCertBench.TRACEDIST QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

lemma isProj_one {ι : Type} [Fintype ι] [DecidableEq ι] : IsProj (1 : Matrix ι ι ℂ) :=
  ⟨conjTranspose_one, Matrix.one_mul 1⟩

lemma seqProd_ones {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) :
    seqProd (fun _ : Fin N => (1 : Matrix ι ι ℂ)) = 1 := by
  simp [seqProd]

/-- All `ε_i = 0`, for every `N` and every state: `P_i = I`. -/
theorem allZero_hyps {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensity ρ) :
    (∀ i : Fin N, IsProj (1 : Matrix ι ι ℂ)) ∧
      (∀ i : Fin N, trace ((1 : Matrix ι ι ℂ) * ρ) = 1 - ((0 : ℝ) : ℂ)) ∧
      seqProb ρ (fun _ : Fin N => (1 : Matrix ι ι ℂ)) = 1 := by
  refine ⟨fun _ => isProj_one, fun _ => by simp [hρ.2], ?_⟩
  simp [seqProb, seqOut, seqProd_ones, hρ.2]

theorem allZero_post {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensity ρ) : postState ρ (fun _ : Fin N => (1 : Matrix ι ι ℂ)) = ρ := by
  simp [postState, seqOut, seqProd_ones, hρ.2]

/-- `|0⟩⟨0|` on a qubit. -/
def p0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 0 1

/-- `I/2` on a qubit. -/
def half : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • 1

lemma isProj_p0 : IsProj p0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [p0, conjTranspose_apply, Matrix.single_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [p0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

lemma isDensity_half : IsDensity half := by
  refine ⟨?_, ?_⟩
  · exact Matrix.PosSemidef.one.smul (by norm_num [Complex.le_def])
  · norm_num [half, Matrix.trace_smul]

/-- `N = 1`, `ρ = I/2`, `P_1 = |0⟩⟨0|`: the hypotheses hold with `ε_1 = 1/2`, and the probability
`1/2` is positive. -/
theorem one_hyps :
    IsDensity half ∧ (∀ i : Fin 1, IsProj ((fun _ : Fin 1 => p0) i)) ∧
      (∀ i : Fin 1, trace ((fun _ : Fin 1 => p0) i * half) = 1 - (((1 / 2 : ℝ)) : ℂ)) ∧
      seqProb half (fun _ : Fin 1 => p0) = 1 / 2 := by
  refine ⟨isDensity_half, fun _ => isProj_p0, fun _ => ?_, ?_⟩
  · simp [p0, half, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single_apply]
    norm_num
  · simp [seqProb, seqOut, seqProd, p0, half, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.single_apply, conjTranspose_apply]

theorem one_post : postState half (fun _ : Fin 1 => p0) = p0 := by
  have h : seqOut half (fun _ : Fin 1 => p0) = (1 / 2 : ℂ) • p0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [seqOut, seqProd, p0, half, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
        conjTranspose_apply]
  rw [postState, h, Matrix.trace_smul, smul_smul]
  have : trace p0 = 1 := by simp [p0, Matrix.trace, Fin.sum_univ_two, Matrix.single_apply]
  rw [this]
  norm_num

/-- Gao's `D(ρ, σ) = tr √((ρ − σ)(ρ − σ)†)` agrees with TRACEDIST's `‖ρ − σ‖₁ = Tr √((ρ − σ)†(ρ − σ))`
when `ρ − σ` is Hermitian. -/
theorem gaoD_eq {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (trace (cfc Real.sqrt (A * Aᴴ))).re = traceNorm A := by
  rw [traceNorm, hA.eq]

theorem traceDist_eq {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    traceDist ρ σ = traceNorm (ρ - σ) / 2 :=
  rfl

end

end QCertBench.QUNIONBOUND.Sanity
