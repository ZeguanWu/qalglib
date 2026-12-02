import QCertBench.TROTTER.Main

/-!
# TROTTER: sanity checks

The hypotheses of each claim can hold together, with non-commuting summands where the claim is
about non-commuting summands (AGENTS.md §3 step 2.3):
* `lieTrotter_hyps`: the hypotheses of `Lemma6` (both parts) and `Corollary7` for `p = 1`,
  `Υ = 1`, `Γ = 2`, with the anti-Hermitian, non-commuting summands `iσ_x`, `iσ_z`;
* `exact_hyps`: for every order `p` and every number of stages `Υ ≥ 1`, an instance of the
  same hypotheses (one summand `iσ_z ≠ 0`, coefficients `1/Υ`; the formula is exact);
* `pauli_hyps`: the hypotheses of `Eq517`, `Eqs54_55`, `BlockFirstOrder`, `BlockLimit` and
  `NCTheorem43` for the Hermitian, non-commuting `σ_x`, `σ_z`.
-/

namespace QCertBench.TROTTER.Sanity

open Matrix Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator

/-- Pauli `X`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Z`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem σx_hermitian : σx.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx]

theorem σz_hermitian : σz.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz]

theorem σx_σz_ne : σx * σz ≠ σz * σx := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [σx, σz, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem σz_ne_zero : σz ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [σz] at h00

/-- The hypotheses of `Lemma6` and `Corollary7` hold together for the Lie–Trotter formula with
the non-commuting anti-Hermitian summands `iσ_x`, `iσ_z` (`p = 1`, `Υ = 1`, `Γ = 2`). -/
theorem lieTrotter_hyps :
    (∀ (υ : Fin 1) (γ : Fin 2), |(fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) υ γ| ≤ 1) ∧
    (∀ γ, (![Complex.I • σx, Complex.I • σz] γ)ᴴ = -(![Complex.I • σx, Complex.I • σz] γ)) ∧
    IsOrder 1 (productFormula (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1)
        ![Complex.I • σx, Complex.I • σz])
      (∑ γ, ![Complex.I • σx, Complex.I • σz] γ) ∧
    (Complex.I • σx) * (Complex.I • σz) ≠ (Complex.I • σz) * (Complex.I • σx) := by
  refine ⟨fun _ _ => by norm_num, ?_, lieTrotterFirstOrder _ 2 _, ?_⟩
  · intro γ
    fin_cases γ
    · exact antiHermitian_I_smul σx_hermitian
    · exact antiHermitian_I_smul σz_hermitian
  · intro h
    apply σx_σz_ne
    simp only [smul_mul_smul_comm] at h
    exact smul_right_injective _ (mul_ne_zero Complex.I_ne_zero Complex.I_ne_zero) h

/-- For every order `p` and every `Υ ≥ 1`, the hypotheses of `Lemma6` and `Corollary7` hold
together: one summand `iσ_z ≠ 0` and coefficients `1/Υ`, so `𝒮(t) = (e^{(t/Υ) iσ_z})^Υ = e^{tH}`. -/
theorem exact_hyps (p Υ : ℕ) (hΥ : 1 ≤ Υ) :
    (∀ (υ : Fin Υ) (γ : Fin 1), |(fun (_ : Fin Υ) (_ : Fin 1) => 1 / (Υ : ℝ)) υ γ| ≤ 1) ∧
    (∀ γ, (![Complex.I • σz] γ)ᴴ = -(![Complex.I • σz] γ)) ∧
    IsOrder p (productFormula (fun (_ : Fin Υ) (_ : Fin 1) => 1 / (Υ : ℝ)) (fun _ => 1)
        ![Complex.I • σz])
      (∑ γ, ![Complex.I • σz] γ) ∧
    Complex.I • σz ≠ 0 := by
  have hΥ' : (1 : ℝ) ≤ Υ := by exact_mod_cast hΥ
  refine ⟨fun _ _ => ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 hΥ'
  · intro γ
    fin_cases γ
    exact antiHermitian_I_smul σz_hermitian
  · have hexact : productFormula (fun (_ : Fin Υ) (_ : Fin 1) => 1 / (Υ : ℝ)) (fun _ => 1)
        ![Complex.I • σz] = fun t => NormedSpace.exp (t • ∑ γ, ![Complex.I • σz] γ) := by
      funext t
      rw [Fin.sum_univ_one, exp_smul_eq_pow _ t (r := Υ) (by omega)]
      simp [productFormula, List.ofFn_const, List.reverse_replicate, List.prod_replicate,
        div_eq_mul_inv]
    unfold IsOrder
    rw [hexact]
    simpa using isBigO_zero (fun t : ℝ => t ^ (p + 1)) (𝓝 (0 : ℝ))
  · exact smul_ne_zero Complex.I_ne_zero σz_ne_zero

/-- The hypotheses of the LL claims, the block's claims and NC Theorem 4.3 hold together for the
non-commuting Hermitian `σ_x`, `σ_z` (as `H₁, H₂`, as `A, B`, and as the block's `H₁, H₂` with
`m = 2`), with the common norm bound `Λ = ‖σ_x‖ + ‖σ_z‖`; the times, step counts and accuracies
(`Δt, t ≥ 0`, `L, r ≥ 1`, `ε > 0`) can be chosen freely. -/
theorem pauli_hyps :
    σx.IsHermitian ∧ σz.IsHermitian ∧ σx * σz ≠ σz * σx ∧
    (∀ j, (![σx, σz] j).IsHermitian) ∧ (∀ j, ‖![σx, σz] j‖ ≤ ‖σx‖ + ‖σz‖) :=
  ⟨σx_hermitian, σz_hermitian, σx_σz_ne,
    fun j => by fin_cases j <;> simp [σx_hermitian, σz_hermitian],
    fun j => by fin_cases j <;> simp⟩

end QCertBench.TROTTER.Sanity
