import QCertBench.MPFSIM.Statement
import QCertBench.MPFWELL.Main

/-!
# MPFSIM: sanity checks of the statement

Nothing here uses the main theorem. The checks:
* `orderConditions_exist`: for every `m ≥ 1`, item MPFWELL's rounded exponents (10) are positive
  integers whose coefficients satisfy the order conditions (4) (MPFWELL's accepted `Eq10`).
* `symmetricU2_single`, `taylorOrder_single`: for a Hamiltonian with one term (so the terms
  commute), `U₂(δ) = e^{−iHδ}`, and every multiproduct formula with `∑_j a_j = 1` satisfies
  `TaylorOrder`. So the premise of `Eq14` and `Simulation` can hold for every order `2m` and every
  Hermitian `h₀`.
* `hypotheses_hold`: all hypotheses of `Simulation` hold together, for every `m ≥ 1`, every
  Hermitian `h₀`, every `t ≥ 0` and every `ε ∈ (0, 1]`.
-/

namespace QCertBench.MPFSIM.Sanity

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The order conditions can hold** for every order `2m ≥ 2`, with distinct positive integer
exponents (item MPFWELL's (10) at `K = √8 m/π`). -/
theorem orderConditions_exist (m : ℕ) (hm : 0 < m) :
    ∃ (a : Fin m → ℝ) (k : Fin m → ℕ), (∀ j, 0 < k j) ∧ Function.Injective k ∧
      MPFWELL.OrderConditions m (fun j => (k j : ℝ)) a := by
  obtain ⟨hinj, hpos, hord, -⟩ :=
    MPFWELL.statement.2.2.2.2.1.1 m hm (Real.sqrt 8 * m / Real.pi) le_rfl
  exact ⟨_, _, hpos, hinj, hord⟩

/-- With one term, `U₂(δ) = e^{−ih₀δ/2} e^{−ih₀δ/2} = e^{−ih₀δ}`. -/
theorem symmetricU2_single (h₀ : Matrix ι ι ℂ) (δ : ℝ) :
    MPFWELL.symmetricU2 (fun _ : Fin 1 => h₀) δ = evolution (fun _ : Fin 1 => h₀) δ := by
  set G : Matrix ι ι ℂ := -(Complex.I • h₀)
  have hU : MPFWELL.symmetricU2 (fun _ : Fin 1 => h₀) δ =
      NormedSpace.exp ((δ * (1 / 2 : ℝ)) • G) * NormedSpace.exp ((δ * (1 / 2 : ℝ)) • G) := by
    simp [MPFWELL.symmetricU2, TROTTER.productFormula, List.ofFn_succ, G]
  rw [hU, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  simp only [evolution, Finset.univ_unique, Finset.sum_singleton]
  congr 2
  ring

/-- With one term, every multiproduct formula with `∑_j a_j = 1` is `e^{−iHΔ}`. -/
theorem multiproduct_single (h₀ : Matrix ι ι ℂ) {M : ℕ} (a : Fin M → ℝ) (k : Fin M → ℕ)
    (hk : ∀ j, 0 < k j) (ha : ∑ j, a j = 1) (Δ : ℝ) :
    MPFWELL.multiproduct (MPFWELL.symmetricU2 (fun _ : Fin 1 => h₀)) a k Δ =
      evolution (fun _ : Fin 1 => h₀) Δ := by
  simp only [MPFWELL.multiproduct, symmetricU2_single]
  have hj : ∀ j, evolution (fun _ : Fin 1 => h₀) (Δ / k j) ^ k j =
      evolution (fun _ : Fin 1 => h₀) Δ := by
    intro j
    rw [evolution, evolution, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    have : (k j : ℝ) ≠ 0 := by exact_mod_cast (hk j).ne'
    field_simp
  simp only [hj, ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, ha, Complex.ofReal_one, one_smul]

/-- **`TaylorOrder` holds** for one term, for every order, whenever `∑_j a_j = 1`. -/
theorem taylorOrder_single (h₀ : Matrix ι ι ℂ) {M : ℕ} (a : Fin M → ℝ) (k : Fin M → ℕ)
    (hk : ∀ j, 0 < k j) (ha : ∑ j, a j = 1) (m : ℕ) :
    TaylorOrder (fun _ : Fin 1 => h₀) a k m := by
  intro n _
  have h0 : (fun Δ => MPFWELL.multiproduct (MPFWELL.symmetricU2 (fun _ : Fin 1 => h₀)) a k Δ -
      evolution (fun _ : Fin 1 => h₀) Δ) = fun _ => 0 := by
    funext Δ
    rw [multiproduct_single h₀ a k hk ha, sub_self]
  rw [h0]
  simp

/-- **All hypotheses of `Simulation` hold together**: for every `m ≥ 1`, Hermitian `h₀`, `t ≥ 0`
and `ε ∈ (0, 1]`, item MPFWELL's rounded exponents and coefficients with the one-term Hamiltonian
`h₀`. -/
theorem hypotheses_hold (m : ℕ) (hm : 1 ≤ m) (h₀ : Matrix ι ι ℂ) (hh : h₀.IsHermitian) :
    ∃ (a : Fin m → ℝ) (k : Fin m → ℕ),
      (∀ γ : Fin 1, ((fun _ : Fin 1 => h₀) γ).IsHermitian) ∧ (∀ j, 0 < k j) ∧
      MPFWELL.OrderConditions m (fun j => (k j : ℝ)) a ∧
      TaylorOrder (fun _ : Fin 1 => h₀) a k m := by
  obtain ⟨a, k, hk, -, hord⟩ := orderConditions_exist m hm
  have ha : ∑ j, a j = 1 := by
    have := hord 0 hm
    simpa using this
  exact ⟨a, k, fun _ => hh, hk, hord, taylorOrder_single h₀ a k hk ha m⟩

end

end QCertBench.MPFSIM.Sanity
