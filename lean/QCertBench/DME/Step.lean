import QCertBench.DME.Swap
import QCertBench.QDRIFT.Norms
import QCertBench.QDRIFT.Step

/-!
# DME: one step exactly (claim `OneStep`, KLLR17 (96))

* `conj_expand`: `(c𝟙 + dS)N(c𝟙 + eS) = c²N + ce NS + dc SN + de SNS`.
* The partial traces over the copy of `N`, `NS`, `SN` and `SNS` for `N = X ⊗ ρ` (on `A × A₁`) and for
  `N = σ ⊗ ρ` (on `(A × B) × A₁`, with `S_{AA₁} ⊗ 𝟙_B`).
* `lmrStep_eq`: one step is `cos²Δ id − sin Δ cos Δ ℒ_ρ + sin²Δ R_ρ`, with QDRIFT's `ℒ_ρ = i[ρ, ·]` and
  the replacement map `R_ρ(X) = Tr(X) ρ`; with a reference `B` this is (96).
-/

namespace QCertBench.DME

open Matrix Complex QCertBench.CPTP QCertBench.DIAMOND QCertBench.DENSITY QCertBench.QDRIFT
open scoped Kronecker

noncomputable section

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conj_expand (c d e : ℂ) (S N : Matrix ι ι ℂ) :
    (c • (1 : Matrix ι ι ℂ) + d • S) * N * (c • 1 + e • S) =
      (c * c) • N + (c * e) • (N * S) + (d * c) • (S * N) + (d * e) • (S * N * S) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  module

variable {Y Z : Type*} [Fintype Z]

theorem traceRight_add (M N : Matrix (Y × Z) (Y × Z) ℂ) :
    traceRight (M + N) = traceRight M + traceRight N := by
  ext a b
  simp [traceRight, Finset.sum_add_distrib]

theorem traceRight_smul (c : ℂ) (M : Matrix (Y × Z) (Y × Z) ℂ) :
    traceRight (c • M) = c • traceRight M := by
  ext a b
  simp [traceRight, Finset.mul_sum]

end General

/-- The coefficients of the expansion with `c = cos Δ`, `d = −i sin Δ`, `e = i sin Δ`. -/
theorem coeffs (Δ : ℝ) :
    ((Real.cos Δ : ℝ) : ℂ) * ((Real.cos Δ : ℝ) : ℂ) = ((Real.cos Δ ^ 2 : ℝ) : ℂ) ∧
    ((Real.cos Δ : ℝ) : ℂ) * (I * ((Real.sin Δ : ℝ) : ℂ)) =
      I * ((Real.sin Δ * Real.cos Δ : ℝ) : ℂ) ∧
    (I * ((-Real.sin Δ : ℝ) : ℂ)) * ((Real.cos Δ : ℝ) : ℂ) =
      -(I * ((Real.sin Δ * Real.cos Δ : ℝ) : ℂ)) ∧
    (I * ((-Real.sin Δ : ℝ) : ℂ)) * (I * ((Real.sin Δ : ℝ) : ℂ)) = ((Real.sin Δ ^ 2 : ℝ) : ℂ) := by
  refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, ?_⟩
  rw [Complex.ofReal_neg, Complex.ofReal_pow]
  linear_combination (-(Real.sin Δ : ℂ) ^ 2) * I_sq

theorem expI_swap_neg (A : Type) [Fintype A] [DecidableEq A] (Δ : ℝ) :
    expI (swap A) (-Δ) = ((Real.cos Δ : ℝ) : ℂ) • (1 : Matrix (A × A) (A × A) ℂ) +
      (I * ((-Real.sin Δ : ℝ) : ℂ)) • swap A := by
  rw [expI_of_sq_eq_one (partialSwap A).2.1, Real.cos_neg, Real.sin_neg]

theorem expI_swapAB (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Δ : ℝ) : expI (swapAB A B) Δ = ((Real.cos Δ : ℝ) : ℂ) • (1 : Matrix ((A × B) × A) _ ℂ) +
      (I * ((Real.sin Δ : ℝ) : ℂ)) • swapAB A B :=
  expI_of_sq_eq_one (swapAB_mul_self A B) Δ

theorem expI_swapAB_neg (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Δ : ℝ) : expI (swapAB A B) (-Δ) = ((Real.cos Δ : ℝ) : ℂ) • (1 : Matrix ((A × B) × A) _ ℂ) +
      (I * ((-Real.sin Δ : ℝ) : ℂ)) • swapAB A B := by
  rw [expI_of_sq_eq_one (swapAB_mul_self A B), Real.cos_neg, Real.sin_neg]

section OnA

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The replacement map `R_ρ(X) = Tr(X) ρ`. -/
def repl (ρ : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun X := trace X • ρ
  map_add' X Y := by rw [trace_add, add_smul]
  map_smul' c X := by rw [trace_smul, smul_eq_mul, mul_smul]; rfl

omit [DecidableEq A] in
theorem repl_apply (ρ X : Matrix A A ℂ) : repl ρ X = trace X • ρ := rfl

omit [DecidableEq A] in
theorem trR_kron (X ρ : Matrix A A ℂ) : traceRight (X ⊗ₖ ρ) = trace ρ • X := by
  ext a a'
  simp [traceRight, trace, kroneckerMap_apply, Finset.mul_sum, mul_comm]

theorem trR_kron_swap (X ρ : Matrix A A ℂ) : traceRight ((X ⊗ₖ ρ) * swap A) = X * ρ := by
  ext a a'
  simp only [traceRight, of_apply, swap_eq_perm, mul_perm_apply, kroneckerMap_apply]
  rw [mul_apply]

theorem trR_swap_kron (X ρ : Matrix A A ℂ) : traceRight (swap A * (X ⊗ₖ ρ)) = ρ * X := by
  ext a a'
  simp only [traceRight, of_apply, swap_eq_perm, perm_mul_apply (swap_involutive A),
    kroneckerMap_apply]
  rw [mul_apply]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem trR_swap_kron_swap (X ρ : Matrix A A ℂ) :
    traceRight (swap A * (X ⊗ₖ ρ) * swap A) = trace X • ρ := by
  ext a a'
  simp only [traceRight, of_apply, swap_eq_perm, mul_perm_apply, perm_mul_apply (swap_involutive A),
    kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply, Finset.sum_mul]

/-- **One step as a map** on `A`: `X ↦ cos²Δ X − i sin Δ cos Δ [ρ, X] + sin²Δ Tr(X) ρ`. -/
theorem lmrStep_eq {ρ : Matrix A A ℂ} (hρ : trace ρ = 1) (Δ : ℝ) :
    lmrStep ρ Δ = ((Real.cos Δ ^ 2 : ℝ) : ℂ) • LinearMap.id -
      ((Real.sin Δ * Real.cos Δ : ℝ) : ℂ) • liou ρ + ((Real.sin Δ ^ 2 : ℝ) : ℂ) • repl ρ := by
  refine LinearMap.ext fun X => ?_
  obtain ⟨h1, h2, h3, h4⟩ := coeffs Δ
  have hstep : lmrStep ρ Δ X =
      traceRight (expI (swap A) (-Δ) * (X ⊗ₖ ρ) * expI (swap A) Δ) := rfl
  rw [hstep, expI_swap_neg, expI_of_sq_eq_one (partialSwap A).2.1, conj_expand, h1, h2, h3, h4,
    traceRight_add, traceRight_add, traceRight_add, traceRight_smul, traceRight_smul,
    traceRight_smul, traceRight_smul, trR_kron, trR_kron_swap, trR_swap_kron, trR_swap_kron_swap,
    hρ]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    liou_apply, repl_apply]
  module

end OnA

section OnAB

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem trR_kronAB (σ : Matrix (A × B) (A × B) ℂ) (ρ : Matrix A A ℂ) :
    traceRight (σ ⊗ₖ ρ) = trace ρ • σ := by
  ext p q
  simp [traceRight, trace, kroneckerMap_apply, Finset.mul_sum, mul_comm]

theorem trR_kronAB_swap (σ : Matrix (A × B) (A × B) ℂ) (ρ : Matrix A A ℂ) :
    traceRight ((σ ⊗ₖ ρ) * swapAB A B) = σ * (ρ ⊗ₖ (1 : Matrix B B ℂ)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [traceRight, of_apply, swapAB_eq_perm, mul_perm_apply, kroneckerMap_apply]
  simp only [mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem trR_swap_kronAB (σ : Matrix (A × B) (A × B) ℂ) (ρ : Matrix A A ℂ) :
    traceRight (swapAB A B * (σ ⊗ₖ ρ)) = (ρ ⊗ₖ (1 : Matrix B B ℂ)) * σ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [traceRight, of_apply, swapAB_eq_perm, perm_mul_apply (swapAB_involutive A B),
    kroneckerMap_apply]
  simp only [mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem trR_swap_kronAB_swap (σ : Matrix (A × B) (A × B) ℂ) (ρ : Matrix A A ℂ) :
    traceRight (swapAB A B * (σ ⊗ₖ ρ) * swapAB A B) = ρ ⊗ₖ traceLeft σ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [traceRight, traceLeft, of_apply, swapAB_eq_perm, mul_perm_apply,
    perm_mul_apply (swapAB_involutive A B), kroneckerMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- `R_ρ ⊗ 1_B` maps `σ` to `ρ ⊗ Tr_A σ`. -/
theorem tensorId_repl (ρ : Matrix A A ℂ) (σ : Matrix (A × B) (A × B) ℂ) :
    tensorId (repl ρ) B σ = ρ ⊗ₖ traceLeft σ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [tensorId_apply, repl_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply, of_apply,
    kroneckerMap_apply, traceLeft]
  exact mul_comm _ _

/-- **The claim `OneStep`** ((96)). -/
theorem oneStep : OneStep := by
  intro A B _ _ _ _ ρ hρ ε σ
  obtain ⟨h1, h2, h3, h4⟩ := coeffs ε
  have hlit : traceRight (expI (swapAB A B) (-ε) * (σ ⊗ₖ ρ) * expI (swapAB A B) ε) =
      ((Real.cos ε ^ 2 : ℝ) : ℂ) • σ -
        (I * ((Real.sin ε * Real.cos ε : ℝ) : ℂ)) •
          ((ρ ⊗ₖ (1 : Matrix B B ℂ)) * σ - σ * (ρ ⊗ₖ (1 : Matrix B B ℂ))) +
        ((Real.sin ε ^ 2 : ℝ) : ℂ) • (ρ ⊗ₖ traceLeft σ) := by
    rw [expI_swapAB_neg, expI_swapAB, conj_expand, h1, h2, h3, h4, traceRight_add,
      traceRight_add, traceRight_add, traceRight_smul, traceRight_smul, traceRight_smul,
      traceRight_smul, trR_kronAB, trR_kronAB_swap, trR_swap_kronAB, trR_swap_kronAB_swap, hρ.2]
    module
  refine ⟨hlit, ?_⟩
  rw [hlit, lmrStep_eq hρ.2, tensorId_add, tensorId_sub, tensorId_smul', tensorId_smul',
    tensorId_smul', tensorId_id']
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    tensorId_liou, tensorId_repl]
  module

end OnAB

end

end QCertBench.DME
