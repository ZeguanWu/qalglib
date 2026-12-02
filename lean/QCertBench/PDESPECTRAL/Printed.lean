import QCertBench.PDESPECTRAL.Norms
import QCertBench.PDESPECTRAL.Sanity

/-!
# PDESPECTRAL: evidence against two printed claims

These are not claims of the item. They are the Lean evidence recorded in `ITEM.md`.
* **R5, Lemma 9 as printed** (4.63)–(4.65), specialized to `d = 2`: "if `σ_max(M_j) ≤ s^max_j` and
  `σ_min(M_j) ≥ s^min_j`, then `κ_L ≤ ∑ s^max_j / ∑ s^min_j`" for the Kronecker sum
  `L = M₁ ⊗ I + I ⊗ M₂`. With `M₁ = diag(1, 2)` and `M₂ = (−1/2)`, `L = diag(1/2, 3/2)` has
  `κ_L = 3 > 5/3`.
* **R8, Lemma 8's `σ_max(D̄^{(2)}_n) ≤ n⁴` for every `n ≥ 1`**, as printed: at `n = 1`,
  `D̄^{(2)}_1 = [[1, −1], [1, 1]]` maps `(1, −1)` to `(2, 0)`, so `σ_max ≥ √2 > 1`.

`κ_L ≤ K` is written `CondLe L K`: `‖Lx‖ ‖y‖ ≤ K ‖x‖ ‖Ly‖` for all `x`, `y`, i.e.
`σ_max(L) ≤ K σ_min(L)`.
-/

namespace QCertBench.PDESPECTRAL

open Matrix Finset

noncomputable section

/-- The Kronecker sum `M₁ ⊗ I + I ⊗ M₂` (4.63) with `d = 2`. -/
def kronSum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M₁ : Matrix ι ι ℂ) (M₂ : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.kronecker M₁ (1 : Matrix κ κ ℂ) + Matrix.kronecker (1 : Matrix ι ι ℂ) M₂

/-- `κ_L ≤ K`: `σ_max(L) ≤ K σ_min(L)`, written `‖Lx‖ ‖y‖ ≤ K ‖x‖ ‖Ly‖` for all `x`, `y`. -/
def CondLe {ι : Type} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℂ) (K : ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℂ ι,
    ‖Matrix.toEuclideanLin L x‖ * ‖y‖ ≤ K * (‖x‖ * ‖Matrix.toEuclideanLin L y‖)

/-- **Lemma 9 as printed**, with `d = 2` (CLO20 (4.63)–(4.65)). -/
def Lemma9PrintedTwo : Prop :=
  ∀ (N₁ N₂ : ℕ) (M₁ : Matrix (Fin N₁) (Fin N₁) ℂ) (M₂ : Matrix (Fin N₂) (Fin N₂) ℂ)
    (a₁ b₁ a₂ b₂ : ℝ),
    SigmaMaxLe M₁ a₁ → SigmaMinGe M₁ b₁ → SigmaMaxLe M₂ a₂ → SigmaMinGe M₂ b₂ →
      CondLe (kronSum M₁ M₂) ((a₁ + a₂) / (b₁ + b₂))

/-- **Lemma 8's `σ_max` bound as printed**, for every `n ≥ 1`. -/
def Lemma8MaxPrinted : Prop :=
  ∀ n : ℕ, 1 ≤ n → SigmaMaxLe (dbarCheb n) ((n : ℝ) ^ 4)

/-- The norm of `x` with the given entries. -/
lemma norm_sq_toLp {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [euclid_norm_sq]

/-- The norm of `Lx` for `x` with the given entries. -/
lemma norm_sq_toEuclideanLin_toLp {ι : Type} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℂ)
    (v : ι → ℂ) :
    ‖Matrix.toEuclideanLin L (WithLp.toLp 2 v)‖ ^ 2 = ∑ i, ‖(L *ᵥ v) i‖ ^ 2 := by
  rw [toEuclideanLin_norm_sq]

/-- `diag(1, 2)` has `σ_max ≤ 2` and `σ_min ≥ 1`. -/
lemma diag12_bounds :
    SigmaMaxLe (diagonal ![(1 : ℂ), 2]) 2 ∧ SigmaMinGe (diagonal ![(1 : ℂ), 2]) 1 := by
  refine ⟨sigmaMaxLe_of_sq (by norm_num) fun v => ?_, sigmaMinGe_of_sq (by norm_num) fun v => ?_⟩
  · simp only [mulVec_diagonal, Fin.sum_univ_two, norm_mul]
    norm_num
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  · simp only [mulVec_diagonal, Fin.sum_univ_two, norm_mul]
    norm_num
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]

/-- `(−1/2)` has `σ_max ≤ 1/2` and `σ_min ≥ 1/2`. -/
lemma diagHalf_bounds :
    SigmaMaxLe (diagonal ![(-1 / 2 : ℂ)]) (1 / 2) ∧ SigmaMinGe (diagonal ![(-1 / 2 : ℂ)]) (1 / 2) := by
  have h : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_two]
  refine ⟨sigmaMaxLe_of_sq (by norm_num) fun v => ?_, sigmaMinGe_of_sq (by norm_num) fun v => ?_⟩
  · simp only [mulVec_diagonal, Fin.sum_univ_one, norm_mul, Matrix.cons_val_fin_one, h]
    nlinarith [sq_nonneg ‖v 0‖]
  · simp only [mulVec_diagonal, Fin.sum_univ_one, norm_mul, Matrix.cons_val_fin_one, h]
    nlinarith [sq_nonneg ‖v 0‖]

/-- The entries of `L = diag(1, 2) ⊗ I + I ⊗ (−1/2)`: `L = diag(1/2, 3/2)`. -/
lemma kronSum_example_apply (i j : Fin 2 × Fin 1) :
    kronSum (diagonal ![(1 : ℂ), 2]) (diagonal ![(-1 / 2 : ℂ)]) i j =
      if i = j then (if i.1 = 0 then 1 / 2 else 3 / 2) else 0 := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
    simp [kronSum] <;> norm_num

/-- **Lemma 9 is false as printed** (R5, PSP-1). -/
theorem printed_lemma9_false : ¬ Lemma9PrintedTwo := by
  intro h
  have hL := h 2 1 (diagonal ![(1 : ℂ), 2]) (diagonal ![(-1 / 2 : ℂ)]) 2 1 (1 / 2) (1 / 2)
    diag12_bounds.1 diag12_bounds.2 diagHalf_bounds.1 diagHalf_bounds.2
  set L := kronSum (diagonal ![(1 : ℂ), 2]) (diagonal ![(-1 / 2 : ℂ)])
  -- `x = e_{(1,0)}`, `y = e_{(0,0)}`
  set x : EuclideanSpace ℂ (Fin 2 × Fin 1) := WithLp.toLp 2 (Pi.single (1, 0) 1)
  set y : EuclideanSpace ℂ (Fin 2 × Fin 1) := WithLp.toLp 2 (Pi.single (0, 0) 1)
  have hx : ‖x‖ ^ 2 = 1 := by
    rw [norm_sq_toLp, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, Pi.single_apply]
  have hy : ‖y‖ ^ 2 = 1 := by
    rw [norm_sq_toLp, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, Pi.single_apply]
  have hLx : ‖Matrix.toEuclideanLin L x‖ ^ 2 = 9 / 4 := by
    rw [norm_sq_toEuclideanLin_toLp, Fintype.sum_prod_type]
    simp [L, mulVec, dotProduct, kronSum_example_apply, Fin.sum_univ_two, Pi.single_apply]
    norm_num
  have hLy : ‖Matrix.toEuclideanLin L y‖ ^ 2 = 1 / 4 := by
    rw [norm_sq_toEuclideanLin_toLp, Fintype.sum_prod_type]
    simp [L, mulVec, dotProduct, kronSum_example_apply, Fin.sum_univ_two, Pi.single_apply]
    norm_num
  have h1 := hL x y
  have hxn : ‖x‖ = 1 := by
    have := hx; nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)]
  have hyn : ‖y‖ = 1 := by
    have := hy; nlinarith [norm_nonneg y, sq_nonneg (‖y‖ - 1)]
  have hLxn : ‖Matrix.toEuclideanLin L x‖ = 3 / 2 := by
    have h0 := norm_nonneg (Matrix.toEuclideanLin L x)
    nlinarith [sq_nonneg (‖Matrix.toEuclideanLin L x‖ - 3 / 2)]
  have hLyn : ‖Matrix.toEuclideanLin L y‖ = 1 / 2 := by
    have h0 := norm_nonneg (Matrix.toEuclideanLin L y)
    nlinarith [sq_nonneg (‖Matrix.toEuclideanLin L y‖ - 1 / 2)]
  rw [hxn, hyn, hLxn, hLyn] at h1
  norm_num at h1

/-- **Lemma 8's `σ_max ≤ n⁴` is false as printed at `n = 1`** (R8, PSP-3). -/
theorem printed_lemma8_max_false : ¬ Lemma8MaxPrinted := by
  intro h
  have h1 := h 1 le_rfl
  rw [dbarCheb_one] at h1
  set x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hx := h1 x
  have hxs : ‖x‖ ^ 2 = 2 := by
    rw [norm_sq_toLp, Fin.sum_univ_two]
    norm_num
  have hDx : ‖Matrix.toEuclideanLin !![(1 : ℂ), -1; 1, 1] x‖ ^ 2 = 4 := by
    rw [norm_sq_toEuclideanLin_toLp, Fin.sum_univ_two]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  norm_num at h2
  linarith

end

end QCertBench.PDESPECTRAL
