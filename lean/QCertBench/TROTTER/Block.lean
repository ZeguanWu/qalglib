import QCertBench.TROTTER.Corollary7

/-!
# TROTTER: the Lie–Trotter formula, the block's first-order bound, and NC Theorem 4.3

* `lieTrotterFirstOrder`: CSTWZ (13), `𝒮₁(t) = e^{tH_Γ} ⋯ e^{tH₁}` is of first order. A product
  of exponentials `e^{tB₁} ⋯ e^{tBₙ}` has value `I` and derivative `∑ᵢ Bᵢ` at `0`, the same as
  `e^{tH}` when `∑ᵢ Bᵢ = H`, so the difference is `O(t²)` (`Taylor.lean`, the converse).
* `blockFirstOrder`: the block's `O((mΛt)²/r)`, from CSTWZ (23) with `p = 1`, one stage, all
  coefficients `1` and the order `H₁, …, H_m` from left to right, for the anti-Hermitian
  summands `iH_j`; then `∑_j ‖iH_j‖ = ∑_j ‖H_j‖ ≤ mΛ`.
* `blockLimit`: the bound tends to `0` as `r → ∞`, for `t ≥ 0`; negative `t` is the case
  `−t ≥ 0` for the Hermitian summands `−H_j`.
* `ncTheorem43`: NC Theorem 4.3 is `blockLimit` with `m = 2`.
-/

namespace QCertBench.TROTTER

open Matrix Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator ContDiff Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hasDerivAt_listExp_zero (L : List (Matrix ι ι ℂ)) :
    HasDerivAt (listExp L) L.sum 0 := by
  induction L with
  | nil => rw [listExp_nil]; simpa using hasDerivAt_const (0 : ℝ) (1 : Matrix ι ι ℂ)
  | cons B L ih =>
    rw [listExp_cons]
    have := (hasDerivAt_expPath B 0).fun_mul ih
    simpa [expPath_zero, listExp_zero] using this

/-- A product of exponentials `e^{tB₁} ⋯ e^{tBₙ}` with `∑ᵢ Bᵢ = H` is `e^{tH} + O(t²)`. -/
theorem isBigO_listExp_sub_expPath (L : List (Matrix ι ι ℂ)) (Hs : Matrix ι ι ℂ)
    (h : L.sum = Hs) :
    (fun t : ℝ => listExp L t - expPath Hs t) =O[𝓝 0] fun t : ℝ => t ^ (1 + 1) := by
  refine isBigO_of_iteratedDeriv_eq_zero ((contDiff_listExp L).sub (contDiff_expPath Hs)) ?_
  intro k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · simp [listExp_zero, expPath_zero]
  · rw [iteratedDeriv_one]
    show deriv (listExp L - expPath Hs) 0 = 0
    rw [((hasDerivAt_listExp_zero L).sub (hasDerivAt_expPath Hs 0)).deriv, expPath_zero, mul_one,
      h, sub_self]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_pfList {Υ Γ : ℕ} (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → Matrix ι ι ℂ) : (pfList a π H).sum = ∑ υ, ∑ γ, a υ γ • H (π υ γ) := by
  simp [pfList, List.sum_flatten, List.sum_reverse, List.sum_ofFn, Function.comp_def]

/-- A one-stage formula with coefficients `1` and any order of the summands is of first order. -/
theorem isOrder_one_oneStage {Γ : ℕ} (σ : Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ) :
    IsOrder 1 (productFormula (fun (_ : Fin 1) (_ : Fin Γ) => (1 : ℝ)) (fun _ => σ) H)
      (∑ γ, H γ) := by
  unfold IsOrder
  rw [productFormula_eq_listExp]
  refine isBigO_listExp_sub_expPath _ _ ?_
  rw [sum_pfList]
  simp only [one_smul, Finset.univ_unique, Finset.sum_singleton]
  exact Equiv.sum_comp σ H

/-- **CSTWZ (13)**: the Lie–Trotter formula is of first order. -/
theorem lieTrotterFirstOrder : LieTrotterFirstOrder := by
  intro ι _ _ Γ H
  exact isOrder_one_oneStage 1 H

theorem reverse_ofFn_rev {α : Type*} {n : ℕ} (g : Fin n → α) :
    (List.ofFn fun i => g (Fin.rev i)).reverse = List.ofFn g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  ext
  simp only [List.length_ofFn, Fin.val_rev] at h1 h2 ⊢
  omega

/-- The block's product `e^{tB₁} ⋯ e^{tB_m}` (left to right) is the one-stage formula (15)
with coefficients `1` and `π₁ = rev`. -/
theorem ofFn_prod_eq_productFormula {m : ℕ} (B : Fin m → Matrix ι ι ℂ) (τ : ℝ) :
    (List.ofFn fun j => NormedSpace.exp (τ • B j)).prod =
      productFormula (fun (_ : Fin 1) (_ : Fin m) => (1 : ℝ)) (fun _ => Fin.revPerm) B τ := by
  simp only [productFormula, mul_one, List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one,
    Fin.revPerm_apply]
  rw [reverse_ofFn_rev (fun j => NormedSpace.exp (τ • B j))]

omit [Fintype ι] [DecidableEq ι] in
theorem antiHermitian_I_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (Complex.I • A)ᴴ = -(Complex.I • A) := by
  rw [conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_I, neg_smul]

/-- **The block's first-order bound**, with the constant `max C 0` for the constant `C` of
Corollary 7 at `p = 1`, `Υ = 1`. -/
theorem blockFirstOrder : BlockFirstOrder := by
  obtain ⟨C, hC⟩ := corollary7 1 1 le_rfl
  refine ⟨max C 0, ?_⟩
  intro ι _ _ m H Λ t r hH hΛ ht hr
  set B : Fin m → Matrix ι ι ℂ := fun j => Complex.I • H j with hB
  have hBanti : ∀ j, (B j)ᴴ = -B j := fun j => antiHermitian_I_smul (hH j)
  have hord : IsOrder 1 (productFormula (fun (_ : Fin 1) (_ : Fin m) => (1 : ℝ))
      (fun _ => Fin.revPerm) B) (∑ j, B j) := isOrder_one_oneStage Fin.revPerm B
  obtain ⟨h23a, h23b, -⟩ := hC ι m _ _ B (fun _ _ => by norm_num) hBanti hord t ht r hr
  have hnormB : ∑ j, ‖B j‖ = ∑ j, ‖H j‖ := by
    simp [hB, norm_smul]
  have hsumB : ∑ j, B j = Complex.I • ∑ j, H j := by
    rw [hB, Finset.smul_sum]
  have hΛ1 : ∑ j, ‖H j‖ ≤ m * Λ := by
    calc ∑ j, ‖H j‖ ≤ ∑ _j : Fin m, Λ := Finset.sum_le_sum fun j _ => hΛ j
      _ = m * Λ := by simp
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hsq : ((∑ j, ‖H j‖) * t) ^ (1 + 1) ≤ (m * Λ * t) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _) ht)
      (mul_le_mul_of_nonneg_right hΛ1 ht) 2
  have hlhs : (List.ofFn fun j => NormedSpace.exp ((t / r) • (Complex.I • H j))).prod ^ r -
      NormedSpace.exp (t • (Complex.I • ∑ j, H j)) =
      productFormula (fun (_ : Fin 1) (_ : Fin m) => (1 : ℝ)) (fun _ => Fin.revPerm) B (t / r) ^ r -
        NormedSpace.exp (t • ∑ j, B j) := by
    rw [hsumB, ← ofFn_prod_eq_productFormula]
  rw [hlhs]
  refine (h23a.trans h23b).trans ?_
  rw [hnormB, pow_one]
  calc C * ((∑ j, ‖H j‖) * t) ^ (1 + 1) / r ≤ max C 0 * ((∑ j, ‖H j‖) * t) ^ (1 + 1) / r := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (m * Λ * t) ^ 2 / r := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hrpos.le)
          (le_max_right _ _)

/-- The block's limit for `t ≥ 0`. -/
theorem blockLimit_of_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (H : Fin m → Matrix ι ι ℂ) {t : ℝ} (hH : ∀ j, (H j).IsHermitian) (ht : 0 ≤ t) :
    Tendsto (fun r : ℕ => (List.ofFn fun j =>
        NormedSpace.exp ((t / r) • (Complex.I • H j))).prod ^ r)
      atTop (𝓝 (NormedSpace.exp (t • (Complex.I • ∑ j, H j)))) := by
  obtain ⟨C, hC⟩ := blockFirstOrder
  set Λ := ∑ j, ‖H j‖
  have hΛ : ∀ j, ‖H j‖ ≤ Λ := fun j =>
    Finset.single_le_sum (f := fun j => ‖H j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (C * (m * Λ * t) ^ 2))
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact hC ι m H Λ t r hH hΛ ht hr

/-- **The block's limit**, for every real `t`. -/
theorem blockLimit : BlockLimit := by
  intro ι _ _ m H t hH
  rcases le_total 0 t with ht | ht
  · exact blockLimit_of_nonneg H hH ht
  · have := blockLimit_of_nonneg (fun j => -H j) (fun j => (hH j).neg) (neg_nonneg.2 ht)
    simpa [neg_div, Finset.sum_neg_distrib] using this

/-- **NC Theorem 4.3** (Trotter formula), the block's limit with `m = 2`. -/
theorem ncTheorem43 : NCTheorem43 := by
  intro ι _ _ A B t hA hB
  have hH : ∀ j, (![A, B] j).IsHermitian := by
    intro j; fin_cases j <;> simpa
  have := blockLimit ι 2 ![A, B] t hH
  simpa [List.ofFn_succ, Fin.sum_univ_two] using this

end QCertBench.TROTTER
