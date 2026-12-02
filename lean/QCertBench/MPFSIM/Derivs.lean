import QCertBench.MPFSIM.Statement
import QCertBench.TROTTER.Main

/-!
# MPFSIM: the derivatives of `U₂^j(δ/j)` and `e^{−iHδ}`

`U₂(δ)` is item TROTTER's `listExp` of the generators `−ih_γ/2` (two stages, `genU2`), so
`U₂^j(δ/j)` is the `listExp` of `j` copies of the generators scaled by `1/j` (`u2pow_eq`). Their
norms add up to `λ` (`norm_sum_genPow`), and every factor is unitary for Hermitian `h_γ`, so TROTTER's
multinomial bound (21) gives `‖dⁿ/dδⁿ U₂^j(δ/j)‖ ≤ λⁿ` (`norm_iteratedDeriv_u2pow_le`). Likewise
`‖dⁿ/dδⁿ e^{−iHδ}‖ = ‖(−iH)ⁿ e^{−iHδ}‖ ≤ λⁿ` (`norm_iteratedDeriv_evolution_le`). These are the bounds
behind LKW19's (13) ([3, 10]).
-/

namespace QCertBench.MPFSIM

open Matrix
open scoped Matrix.Norms.L2Operator ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : ℕ}

lemma lam_nonneg (h : Fin Γ → Matrix ι ι ℂ) : 0 ≤ lam h :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The generators of `U₂` (LKW19 (1)): item TROTTER's `pfList` for two stages with coefficients
`1/2`, the second reversed, and the generators `−ih_γ`. -/
abbrev genU2 (h : Fin Γ → Matrix ι ι ℂ) : List (Matrix ι ι ℂ) :=
  TROTTER.pfList (fun (_ : Fin 2) (_ : Fin Γ) => (1 / 2 : ℝ)) ![1, Fin.revPerm]
    (fun γ => -(Complex.I • h γ))

lemma symmetricU2_eq (h : Fin Γ → Matrix ι ι ℂ) :
    MPFWELL.symmetricU2 h = TROTTER.listExp (genU2 h) := by
  funext δ
  exact congrFun (TROTTER.productFormula_eq_listExp _ _ _) δ

lemma norm_neg_I_smul (A : Matrix ι ι ℂ) : ‖-(Complex.I • A)‖ = ‖A‖ := by
  rw [norm_neg, norm_smul, Complex.norm_I, one_mul]

lemma norm_sum_genU2 (h : Fin Γ → Matrix ι ι ℂ) : ((genU2 h).map fun B => ‖B‖).sum = lam h := by
  simp only [genU2, TROTTER.pfList, List.map_flatten, List.sum_flatten, List.map_reverse,
    List.sum_reverse, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have hs : ∀ υ : Fin 2, ∑ γ, ‖(1 / 2 : ℝ) • -(Complex.I • h ((![1, Fin.revPerm] : Fin 2 →
      Equiv.Perm (Fin Γ)) υ γ))‖ = 1 / 2 * lam h := by
    intro υ
    simp only [norm_smul, norm_neg_I_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [← Finset.mul_sum, Equiv.sum_comp _ (fun γ => ‖h γ‖)]
    rfl
  rw [Fin.sum_univ_two, hs, hs]
  ring

lemma antiHermitian_neg_I_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (-(Complex.I • A))ᴴ = -(-(Complex.I • A)) := by
  rw [conjTranspose_neg, conjTranspose_smul, hA.eq, neg_neg, Complex.star_def, Complex.conj_I,
    neg_smul, neg_neg]

lemma antiHermitian_genU2 {h : Fin Γ → Matrix ι ι ℂ} (hh : ∀ γ, (h γ).IsHermitian) :
    ∀ B ∈ genU2 h, Bᴴ = -B :=
  TROTTER.antiHermitian_of_mem_pfList _ _ _ fun γ => antiHermitian_neg_I_smul (hh γ)

/-! ## `listExp` of scaled and repeated lists -/

lemma listExp_map_smul (c : ℝ) (L : List (Matrix ι ι ℂ)) (δ : ℝ) :
    TROTTER.listExp (L.map fun B => c • B) δ = TROTTER.listExp L (c * δ) := by
  simp only [TROTTER.listExp, List.map_map, Function.comp_def, TROTTER.expPath, smul_smul]
  congr 2
  funext B
  rw [mul_comm]

lemma listExp_append (A B : List (Matrix ι ι ℂ)) (δ : ℝ) :
    TROTTER.listExp (A ++ B) δ = TROTTER.listExp A δ * TROTTER.listExp B δ := by
  simp [TROTTER.listExp, List.map_append, List.prod_append]

lemma listExp_replicate (A : List (Matrix ι ι ℂ)) (δ : ℝ) :
    ∀ j : ℕ, TROTTER.listExp (List.replicate j A).flatten δ = TROTTER.listExp A δ ^ j
  | 0 => by simp [TROTTER.listExp]
  | j + 1 => by
    rw [List.replicate_succ, List.flatten_cons, listExp_append, listExp_replicate A δ j, pow_succ']

/-- The generators of `U₂^j(δ/j)`: `j` copies of those of `U₂`, scaled by `1/j`. -/
abbrev genPow (h : Fin Γ → Matrix ι ι ℂ) (j : ℕ) : List (Matrix ι ι ℂ) :=
  (List.replicate j ((genU2 h).map fun B => (j : ℝ)⁻¹ • B)).flatten

lemma u2pow_eq (h : Fin Γ → Matrix ι ι ℂ) (j : ℕ) :
    (fun δ => MPFWELL.symmetricU2 h (δ / j) ^ j) = TROTTER.listExp (genPow h j) := by
  funext δ
  rw [genPow, listExp_replicate, listExp_map_smul, symmetricU2_eq, div_eq_inv_mul]

lemma norm_sum_genPow (h : Fin Γ → Matrix ι ι ℂ) {j : ℕ} (hj : 0 < j) :
    ((genPow h j).map fun B => ‖B‖).sum = lam h := by
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  simp only [genPow, List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate,
    List.map_map, Function.comp_def, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  rw [List.sum_map_mul_left, norm_sum_genU2, nsmul_eq_mul]
  field_simp

lemma antiHermitian_genPow {h : Fin Γ → Matrix ι ι ℂ} (hh : ∀ γ, (h γ).IsHermitian) (j : ℕ) :
    ∀ B ∈ genPow h j, Bᴴ = -B := by
  intro B hB
  simp only [genPow, List.mem_flatten, List.mem_replicate] at hB
  obtain ⟨l, ⟨-, rfl⟩, hBl⟩ := hB
  obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hBl
  rw [conjTranspose_smul, star_trivial, antiHermitian_genU2 hh B' hB', smul_neg]

lemma prod_norm_expPath_le_one (L : List (Matrix ι ι ℂ)) (hL : ∀ B ∈ L, Bᴴ = -B) (τ : ℝ) :
    (L.map fun B => ‖TROTTER.expPath B τ‖).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [List.map_cons, List.prod_cons]
    have h1 := TROTTER.norm_expPath_le_one (hL B (by simp)) τ
    have h2 := ih fun B' hB' => hL B' (by simp [hB'])
    have h3 : 0 ≤ (L.map fun B => ‖TROTTER.expPath B τ‖).prod :=
      List.prod_nonneg fun x hx => by
        obtain ⟨B', -, rfl⟩ := List.mem_map.1 hx
        exact norm_nonneg _
    exact mul_le_one₀ h1 h3 h2

/-! ## The derivative bounds -/

lemma contDiff_u2pow (h : Fin Γ → Matrix ι ι ℂ) (j : ℕ) :
    ContDiff ℝ ∞ (fun δ => MPFWELL.symmetricU2 h (δ / j) ^ j) := by
  rw [u2pow_eq]
  exact TROTTER.contDiff_listExp _

/-- `‖dⁿ/dδⁿ U₂^j(δ/j)‖ ≤ λⁿ` for Hermitian `h_γ` and `j ≥ 1`. -/
theorem norm_iteratedDeriv_u2pow_le {h : Fin Γ → Matrix ι ι ℂ} (hh : ∀ γ, (h γ).IsHermitian)
    {j : ℕ} (hj : 0 < j) (n : ℕ) (δ : ℝ) :
    ‖iteratedDeriv n (fun δ => MPFWELL.symmetricU2 h (δ / j) ^ j) δ‖ ≤ lam h ^ n := by
  rw [u2pow_eq]
  refine (TROTTER.norm_iteratedDeriv_listExp_le _ n δ).trans ?_
  rw [norm_sum_genPow h hj]
  calc lam h ^ n * ((genPow h j).map fun B => ‖TROTTER.expPath B δ‖).prod
      ≤ lam h ^ n * 1 :=
        mul_le_mul_of_nonneg_left (prod_norm_expPath_le_one _ (antiHermitian_genPow hh j) δ)
          (pow_nonneg (lam_nonneg h) n)
    _ = lam h ^ n := mul_one _

lemma evolution_eq (h : Fin Γ → Matrix ι ι ℂ) :
    evolution h = TROTTER.expPath (-(Complex.I • ∑ γ, h γ)) := rfl

lemma isHermitian_sum {h : Fin Γ → Matrix ι ι ℂ} (hh : ∀ γ, (h γ).IsHermitian) :
    (∑ γ, h γ).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun γ _ => (hh γ).eq

lemma contDiff_evolution (h : Fin Γ → Matrix ι ι ℂ) : ContDiff ℝ ∞ (evolution h) := by
  rw [evolution_eq]
  exact TROTTER.contDiff_expPath _

/-- `‖dⁿ/dδⁿ e^{−iHδ}‖ ≤ λⁿ` for Hermitian `h_γ`. -/
theorem norm_iteratedDeriv_evolution_le {h : Fin Γ → Matrix ι ι ℂ}
    (hh : ∀ γ, (h γ).IsHermitian) (n : ℕ) (δ : ℝ) :
    ‖iteratedDeriv n (evolution h) δ‖ ≤ lam h ^ n := by
  rw [evolution_eq, TROTTER.iteratedDeriv_expPath]
  have hB : ‖-(Complex.I • ∑ γ, h γ)‖ ≤ lam h := by
    rw [norm_neg_I_smul]
    exact norm_sum_le _ _
  have hE := TROTTER.norm_expPath_le_one (antiHermitian_neg_I_smul (isHermitian_sum hh)) δ
  calc ‖(-(Complex.I • ∑ γ, h γ)) ^ n * TROTTER.expPath (-(Complex.I • ∑ γ, h γ)) δ‖
      ≤ ‖(-(Complex.I • ∑ γ, h γ)) ^ n‖ * ‖TROTTER.expPath (-(Complex.I • ∑ γ, h γ)) δ‖ :=
        norm_mul_le _ _
    _ ≤ lam h ^ n * 1 := by
        refine mul_le_mul ((TROTTER.norm_pow_le_pow_norm _ n).trans
          (pow_le_pow_left₀ (norm_nonneg _) hB n)) hE (norm_nonneg _)
          (pow_nonneg (lam_nonneg h) n)
    _ = lam h ^ n := mul_one _

/-- `e^{−iHδ}` is unitary for Hermitian `h_γ`. -/
lemma evolution_mem_unitaryGroup {h : Fin Γ → Matrix ι ι ℂ} (hh : ∀ γ, (h γ).IsHermitian)
    (δ : ℝ) : evolution h δ ∈ unitaryGroup ι ℂ := by
  rw [evolution_eq]
  exact TROTTER.expPath_mem_unitaryGroup (antiHermitian_neg_I_smul (isHermitian_sum hh)) δ

end

end QCertBench.MPFSIM
