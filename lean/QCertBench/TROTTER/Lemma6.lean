import QCertBench.TROTTER.ExpPath
import QCertBench.TROTTER.Taylor

/-!
# TROTTER: CSTWZ Lemma 6 (Trotter error with 1-norm scaling)

CSTWZ's route: the derivatives of `f(t) = 𝒮(t) − e^{tH}` of order `≤ p` vanish at `0` (the
order condition, `QCertBench.TROTTER.iteratedDeriv_eq_zero_of_isBigO`); Taylor's theorem (19)
bounds `‖f(t)‖` by `t^{p+1}/p!` times a bound on `‖f^{(p+1)}‖` on `[0, t]`; and (21)–(22) bound
`‖𝒮^{(p+1)}(u)‖ ≤ (Υ ∑_γ ‖H_γ‖)^{p+1} ∏ ‖e^{u a H}‖` and `‖H^{p+1} e^{uH}‖ ≤ (∑_γ ‖H_γ‖)^{p+1} ‖e^{uH}‖`.
The exponential factors are at most `e^{tΥ ∑_γ ‖H_γ‖}` in general (17), and at most `1` for
anti-Hermitian `H_γ` (18). The constant is `C = (Υ^{p+1} + 1)/p!`.
-/

namespace QCertBench.TROTTER

open Matrix Filter Topology Asymptotics Set
open scoped Matrix.Norms.L2Operator ContDiff Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generators of the product formula (15), its factors read from left to right:
`a_{(υ,γ)} H_{π_υ(γ)}` for stage `Υ` down to stage `1` and, within a stage, `γ = Γ` down to `1`. -/
noncomputable def pfList {Υ Γ : ℕ} (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → Matrix ι ι ℂ) : List (Matrix ι ι ℂ) :=
  (List.ofFn fun υ : Fin Υ =>
    (List.ofFn fun γ : Fin Γ => a υ γ • H (π υ γ)).reverse).reverse.flatten

variable {Υ Γ : ℕ} (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
  (H : Fin Γ → Matrix ι ι ℂ)

theorem productFormula_eq_listExp : productFormula a π H = listExp (pfList a π H) := by
  funext t
  simp [productFormula, listExp, pfList, List.map_flatten, List.prod_flatten, List.map_reverse,
    List.map_ofFn, Function.comp_def, expPath, mul_smul]

theorem sum_norm_pfList_le (ha : ∀ υ γ, |a υ γ| ≤ 1) :
    ((pfList a π H).map fun B => ‖B‖).sum ≤ Υ * ∑ γ, ‖H γ‖ := by
  simp only [pfList, List.map_flatten, List.sum_flatten, List.map_reverse, List.sum_reverse,
    List.map_ofFn, List.sum_ofFn, Function.comp_def]
  calc ∑ υ, ∑ γ, ‖a υ γ • H (π υ γ)‖ ≤ ∑ υ : Fin Υ, ∑ γ, ‖H (π υ γ)‖ := by
        gcongr with υ _ γ _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha υ γ)
    _ = ∑ _υ : Fin Υ, ∑ γ, ‖H γ‖ :=
        Finset.sum_congr rfl fun υ _ => Equiv.sum_comp (π υ) (fun γ => ‖H γ‖)
    _ = Υ * ∑ γ, ‖H γ‖ := by simp

omit [Fintype ι] [DecidableEq ι] in
theorem antiHermitian_of_mem_pfList (hH : ∀ γ, (H γ)ᴴ = -H γ) :
    ∀ B ∈ pfList a π H, Bᴴ = -B := by
  intro B hB
  simp only [pfList, List.mem_flatten, List.mem_reverse, List.mem_ofFn] at hB
  obtain ⟨l, ⟨υ, rfl⟩, hBl⟩ := hB
  simp only [List.mem_reverse, List.mem_ofFn] at hBl
  obtain ⟨γ, rfl⟩ := hBl
  rw [conjTranspose_smul, star_trivial, hH, smul_neg]

theorem sum_norm_nonneg (L : List (Matrix ι ι ℂ)) : 0 ≤ (L.map fun B => ‖B‖).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg B

theorem prod_norm_expPath_nonneg (L : List (Matrix ι ι ℂ)) (y : ℝ) :
    0 ≤ (L.map fun B => ‖expPath B y‖).prod :=
  List.prod_nonneg fun x hx => by
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _

/-- The exponential factors of (21): `∏ᵢ ‖e^{yBᵢ}‖ ≤ e^{y ∑ᵢ ‖Bᵢ‖}` for `y ≥ 0`. -/
theorem prod_norm_expPath_le_exp (L : List (Matrix ι ι ℂ)) {y : ℝ} (hy : 0 ≤ y) :
    (L.map fun B => ‖expPath B y‖).prod ≤ Real.exp (y * (L.map fun B => ‖B‖).sum) := by
  induction L with
  | nil => simp
  | cons B L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, Real.exp_add]
    have h1 : ‖expPath B y‖ ≤ Real.exp (y * ‖B‖) := by
      refine (norm_exp_le _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hy]
    exact mul_le_mul h1 ih (prod_norm_expPath_nonneg L y) (Real.exp_pos _).le

/-- For anti-Hermitian generators, `∏ᵢ ‖e^{yBᵢ}‖ ≤ 1`. -/
theorem prod_norm_expPath_le_one (L : List (Matrix ι ι ℂ)) (hL : ∀ B ∈ L, Bᴴ = -B) (y : ℝ) :
    (L.map fun B => ‖expPath B y‖).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons B L ih =>
    simp only [List.map_cons, List.prod_cons]
    calc _ ≤ 1 * 1 := mul_le_mul (norm_expPath_le_one (hL B (by simp)) y)
          (ih fun B' hB' => hL B' (by simp [hB'])) (prod_norm_expPath_nonneg L y) zero_le_one
      _ = 1 := one_mul 1

/-- **CSTWZ Lemma 6**, Eqs. (17) and (18), with `C = (Υ^{p+1} + 1)/p!`. -/
theorem lemma6 : Lemma6 := by
  intro p Υ
  refine ⟨((Υ : ℝ) ^ (p + 1) + 1) / p !, ?_⟩
  intro ι _ _ Γ a π H ha hord t ht
  set L := pfList a π H with hL
  set Hs := ∑ γ, H γ with hHs
  set Λ := ∑ γ, ‖H γ‖ with hΛdef
  set f : ℝ → Matrix ι ι ℂ := fun τ => listExp L τ - expPath Hs τ with hfdef
  have hf : ContDiff ℝ ∞ f := (contDiff_listExp L).sub (contDiff_expPath Hs)
  have hfeq : (fun τ => productFormula a π H τ - NormedSpace.exp (τ • Hs)) = f := by
    rw [productFormula_eq_listExp]; rfl
  have h0 : ∀ k ≤ p, iteratedDeriv k f 0 = 0 :=
    iteratedDeriv_eq_zero_of_isBigO hf (by rw [← hfeq]; exact hord)
  have hD : ∀ y, iteratedDeriv (p + 1) f y =
      iteratedDeriv (p + 1) (listExp L) y - iteratedDeriv (p + 1) (expPath Hs) y := fun y =>
    iteratedDeriv_fun_sub (contDiff_infty.1 (contDiff_listExp L) _).contDiffAt
      (contDiff_infty.1 (contDiff_expPath Hs) _).contDiffAt
  have hsum : (L.map fun B => ‖B‖).sum ≤ Υ * Λ := sum_norm_pfList_le a π H ha
  have hsum0 : 0 ≤ (L.map fun B => ‖B‖).sum := sum_norm_nonneg L
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun γ _ => norm_nonneg (H γ)
  have hHsΛ : ‖Hs‖ ≤ Λ := norm_sum_le _ _
  have hpow : ((L.map fun B => ‖B‖).sum) ^ (p + 1) ≤ ((Υ : ℝ) * Λ) ^ (p + 1) :=
    pow_le_pow_left₀ hsum0 hsum _
  have hpowH : ‖Hs‖ ^ (p + 1) ≤ Λ ^ (p + 1) := pow_le_pow_left₀ (norm_nonneg _) hHsΛ _
  have hval : ‖productFormula a π H t - NormedSpace.exp (t • Hs)‖ = ‖f t‖ := by
    rw [← hfeq]
  refine ⟨fun hΥ => ?_, fun hanti => ?_⟩
  · -- (17)
    set Ex := Real.exp (t * Υ * Λ)
    have hM : ∀ y ∈ Icc 0 t, ‖iteratedDeriv (p + 1) f y‖ ≤
        ((Υ : ℝ) ^ (p + 1) + 1) * Λ ^ (p + 1) * Ex := by
      intro y hy
      rw [hD]
      refine (norm_sub_le _ _).trans ?_
      have hyt : y * (L.map fun B => ‖B‖).sum ≤ t * Υ * Λ := by
        calc y * (L.map fun B => ‖B‖).sum ≤ t * (L.map fun B => ‖B‖).sum := by
              gcongr; exact hy.2
          _ ≤ t * (Υ * Λ) := by gcongr
          _ = t * Υ * Λ := by ring
      have hyt' : ‖y • Hs‖ ≤ t * Υ * Λ := by
        rw [norm_smul, Real.norm_of_nonneg hy.1]
        have hΥ' : (1 : ℝ) ≤ Υ := by exact_mod_cast hΥ
        calc y * ‖Hs‖ ≤ t * Λ := mul_le_mul hy.2 hHsΛ (norm_nonneg _) ht
          _ = t * 1 * Λ := by ring
          _ ≤ t * Υ * Λ := by gcongr
      have h1 : ‖iteratedDeriv (p + 1) (listExp L) y‖ ≤ ((Υ : ℝ) * Λ) ^ (p + 1) * Ex :=
        (norm_iteratedDeriv_listExp_le L (p + 1) y).trans
          (mul_le_mul hpow ((prod_norm_expPath_le_exp L hy.1).trans (Real.exp_le_exp.2 hyt))
            (prod_norm_expPath_nonneg L y) (by positivity))
      have h2 : ‖iteratedDeriv (p + 1) (expPath Hs) y‖ ≤ Λ ^ (p + 1) * Ex :=
        (norm_iteratedDeriv_expPath_le Hs (p + 1) y).trans
          (mul_le_mul hpowH ((norm_exp_le _).trans (Real.exp_le_exp.2 hyt')) (norm_nonneg _)
            (by positivity))
      calc _ ≤ ((Υ : ℝ) * Λ) ^ (p + 1) * Ex + Λ ^ (p + 1) * Ex := add_le_add h1 h2
        _ = ((Υ : ℝ) ^ (p + 1) + 1) * Λ ^ (p + 1) * Ex := by ring
    rw [hval]
    calc ‖f t‖ ≤ ((Υ : ℝ) ^ (p + 1) + 1) * Λ ^ (p + 1) * Ex * t ^ (p + 1) / p ! :=
          norm_le_of_iteratedDeriv_eq_zero hf h0 ht hM
      _ = ((Υ : ℝ) ^ (p + 1) + 1) / p ! * (Λ * t) ^ (p + 1) * Ex := by ring
  · -- (18)
    have hantiL := antiHermitian_of_mem_pfList a π H hanti
    have hantiHs : Hsᴴ = -Hs := by
      rw [hHs, conjTranspose_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun γ _ => hanti γ
    have hM : ∀ y ∈ Icc 0 t, ‖iteratedDeriv (p + 1) f y‖ ≤
        ((Υ : ℝ) ^ (p + 1) + 1) * Λ ^ (p + 1) := by
      intro y hy
      rw [hD]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖iteratedDeriv (p + 1) (listExp L) y‖ ≤ ((Υ : ℝ) * Λ) ^ (p + 1) := by
        refine (norm_iteratedDeriv_listExp_le L (p + 1) y).trans ?_
        calc _ ≤ ((Υ : ℝ) * Λ) ^ (p + 1) * 1 :=
              mul_le_mul hpow (prod_norm_expPath_le_one L hantiL y)
                (prod_norm_expPath_nonneg L y) (by positivity)
          _ = _ := mul_one _
      have h2 : ‖iteratedDeriv (p + 1) (expPath Hs) y‖ ≤ Λ ^ (p + 1) := by
        refine (norm_iteratedDeriv_expPath_le Hs (p + 1) y).trans ?_
        calc _ ≤ Λ ^ (p + 1) * 1 :=
              mul_le_mul hpowH (norm_expPath_le_one hantiHs y) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
      calc _ ≤ ((Υ : ℝ) * Λ) ^ (p + 1) + Λ ^ (p + 1) := add_le_add h1 h2
        _ = ((Υ : ℝ) ^ (p + 1) + 1) * Λ ^ (p + 1) := by ring
    rw [hval]
    calc ‖f t‖ ≤ ((Υ : ℝ) ^ (p + 1) + 1) * Λ ^ (p + 1) * t ^ (p + 1) / p ! :=
          norm_le_of_iteratedDeriv_eq_zero hf h0 ht hM
      _ = ((Υ : ℝ) ^ (p + 1) + 1) / p ! * (Λ * t) ^ (p + 1) := by ring

end QCertBench.TROTTER
