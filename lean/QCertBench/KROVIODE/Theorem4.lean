import QCertBench.KROVIODE.Theorem5

/-!
# KROVIODE: Kro22 Theorem 4 in the form its proof supports

* `norm_tayTl_le`: `‖T_{ℓ,k}(Ah)‖ ≤ e` (5.68); `norm_tayT_pow_le`: Kro22 Lemma 13, `‖T_k(Ah)ʳ‖ ≤ C(A)(1+δ)` for
  `r ≤ m`.
* `stepMat_mulVec`: `M₂(I − M₁)⁻¹ v = |0⟩ ⊗ Σ_ℓ T_{ℓ,k} v_ℓ`, of norm at most `√(k+1) e ‖v‖` ((5.69)–(5.72) with
  `ℓ` ranging over `k + 1` values).
* `norm_lMat_le`: `‖L‖ ≤ 1 + √(k+1)e`; `norm_lMat_inv_le`: `‖L⁻¹‖ ≤ 1 + (m+p)√(k+1)eC(A)(1+δ)`, from
  `z = L⁻¹w = w + Nz`: on the time steps `i ≤ m`, `z_i − w_i = |0⟩ ⊗ Σ_{j<i} T_k^{i−1−j} Σ_ℓ T_{ℓ,k}(w_j)_ℓ`
  ((5.73)–(5.75) with the `√(k+1)` that (5.74) drops), and the identity steps add `w_j`.
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

local notation "toE" => toEuclideanCLM (𝕜 := ℂ)

/-! ## `T_{ℓ,k}` and Lemma 13 -/

lemma sum_inv_factorial_le (n : ℕ) : ∑ j ∈ Finset.range n, 1 / (j ! : ℝ) ≤ Real.exp 1 :=
  sum_le_hasSum _ (fun _ _ => by positivity) hasSum_exp_one

/-- **`‖T_{ℓ,k}(M)‖ ≤ e`** for `‖M‖ ≤ 1` (Eq. (5.68)). -/
lemma norm_tayTl_le {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) (l k : ℕ) : ‖tayTl l k M‖ ≤ Real.exp 1 := by
  rw [tayTl]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (sum_inv_factorial_le _))
  rw [norm_smul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have h1 : ‖M ^ j‖ ≤ 1 := (norm_pow_le_pow M j).trans (pow_le_one₀ (norm_nonneg _) hM)
  have h2 : (l ! : ℝ) / ((l + j)! : ℝ) ≤ 1 / (j ! : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := factorial_mul_le l j
    linarith
  calc (l ! : ℝ) / ((l + j)! : ℝ) * ‖M ^ j‖ ≤ 1 / (j ! : ℝ) * 1 :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = 1 / (j ! : ℝ) := mul_one _

lemma norm_exp_smul_le (A : Matrix (Fin N) (Fin N) ℂ) {t T : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (T * ‖A‖) := by
  refine (norm_exp_le _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)

/-- `‖exp(tA)‖ ≤ C(A)` for `t ∈ [0, T]`. -/
lemma le_expSup (A : Matrix (Fin N) (Fin N) ℂ) {t T : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ expSup A T := by
  refine le_csSup ⟨Real.exp (T * ‖A‖), ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact norm_exp_smul_le A hs

/-- `T_k(M)ʳ = uʳ exp(M)ʳ`. -/
lemma tayT_pow_eq (k r : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    tayT k M ^ r = uMat k M ^ r * NormedSpace.exp M ^ r := by
  have hc : Commute (tayT k M) (NormedSpace.exp (-M)) := (commute_tayT k M).symm.neg_right.exp_right
  have he : Commute (NormedSpace.exp (-M)) (NormedSpace.exp M) :=
    ((Commute.refl M).neg_left).exp_left.exp_right
  rw [uMat, hc.mul_pow, Matrix.mul_assoc, ← he.mul_pow, exp_neg_mul_exp', one_pow, Matrix.mul_one]

/-- **Kro22 Lemma 13**: `‖T_k(Ah)ʳ‖ ≤ C(A)(1 + δ)` for `r ≤ m`, under (5.45) with `δ ≤ e`. -/
lemma norm_tayT_pow_le {A : Matrix (Fin N) (Fin N) ℂ} {h : ℝ} (hh : 0 ≤ h) (hA : ‖(h : ℂ) • A‖ ≤ 1)
    {m k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp 1) {X B : ℝ} (hX : 0 < X) (hB : 0 ≤ B)
    (hkf : m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * B / X) ≤ (k + 1)!) (r : ℕ) (hr : r ≤ m) :
    ‖tayT k ((h : ℂ) • A) ^ r‖ ≤ expSup A (m * h) * (1 + δ) := by
  have hsmall := small_of_545 hδ0 hδe hB hX hh hkf
  have hr' : (r : ℝ) ≤ m := by exact_mod_cast hr
  have hsr : r * Real.exp 2 / ((k + 1)! : ℝ) ≤ 1 := le_trans (by gcongr) hsmall
  have hu := norm_one_sub_uMat_pow_le' hA k r hsr
  -- `(e − 1)re²/(k+1)! ≤ me³/(k+1)! ≤ δ`
  have hd : (Real.exp 1 - 1) * r * Real.exp 2 / (k + 1)! ≤ δ := by
    have hF : (0 : ℝ) < (k + 1)! := by positivity
    have h1 : m * Real.exp 3 / δ ≤ (k + 1)! := by
      refine le_trans ?_ hkf
      refine le_mul_of_one_le_right (by positivity) ?_
      have : 0 ≤ m * h * Real.exp 2 * B / X := by positivity
      linarith
    rw [div_le_iff₀ hF]
    rw [div_le_iff₀ hδ0] at h1
    have e3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 : (Real.exp 1 - 1) * r * Real.exp 2 ≤ m * Real.exp 3 := by
      rw [e3]
      have he : Real.exp 1 - 1 ≤ Real.exp 1 := by linarith [Real.exp_pos 1]
      have : (Real.exp 1 - 1) * r ≤ Real.exp 1 * m :=
        mul_le_mul he hr' (by positivity) (by positivity)
      nlinarith [Real.exp_pos 2]
    nlinarith
  have hU : ‖uMat k ((h : ℂ) • A) ^ r‖ ≤ 1 + δ := by
    have e : uMat k ((h : ℂ) • A) ^ r = 1 - (1 - uMat k ((h : ℂ) • A) ^ r) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add norm_one_le' (hu.trans hd))
  have hE : ‖NormedSpace.exp ((h : ℂ) • A) ^ r‖ ≤ expSup A (m * h) := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      show (r : ℂ) * (h : ℂ) = (((r : ℝ) * h : ℝ) : ℂ) by push_cast; ring]
    exact le_expSup A ⟨by positivity, mul_le_mul_of_nonneg_right hr' hh⟩
  rw [tayT_pow_eq]
  calc ‖uMat k ((h : ℂ) • A) ^ r * NormedSpace.exp ((h : ℂ) • A) ^ r‖
      ≤ ‖uMat k ((h : ℂ) • A) ^ r‖ * ‖NormedSpace.exp ((h : ℂ) • A) ^ r‖ := norm_mul_le _ _
    _ ≤ (1 + δ) * expSup A (m * h) := mul_le_mul hU hE (norm_nonneg _) (by linarith)
    _ = expSup A (m * h) * (1 + δ) := mul_comm _ _

/-! ## Euclidean norms of functions -/

/-- The Euclidean norm `√(Σ |f(x)|²)` of a function. -/
def en {ι : Type*} [Fintype ι] (f : ι → ℂ) : ℝ := Real.sqrt (∑ x, ‖f x‖ ^ 2)

lemma en_eq_norm {ι : Type*} [Fintype ι] (f : ι → ℂ) : en f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ := by
  rw [en, EuclideanSpace.norm_eq]

lemma en_nonneg {ι : Type*} [Fintype ι] (f : ι → ℂ) : 0 ≤ en f := Real.sqrt_nonneg _

lemma en_sq {ι : Type*} [Fintype ι] (f : ι → ℂ) : en f ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma en_add_le {ι : Type*} [Fintype ι] (f g : ι → ℂ) : en (f + g) ≤ en f + en g := by
  rw [en_eq_norm, en_eq_norm, en_eq_norm]
  exact norm_add_le _ _

lemma en_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (f : ι → ℂ) :
    en (M *ᵥ f) ≤ ‖M‖ * en f := by
  rw [en_eq_norm, en_eq_norm]
  exact Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 f)

/-- `‖M‖ ≤ K` from `en(M v) ≤ K en(v)` for every `v`. -/
lemma norm_le_of_en {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ f : ι → ℂ, en (M *ᵥ f) ≤ K * en f) : ‖M‖ ≤ K := by
  refine QCertBench.ADIABATIC.norm_le_of_forall_apply hK fun v => ?_
  have := h v.ofLp
  rw [en_eq_norm, en_eq_norm, WithLp.toLp_ofLp] at this
  have e : toE M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by
    rw [← Matrix.ofLp_toEuclideanCLM, WithLp.toLp_ofLp]
  rw [e]
  exact this

/-- Splitting the first register: `en(f)² = Σ_i en(f(i, ·))²`. -/
lemma en_sq_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    en f ^ 2 = ∑ i, en (fun w => f (i, w)) ^ 2 := by
  rw [en_sq, Fintype.sum_prod_type]
  simp_rw [en_sq]

/-- `Σ_i aᵢ ≤ √n √(Σ aᵢ²)`. -/
lemma sum_le_sqrt_mul {α : Type*} [Fintype α] (a : α → ℝ) :
    ∑ i, a i ≤ Real.sqrt (Fintype.card α) * Real.sqrt (∑ i, a i ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) a
  simpa [Finset.card_univ] using this

/-! ## The Taylor block on a general vector -/

/-- `Σ_ℓ T_{ℓ,k}(M) v_ℓ`. -/
def xTil (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin (k + 1) × Fin N → ℂ) : Fin N → ℂ :=
  ∑ l : Fin (k + 1), tayTl l k M *ᵥ fun a => v (l, a)

lemma basisVec_sum (k : ℕ) (v : Fin (k + 1) × Fin N → ℂ) :
    v = ∑ l : Fin (k + 1), basisVec k l (fun a => v (l, a)) := by
  funext w
  obtain ⟨j, a⟩ := w
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basisVec]
  · intro l _ hl
    have : (j : ℕ) ≠ l := fun h => hl (Fin.ext h).symm
    simp [basisVec, this]
  · simp

lemma basisVec_add (k l : ℕ) (u v : Fin N → ℂ) : basisVec k l (u + v) = basisVec k l u + basisVec k l v := by
  funext w
  simp only [basisVec, Pi.add_apply]
  split_ifs <;> simp

lemma basisVec_finsum (k l : ℕ) {α : Type*} (s : Finset α) (u : α → Fin N → ℂ) :
    basisVec k l (∑ i ∈ s, u i) = ∑ i ∈ s, basisVec k l (u i) := by
  funext w
  simp only [basisVec, Finset.sum_apply]
  split_ifs <;> simp

/-- **`M₂(I − M₁)⁻¹ v = |0⟩ ⊗ Σ_ℓ T_{ℓ,k} v_ℓ`**. -/
lemma stepMat_mulVec (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin (k + 1) × Fin N → ℂ) :
    stepMat k M *ᵥ v = basisVec k 0 (xTil k M v) := by
  conv_lhs => rw [basisVec_sum k v]
  rw [Matrix.mulVec_sum, xTil, basisVec_finsum]
  exact Finset.sum_congr rfl fun l _ => stepMat_mulVec_basisVec k M l (by omega) _

lemma en_basisVec (k l : ℕ) (hl : l ≤ k) (u : Fin N → ℂ) : en (basisVec k l u) = en u := by
  rw [en, en, Fintype.sum_prod_type, Finset.sum_eq_single ⟨l, by omega⟩]
  · simp [basisVec]
  · intro j _ hj
    have : (j : ℕ) ≠ l := fun h => hj (Fin.ext h)
    simp [basisVec, this]
  · simp

lemma en_zero' {ι : Type*} [Fintype ι] : en (0 : ι → ℂ) = 0 := by
  simp [en]

lemma en_sum_le {ι α : Type*} [Fintype ι] (s : Finset α) (f : α → ι → ℂ) :
    en (∑ i ∈ s, f i) ≤ ∑ i ∈ s, en (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [en_zero']
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    linarith [en_add_le (f a) (∑ i ∈ s, f i)]

/-- `en(Σ_ℓ T_{ℓ,k} v_ℓ) ≤ √(k+1) e en(v)` for `‖M‖ ≤ 1`. -/
lemma en_xTil_le {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) (k : ℕ) (v : Fin (k + 1) × Fin N → ℂ) :
    en (xTil k M v) ≤ Real.sqrt (k + 1) * Real.exp 1 * en v := by
  have h1 : en (xTil k M v) ≤ Real.exp 1 * ∑ l : Fin (k + 1), en (fun a => v (l, a)) := by
    rw [xTil, Finset.mul_sum]
    refine (en_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    exact (en_mulVec_le (tayTl l k M) (fun a => v (l, a))).trans (by
      exact mul_le_mul_of_nonneg_right (norm_tayTl_le hM l k) (en_nonneg (fun a => v (l, a))))
  have h2 : ∑ l : Fin (k + 1), en (fun a => v (l, a)) ≤ Real.sqrt (k + 1) * en v := by
    have := sum_le_sqrt_mul (fun l : Fin (k + 1) => en (fun a => v (l, a)))
    rwa [Fintype.card_fin, ← en_sq_prod, Real.sqrt_sq (en_nonneg _), Nat.cast_add, Nat.cast_one] at this
  calc en (xTil k M v) ≤ Real.exp 1 * ∑ l : Fin (k + 1), en (fun a => v (l, a)) := h1
    _ ≤ Real.exp 1 * (Real.sqrt (k + 1) * en v) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
    _ = Real.sqrt (k + 1) * Real.exp 1 * en v := by ring

end

end QCertBench.KROVIODE
