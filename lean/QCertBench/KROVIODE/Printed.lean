import QCertBench.KROVIODE.Kappa

/-!
# KROVIODE: the printed bounds (5.64) and (5.76) are false

The instance `N = 1`, `A = 0`, `h = 1`, `m = p = 1`, `δ = 1`, `x₀ = e₀`, `b = 0` meets the hypotheses of Theorem 4
for every `k ≥ 3` (Eq. (5.45) reads `e³ ≤ (k+1)!`). There `Ah = 0`, the stage block is `M₂ = |0⟩⟨1…1|` and
`N = |1⟩⟨0| ⊗ M₂`. For `w = |0⟩ ⊗ Σ_ℓ |ℓ⟩`, `Lw = w − (k+1)|1,0⟩` and `L⁻¹w = w + (k+1)|1,0⟩` both have norm
`√(k+2)‖w‖`, so `κ_L ≥ k + 2` (`condNum_ge`), while `C(A) = 1`. So (5.64), `κ_L ≤ 4e(1+e) < 41`, fails at
`k = 40`, and (5.76), `κ_L ≤ 4c√k`, fails once `k ≥ 16c²`.
-/

namespace QCertBench.KROVIODE.Printed

open Matrix QCertBench.ODETAYLORLS QCertBench.KROVIODE
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

local notation "Z0" => (0 : Matrix (Fin 1) (Fin 1) ℂ)

/-- `|0⟩ ⊗ Σ_ℓ |ℓ⟩` (time slot `0`, every Taylor slot, `N = 1`). -/
def wv (k : ℕ) : Fin (1 + 1) × (Fin (k + 1) × Fin 1) → ℂ := fun x => if (x.1 : ℕ) = 0 then 1 else 0

lemma sl_wv_zero (k : ℕ) : sl (wv k) 0 = fun _ => 1 := by
  rw [sl_of_lt (wv k) (show 0 < 1 + 1 by norm_num)]
  funext w
  simp [wv]

lemma sl_wv_one (k : ℕ) : sl (wv k) 1 = 0 := by
  rw [sl_of_lt (wv k) (show 1 < 1 + 1 by norm_num)]
  funext w
  simp [wv]

lemma tayTl_zero_mat (l k : ℕ) : tayTl l k Z0 = 1 := by
  rw [tayTl, Finset.sum_range_succ']
  simp [pow_succ, div_self, Nat.factorial_ne_zero]

lemma xTil_ones (k : ℕ) : xTil k Z0 (fun _ => 1) = fun _ => ((k + 1 : ℕ) : ℂ) := by
  funext a
  simp [xTil, tayTl_zero_mat, Finset.sum_apply]

lemma ones_sq (k : ℕ) : en (fun _ : Fin (k + 1) × Fin 1 => (1 : ℂ)) ^ 2 = ((k + 1 : ℕ) : ℝ) := by
  rw [en_sq]
  simp

lemma const_sq (k : ℕ) : en (fun _ : Fin 1 => ((k + 1 : ℕ) : ℂ)) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 := by
  rw [en_sq, Fin.sum_univ_one, Complex.norm_natCast]

lemma en_sq_two {k : ℕ} (f : Fin (1 + 1) × (Fin (k + 1) × Fin 1) → ℂ) :
    en f ^ 2 = en (sl f 0) ^ 2 + en (sl f 1) ^ 2 := by
  rw [en_sq_slots, Finset.sum_range_succ, Finset.sum_range_one]

lemma sl_Lw_zero (k : ℕ) : sl (lMat 1 1 k Z0 *ᵥ wv k) 0 = fun _ => 1 := by
  rw [lMat_mulVec, sl_sub, sl_nMat_zero, sl_wv_zero, sub_zero]

lemma sl_Lw_one (k : ℕ) : sl (lMat 1 1 k Z0 *ᵥ wv k) 1 = -basisVec k 0 (fun _ => ((k + 1 : ℕ) : ℂ)) := by
  have h := sl_nMat_succ Z0 (wv k) (i := 0) (by norm_num)
  rw [zero_add, ite_pos' (by norm_num : (0 : ℕ) < 1), sl_wv_zero, stepMat_mulVec, xTil_ones] at h
  rw [lMat_mulVec, sl_sub, h, sl_wv_one, zero_sub]

lemma sl_Liw_zero (k : ℕ) : sl ((lMat 1 1 k Z0)⁻¹ *ᵥ wv k) 0 = fun _ => 1 := by
  rw [lMat_inv_fix, sl_add, sl_nMat_zero, add_zero, sl_wv_zero]

lemma sl_Liw_one (k : ℕ) : sl ((lMat 1 1 k Z0)⁻¹ *ᵥ wv k) 1 = basisVec k 0 (fun _ => ((k + 1 : ℕ) : ℂ)) := by
  have h := sl_nMat_succ Z0 ((lMat 1 1 k Z0)⁻¹ *ᵥ wv k) (i := 0) (by norm_num)
  rw [zero_add, ite_pos' (by norm_num : (0 : ℕ) < 1), sl_Liw_zero, stepMat_mulVec, xTil_ones] at h
  rw [lMat_inv_fix, sl_add, h, sl_wv_one, zero_add]

lemma en_w_sq (k : ℕ) : en (wv k) ^ 2 = ((k + 1 : ℕ) : ℝ) := by
  rw [en_sq_two, sl_wv_zero, sl_wv_one, en_zero', ones_sq]
  ring

lemma en_Lw_sq (k : ℕ) :
    en (lMat 1 1 k Z0 *ᵥ wv k) ^ 2 = ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2 := by
  rw [en_sq_two, sl_Lw_zero, sl_Lw_one, en_neg, en_basisVec k 0 (Nat.zero_le _), ones_sq, const_sq]

lemma en_Liw_sq (k : ℕ) :
    en ((lMat 1 1 k Z0)⁻¹ *ᵥ wv k) ^ 2 = ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2 := by
  rw [en_sq_two, sl_Liw_zero, sl_Liw_one, en_basisVec k 0 (Nat.zero_le _), ones_sq, const_sq]

lemma sq_le_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℂ) (v : ι → ℂ) {c : ℝ}
    (hv : 0 < en v) (h : c * en v ^ 2 ≤ en (L *ᵥ v) ^ 2) : c ≤ ‖L‖ ^ 2 := by
  have h1 := en_mulVec_le L v
  have h2 : en (L *ᵥ v) ^ 2 ≤ (‖L‖ * en v) ^ 2 := pow_le_pow_left₀ (en_nonneg _) h1 2
  have hv2 : 0 < en v ^ 2 := pow_pos hv 2
  rw [mul_pow] at h2
  nlinarith

/-- **`κ_L ≥ k + 2`** in the instance. -/
theorem condNum_ge (k : ℕ) : ((k + 2 : ℕ) : ℝ) ≤ condNum (lMat 1 1 k Z0) := by
  have hw := en_w_sq k
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hv : 0 < en (wv k) := by
    have h2 : 0 < en (wv k) ^ 2 := by rw [hw]; exact hk
    refine lt_of_le_of_ne (en_nonneg _) fun h => ?_
    rw [← h] at h2
    norm_num at h2
  have e1 : ((k + 2 : ℕ) : ℝ) * en (wv k) ^ 2 = ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hw]
    push_cast
    ring
  have a := sq_le_norm_sq (lMat 1 1 k Z0) (wv k) hv (le_of_eq (by rw [e1, en_Lw_sq]))
  have b := sq_le_norm_sq ((lMat 1 1 k Z0)⁻¹) (wv k) hv (le_of_eq (by rw [e1, en_Liw_sq]))
  have h2 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
  have hP : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ (‖lMat 1 1 k Z0‖ * ‖(lMat 1 1 k Z0)⁻¹‖) ^ 2 := by
    rw [sq, mul_pow]
    exact mul_le_mul a b h2 (sq_nonneg _)
  rw [condNum]
  exact le_of_sq_le_sq_nonneg h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hP

/-! ## The instance meets the hypotheses -/

/-- The initial vector `e₀ ∈ ℂ¹`. -/
def xe0 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1

lemma odeSol_xe0 (t : ℝ) : odeSol Z0 xe0 0 t = xe0 := by
  simp [odeSol]

lemma xe0_ne : xe0 ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [xe0])

lemma exp_one_ge : (1 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

lemma exp_three_le_fact {k : ℕ} (hk : 3 ≤ k) : Real.exp 3 ≤ ((k + 1)! : ℝ) := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
  have h24 : 24 ≤ (k + 1)! := by
    have := Nat.factorial_le (show 4 ≤ k + 1 by omega)
    rwa [show (4 : ℕ)! = 24 from rfl] at this
  have h5 : (24 : ℝ) ≤ ((k + 1)! : ℝ) := by exact_mod_cast h24
  rw [e]
  linarith [show (2.7182818286 : ℝ) ^ 3 < 24 by norm_num]

lemma expSup_Z0 (T : ℝ) (hT : 0 ≤ T) : expSup Z0 T = 1 := by
  refine le_antisymm ?_ (one_le_expSup (by norm_num) Z0 hT)
  unfold expSup
  refine csSup_le ((Set.nonempty_Icc.2 hT).image _) ?_
  rintro _ ⟨t, _, rfl⟩
  simp only [smul_zero, NormedSpace.exp_zero]
  exact norm_one_le'

/-! ## The refutations -/

/-- **(5.64) is false**: at `k = 40`, `κ_L ≥ 42 > 4e(1+e)`. -/
theorem not_theorem4Printed : ¬Theorem4Printed := by
  intro H
  have h := H 1 Z0 1 1 1 40 1 xe0 0 zero_le_one (by simp) one_pos exp_one_ge (by norm_num) le_rfl
    (by rw [odeSol_xe0]; exact xe0_ne)
    (by
      simp only [norm_zero, mul_zero, zero_div, add_zero, mul_one, Nat.cast_one, one_mul, div_one]
      exact exp_three_le_fact (by norm_num))
  rw [smul_zero, expSup_Z0 _ (by positivity)] at h
  have hκ := condNum_ge 40
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hee : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 := mul_self_lt_mul_self he0.le he
  push_cast at h hκ
  linarith

/-- **(5.76) is false**: for any `c`, at `k = ⌈16c²⌉ + 3`, `κ_L ≥ k + 2 > k ≥ 4c√k`. -/
theorem not_theorem4PrintedBigO : ¬Theorem4PrintedBigO := by
  rintro ⟨c, H⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈16 * c ^ 2⌉₊ + 3 := ⟨_, rfl⟩
  have hk3 : 3 ≤ k := by omega
  have h := H 1 Z0 1 1 1 k 1 xe0 0 zero_le_one (by simp) one_pos exp_one_ge (by omega) le_rfl
    (by rw [odeSol_xe0]; exact xe0_ne)
    (by
      simp only [norm_zero, mul_zero, zero_div, add_zero, mul_one, Nat.cast_one, one_mul, div_one]
      exact exp_three_le_fact hk3)
  rw [smul_zero, expSup_Z0 _ (by positivity)] at h
  have hκ := condNum_ge k
  have hck : 16 * c ^ 2 ≤ (k : ℝ) := by
    rw [hk]
    push_cast
    linarith [Nat.le_ceil (16 * c ^ 2)]
  have hs : 4 * |c| ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by rw [mul_pow, sq_abs]; linarith)
  have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  have hs0 := Real.sqrt_nonneg (k : ℝ)
  have h1 : c * Real.sqrt k ≤ |c| * Real.sqrt k := mul_le_mul_of_nonneg_right (le_abs_self c) hs0
  have h2 : 4 * |c| * Real.sqrt k ≤ Real.sqrt k * Real.sqrt k := mul_le_mul_of_nonneg_right hs hs0
  push_cast at h hκ
  linarith

end

end QCertBench.KROVIODE.Printed
