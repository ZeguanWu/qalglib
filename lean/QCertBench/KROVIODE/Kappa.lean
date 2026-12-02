import QCertBench.KROVIODE.Theorem4

/-!
# KROVIODE: the condition number of `L` (Kro22 Theorem 4, in the form its proof supports)

* `en_nMat_le`: `‖Nf‖ ≤ √(k+1)e ‖f‖` (each time step is `M₂(I − M₁)⁻¹` or `I`, (5.65)–(5.72)).
* `en_lMat_inv_le`: for `z = L⁻¹w = w + Nz`, on the time steps `i ≤ m`,
  `z_i − w_i = |0⟩ ⊗ Σ_{j<i} T_k^{i−1−j} Σ_ℓ T_{ℓ,k}(w_j)_ℓ`, so `‖z_i − w_i‖ ≤ B Σ_{j<i} ‖w_j‖` with
  `B = √(k+1)eC(A)(1+δ)` (Lemma 13), and the identity steps keep this bound; hence
  `‖z‖ ≤ (1 + (m+p)B)‖w‖` ((5.73)–(5.75) with the `√(k+1)` that (5.74) drops).
* `theorem4`.
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq hy]
  exact Real.sqrt_le_sqrt h

lemma en_neg {ι : Type*} [Fintype ι] (f : ι → ℂ) : en (-f) = en f := by
  simp [en]

/-! ## Time slots -/

/-- The time slot `j` of a vector (zero beyond the register). -/
def sl {m p k : ℕ} (f : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) (j : ℕ) : Fin (k + 1) × Fin N → ℂ :=
  if h : j < m + p then fun w => f (⟨j, h⟩, w) else 0

lemma sl_of_lt {m p k : ℕ} (f : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) {j : ℕ} (h : j < m + p) :
    sl f j = fun w => f (⟨j, h⟩, w) := by
  simp [sl, h]

lemma sl_add {m p k : ℕ} (f g : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) (j : ℕ) :
    sl (f + g) j = sl f j + sl g j := by
  by_cases h : j < m + p
  · rw [sl_of_lt _ h, sl_of_lt _ h, sl_of_lt _ h]
    rfl
  · simp [sl, h]

lemma sl_sub {m p k : ℕ} (f g : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) (j : ℕ) :
    sl (f - g) j = sl f j - sl g j := by
  by_cases h : j < m + p
  · rw [sl_of_lt _ h, sl_of_lt _ h, sl_of_lt _ h]
    rfl
  · simp [sl, h]

lemma en_sq_slots {m p k : ℕ} (f : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) :
    en f ^ 2 = ∑ j ∈ Finset.range (m + p), en (sl f j) ^ 2 := by
  rw [en_sq_prod, ← Fin.sum_univ_eq_sum_range (fun j => en (sl f j) ^ 2) (m + p)]
  exact Finset.sum_congr rfl fun j _ => by rw [sl_of_lt f j.isLt]

lemma sl_nMat_zero {m p k : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (f : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) :
    sl (nMat m p k M *ᵥ f) 0 = 0 := by
  by_cases h : 0 < m + p
  · rw [sl_of_lt _ h]
    funext w
    exact nMat_mulVec_zero m p k M f h w
  · simp [sl, h]

lemma sl_nMat_succ {m p k : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (f : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ)
    {i : ℕ} (hi : i + 1 < m + p) :
    sl (nMat m p k M *ᵥ f) (i + 1) = if i < m then stepMat k M *ᵥ sl f i else sl f i := by
  rw [sl_of_lt _ hi, sl_of_lt _ (by omega : i < m + p)]
  funext w
  rw [nMat_mulVec_succ]
  split_ifs <;> rfl

lemma lMat_mulVec (m p k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) :
    lMat m p k M *ᵥ v = v - nMat m p k M *ᵥ v := by
  rw [lMat, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- `z = L⁻¹w` solves `z = w + Nz`. -/
lemma lMat_inv_fix (m p k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (w : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) :
    (lMat m p k M)⁻¹ *ᵥ w = w + nMat m p k M *ᵥ ((lMat m p k M)⁻¹ *ᵥ w) := by
  have hU := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_lMat m p k M)
  have hLz : lMat m p k M *ᵥ ((lMat m p k M)⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  rw [lMat_mulVec] at hLz
  exact sub_eq_iff_eq_add.1 hLz

lemma xTil_basisVec_zero (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    xTil k M (basisVec k 0 u) = tayT k M *ᵥ u := by
  rw [xTil, Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [← tayTl_zero]
    congr 1
  · intro l _ hl
    have hl' : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
    have : (fun a => basisVec k 0 u (l, a)) = 0 := by
      funext a
      simp [basisVec, hl']
    rw [this, Matrix.mulVec_zero]
  · simp

lemma xTil_add (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (u v : Fin (k + 1) × Fin N → ℂ) :
    xTil k M (u + v) = xTil k M u + xTil k M v := by
  rw [xTil, xTil, xTil, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Matrix.mulVec_add]
  rfl

lemma basisVec_zero' (k l : ℕ) : basisVec k l (0 : Fin N → ℂ) = 0 := by
  funext w
  simp [basisVec]

/-! ## `‖L‖` -/

lemma sqrt_e_ge_one (k : ℕ) : 1 ≤ Real.sqrt (k + 1) * Real.exp 1 := by
  have h1 : 1 ≤ Real.sqrt (k + 1) := by
    rw [Real.one_le_sqrt]
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have h2 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  exact one_le_mul_of_one_le_of_one_le h1 h2

lemma shift_sum_le (n : ℕ) (a b : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, 0 ≤ b i) (h0 : a 0 = 0)
    (hs : ∀ i, i + 1 < n → a (i + 1) ≤ C * b i) :
    ∑ i ∈ Finset.range n, a i ≤ C * ∑ i ∈ Finset.range n, b i := by
  rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ', h0, add_zero, Finset.sum_range_succ, mul_add]
    have h1 : ∑ i ∈ Finset.range n, a (i + 1) ≤ C * ∑ i ∈ Finset.range n, b i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hs i (by simp only [Finset.mem_range] at hi; omega)
    have h2 : 0 ≤ C * b n := mul_nonneg hC (hb n)
    linarith

/-- `‖N f‖ ≤ √(k+1)e ‖f‖`. -/
lemma en_nMat_le {m p k : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1)
    (f : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) :
    en (nMat m p k M *ᵥ f) ≤ Real.sqrt (k + 1) * Real.exp 1 * en f := by
  have hc1 := sqrt_e_ge_one k
  have hsq : en (nMat m p k M *ᵥ f) ^ 2 ≤ (Real.sqrt (k + 1) * Real.exp 1 * en f) ^ 2 := by
    rw [en_sq_slots, mul_pow, en_sq_slots]
    refine shift_sum_le (m + p) (fun i => en (sl (nMat m p k M *ᵥ f) i) ^ 2) (fun i => en (sl f i) ^ 2)
      (sq_nonneg _) (fun i => sq_nonneg (en (sl f i))) ?_ ?_
    · simp [sl_nMat_zero, en_zero']
    · intro i hi
      show en (sl (nMat m p k M *ᵥ f) (i + 1)) ^ 2 ≤ (Real.sqrt (k + 1) * Real.exp 1) ^ 2 * en (sl f i) ^ 2
      rw [sl_nMat_succ M f hi, ← mul_pow]
      refine pow_le_pow_left₀ (en_nonneg _) ?_ 2
      split_ifs
      · rw [stepMat_mulVec, en_basisVec k 0 (Nat.zero_le _)]
        exact en_xTil_le hM k _
      · exact le_mul_of_one_le_left (en_nonneg _) hc1
  exact le_of_sq_le_sq_nonneg (en_nonneg _) (mul_nonneg (by linarith) (en_nonneg f)) hsq

/-- **`‖L‖ ≤ 1 + √(k+1)e`** ((5.65) with (5.72)). -/
lemma norm_lMat_le {m p k : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) :
    ‖lMat m p k M‖ ≤ 1 + Real.sqrt (k + 1) * Real.exp 1 := by
  have hc1 := sqrt_e_ge_one k
  refine norm_le_of_en (by linarith) fun f => ?_
  rw [lMat_mulVec, sub_eq_add_neg]
  refine (en_add_le _ _).trans ?_
  rw [en_neg]
  have := en_nMat_le (m := m) (p := p) hM f
  linarith

/-! ## `‖L⁻¹‖` -/

/-- `u_i = Σ_{j<i} T_k^{i−1−j} x̃(w_j)`, by `u_0 = 0`, `u_{i+1} = x̃(w_i) + T_k u_i`. -/
def uSeq (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (ws : ℕ → Fin (k + 1) × Fin N → ℂ) : ℕ → Fin N → ℂ
  | 0 => 0
  | i + 1 => xTil k M (ws i) + tayT k M *ᵥ uSeq k M ws i

lemma uSeq_eq (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (ws : ℕ → Fin (k + 1) × Fin N → ℂ) (i : ℕ) :
    uSeq k M ws i = ∑ j ∈ Finset.range i, tayT k M ^ (i - 1 - j) *ᵥ xTil k M (ws j) := by
  induction i with
  | zero => simp [uSeq]
  | succ i ih =>
    rw [uSeq, ih, Matrix.mulVec_sum, Finset.sum_range_succ, show i + 1 - 1 - i = 0 by omega, pow_zero,
      Matrix.one_mulVec, add_comm (xTil k M (ws i))]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Matrix.mulVec_mulVec, ← pow_succ', show i - 1 - j + 1 = i + 1 - 1 - j by omega]

/-- On the steps `i ≤ m`, `z_i = w_i + |0⟩ ⊗ u_i`. -/
lemma slot_eq_of_le {m p k : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (zs ws : ℕ → Fin (k + 1) × Fin N → ℂ)
    (h0 : zs 0 = ws 0)
    (hs : ∀ i, i + 1 < m + p → zs (i + 1) = ws (i + 1) + if i < m then stepMat k M *ᵥ zs i else zs i) :
    ∀ i, i ≤ m → i < m + p → zs i = ws i + basisVec k 0 (uSeq k M ws i) := by
  intro i
  induction i with
  | zero =>
    intro _ _
    rw [h0, uSeq, basisVec_zero', add_zero]
  | succ i ih =>
    intro hi hip
    rw [hs i hip, ite_pos' (by omega : i < m), ih (by omega) (by omega), stepMat_mulVec, xTil_add,
      xTil_basisVec_zero, uSeq]

lemma en_slot_le_of_le {m p k : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) {C : ℝ}
    (hT : ∀ r, r ≤ m → ‖tayT k M ^ r‖ ≤ C) (zs ws : ℕ → Fin (k + 1) × Fin N → ℂ) (h0 : zs 0 = ws 0)
    (hs : ∀ i, i + 1 < m + p → zs (i + 1) = ws (i + 1) + if i < m then stepMat k M *ᵥ zs i else zs i)
    {i : ℕ} (hi : i ≤ m) (hip : i < m + p) :
    en (zs i - ws i) ≤ Real.sqrt (k + 1) * Real.exp 1 * C * ∑ j ∈ Finset.range i, en (ws j) := by
  rw [slot_eq_of_le M zs ws h0 hs i hi hip, add_sub_cancel_left, en_basisVec k 0 (Nat.zero_le _), uSeq_eq,
    Finset.mul_sum]
  refine (en_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hC : ‖tayT k M ^ (i - 1 - j)‖ ≤ C := hT _ (by omega)
  have hx := en_xTil_le hM k (ws j)
  calc en (tayT k M ^ (i - 1 - j) *ᵥ xTil k M (ws j))
      ≤ ‖tayT k M ^ (i - 1 - j)‖ * en (xTil k M (ws j)) := en_mulVec_le _ _
    _ ≤ C * (Real.sqrt (k + 1) * Real.exp 1 * en (ws j)) :=
        mul_le_mul hC hx (en_nonneg _) ((norm_nonneg _).trans hC)
    _ = Real.sqrt (k + 1) * Real.exp 1 * C * en (ws j) := by ring

/-- `‖z_i − w_i‖ ≤ B Σ_{j<i} ‖w_j‖` on every time step. -/
lemma en_slot_le {m p k : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) {C : ℝ}
    (hT : ∀ r, r ≤ m → ‖tayT k M ^ r‖ ≤ C) (hB1 : 1 ≤ Real.sqrt (k + 1) * Real.exp 1 * C)
    (zs ws : ℕ → Fin (k + 1) × Fin N → ℂ) (h0 : zs 0 = ws 0)
    (hs : ∀ i, i + 1 < m + p → zs (i + 1) = ws (i + 1) + if i < m then stepMat k M *ᵥ zs i else zs i) :
    ∀ i, i < m + p →
      en (zs i - ws i) ≤ Real.sqrt (k + 1) * Real.exp 1 * C * ∑ j ∈ Finset.range i, en (ws j) := by
  intro i
  induction i with
  | zero => exact fun hip => en_slot_le_of_le hM hT zs ws h0 hs (Nat.zero_le _) hip
  | succ i ih =>
    intro hip
    by_cases him : i + 1 ≤ m
    · exact en_slot_le_of_le hM hT zs ws h0 hs him hip
    · rw [hs i hip, ite_neg' (by omega : ¬i < m), add_sub_cancel_left, Finset.sum_range_succ, mul_add]
      have h1 := ih (by omega)
      have h2 : en (zs i) ≤ en (ws i) + en (zs i - ws i) := by
        calc en (zs i) = en (ws i + (zs i - ws i)) := by congr 1; abel
          _ ≤ en (ws i) + en (zs i - ws i) := en_add_le _ _
      have h3 : en (ws i) ≤ Real.sqrt (k + 1) * Real.exp 1 * C * en (ws i) :=
        le_mul_of_one_le_left (en_nonneg _) hB1
      linarith

lemma en_sub_le {m p k : ℕ} {B : ℝ} (hB : 0 ≤ B) (z w : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ)
    (hsl : ∀ i, i < m + p → en (sl z i - sl w i) ≤ B * ∑ j ∈ Finset.range i, en (sl w j)) :
    en (z - w) ≤ (m + p) * B * en w := by
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (m + p), en (sl w j) := Finset.sum_nonneg fun j _ => en_nonneg _
  have hCS : (∑ j ∈ Finset.range (m + p), en (sl w j)) ^ 2 ≤ (m + p) * en w ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + p)) (fun _ => (1 : ℝ)) (fun j => en (sl w j))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    rw [en_sq_slots]
    push_cast at this
    exact this
  have hsq : en (z - w) ^ 2 ≤ (m + p) * (B * ∑ j ∈ Finset.range (m + p), en (sl w j)) ^ 2 := by
    rw [en_sq_slots]
    have h : ∀ i ∈ Finset.range (m + p),
        en (sl (z - w) i) ^ 2 ≤ (B * ∑ j ∈ Finset.range (m + p), en (sl w j)) ^ 2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [sl_sub]
      refine pow_le_pow_left₀ (en_nonneg _) ((hsl i hi).trans ?_) 2
      refine mul_le_mul_of_nonneg_left ?_ hB
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun j _ _ => en_nonneg _
      simp only [Finset.mem_range] at hx ⊢
      omega
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp
  have hmp : (0 : ℝ) ≤ m + p := by positivity
  have h4 : (m + p) * (B * ∑ j ∈ Finset.range (m + p), en (sl w j)) ^ 2 ≤ ((m + p) * B * en w) ^ 2 := by
    calc (m + p) * (B * ∑ j ∈ Finset.range (m + p), en (sl w j)) ^ 2
        = (m + p) * B ^ 2 * (∑ j ∈ Finset.range (m + p), en (sl w j)) ^ 2 := by ring
      _ ≤ (m + p) * B ^ 2 * ((m + p) * en w ^ 2) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = ((m + p) * B * en w) ^ 2 := by ring
  exact le_of_sq_le_sq_nonneg (en_nonneg _) (mul_nonneg (mul_nonneg hmp hB) (en_nonneg w)) (hsq.trans h4)

/-- **`‖L⁻¹w‖ ≤ (1 + (m+p)B)‖w‖`** with `B = √(k+1)eC`, for `C` bounding `‖T_k^r‖`, `r ≤ m` ((5.73)–(5.75)). -/
lemma en_lMat_inv_le {m p k : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) {C : ℝ}
    (hT : ∀ r, r ≤ m → ‖tayT k M ^ r‖ ≤ C) (hB1 : 1 ≤ Real.sqrt (k + 1) * Real.exp 1 * C)
    (w : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) :
    en ((lMat m p k M)⁻¹ *ᵥ w) ≤ (1 + (m + p) * (Real.sqrt (k + 1) * Real.exp 1 * C)) * en w := by
  have hz := lMat_inv_fix m p k M w
  generalize (lMat m p k M)⁻¹ *ᵥ w = z at hz ⊢
  have h0 : sl z 0 = sl w 0 := by
    conv_lhs => rw [hz]
    rw [sl_add, sl_nMat_zero, add_zero]
  have hs : ∀ i, i + 1 < m + p →
      sl z (i + 1) = sl w (i + 1) + if i < m then stepMat k M *ᵥ sl z i else sl z i := by
    intro i hi
    conv_lhs => rw [hz]
    rw [sl_add, sl_nMat_succ M z hi]
  have hB0 : 0 ≤ Real.sqrt (k + 1) * Real.exp 1 * C := by linarith
  have hsub := en_sub_le hB0 z w fun i hi => en_slot_le hM hT hB1 (sl z) (sl w) h0 hs i hi
  calc en z = en (w + (z - w)) := by congr 1; abel
    _ ≤ en w + en (z - w) := en_add_le _ _
    _ ≤ en w + (m + p) * (Real.sqrt (k + 1) * Real.exp 1 * C) * en w := by linarith
    _ = (1 + (m + p) * (Real.sqrt (k + 1) * Real.exp 1 * C)) * en w := by ring

/-! ## Theorem 4 -/

lemma one_le_norm_one {N : ℕ} (hN : 0 < N) : 1 ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ := by
  have hv : 0 < en (fun _ : Fin N => (1 : ℂ)) := by
    rw [en]
    apply Real.sqrt_pos.2
    simpa using hN
  have h := en_mulVec_le (1 : Matrix (Fin N) (Fin N) ℂ) (fun _ => 1)
  rw [Matrix.one_mulVec] at h
  nlinarith

lemma one_le_expSup {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ expSup A T := by
  have h := le_expSup A (t := 0) ⟨le_refl 0, hT⟩
  rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero] at h
  exact (one_le_norm_one hN).trans h

/-- **Kro22 Theorem 4, in the form its proof supports.** -/
theorem theorem4 : Theorem4 := by
  intro N A h m p k δ x0 b hh hA hδ0 hδe hk hp hx hkf
  have hX : 0 < ‖odeSol A x0 b (m * h)‖ := norm_pos_iff.2 hx
  have hT : ∀ r, r ≤ m → ‖tayT k ((h : ℂ) • A) ^ r‖ ≤ expSup A (m * h) * (1 + δ) :=
    fun r hr => norm_tayT_pow_le hh hA hδ0 hδe hX (norm_nonneg b) hkf r hr
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (by rw [EuclideanSpace.norm_eq]; simp) hX.ne'
    · exact h0
  have hE : 1 ≤ expSup A (m * h) := one_le_expSup hN A (by positivity)
  have hc1 := sqrt_e_ge_one k
  have hC1 : 1 ≤ expSup A (m * h) * (1 + δ) := one_le_mul_of_one_le_of_one_le hE (by linarith)
  have hB1 : 1 ≤ Real.sqrt (k + 1) * Real.exp 1 * (expSup A (m * h) * (1 + δ)) :=
    one_le_mul_of_one_le_of_one_le hc1 hC1
  have hBn : 0 ≤ (m + p : ℝ) * (Real.sqrt (k + 1) * Real.exp 1 * (expSup A (m * h) * (1 + δ))) :=
    mul_nonneg (by positivity) (by linarith)
  have hL := norm_lMat_le (m := m) (p := p) (k := k) hA
  have hLi : ‖(lMat m p k ((h : ℂ) • A))⁻¹‖ ≤
      1 + (m + p) * (Real.sqrt (k + 1) * Real.exp 1 * (expSup A (m * h) * (1 + δ))) :=
    norm_le_of_en (by linarith) (en_lMat_inv_le hA hT hB1)
  rw [condNum]
  calc ‖lMat m p k ((h : ℂ) • A)‖ * ‖(lMat m p k ((h : ℂ) • A))⁻¹‖
      ≤ (1 + Real.sqrt (k + 1) * Real.exp 1) *
          (1 + (m + p) * (Real.sqrt (k + 1) * Real.exp 1 * (expSup A (m * h) * (1 + δ)))) :=
        mul_le_mul hL hLi (norm_nonneg _) (by linarith)
    _ = _ := by ring

end

end QCertBench.KROVIODE
