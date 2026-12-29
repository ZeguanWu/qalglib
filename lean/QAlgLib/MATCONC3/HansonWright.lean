import QAlgLib.MATCONC3.Gauss
import QAlgLib.MATCONC3.SignMGF

/-!
# MATCONC3: Fact 1 of Liu et al., Hanson–Wright for signs

`Liu26` (arXiv:2610.18589v1), Appendix B1, Fact 1, frozen by item MATCONC2 as
`MATCONC2.HansonWright`. The proof is that of `RV13` (Rudelson and Vershynin, arXiv:1306.2872v3),
Theorem 1.1, for independent uniform signs `σ_i`:

* **Step 1 is empty.** Since `σ_i² = 1`, `σᵀAσ − tr A = S := ∑_{i≠j} a_ij σ_iσ_j` (`quad_sub_trace`):
  the diagonal sum `∑_i a_ii(σ_i² − Eσ_i²)` is `0`, so `p₁ = 0`.
* **Step 2, decoupling.** With independent selectors `δ_i ∈ {0, 1}` of mean `1/2`,
  `S = 4 E_δ S_δ`, `S_δ = ∑_{i,j} δ_i(1 − δ_j) a_ij σ_iσ_j` (`sum_dchaos`), and Jensen's inequality
  gives `E exp(λS) ≤ E_{σ,δ} exp(4λS_δ)` (`exp_chaos_le`). For fixed `δ`, `S_δ = ∑_{j∉Λ} σ_j b_j` with
  `b_j = ∑_{i∈Λ} a_ij σ_i` (`dchaos_eq`), and the sub-Gaussian bound for the signs outside
  `Λ = Λ_δ` gives `E exp(4λS_δ) ≤ E exp(8λ² ∑_{j∉Λ} b_j²)`.
* **Step 3, reduction to normal variables.** `exp(8λ² ∑_{j∉Λ} b_j²) = E_g exp(4λ ∑_{j∉Λ} g_j b_j)`
  (normal moment generating function), and `∑_{j∉Λ} g_j b_j = ∑_{i∈Λ} σ_i d_i` with
  `d_i = ∑_{j∉Λ} a_ij g_j` (`linear_swap`); the sub-Gaussian bound for the signs in `Λ` gives
  `E exp(4λS_δ) ≤ E_g exp(8λ² ‖A_δ g‖²)`, `A_δ = P_δ A (I − P_δ)` (`blockOf`, `quad_blockOf`).
* **Step 4.** The Gaussian chaos bound (`integral_exp_quad_le`) with `‖A_δ‖ ≤ ‖A‖`
  (`norm_blockOf_le`) and `‖A_δ‖_F ≤ ‖A‖_F` (`frobSq_blockOf_le`): `E exp(4λS_δ) ≤ exp(16λ²‖A‖_F²)` for
  `8λ²‖A‖² ≤ 1/4` (`sum_exp_dchaos_le`), hence `E exp(λS) ≤ exp(16λ²‖A‖_F²)` (`sum_exp_chaos_le`).
* **Step 5.** The exponential Markov inequality for `S` and for the matrix `−A` (`prob_tail_le`, item
  MATCONC's `prob_le_laplace`) and the choice `λ = min(t/(32‖A‖_F²), 1/(6‖A‖))`, which gives the
  constant `c = 1/64` (`hansonWright`).

The constants `8`, `16`, `1/4`, `1/6`, `1/64` are this file's choices where `RV13` writes `C`, `C'`,
`c₀`, `c`.
-/

namespace QAlgLib.MATCONC3

open MeasureTheory ProbabilityTheory Matrix QAlgLib.MATCONC
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u₁ u₂

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The chaos and its decoupled form -/

/-- The off-diagonal chaos `S = ∑_{i≠j} a_ij e_i e_j` at the sign pattern `e`. -/
def chaos (A : Matrix ι ι ℝ) (e : ι → Bool) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else A i j * pm (e i) * pm (e j)

/-- The decoupled chaos `S_δ = ∑_{i,j} δ_i (1 − δ_j) a_ij e_i e_j` (`RV13`, Step 2). -/
def dchaos (A : Matrix ι ι ℝ) (δ e : ι → Bool) : ℝ :=
  ∑ i, ∑ j, sel (δ i) * (1 - sel (δ j)) * (A i j * pm (e i) * pm (e j))

omit [Fintype ι] [DecidableEq ι] in
lemma pm_mul_self (b : Bool) : pm b * pm b = 1 := by
  cases b <;> simp [pm]

/-- **For signs the diagonal part vanishes**: `σᵀAσ − tr A = ∑_{i≠j} a_ij σ_iσ_j`. -/
lemma quad_sub_trace (A : Matrix ι ι ℝ) (e : ι → Bool) :
    (fun i => pm (e i)) ⬝ᵥ (A *ᵥ fun i => pm (e i)) - A.trace = chaos A e := by
  simp only [dotProduct, mulVec, trace, diag, chaos]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ j, (if i = j then (0 : ℝ) else A i j * pm (e i) * pm (e j)) =
      A i j * pm (e i) * pm (e j) - (if i = j then A i j * pm (e i) * pm (e j) else 0) := by
    intro j
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [mul_assoc (A i i), pm_mul_self, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Decoupling with selectors** (`RV13`, Step 2): `∑_δ S_δ = 2^n/4 · S`, i.e. `S = 4 E_δ S_δ`. -/
lemma sum_dchaos (A : Matrix ι ι ℝ) (e : ι → Bool) :
    ∑ δ, dchaos A δ e = (Fintype.card (ι → Bool) : ℝ) / 4 * chaos A e := by
  simp only [dchaos, chaos]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, sum_sel_mul_sel]
  split_ifs <;> ring

/-- **Jensen's inequality** (`RV13`, (1.3)): `exp(λS) ≤ E_δ exp(4λS_δ)`. -/
lemma exp_chaos_le (A : Matrix ι ι ℝ) (l : ℝ) (e : ι → Bool) :
    Real.exp (l * chaos A e) ≤
      (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ δ, Real.exp (4 * l * dchaos A δ e) := by
  have hc : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  have h := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : ι → Bool => (Fintype.card (ι → Bool) : ℝ)⁻¹)
    (p := fun δ => 4 * l * dchaos A δ e) (fun _ _ => inv_nonneg.2 hc.le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    (fun _ _ => Set.mem_univ _)
  calc Real.exp (l * chaos A e)
      = Real.exp (∑ δ, (Fintype.card (ι → Bool) : ℝ)⁻¹ • (4 * l * dchaos A δ e)) := by
        congr 1
        simp only [smul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_dchaos]
        field_simp
    _ ≤ ∑ δ, (Fintype.card (ι → Bool) : ℝ)⁻¹ • Real.exp (4 * l * dchaos A δ e) := h
    _ = (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ δ, Real.exp (4 * l * dchaos A δ e) := by
        simp only [smul_eq_mul]
        rw [Finset.mul_sum]

/-! ## Fixed selectors -/

/-- The coefficient `b_j = ∑_{i∈Λ} a_ij e_i` of the sign `e_j`, `j ∉ Λ_δ`, in `S_δ`. -/
def bcoef (A : Matrix ι ι ℝ) (δ : ι → Bool) (j : ι) (e : ι → Bool) : ℝ :=
  ∑ i, sel (δ i) * A i j * pm (e i)

/-- The coefficient `d_i = ∑_{j∉Λ} a_ij g_j` of the sign `e_i`, `i ∈ Λ_δ`, after the Gaussian
replacement. -/
def dcoef (A : Matrix ι ι ℝ) (δ : ι → Bool) (i : ι) (g : ι → ℝ) : ℝ :=
  ∑ j, (1 - sel (δ j)) * A i j * g j

/-- The coefficients `4λ b_j` for `j ∉ Λ_δ`, and `0` for `j ∈ Λ_δ`, of the Gaussian linear form. -/
def ccoef (A : Matrix ι ι ℝ) (δ : ι → Bool) (l : ℝ) (e : ι → Bool) (j : ι) : ℝ :=
  (1 - sel (δ j)) * (4 * l * bcoef A δ j e)

/-- `A_δ = P_δ A (I − P_δ)`: the block of `A` with rows in `Λ_δ = {i : δ_i = 1}` and columns
outside it (`RV13`, Step 3). -/
def blockOf (A : Matrix ι ι ℝ) (δ : ι → Bool) : Matrix ι ι ℝ :=
  diagonal (fun i => sel (δ i)) * A * diagonal (fun j => 1 - sel (δ j))

lemma blockOf_apply (A : Matrix ι ι ℝ) (δ : ι → Bool) (i j : ι) :
    blockOf A δ i j = sel (δ i) * A i j * (1 - sel (δ j)) := by
  simp [blockOf, diagonal_mul, mul_diagonal]

omit [DecidableEq ι] in
lemma sum_filter_false (δ : ι → Bool) (f : ι → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j => δ j = false), f j = ∑ j, (1 - sel (δ j)) * f j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases δ j <;> simp [sel]

omit [DecidableEq ι] in
lemma sum_filter_true (δ : ι → Bool) (f : ι → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => δ i = true), f i = ∑ i, sel (δ i) * f i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases δ i <;> simp [sel]

omit [DecidableEq ι] in
/-- `S_δ = ∑_{j∉Λ} σ_j b_j` (`RV13`, Step 2). -/
lemma dchaos_eq (A : Matrix ι ι ℝ) (δ e : ι → Bool) :
    dchaos A δ e = ∑ j, (1 - sel (δ j)) * (bcoef A δ j e * pm (e j)) := by
  rw [dchaos, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bcoef, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `b_j` does not depend on the signs outside `Λ_δ`. -/
lemma bcoef_flipAt (A : Matrix ι ι ℝ) (δ : ι → Bool) (j : ι) :
    FlipInv (Finset.univ.filter (fun j => δ j = false)) (bcoef A δ j) := by
  intro k hk e
  have hk' : δ k = false := (Finset.mem_filter.1 hk).2
  unfold bcoef
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i = k
  · subst hik
    simp [sel, hk']
  · rw [flipAt_ne hik]

omit [DecidableEq ι] in
/-- **The change of order** (`RV13`, Step 3): `∑_{j∉Λ} g_j b_j = ∑_{i∈Λ} σ_i d_i`. -/
lemma linear_swap (A : Matrix ι ι ℝ) (δ e : ι → Bool) (l : ℝ) (g : ι → ℝ) :
    ∑ j, ccoef A δ l e j * g j = ∑ i, sel (δ i) * (4 * l * dcoef A δ i g * pm (e i)) := by
  simp only [ccoef, bcoef, dcoef, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `‖A_δ g‖² = ∑_{i∈Λ} d_i²`. -/
lemma quad_blockOf (A : Matrix ι ι ℝ) (δ : ι → Bool) (g : ι → ℝ) :
    quad (blockOf A δ) g = ∑ i, sel (δ i) * dcoef A δ i g ^ 2 := by
  unfold quad
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, blockOf A δ i j * g j = sel (δ i) * dcoef A δ i g := by
    rw [dcoef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [blockOf_apply]
    ring
  rw [h1, mul_pow]
  cases δ i <;> simp [sel]

/-- A diagonal matrix with entries in `{0, 1}` is an orthogonal projection, of norm at most `1`
(C*-identity: `‖D‖² = ‖DᴴD‖ = ‖D‖`). -/
lemma norm_diagonal_le_one (d : ι → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) : ‖diagonal d‖ ≤ 1 := by
  have hP : (diagonal d)ᴴ * diagonal d = diagonal d := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    rcases hd i with h | h <;> simp [h]
  have h := l2_opNorm_conjTranspose_mul_self (diagonal d)
  rw [hP] at h
  have h0 := norm_nonneg (diagonal d)
  nlinarith

/-- `‖A_δ‖ ≤ ‖A‖` (`RV13`, Step 4). -/
lemma norm_blockOf_le (A : Matrix ι ι ℝ) (δ : ι → Bool) : ‖blockOf A δ‖ ≤ ‖A‖ := by
  have h1 := norm_diagonal_le_one (fun i => sel (δ i)) fun i => by cases δ i <;> simp [sel]
  have h2 := norm_diagonal_le_one (fun j => 1 - sel (δ j)) fun j => by cases δ j <;> simp [sel]
  unfold blockOf
  calc ‖diagonal (fun i => sel (δ i)) * A * diagonal (fun j => 1 - sel (δ j))‖
      ≤ ‖diagonal (fun i => sel (δ i))‖ * ‖A‖ * ‖diagonal (fun j => 1 - sel (δ j))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

omit [DecidableEq ι] in
lemma frobSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ MATCONC2.frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖A_δ‖_F ≤ ‖A‖_F` (`RV13`, Step 4). -/
lemma frobSq_blockOf_le (A : Matrix ι ι ℝ) (δ : ι → Bool) :
    MATCONC2.frobSq (blockOf A δ) ≤ MATCONC2.frobSq A := by
  unfold MATCONC2.frobSq
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [blockOf_apply]
  cases δ i <;> cases δ j <;> simp [sel] <;> positivity

/-- **Fixed selectors** (`RV13`, Steps 2–4): `E_σ exp(4λS_δ) ≤ exp(16λ²‖A‖_F²)` when
`8λ²‖A‖² ≤ 1/4`, as a sum over the sign patterns. -/
theorem sum_exp_dchaos_le (A : Matrix ι ι ℝ) (δ : ι → Bool) {l : ℝ}
    (hl : 8 * l ^ 2 * ‖A‖ ^ 2 ≤ 1 / 4) :
    ∑ e, Real.exp (4 * l * dchaos A δ e) ≤
      (Fintype.card (ι → Bool) : ℝ) * Real.exp (16 * l ^ 2 * MATCONC2.frobSq A) := by
  have hcard : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  -- Step 2: the signs outside `Λ`
  have h2 : ∑ e, Real.exp (4 * l * dchaos A δ e) ≤
      ∑ e, Real.exp ((fun _ => (0 : ℝ)) e + ∑ j ∈ Finset.univ.filter (fun j => δ j = false),
        (fun j e => 4 * l * bcoef A δ j e) j e ^ 2 / 2) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun e _ => ?_)
      (sum_exp_signs_le _ (fun _ => 0) (fun j e => 4 * l * bcoef A δ j e) (fun _ _ _ => rfl)
        (fun j k hk e => by simp only [bcoef_flipAt A δ j k hk e]))
    congr 1
    rw [zero_add, sum_filter_false, dchaos_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Step 3: the Gaussian replacement
  have h3 : ∀ e, Real.exp ((fun _ => (0 : ℝ)) e + ∑ j ∈ Finset.univ.filter (fun j => δ j = false),
        (fun j e => 4 * l * bcoef A δ j e) j e ^ 2 / 2) =
      ∫ g, Real.exp (∑ j, ccoef A δ l e j * g j) ∂(gaussVec ι) := by
    intro e
    rw [integral_exp_sum_gauss, zero_add, sum_filter_false]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ccoef]
    cases δ j <;> simp [sel]
  have h4 : ∑ e, ∫ g, Real.exp (∑ j, ccoef A δ l e j * g j) ∂(gaussVec ι) =
      ∫ g, ∑ e, Real.exp (∑ j, ccoef A δ l e j * g j) ∂(gaussVec ι) :=
    (integral_finsetSum _ fun e _ => integrable_exp_sum_gauss _).symm
  -- Step 3: the signs in `Λ`, for every value of the Gaussian vector
  have h5 : ∀ g : ι → ℝ, ∑ e, Real.exp (∑ j, ccoef A δ l e j * g j) ≤
      (Fintype.card (ι → Bool) : ℝ) * Real.exp (8 * l ^ 2 * quad (blockOf A δ) g) := by
    intro g
    have h6 : ∑ e : ι → Bool, Real.exp (0 + ∑ i ∈ Finset.univ.filter (fun i => δ i = true),
          4 * l * dcoef A δ i g * pm (e i)) ≤
        ∑ e : ι → Bool, Real.exp (0 + ∑ i ∈ Finset.univ.filter (fun i => δ i = true),
          (4 * l * dcoef A δ i g) ^ 2 / 2) :=
      sum_exp_signs_le (Finset.univ.filter (fun i => δ i = true)) (fun _ => 0)
        (fun i _ => 4 * l * dcoef A δ i g) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    have e1 : ∀ e : ι → Bool, ∑ j, ccoef A δ l e j * g j =
        0 + ∑ i ∈ Finset.univ.filter (fun i => δ i = true), 4 * l * dcoef A δ i g * pm (e i) := by
      intro e
      rw [zero_add, sum_filter_true]
      exact linear_swap A δ e l g
    have e2 : (0 : ℝ) + ∑ i ∈ Finset.univ.filter (fun i => δ i = true),
        (4 * l * dcoef A δ i g) ^ 2 / 2 = 8 * l ^ 2 * quad (blockOf A δ) g := by
      rw [zero_add, sum_filter_true, quad_blockOf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    calc ∑ e, Real.exp (∑ j, ccoef A δ l e j * g j)
        = ∑ e : ι → Bool, Real.exp (0 + ∑ i ∈ Finset.univ.filter (fun i => δ i = true),
            4 * l * dcoef A δ i g * pm (e i)) := Finset.sum_congr rfl fun e _ => by rw [e1 e]
      _ ≤ _ := h6
      _ = (Fintype.card (ι → Bool) : ℝ) * Real.exp (8 * l ^ 2 * quad (blockOf A δ) g) := by
          rw [e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Step 4: the Gaussian chaos
  have hθ : 0 ≤ 8 * l ^ 2 := by positivity
  have hB : 8 * l ^ 2 * ‖blockOf A δ‖ ^ 2 ≤ 1 / 4 := by
    have h' : ‖blockOf A δ‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_blockOf_le A δ) 2
    have := mul_le_mul_of_nonneg_left h' hθ
    linarith
  have hint := integrable_exp_quad (blockOf A δ) hθ hB
  have hF : 2 * (8 * l ^ 2) * MATCONC2.frobSq (blockOf A δ) ≤ 16 * l ^ 2 * MATCONC2.frobSq A := by
    have := mul_le_mul_of_nonneg_left (frobSq_blockOf_le A δ) (show (0 : ℝ) ≤ 16 * l ^ 2 by positivity)
    linarith
  calc ∑ e, Real.exp (4 * l * dchaos A δ e)
      ≤ ∑ e, ∫ g, Real.exp (∑ j, ccoef A δ l e j * g j) ∂(gaussVec ι) := by
        refine h2.trans (le_of_eq (Finset.sum_congr rfl fun e _ => h3 e))
    _ = ∫ g, ∑ e, Real.exp (∑ j, ccoef A δ l e j * g j) ∂(gaussVec ι) := h4
    _ ≤ ∫ g, (Fintype.card (ι → Bool) : ℝ) * Real.exp (8 * l ^ 2 * quad (blockOf A δ) g)
          ∂(gaussVec ι) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun g => Finset.sum_nonneg fun e _ => (Real.exp_pos _).le)
          (hint.const_mul _) (ae_of_all _ h5)
    _ = (Fintype.card (ι → Bool) : ℝ) *
          ∫ g, Real.exp (8 * l ^ 2 * quad (blockOf A δ) g) ∂(gaussVec ι) :=
        integral_const_mul _ _
    _ ≤ (Fintype.card (ι → Bool) : ℝ) *
          Real.exp (2 * (8 * l ^ 2) * MATCONC2.frobSq (blockOf A δ)) :=
        mul_le_mul_of_nonneg_left (integral_exp_quad_le (blockOf A δ) hθ hB) hcard.le
    _ ≤ (Fintype.card (ι → Bool) : ℝ) * Real.exp (16 * l ^ 2 * MATCONC2.frobSq A) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hF) hcard.le

/-- **The moment generating function of the chaos** (`RV13`, end of Step 4):
`E exp(λS) ≤ exp(16λ²‖A‖_F²)` when `8λ²‖A‖² ≤ 1/4`, as a sum over the sign patterns. -/
theorem sum_exp_chaos_le (A : Matrix ι ι ℝ) {l : ℝ} (hl : 8 * l ^ 2 * ‖A‖ ^ 2 ≤ 1 / 4) :
    ∑ e, Real.exp (l * chaos A e) ≤
      (Fintype.card (ι → Bool) : ℝ) * Real.exp (16 * l ^ 2 * MATCONC2.frobSq A) := by
  have hc : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  calc ∑ e, Real.exp (l * chaos A e)
      ≤ ∑ e, (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ δ, Real.exp (4 * l * dchaos A δ e) :=
        Finset.sum_le_sum fun e _ => exp_chaos_le A l e
    _ = (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ δ, ∑ e, Real.exp (4 * l * dchaos A δ e) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ _δ : ι → Bool,
          (Fintype.card (ι → Bool) : ℝ) * Real.exp (16 * l ^ 2 * MATCONC2.frobSq A) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => sum_exp_dchaos_le A δ hl)
          (inv_nonneg.2 hc.le)
    _ = (Fintype.card (ι → Bool) : ℝ) * Real.exp (16 * l ^ 2 * MATCONC2.frobSq A) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-! ## The tails -/

/-- **One tail** (`RV13`, (1.2) and Step 5): `Pr(σᵀAσ − tr A ≥ t) ≤ exp(−λt + 16λ²‖A‖_F²)` for
`λ ≥ 0` with `8λ²‖A‖² ≤ 1/4`. -/
lemma prob_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ι → Ω → ℝ} (h : IsRademacherFamily P σ) (A : Matrix ι ι ℝ) (t : ℝ) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : 8 * l ^ 2 * ‖A‖ ^ 2 ≤ 1 / 4) :
    P.real {ω | t ≤ (fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace} ≤
      Real.exp (-(l * t) + 16 * l ^ 2 * MATCONC2.frobSq A) := by
  have hc : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  have h1 := h.prob_le_laplace (fun x => x ⬝ᵥ (A *ᵥ x) - A.trace) t hl0
  simp only [quad_sub_trace] at h1
  refine h1.trans ?_
  calc (Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ e : ι → Bool, Real.exp (-(l * t)) * Real.exp (l * chaos A e)
      = Real.exp (-(l * t)) *
          ((Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ e, Real.exp (l * chaos A e)) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ Real.exp (-(l * t)) * ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ((Fintype.card (ι → Bool) : ℝ) * Real.exp (16 * l ^ 2 * MATCONC2.frobSq A))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_exp_chaos_le A hl) (inv_nonneg.2 hc.le))
          (Real.exp_pos _).le
    _ = Real.exp (-(l * t) + 16 * l ^ 2 * MATCONC2.frobSq A) := by
        rw [Real.exp_add]
        field_simp

end

/-! ## Fact 1 -/

/-- **`Liu26` Fact 1** (`RV13` Theorem 1.1 for uniform signs), with the absolute constant
`c = 1/64`. -/
theorem hansonWright : MATCONC2.HansonWright.{u₁, u₂} := by
  refine ⟨1 / 64, by norm_num, ?_⟩
  intro Ω _ P _ ι _ _ σ h A t ht
  have hF0 := frobSq_nonneg A
  have hN0 : 0 ≤ ‖A‖ := norm_nonneg _
  have hP1 : P.real {ω | t < |(fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace|} ≤ 1 :=
    measureReal_le_one
  -- the degenerate cases `‖A‖_F = 0` or `‖A‖ = 0`: the bound is at least `2`
  by_cases hdeg : MATCONC2.frobSq A = 0 ∨ ‖A‖ = 0
  · have hmin : min (t ^ 2 / MATCONC2.frobSq A) (t / ‖A‖) ≤ 0 := by
      rcases hdeg with h0 | h0
      · exact (min_le_left _ _).trans (by rw [h0, div_zero])
      · exact (min_le_right _ _).trans (by rw [h0, div_zero])
    have : (1 : ℝ) ≤ Real.exp (-(1 / 64 * min (t ^ 2 / MATCONC2.frobSq A) (t / ‖A‖))) :=
      Real.one_le_exp (by nlinarith)
    linarith
  have hF : 0 < MATCONC2.frobSq A := lt_of_le_of_ne hF0 fun h0 => hdeg (Or.inl h0.symm)
  have hN : 0 < ‖A‖ := lt_of_le_of_ne hN0 fun h0 => hdeg (Or.inr h0.symm)
  -- the choice of `λ`
  set F := MATCONC2.frobSq A with hFdef
  set N := ‖A‖ with hNdef
  set l := min (t / (32 * F)) (1 / (6 * N)) with hl_def
  have hl0 : 0 ≤ l := le_min (by positivity) (by positivity)
  have hl1 : l ≤ t / (32 * F) := min_le_left _ _
  have hl2 : l ≤ 1 / (6 * N) := min_le_right _ _
  have hlN : 8 * l ^ 2 * N ^ 2 ≤ 1 / 4 := by
    have h1 : l * N ≤ 1 / 6 := by
      rw [le_div_iff₀ (by positivity)] at hl2
      linarith
    have h2 : (l * N) ^ 2 ≤ (1 / 6) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hkey : -(l * t) + 16 * l ^ 2 * F ≤ -(1 / 64 * min (t ^ 2 / F) (t / N)) := by
    have h1 : 16 * l ^ 2 * F ≤ l * t / 2 := by
      have : l * (32 * F) ≤ t := by rwa [le_div_iff₀ (by positivity)] at hl1
      nlinarith
    have h2 : 1 / 64 * min (t ^ 2 / F) (t / N) ≤ l * t / 2 := by
      rcases min_cases (t / (32 * F)) (1 / (6 * N)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hl_def, hm]
        calc 1 / 64 * min (t ^ 2 / F) (t / N) ≤ 1 / 64 * (t ^ 2 / F) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          _ = t / (32 * F) * t / 2 := by
              field_simp
              ring
      · rw [hl_def, hm]
        have htN : 0 ≤ t / N := div_nonneg ht hN.le
        have e : 1 / (6 * N) * t / 2 = t / N / 12 := by
          field_simp
          ring
        calc 1 / 64 * min (t ^ 2 / F) (t / N) ≤ 1 / 64 * (t / N) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ ≤ 1 / (6 * N) * t / 2 := by
              rw [e]
              linarith
    linarith
  -- the two tails
  have hlN' : 8 * l ^ 2 * ‖-A‖ ^ 2 ≤ 1 / 4 := by rwa [norm_neg]
  have hup := prob_tail_le h A t hl0 hlN
  have hlo := prob_tail_le h (-A) t hl0 hlN'
  have eneg : ∀ x : ι → ℝ, x ⬝ᵥ ((-A) *ᵥ x) - (-A).trace = -(x ⬝ᵥ (A *ᵥ x) - A.trace) := by
    intro x
    rw [neg_mulVec, dotProduct_neg, trace_neg]
    ring
  have hfneg : MATCONC2.frobSq (-A) = F := by
    simp [hFdef, MATCONC2.frobSq]
  simp only [eneg, hfneg] at hlo
  have hsub : {ω | t < |(fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace|} ⊆
      {ω | t ≤ (fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace} ∪
        {ω | t ≤ -((fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.1 hω with h1 | h1
    · exact Or.inl h1.le
    · exact Or.inr h1.le
  have hexp := Real.exp_le_exp.2 hkey
  calc P.real {ω | t < |(fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace|}
      ≤ P.real ({ω | t ≤ (fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace} ∪
          {ω | t ≤ -((fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace)}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ (fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace} +
          P.real {ω | t ≤ -((fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace)} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(1 / 64 * min (t ^ 2 / F) (t / N))) := by linarith

end QAlgLib.MATCONC3
