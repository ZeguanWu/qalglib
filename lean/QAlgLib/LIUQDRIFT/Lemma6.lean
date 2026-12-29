import QAlgLib.LIUQDRIFT.Blocks
import QAlgLib.LIUQDRIFT.Binomial
import QAlgLib.MATCONC2.MainB2
import QAlgLib.MATCONC2.Chernoff

/-!
# LIUQDRIFT: Lemma 6, the random block-sparse split (Liu et al., App. B2)

`Liu26` (arXiv:2610.18589v1), proof of Lemma 6 on pp. 15–16:

* For each piece `k`, `H_k − H'/s = ∑_p Z_p` with `Z_p = (1[a_p = k] − 1/s) B_p` (`sum_summand`).
  The `Z_p` are independent, Hermitian, mean zero (`E 1[a_p = k] = 1/s`) and `‖Z_p‖ ≤ g`
  (`norm_pairPart_le`): a Bernstein family (`isBernsteinFamily_summand`).
* The variance: `E Z_p² = (1/s)(1 − 1/s) B_p²` and `‖∑_p B_p²‖ = ‖pinch(H'²)‖ ≤ ‖H'‖²`, so
  `v ≤ ‖H'‖²/s` (`matVar_summand_le`).
* Matrix Bernstein (`MATCONC2.matrixBernstein_of_le`) at `t = ‖H'‖√(2ℓ/s) + (2/3)gℓ`:
  `t² − 2ℓ(v + gt/3) ≥ 0`, so `Pr(‖H_k − H'/s‖ > t) ≤ 2N e^{−ℓ} = δ/(4s)`; over the `s` pieces, `δ/4`.
* Chernoff (`MATCONC2.binomialChernoff`): the number of block pairs of block row `I` assigned to `k`
  is Binomial(`D`, `1/s`) (`hasLaw_card_filter`), so it exceeds `m₀` with probability at most
  `e^{−ℓ} = δ/(8Ns)`; over the `sD` pairs `(k, I)`, `Dδ/(8N) ≤ δ/8`. Block columns are block rows,
  since `H_k` is Hermitian.
* Outside these events `GoodSplit` holds (`goodSplit_of`), including the last clause: if
  `g ≤ ‖H'‖/√(sℓ)`, then `‖H_k‖ ≤ (1 + 3/2 + 2/3)‖H'‖√(ℓ/s) ≤ 4‖H'‖√(ℓ/s)`, using `ℓ ≥ 1`.
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory ProbabilityTheory Matrix Finset QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {r m : ℕ}

/-! ## The constants -/

lemma card_qubits (n : ℕ) : (Fintype.card (Qubits n) : ℝ) = 2 ^ n := by
  simp [Qubits]

/-- `ℓ = log(8Ns/δ) ≥ 1`, since `8Ns/δ > 16 > e` for `s ≥ 1` and `δ < 1/2`. -/
lemma ell_ge_one {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 ≤ ell r m s δ := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hN : (1 : ℝ) ≤ 2 ^ (r + m) := one_le_pow₀ (by norm_num)
  have hy : 16 ≤ 8 * 2 ^ (r + m) * (s : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith [mul_le_mul hN hs1 zero_le_one (by positivity : (0 : ℝ) ≤ 2 ^ (r + m))]
  rw [ell, Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma exp_neg_ell {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-ell r m s δ) = δ / (8 * 2 ^ (r + m) * s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Real.exp_neg, ell, Real.exp_log (by positivity), inv_div]

/-- The last clause of Lemma 6 from (13): for `ℓ ≥ 1`, `s ≥ 1` and `g ≤ h/√(sℓ)`,
`h/s + h√(2ℓ/s) + (2/3)gℓ ≤ (1 + 3/2 + 2/3) h√(ℓ/s) ≤ 4h√(ℓ/s)`. -/
lemma bound_le_four {h g L s : ℝ} (hh : 0 ≤ h) (hs : 1 ≤ s) (hL : 1 ≤ L)
    (hg : g ≤ h / √(s * L)) :
    h / s + h * √(2 * L / s) + 2 / 3 * g * L ≤ 4 * h * √(L / s) := by
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < L := by linarith
  have hr : 0 ≤ √(L / s) := Real.sqrt_nonneg _
  have h1 : 1 / s ≤ √(L / s) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hs0]
    nlinarith
  have h2 : √(2 * L / s) ≤ 3 / 2 * √(L / s) := by
    have hs2 : √(2 : ℝ) ≤ 3 / 2 := by
      calc √(2 : ℝ) ≤ √((3 / 2) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right hs2 hr
  have h3 : g * L ≤ h * √(L / s) := by
    have hu := Real.sqrt_pos.2 hL0
    have hv := Real.sqrt_pos.2 hs0
    have e : h / √(s * L) * L = h * √(L / s) := by
      rw [Real.sqrt_mul hs0.le, Real.sqrt_div hL0.le]
      have e1 : L = √L ^ 2 := (Real.sq_sqrt hL0.le).symm
      calc h / (√s * √L) * L = h / (√s * √L) * √L ^ 2 := by rw [← e1]
        _ = h * (√L / √s) := by
          rw [div_mul_eq_mul_div, mul_div_assoc',
            div_eq_div_iff (mul_ne_zero hv.ne' hu.ne') hv.ne']
          ring
    calc g * L ≤ h / √(s * L) * L := mul_le_mul_of_nonneg_right hg hL0.le
      _ = h * √(L / s) := e
  have h1' : h / s ≤ h * √(L / s) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1 hh
  have h2' : h * √(2 * L / s) ≤ h * (3 / 2 * √(L / s)) := mul_le_mul_of_nonneg_left h2 hh
  nlinarith [mul_nonneg hh hr]

/-! ## The good event, deterministically -/

/-- If every piece is within `t = ‖H'‖√(2ℓ/s) + (2/3)gℓ` of `H'/s` and no block row has more than
`m₀` block pairs assigned to one piece, then `GoodSplit` holds. -/
lemma goodSplit_of {H : Op (r + m)} (hH : H.IsHermitian) {g : ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (b : Sym2 (Qubits r) → Fin s)
    (hn : ∀ k, ‖piece H b k - (1 / s : ℝ) • H‖ ≤
      ‖H‖ * √(2 * ell r m s δ / s) + 2 / 3 * g * ell r m s δ)
    (hc : ∀ k I, ((univ.filter fun J => b s(I, J) = k).card : ℝ) ≤ m0 r m s δ) :
    GoodSplit H g s δ b := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hnorm : ∀ k, ‖piece H b k‖ ≤
      ‖H‖ / s + ‖H‖ * √(2 * ell r m s δ / s) + 2 / 3 * g * ell r m s δ := by
    intro k
    have h1 : ‖(1 / s : ℝ) • H‖ = ‖H‖ / s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_eq_div]
    calc ‖piece H b k‖ = ‖(piece H b k - (1 / s : ℝ) • H) + (1 / s : ℝ) • H‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖piece H b k - (1 / s : ℝ) • H‖ + ‖(1 / s : ℝ) • H‖ := norm_add_le _ _
      _ ≤ _ := by
          rw [h1]
          linarith [hn k]
  have hrow : ∀ k I, ((univ.filter fun J => blk (piece H b k) I J ≠ 0).card : ℝ) ≤ m0 r m s δ :=
    fun k I => (Nat.cast_le.2 (card_row_le H b k I)).trans (hc k I)
  refine ⟨hnorm, hrow, fun k J => ?_, fun hg k => ?_⟩
  · rw [card_col_eq (isHermitian_piece hH b k) J]
    exact hrow k J
  · have hL := ell_ge_one (r := r) (m := m) hs hδ hδ1
    exact (hnorm k).trans (bound_le_four (norm_nonneg H) (by exact_mod_cast hs) hL hg)

/-! ## The Bernstein family of a piece -/

/-- The centered indicator `1[j = k] − 1/s`. -/
def cind {s : ℕ} (k j : Fin s) : ℝ := (if j = k then 1 else 0) - 1 / s

/-- The summand `Z_p = (1[a_p = k] − 1/s) B_p` of matrix Bernstein for the piece `k`
(`Liu26` p. 15). -/
def summand (H : Op (r + m)) {s : ℕ} (k : Fin s) {Ω : Type*} (a : Sym2 (Qubits r) → Ω → Fin s)
    (p : Sym2 (Qubits r)) (ω : Ω) : Op (r + m) :=
  cind k (a p ω) • pairPart H p

/-- `∑_p Z_p = H_k − H'/s`. -/
lemma sum_summand (H : Op (r + m)) {s : ℕ} (k : Fin s) {Ω : Type*}
    (a : Sym2 (Qubits r) → Ω → Fin s) (ω : Ω) :
    ∑ p, summand H k a p ω = piece H (fun p => a p ω) k - (1 / s : ℝ) • H := by
  simp only [summand, cind, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_pairPart]
  rw [piece_eq_sum]

lemma abs_cind_le {s : ℕ} (hs : 1 ≤ s) (k j : Fin s) : |cind k j| ≤ 1 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (0 : ℝ) < 1 / s := by positivity
  have h2 : (1 : ℝ) / s ≤ 1 := by
    rw [div_le_one hs0]
    exact_mod_cast hs
  rw [cind, abs_le]
  split_ifs <;> constructor <;> linarith

lemma sum_cind {s : ℕ} (hs : 1 ≤ s) (k : Fin s) : ∑ j, 1 / (s : ℝ) * cind k j = 0 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs0' : (s : ℝ) ≠ 0 := hs0.ne'
  have e : ∀ j, 1 / (s : ℝ) * cind k j = 1 / s * (if j = k then 1 else 0) - 1 / s * (1 / s) := by
    intro j
    rw [cind, mul_sub]
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma sum_cind_sq {s : ℕ} (hs : 1 ≤ s) (k : Fin s) :
    ∑ j, 1 / (s : ℝ) * cind k j ^ 2 = 1 / (s : ℝ) * (1 - 1 / s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs0' : (s : ℝ) ≠ 0 := hs0.ne'
  have e : ∀ j, 1 / (s : ℝ) * cind k j ^ 2 =
      1 / (s : ℝ) * (1 - 2 / s) * (if j = k then 1 else 0) + 1 / s * (1 / s ^ 2) := by
    intro j
    rw [cind]
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- For `X` uniform on `s` values, `E φ(X) = (1/s) ∑_j φ(j)`. -/
lemma integral_comp_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} {X : Ω → Fin s} (hX : Measurable X)
    (hu : ∀ j, P.real {ω | X ω = j} = 1 / s) (φ : Fin s → ℝ) :
    ∫ ω, φ (X ω) ∂P = ∑ j, 1 / (s : ℝ) * φ j := by
  rw [← integral_map hX.aemeasurable (measurable_of_finite φ).aestronglyMeasurable,
    integral_fintype]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_measureReal_apply hX (measurableSet_singleton j), smul_eq_mul]
    congr 1
    exact hu j
  · exact Integrable.of_finite

lemma isHermitian_summand {H : Op (r + m)} (hH : H.IsHermitian) {s : ℕ} (k : Fin s) {Ω : Type*}
    (a : Sym2 (Qubits r) → Ω → Fin s) (p : Sym2 (Qubits r)) (ω : Ω) :
    (summand H k a p ω).IsHermitian :=
  (isHermitian_pairPart hH p).smul (IsSelfAdjoint.all _)

/-- **The `Z_p` form a Bernstein family with `R = g`** (`Liu26` p. 15). -/
theorem isBernsteinFamily_summand {H : Op (r + m)} (hH : H.IsHermitian) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ I J, ‖blk H I J‖ ≤ g) {s : ℕ} (hs : 1 ≤ s) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Sym2 (Qubits r) → Ω → Fin s}
    (ha : IsUniformAssignment P a) (k : Fin s) :
    MATCONC2.IsBernsteinFamily P (summand H k a) g := by
  have hsm : ∀ p, Measurable fun j : Fin s => cind k j • pairPart H p :=
    fun p => measurable_of_finite _
  refine ⟨fun p => (hsm p).comp (ha.measurable p),
    ha.indep.comp (fun p j => cind k j • pairPart H p) hsm, isHermitian_summand hH k a,
    fun p => ?_, fun p => ?_⟩
  · have hmean : ∫ ω, cind k (a p ω) ∂P = 0 := by
      rw [integral_comp_uniform (ha.measurable p) (ha.uniform p), sum_cind hs]
    ext i j
    simp only [MATCONC2.expect, of_apply, summand, Matrix.smul_apply, Complex.real_smul,
      Matrix.zero_apply]
    rw [integral_mul_const, integral_complex_ofReal, hmean]
    simp
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [summand, norm_smul, Real.norm_eq_abs]
    calc |cind k (a p ω)| * ‖pairPart H p‖ ≤ 1 * g :=
          mul_le_mul (abs_cind_le hs k _) (norm_pairPart_le H hg0 hg p) (norm_nonneg _)
            zero_le_one
      _ = g := one_mul g

/-- **The variance**: `v = ‖∑_p E Z_p²‖ = (1/s)(1 − 1/s)‖pinch(H'²)‖ ≤ ‖H'‖²/s`. -/
theorem matVar_summand_le {H : Op (r + m)} {s : ℕ} (hs : 1 ≤ s) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Sym2 (Qubits r) → Ω → Fin s}
    (ha : IsUniformAssignment P a) (k : Fin s) :
    MATCONC2.matVar P (summand H k a) ≤ ‖H‖ ^ 2 / s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hq0 : (0 : ℝ) < 1 / s := by positivity
  have hq1 : (1 : ℝ) / s ≤ 1 := by
    rw [div_le_one hs0]
    exact_mod_cast hs
  set σ : ℝ := 1 / s * (1 - 1 / s) with hσ
  have hσ0 : 0 ≤ σ := mul_nonneg hq0.le (by linarith)
  have hσ1 : σ ≤ 1 / s := mul_le_of_le_one_right hq0.le (by linarith)
  have hE : ∀ p, MATCONC2.expect P (fun ω => summand H k a p ω ^ 2) = σ • pairPart H p ^ 2 := by
    intro p
    have h2 : ∫ ω, cind k (a p ω) ^ 2 ∂P = σ :=
      (integral_comp_uniform (ha.measurable p) (ha.uniform p) (fun j => cind k j ^ 2)).trans
        (sum_cind_sq hs k)
    ext i j
    simp only [MATCONC2.expect, of_apply, summand, smul_pow, Matrix.smul_apply, Complex.real_smul]
    rw [integral_mul_const, integral_complex_ofReal, h2]
  unfold MATCONC2.matVar
  rw [Finset.sum_congr rfl fun p _ => hE p, ← Finset.smul_sum, sum_pairPart_sq, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hσ0]
  calc σ * ‖pinch (H ^ 2)‖ ≤ 1 / s * ‖H‖ ^ 2 := by
        refine mul_le_mul hσ1 ((norm_pinch_le _).trans ?_) (norm_nonneg _) hq0.le
        rw [sq, sq]
        exact l2_opNorm_mul H H
    _ = ‖H‖ ^ 2 / s := by ring

/-! ## The bad events -/

/-- The event that the piece `k` is farther than `t` from `H'/s`. -/
def normBad (H : Op (r + m)) {s : ℕ} {Ω : Type*} (a : Sym2 (Qubits r) → Ω → Fin s) (t : ℝ)
    (k : Fin s) : Set Ω :=
  {ω | t < ‖piece H (fun p => a p ω) k - (1 / s : ℝ) • H‖}

/-- The event that more than `M` block pairs of block row `I` are assigned to the piece `k`. -/
def countBad {s : ℕ} {Ω : Type*} (a : Sym2 (Qubits r) → Ω → Fin s) (M : ℝ) (k : Fin s)
    (I : Qubits r) : Set Ω :=
  {ω | M < ((univ.filter fun J => a s(I, J) ω = k).card : ℝ)}

/-- **Lemma 6, the probability of the good event** (`Liu26` pp. 15–16). -/
theorem prob_goodSplit {H : Op (r + m)} (hH : H.IsHermitian) {g : ℝ}
    (hg : ∀ I J, ‖blk H I J‖ ≤ g) {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Sym2 (Qubits r) → Ω → Fin s} (ha : IsUniformAssignment P a) :
    1 - δ ≤ P.real {ω | GoodSplit H g s δ fun p => a p ω} := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hL1 := ell_ge_one (r := r) (m := m) hs hδ hδ1
  have hg0 : 0 ≤ g := (norm_nonneg _).trans (hg default default)
  have hexp := exp_neg_ell (r := r) (m := m) hs hδ
  set L := ell r m s δ with hLdef
  set t := ‖H‖ * √(2 * L / s) + 2 / 3 * g * L with htdef
  have hB0 : 0 ≤ 2 / 3 * g * L := mul_nonneg (mul_nonneg (by norm_num) hg0) (by linarith)
  have hA0 : 0 ≤ ‖H‖ * √(2 * L / s) := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have ht0 : 0 ≤ t := by linarith
  -- matrix Bernstein for each piece
  have hN : ∀ k, P.real (normBad H a t k) ≤ δ / (4 * s) := by
    intro k
    by_cases hH0 : H = 0
    · have hempty : normBad H a t k = ∅ := by
        ext ω
        simp only [normBad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hp : piece H (fun p => a p ω) k = 0 := by
          ext x y
          simp [piece, hH0]
        rw [hp, hH0, smul_zero, sub_zero, norm_zero]
        exact ht0
      rw [hempty, measureReal_empty]
      positivity
    · have hHpos : 0 < ‖H‖ := norm_pos_iff.2 hH0
      have hA : 0 < ‖H‖ * √(2 * L / s) := mul_pos hHpos (Real.sqrt_pos.2 (by positivity))
      have ht : 0 < t := by linarith
      have hb := MATCONC2.matrixBernstein_of_le (isBernsteinFamily_summand hH hg0 hg hs ha k)
        hg0 (matVar_summand_le hs ha k) ht
      have hev : {ω | t < ‖∑ p, summand H k a p ω‖} = normBad H a t k := by
        ext ω
        simp only [normBad, Set.mem_ofPred_eq, sum_summand]
      rw [hev] at hb
      have hden : 0 < ‖H‖ ^ 2 / s + g * t / 3 := by
        have h1 : 0 < ‖H‖ ^ 2 / s := div_pos (pow_pos hHpos 2) hs0
        have h2 : 0 ≤ g * t / 3 := by
          have := mul_nonneg hg0 ht0
          linarith
        linarith
      have hkey : L ≤ t ^ 2 / (2 * (‖H‖ ^ 2 / s + g * t / 3)) := by
        rw [le_div_iff₀ (by linarith)]
        have hsq : (‖H‖ * √(2 * L / s)) ^ 2 = 2 * L * (‖H‖ ^ 2 / s) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have hAB : 0 ≤ ‖H‖ * √(2 * L / s) * (2 / 3 * g * L) := mul_nonneg hA0 hB0
        have e : t ^ 2 - L * (2 * (‖H‖ ^ 2 / s + g * t / 3)) =
            ‖H‖ * √(2 * L / s) * (2 / 3 * g * L) := by
          rw [htdef]
          linear_combination hsq
        linarith
      calc P.real (normBad H a t k)
          ≤ 2 * (Fintype.card (Qubits (r + m)) : ℝ) *
              Real.exp (-(t ^ 2 / (2 * (‖H‖ ^ 2 / s + g * t / 3)))) := hb
        _ ≤ 2 * (Fintype.card (Qubits (r + m)) : ℝ) * Real.exp (-L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hkey)) (by positivity)
        _ = δ / (4 * s) := by
            rw [card_qubits, hexp]
            field_simp
            ring
  -- the Chernoff step for each piece and block row
  have hC : ∀ k I, P.real (countBad a (m0 r m s δ) k I) ≤ Real.exp (-L) := by
    intro k I
    have hinj : Function.Injective fun J : Qubits r => s(I, J) :=
      fun J J' h => Sym2.congr_right.1 h
    obtain ⟨q, hq⟩ : ∃ q : unitInterval, (q : ℝ) = 1 / s :=
      ⟨⟨1 / s, by positivity, (div_le_one hs0).2 (by exact_mod_cast hs)⟩, rfl⟩
    have hlaw := hasLaw_card_filter (fun J => a s(I, J)) (fun J => ha.measurable _)
      (ha.indep.precomp hinj) (fun J k' => ha.uniform _ k') k q hq
    have hc := MATCONC2.binomialChernoff Ω P (Fintype.card (Qubits r)) s hs q hq _ hlaw L
      (by linarith)
    rw [card_qubits] at hc
    exact hc
  -- outside the bad events, the split is good
  have hsub : {ω | GoodSplit H g s δ fun p => a p ω}ᶜ ⊆
      (⋃ k ∈ (univ : Finset (Fin s)), normBad H a t k) ∪
        ⋃ k ∈ (univ : Finset (Fin s)), ⋃ I ∈ (univ : Finset (Qubits r)),
          countBad a (m0 r m s δ) k I := by
    intro ω hω
    by_contra hcon
    apply hω
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_const, not_or,
      not_exists, normBad, countBad, Set.mem_ofPred_eq, not_lt] at hcon
    exact goodSplit_of hH hs hδ hδ1 _ hcon.1 hcon.2
  -- the union bound: `δ/4 + Dδ/(8N) ≤ δ`
  have hbad : P.real ((⋃ k ∈ (univ : Finset (Fin s)), normBad H a t k) ∪
      ⋃ k ∈ (univ : Finset (Fin s)), ⋃ I ∈ (univ : Finset (Qubits r)),
        countBad a (m0 r m s δ) k I) ≤ δ := by
    have h2r : (2 : ℝ) ^ r ≤ 2 ^ (r + m) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right r m)
    calc _ ≤ P.real (⋃ k ∈ (univ : Finset (Fin s)), normBad H a t k) +
          P.real (⋃ k ∈ (univ : Finset (Fin s)), ⋃ I ∈ (univ : Finset (Qubits r)),
            countBad a (m0 r m s δ) k I) := measureReal_union_le _ _
      _ ≤ ∑ k : Fin s, δ / (4 * s) + ∑ k : Fin s, ∑ I : Qubits r, Real.exp (-L) := by
          refine add_le_add ?_ ?_
          · exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => hN k)
          · refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun I _ => hC k I)
      _ ≤ δ := by
          rw [hexp]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            card_qubits]
          have e1 : (s : ℝ) * (δ / (4 * s)) = δ / 4 := by
            field_simp
          have e2 : (s : ℝ) * (2 ^ r * (δ / (8 * 2 ^ (r + m) * s))) =
              2 ^ r / 2 ^ (r + m) * (δ / 8) := by
            field_simp
          have h4 : (2 : ℝ) ^ r / 2 ^ (r + m) ≤ 1 := (div_le_one (by positivity)).2 h2r
          rw [e1, e2]
          nlinarith
  have hunion : 1 ≤ P.real {ω | GoodSplit H g s δ fun p => a p ω} +
      P.real {ω | GoodSplit H g s δ fun p => a p ω}ᶜ := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real ({ω | GoodSplit H g s δ fun p => a p ω} ∪
            {ω | GoodSplit H g s δ fun p => a p ω}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ _ := measureReal_union_le _ _
  have hc := (measureReal_mono hsub).trans hbad
  linarith

/-- **Lemma 6** (`Liu26` p. 7, proof pp. 15–16). -/
theorem lemma6 : Lemma6 := by
  intro r m H hH g hg s hs δ hδ hδ1
  exact ⟨fun a => ⟨fun k => isHermitian_piece hH a k, sum_piece H a⟩,
    fun Ω _ P _ a ha => prob_goodSplit hH hg hs hδ hδ1 ha⟩

end

end QAlgLib.LIUQDRIFT
