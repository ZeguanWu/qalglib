import QCertBench.HADAMARDLEMMA.Layers
import QCertBench.TROTTER.ExpPath

/-!
# HADAMARDLEMMA: the bounds (48)–(49) of CSTWZ19 Theorem 10

`norm_remainder_le`: if every layer satisfies `‖e^{uA_i}‖, ‖e^{−uA_i}‖ ≤ e^{w_i}` for `|u| ≤ |τ|`
(with `w_i ≥ 0`), then `‖𝒞(τ)‖ ≤ α_comm |τ|^p/p! e^{2∑_i w_i}`. CSTWZ19 (44) bounds each term of
(47) by the triangle inequality, with `∫₀^{|τ|} (|τ|−τ₂)^{q_k−1}/(q_k−1)! dτ₂ = |τ|^{q_k}/q_k!`;
here the same estimate is carried through the induction over layers of `remainder_cons`, and the
multinomial coefficients come from `alphaComm_cons`. Then:
* (48): `w_i = |τ| ‖A_i‖`, from `‖e^X‖ ≤ e^{‖X‖}` (item TROTTER's `norm_exp_le`);
* (49): `w_i = 0` for anti-Hermitian `A_i` ("evaluating the spectral norm of a matrix exponential
  as 1"; item TROTTER's `norm_expPath_le_one`).
-/

namespace QCertBench.HADAMARDLEMMA

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

theorem alphaComm_nonneg {s : ℕ} (A : Fin s → M) (B : M) (p : ℕ) : 0 ≤ alphaComm A B p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

theorem alphaComm_zero_right {s : ℕ} (A : Fin s → M) (B : M) : alphaComm A B 0 = ‖B‖ := by
  rw [alphaComm, Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton, nestedAd_zero,
    multinomial_real]
  simp

/-- `‖e^{τA_s} ⋯ e^{τA₁} X e^{−τA₁} ⋯ e^{−τA_s}‖ ≤ e^{2∑_i w_i} ‖X‖`. -/
theorem norm_conj_le : ∀ {s : ℕ} (A : Fin s → M) (w : Fin s → ℝ) (X : M) (τ : ℝ),
    (∀ i, ‖NormedSpace.exp (τ • A i)‖ ≤ Real.exp (w i) ∧
      ‖NormedSpace.exp (-(τ • A i))‖ ≤ Real.exp (w i)) →
    ‖conj A X τ‖ ≤ Real.exp (2 * ∑ i, w i) * ‖X‖
  | 0, A, w, X, τ, _ => by simp [conj_zero]
  | s + 1, A', w', X, τ, hw => by
    obtain ⟨a, A, rfl⟩ : ∃ (a : M) (A : Fin s → M), A' = Fin.cons a A :=
      ⟨A' 0, Fin.tail A', (Fin.cons_self_tail A').symm⟩
    obtain ⟨wa, w, rfl⟩ : ∃ (wa : ℝ) (w : Fin s → ℝ), w' = Fin.cons wa w :=
      ⟨w' 0, Fin.tail w', (Fin.cons_self_tail w').symm⟩
    have ha := hw 0
    simp only [Fin.cons_zero] at ha
    have ih := norm_conj_le A w (conjPath a X τ) τ (fun i => by simpa using hw i.succ)
    rw [conj_cons, Fin.sum_cons]
    calc ‖conj A (conjPath a X τ) τ‖ ≤ Real.exp (2 * ∑ i, w i) * ‖conjPath a X τ‖ := ih
      _ ≤ Real.exp (2 * ∑ i, w i) * (Real.exp wa * Real.exp wa * ‖X‖) := by
        gcongr
        exact (norm_conjPath_le a X τ).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul ha.1 ha.2 (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _))
      _ = Real.exp (2 * (wa + ∑ i, w i)) * ‖X‖ := by
        rw [show 2 * (wa + ∑ i, w i) = 2 * ∑ i, w i + wa + wa by ring, Real.exp_add,
          Real.exp_add]
        ring

/-- The Taylor remainder of one layer: `‖∫₀^τ ((τ−u)^{p−1}/(p−1)!) e^{ua}Ye^{−ua} du‖ ≤
|τ|^p/p! e^{2w} ‖Y‖` when `‖e^{ua}‖, ‖e^{−ua}‖ ≤ e^w` for `|u| ≤ |τ|`. -/
theorem norm_taylorRem_le (a Y : M) {p : ℕ} (hp : 1 ≤ p) (τ wa : ℝ)
    (ha : ∀ u : ℝ, |u| ≤ |τ| → ‖NormedSpace.exp (u • a)‖ ≤ Real.exp wa ∧
      ‖NormedSpace.exp (-(u • a))‖ ≤ Real.exp wa) :
    ‖∫ u in (0 : ℝ)..τ, ((τ - u) ^ (p - 1) / (p - 1)!) • conjPath a Y u‖ ≤
      |τ| ^ p / p ! * (Real.exp (2 * wa) * ‖Y‖) := by
  set K := Real.exp (2 * wa) * ‖Y‖
  rw [intervalIntegral.norm_intervalIntegral_eq]
  refine (norm_integral_le_of_norm_le (g := fun u => |u - τ| ^ (p - 1) / (p - 1)! * K)
    (Continuous.integrableOn_uIoc (by fun_prop)) ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu => ?_
    have hu' : |u| ≤ |τ| := by
      rcases Set.mem_uIcc.1 (Set.uIoc_subset_uIcc hu) with h | h
      · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
      · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
    obtain ⟨h1, h2⟩ := ha u hu'
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, abs_sub_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ‖conjPath a Y u‖
        ≤ ‖NormedSpace.exp (u • a)‖ * ‖NormedSpace.exp (-(u • a))‖ * ‖Y‖ := norm_conjPath_le _ _ _
      _ ≤ Real.exp wa * Real.exp wa * ‖Y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le)
          (norm_nonneg _)
      _ = K := by rw [← Real.exp_add, ← two_mul]
  · have hc : ((p - 1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast Nat.sub_add_cancel hp
    rw [integral_mul_const, integral_div, uIoc_comm, integral_pow_abs_sub_uIoc,
      Nat.sub_add_cancel hp, zero_sub, abs_neg, hc]
    have hf : (p ! : ℝ) = p * (p - 1)! := by
      rw [← Nat.mul_factorial_pred (by omega : p ≠ 0)]; push_cast; ring
    rw [hf]
    have h1 : ((p - 1)! : ℝ) ≠ 0 := by positivity
    have h2 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    field_simp

/-- `|τ|ⁿ/n! · |τ|^{p−n}/(p−n)! = (p choose n) |τ|^p/p!`. -/
theorem pow_div_factorial_mul (τ : ℝ) {n p : ℕ} (hn : n ≤ p) :
    |τ| ^ n / n ! * (|τ| ^ (p - n) / (p - n)!) = (p.choose n : ℝ) * (|τ| ^ p / p !) := by
  rw [Nat.cast_choose ℝ hn, show |τ| ^ p = |τ| ^ n * |τ| ^ (p - n) by
    rw [← pow_add, Nat.add_sub_cancel' hn]]
  have h1 : ((n)! : ℝ) ≠ 0 := by positivity
  have h2 : (((p - n)! : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((p)! : ℝ) ≠ 0 := by positivity
  field_simp

/-- CSTWZ19 (44): `‖𝒞(τ)‖ ≤ α_comm |τ|^p/p! e^{2∑_i w_i}`, for layer weights `w_i ≥ 0` with
`‖e^{uA_i}‖, ‖e^{−uA_i}‖ ≤ e^{w_i}` whenever `|u| ≤ |τ|`. -/
theorem norm_remainder_le : ∀ {s : ℕ} (A : Fin s → M) (w : Fin s → ℝ) (B : M) (p : ℕ) (τ : ℝ),
    (∀ i, 0 ≤ w i) →
    (∀ i (u : ℝ), |u| ≤ |τ| → ‖NormedSpace.exp (u • A i)‖ ≤ Real.exp (w i) ∧
      ‖NormedSpace.exp (-(u • A i))‖ ≤ Real.exp (w i)) →
    ‖remainder A B p τ‖ ≤ alphaComm A B p * |τ| ^ p / p ! * Real.exp (2 * ∑ i, w i)
  | 0, A, w, B, p, τ, _, _ => by
    simp only [remainder, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    have := alphaComm_nonneg A B p
    positivity
  | s + 1, A', w', B, p, τ, hw0, hw => by
    obtain ⟨a, A, rfl⟩ : ∃ (a : M) (A : Fin s → M), A' = Fin.cons a A :=
      ⟨A' 0, Fin.tail A', (Fin.cons_self_tail A').symm⟩
    obtain ⟨wa, w, rfl⟩ : ∃ (wa : ℝ) (w : Fin s → ℝ), w' = Fin.cons wa w :=
      ⟨w' 0, Fin.tail w', (Fin.cons_self_tail w').symm⟩
    have hRHS : 0 ≤ alphaComm (Fin.cons a A : Fin (s + 1) → M) B p * |τ| ^ p / p ! *
        Real.exp (2 * ∑ i, (Fin.cons wa w : Fin (s + 1) → ℝ) i) := by
      have := alphaComm_nonneg (Fin.cons a A : Fin (s + 1) → M) B p
      positivity
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [remainder_zero_right, norm_zero]; exact hRHS
    have hwa : 0 ≤ wa := by simpa using hw0 0
    have hw0' : ∀ i, 0 ≤ w i := fun i => by simpa using hw0 i.succ
    have ha : ∀ u : ℝ, |u| ≤ |τ| → ‖NormedSpace.exp (u • a)‖ ≤ Real.exp wa ∧
        ‖NormedSpace.exp (-(u • a))‖ ≤ Real.exp wa := fun u hu => by simpa using hw 0 u hu
    have hA : ∀ i (u : ℝ), |u| ≤ |τ| → ‖NormedSpace.exp (u • A i)‖ ≤ Real.exp (w i) ∧
        ‖NormedSpace.exp (-(u • A i))‖ ≤ Real.exp (w i) := fun i u hu => by
      simpa using hw i.succ u hu
    have hE : 0 ≤ Real.exp (2 * ∑ i, w i) := (Real.exp_pos _).le
    have hEa : 1 ≤ Real.exp (2 * wa) := Real.one_le_exp (by linarith)
    have hT : 0 ≤ |τ| ^ p / (p ! : ℝ) := by positivity
    -- the first term (CSTWZ's k = 1)
    have h1 : ‖conj A (∫ τ₂ in (0 : ℝ)..τ, ((τ - τ₂) ^ (p - 1) / (p - 1)!) •
        conjPath a ((ad a ^ p) B) τ₂) τ‖ ≤
          ‖(ad a ^ p) B‖ * (|τ| ^ p / (p ! : ℝ)) *
            (Real.exp (2 * wa) * Real.exp (2 * ∑ i, w i)) := by
      refine (norm_conj_le A w _ τ (fun i => hA i τ le_rfl)).trans ?_
      calc Real.exp (2 * ∑ i, w i) * ‖∫ τ₂ in (0 : ℝ)..τ, ((τ - τ₂) ^ (p - 1) / (p - 1)!) •
            conjPath a ((ad a ^ p) B) τ₂‖ ≤
            Real.exp (2 * ∑ i, w i) * (|τ| ^ p / (p ! : ℝ) *
              (Real.exp (2 * wa) * ‖(ad a ^ p) B‖)) :=
          mul_le_mul_of_nonneg_left (norm_taylorRem_le a _ hp τ wa ha) hE
        _ = _ := by ring
    -- the other terms (CSTWZ's k ≥ 2)
    have h2 : ∀ n ∈ Finset.range p,
        ‖(τ ^ n / n !) • remainder A ((ad a ^ n) B) (p - n) τ‖ ≤
          (p.choose n : ℝ) * alphaComm A ((ad a ^ n) B) (p - n) * (|τ| ^ p / (p ! : ℝ)) *
            (Real.exp (2 * wa) * Real.exp (2 * ∑ i, w i)) := by
      intro n hn
      have hn' : n ≤ p := (Finset.mem_range.1 hn).le
      have ih := norm_remainder_le A w ((ad a ^ n) B) (p - n) τ hw0' hA
      have hα := alphaComm_nonneg A ((ad a ^ n) B) (p - n)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      calc |τ| ^ n / n ! * ‖remainder A ((ad a ^ n) B) (p - n) τ‖
          ≤ |τ| ^ n / n ! * (alphaComm A ((ad a ^ n) B) (p - n) * |τ| ^ (p - n) / (p - n)! *
              Real.exp (2 * ∑ i, w i)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = alphaComm A ((ad a ^ n) B) (p - n) * Real.exp (2 * ∑ i, w i) *
              (|τ| ^ n / n ! * (|τ| ^ (p - n) / (p - n)!)) := by ring
        _ = (p.choose n : ℝ) * alphaComm A ((ad a ^ n) B) (p - n) * (|τ| ^ p / (p ! : ℝ)) *
              (1 * Real.exp (2 * ∑ i, w i)) := by
          rw [pow_div_factorial_mul τ hn']; ring
        _ ≤ _ := by
          gcongr
    rw [remainder_cons a A B hp τ]
    calc _ ≤ ‖conj A (∫ τ₂ in (0 : ℝ)..τ, ((τ - τ₂) ^ (p - 1) / (p - 1)!) •
            conjPath a ((ad a ^ p) B) τ₂) τ‖ +
          ∑ n ∈ Finset.range p, ‖(τ ^ n / n !) • remainder A ((ad a ^ n) B) (p - n) τ‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ _ := add_le_add h1 (Finset.sum_le_sum h2)
      _ = alphaComm (Fin.cons a A : Fin (s + 1) → M) B p * |τ| ^ p / (p ! : ℝ) *
            Real.exp (2 * ∑ i, (Fin.cons wa w : Fin (s + 1) → ℝ) i) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, Fin.sum_cons, mul_add, Real.exp_add,
          alphaComm_cons, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
          alphaComm_zero_right, Nat.cast_one]
        ring

end QCertBench.HADAMARDLEMMA
