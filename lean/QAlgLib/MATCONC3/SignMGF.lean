import QAlgLib.MATCONC.Signs

/-!
# MATCONC3: averages over sign patterns for Hanson–Wright

`RV13`: Rudelson and Vershynin, arXiv:1306.2872v3, proof of Theorem 1.1, Steps 2 and 3, for
independent uniform signs. Expectations over signs are written as sums over all patterns
`e : ι → Bool`, with the sign `pm (e i) = ±1` (item MATCONC).

* **The sub-Gaussian moment generating function of a linear combination of signs, conditionally on
  the other signs** (`sum_exp_signs_le`): if `H` and the coefficients `s_j` do not depend on the signs
  with indices in `T`, then `∑_e exp(H + ∑_{j∈T} s_j e_j) ≤ ∑_e exp(H + ∑_{j∈T} s_j²/2)`. `RV13` uses
  the moment generating function bound of centered sub-Gaussian variables (cited there to Vershynin's
  notes, Lemma 5.5) after conditioning on the other variables; for a sign it is
  `E e^{sε} = cosh s ≤ e^{s²/2}`, applied one sign at a time.
* **The selectors** (`sum_sel_mul_sel`): for independent `δ_i ∈ {0, 1}` with mean `1/2`,
  `E δ_i(1 − δ_j) = 1/4` for `i ≠ j` and `0` for `i = j` (`RV13`, Step 2).
-/

namespace QAlgLib.MATCONC3

open QAlgLib.MATCONC

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `F` does not depend on the coordinates with indices in `T`. -/
def FlipInv (T : Finset ι) (F : (ι → Bool) → ℝ) : Prop := ∀ k ∈ T, ∀ e, F (flipAt k e) = F e

omit [Fintype ι] in
lemma pm_flipAt_self (k : ι) (e : ι → Bool) : pm (flipAt k e k) = -pm (e k) := by
  simp only [flipAt, Function.update_self]
  cases e k <;> simp [pm]

omit [Fintype ι] in
lemma flipAt_ne {k j : ι} (h : j ≠ k) (e : ι → Bool) : flipAt k e j = e j := by
  simp [flipAt, h]

/-- The average over a sign pattern does not change when the sign `k` is flipped. -/
lemma two_mul_sum_eq (k : ι) (F : (ι → Bool) → ℝ) :
    2 * ∑ e, F e = ∑ e, (F e + F (flipAt k e)) := by
  rw [Finset.sum_add_distrib, sum_flipAt]
  ring

/-- **One sign**: if `G` and `s` do not depend on the sign `e_k`, then
`∑_e exp(G + s e_k) ≤ ∑_e exp(G + s²/2)`, because `E e^{sε} = cosh s ≤ e^{s²/2}`. -/
lemma sum_exp_one_sign_le (k : ι) (G s : (ι → Bool) → ℝ) (hG : ∀ e, G (flipAt k e) = G e)
    (hs : ∀ e, s (flipAt k e) = s e) :
    ∑ e, Real.exp (G e + s e * pm (e k)) ≤ ∑ e, Real.exp (G e + s e ^ 2 / 2) := by
  have h2 := two_mul_sum_eq k fun e => Real.exp (G e + s e * pm (e k))
  simp only [hG, hs, pm_flipAt_self] at h2
  have hpair : ∀ e, Real.exp (G e + s e * pm (e k)) + Real.exp (G e + s e * -pm (e k)) ≤
      2 * Real.exp (G e + s e ^ 2 / 2) := by
    intro e
    have hc : Real.cosh (s e * pm (e k)) ≤ Real.exp ((s e * pm (e k)) ^ 2 / 2) :=
      Real.cosh_le_exp_half_sq _
    have hpm : (s e * pm (e k)) ^ 2 = s e ^ 2 := by
      rw [mul_pow]
      cases e k <;> simp [pm]
    rw [hpm, Real.cosh_eq] at hc
    have hG0 := Real.exp_pos (G e)
    have h3 := mul_le_mul_of_nonneg_left hc hG0.le
    rw [Real.exp_add, Real.exp_add, Real.exp_add, mul_neg]
    calc Real.exp (G e) * Real.exp (s e * pm (e k)) + Real.exp (G e) * Real.exp (-(s e * pm (e k)))
        = 2 * (Real.exp (G e) *
            ((Real.exp (s e * pm (e k)) + Real.exp (-(s e * pm (e k)))) / 2)) := by ring
      _ ≤ 2 * (Real.exp (G e) * Real.exp (s e ^ 2 / 2)) := by linarith
  have h3 : ∑ e, (Real.exp (G e + s e * pm (e k)) + Real.exp (G e + s e * -pm (e k))) ≤
      ∑ e, 2 * Real.exp (G e + s e ^ 2 / 2) := Finset.sum_le_sum fun e _ => hpair e
  rw [← Finset.mul_sum] at h3
  linarith

/-- **The sub-Gaussian bound for signs, conditionally on the others** (`RV13`, Steps 2–3): if `H`
and every `s_j` do not depend on the signs with indices in `T`, then
`∑_e exp(H + ∑_{j∈T} s_j e_j) ≤ ∑_e exp(H + ∑_{j∈T} s_j²/2)`. -/
theorem sum_exp_signs_le (T : Finset ι) : ∀ (H : (ι → Bool) → ℝ) (s : ι → (ι → Bool) → ℝ),
    FlipInv T H → (∀ j, FlipInv T (s j)) →
    ∑ e, Real.exp (H e + ∑ j ∈ T, s j e * pm (e j)) ≤
      ∑ e, Real.exp (H e + ∑ j ∈ T, s j e ^ 2 / 2) := by
  induction T using Finset.induction_on with
  | empty =>
    intro H s _ _
    simp
  | insert k T hk ih =>
    intro H s hH hs
    have hkT := Finset.mem_insert_self k T
    have hH' : FlipInv T (fun e => H e + s k e ^ 2 / 2) := by
      intro j hj e
      simp only [hH j (Finset.mem_insert_of_mem hj) e, hs k j (Finset.mem_insert_of_mem hj) e]
    have hsT : ∀ j, FlipInv T (s j) := fun j i hi e => hs j i (Finset.mem_insert_of_mem hi) e
    have hG : ∀ e, H (flipAt k e) + ∑ j ∈ T, s j (flipAt k e) * pm (flipAt k e j) =
        H e + ∑ j ∈ T, s j e * pm (e j) := by
      intro e
      rw [hH k hkT e]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      rw [hs j k hkT e, flipAt_ne hjk]
    have h1 := sum_exp_one_sign_le k (fun e => H e + ∑ j ∈ T, s j e * pm (e j)) (s k) hG
      (hs k k hkT)
    have h2 := ih (fun e => H e + s k e ^ 2 / 2) s hH' hsT
    calc ∑ e, Real.exp (H e + ∑ j ∈ insert k T, s j e * pm (e j))
        = ∑ e, Real.exp ((H e + ∑ j ∈ T, s j e * pm (e j)) + s k e * pm (e k)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_insert hk]
          congr 1
          ring
      _ ≤ ∑ e, Real.exp ((H e + ∑ j ∈ T, s j e * pm (e j)) + s k e ^ 2 / 2) := h1
      _ = ∑ e, Real.exp ((H e + s k e ^ 2 / 2) + ∑ j ∈ T, s j e * pm (e j)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          congr 1
          ring
      _ ≤ ∑ e, Real.exp ((H e + s k e ^ 2 / 2) + ∑ j ∈ T, s j e ^ 2 / 2) := h2
      _ = ∑ e, Real.exp (H e + ∑ j ∈ insert k T, s j e ^ 2 / 2) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_insert hk]
          congr 1
          ring

/-! ## The selectors -/

/-- A selector `δ_i ∈ {0, 1}`, from a Boolean. -/
def sel (b : Bool) : ℝ := if b then 1 else 0

lemma sel_add_sel_not (b : Bool) : sel b + sel (!b) = 1 := by
  cases b <;> simp [sel]

/-- **The selectors** (`RV13`, Step 2): `E δ_i(1 − δ_j) = 1/4` for `i ≠ j` and `0` for `i = j`, as a sum
over the `2^n` selector patterns. -/
lemma sum_sel_mul_sel (i j : ι) :
    ∑ δ : ι → Bool, sel (δ i) * (1 - sel (δ j)) =
      if i = j then 0 else (Fintype.card (ι → Bool) : ℝ) / 4 := by
  split_ifs with hij
  · subst hij
    refine Finset.sum_eq_zero fun δ _ => ?_
    cases δ i <;> simp [sel]
  · have hK := two_mul_sum_eq j fun δ => 1 - sel (δ j)
    have hK' : ∀ δ : ι → Bool, 1 - sel (δ j) + (1 - sel (flipAt j δ j)) = 1 := by
      intro δ
      simp only [flipAt, Function.update_self]
      linarith [sel_add_sel_not (δ j)]
    simp only [hK', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hK
    have hF := two_mul_sum_eq i fun δ => sel (δ i) * (1 - sel (δ j))
    have hF' : ∀ δ : ι → Bool, sel (δ i) * (1 - sel (δ j)) +
        sel (flipAt i δ i) * (1 - sel (flipAt i δ j)) = 1 - sel (δ j) := by
      intro δ
      rw [flipAt_ne (Ne.symm hij)]
      simp only [flipAt, Function.update_self]
      linear_combination (1 - sel (δ j)) * sel_add_sel_not (δ i)
    simp only [hF'] at hF
    linarith

end

end QAlgLib.MATCONC3
