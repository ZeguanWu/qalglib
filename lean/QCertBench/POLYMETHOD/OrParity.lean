import QCertBench.POLYMETHOD.General

/-!
# POLYMETHOD: OR and PARITY (§6)

* `degOr_of`: `deg(OR) = N`. "`1 − (1 − x₀)(1 − x₁)…(1 − x_{N−1})` represents OR" (§3.1) gives
  `≤`; for `≥`, a representing `p` symmetrizes to `q` with `q(0) = 0` and `q(k) = 1` for
  `1 ≤ k ≤ N`, so `q − 1` has `N` zeros (a local derivation by the method of Lemma 6.3's proof).
* `prop61_of` (Proposition 6.1, the lower bound): the source's proof. For a zero-error OR network, an
  answer-`0` label `k'` has `p_{k'}(X) = 0` for `X ≠ 0⃗` and `p_{k'}(0⃗) ≠ 0` (Lemma 4.1), and the real
  part of `1 − p_{k'}(X)/p_{k'}(0⃗)` represents OR with degree at most `T`.
* `cor62_of` (Corollary 6.2): an exact OR network is a zero-error one, with `B₀` the complement of
  `B` (the final state is a unit vector).
* `lemma63_of` (Lemma 6.3): the source's proof. An approximating `p` symmetrizes to `q` with
  `q(k) ≤ 1/3` for even `k` and `q(k) ≥ 2/3` for odd `k`, so `q − 1/2` has a zero in each
  `(k, k + 1)`, `k < N`; `≤` by `(1 − ∏(1 − 2x_i))/2`.
* `prop64_of` (Proposition 6.4, the lower bound): Theorem 4.3 and Theorem 4.8 with Lemma 6.3; for a
  zero-error network, `(1 + P₁ − P₀)/2` approximates PARITY (`P_b` the probability of the conclusive
  answer `b`), a local derivation of `Q₂ ≤ Q₀` at the level of polynomials.
-/

namespace QCertBench.POLYMETHOD

open MvPolynomial QCertBench.ADVPOS QCertBench.QUERYPOLY QCertBench.SYMMPOLY Finset

noncomputable section

lemma exists_one_iff {N : ℕ} (x : Fin N → Fin 2) : (∃ i, x i = 1) ↔ 0 < SYMMPOLY.weight x := by
  rw [SYMMPOLY.weight, Finset.card_pos, Finset.filter_nonempty_iff]
  simp

lemma bitR_orFun {N : ℕ} (x : Fin N → Fin 2) :
    bitR (orFun N x) = if SYMMPOLY.weight x = 0 then 0 else 1 := by
  by_cases h : ∃ i, x i = 1
  · have hw := (exists_one_iff x).1 h
    rw [orFun, if_pos h, if_neg (by omega), bitR]
    simp
  · have hw : SYMMPOLY.weight x = 0 := by
      have := (exists_one_iff x).not.1 h
      omega
    rw [orFun, if_neg h, if_pos hw, bitR]
    simp

/-! ## `deg(OR) = N` -/

lemma or_deg_ge (hSV : SymValue) (hL : SYMMPOLY.Lemma32) {N : ℕ} (p : MvPolynomial (Fin N) ℝ)
    (hml : IsMultilinear p) (hrep : Represents p (orFun N)) : N ≤ p.totalDegree := by
  obtain ⟨q, hq, hqx⟩ := sym_avg hSV hL p hml
  have hval : ∀ k ≤ N, q.eval (k : ℝ) = if k = 0 then 0 else 1 := by
    intro k hk
    rw [← weight_ptW hk, hqx]
    apply avg_eq
    intro π
    rw [hrep, bitR_orFun, weight_comp]
  have hr0 : q - Polynomial.C 1 ≠ 0 := by
    intro h
    have h1 := congrArg (Polynomial.eval (0 : ℝ)) h
    have h0 := hval 0 (Nat.zero_le _)
    rw [Nat.cast_zero, if_pos rfl] at h0
    rw [Polynomial.eval_sub, Polynomial.eval_C, h0, Polynomial.eval_zero] at h1
    norm_num at h1
  have hcard := card_le_natDegree hr0 ((Finset.Icc 1 N).image fun k : ℕ => (k : ℝ)) (by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    rw [Polynomial.eval_sub, Polynomial.eval_C, hval k hk2, if_neg (by omega)]
    ring)
  rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc,
    Polynomial.natDegree_sub_C] at hcard
  omega

/-- **`deg(OR) = N`**. -/
theorem degOr_of (hSV : SymValue) (hL : SYMMPOLY.Lemma32) : DegOr := by
  intro N
  apply le_antisymm
  · exact Nat.sInf_le ⟨orPoly N, orPoly_ml N, orPoly_deg N, orPoly_rep N⟩
  · unfold deg
    refine le_csInf ?_ ?_
    · exact ⟨N, orPoly N, orPoly_ml N, orPoly_deg N, orPoly_rep N⟩
    · rintro d ⟨p, hml, hd, hrep⟩
      exact (or_deg_ge hSV hL p hml hrep).trans hd

/-! ## Proposition 6.1 and Corollary 6.2 -/

/-- **Proposition 6.1**, the lower bound: `Q₀(OR) ≥ N`. -/
theorem prop61_of (hSV : SymValue) (hL : SYMMPOLY.Lemma32) : Prop61 := by
  intro N Z _ _ A B₀ B₁ hA
  obtain ⟨-, hA⟩ := hA
  obtain ⟨p, hp, hpx⟩ := lemma41_claim (Fin N) Z A
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin N → Fin 2, x₀ = fun _ => 0 := ⟨_, rfl⟩
  have hor0 : orFun N x₀ = 0 := by
    unfold orFun
    exact if_neg (by simp [hx₀])
  have h0 := hA x₀
  rw [hor0, if_neg (by decide)] at h0
  have hpos : 0 < accProb A B₀ x₀ := by linarith [h0.1, h0.2]
  obtain ⟨k', hk', hne⟩ := exists_amp_ne_zero hpos
  have hvan : ∀ x, (∃ i, x i = 1) → A.finalState (bitQuery Z x) k' = 0 := by
    intro x hx
    have := (hA x).1
    rw [orFun, if_pos hx, if_pos rfl] at this
    exact amp_eq_zero_of_accProb_eq_zero this hk'
  obtain ⟨c, hc⟩ : ∃ c, c = eval (cube ℂ x₀) (p k') := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc, ← hpx]
    exact hne
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (Fin N) ℂ, r = 1 - C c⁻¹ * p k' := ⟨_, rfl⟩
  have hrml : IsMultilinear r := by
    rw [hr]
    exact ml_sub ml_one (ml_C_mul (hp k').1 _)
  have hrdeg : r.totalDegree ≤ A.queries := by
    rw [hr]
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hp k').2
  have hml : IsMultilinear (reP r) := fun m hm i => hrml m (support_reP_subset r hm) i
  have hdeg : (reP r).totalDegree ≤ A.queries := (totalDegree_reP_le r).trans hrdeg
  have hrep : Represents (reP r) (orFun N) := by
    intro x
    rw [eval_reP, cube_ofReal, hr, map_sub, map_one, map_mul, eval_C]
    by_cases hx : ∃ i, x i = 1
    · rw [← hpx, hvan x hx, orFun, if_pos hx, bitR]
      simp
    · have hx0 : x = x₀ := by
        rw [hx₀]
        funext i
        rcases fin_two_cases (x i) with h | h
        · exact h
        · exact absurd ⟨i, h⟩ hx
      have hf : orFun N x = 0 := by
        unfold orFun
        exact if_neg hx
      rw [hf, hx0, ← hc, inv_mul_cancel₀ hc0, bitR]
      simp
  exact (or_deg_ge hSV hL _ hml hrep).trans hdeg

/-- **Corollary 6.2**, the exact case: an exact OR network makes at least `N` queries. -/
theorem cor62_of (hSV : SymValue) (hL : SYMMPOLY.Lemma32) : Cor62 := by
  intro N Z _ _ A B hA
  apply prop61_of hSV hL N Z A Bᶜ B
  refine ⟨disjoint_compl_left, fun x => ?_⟩
  have hc := accProb_add_compl A B x
  have hx := hA x
  rcases fin_two_cases (orFun N x) with h | h
  · rw [h, bitR, Fin.val_zero, Nat.cast_zero] at hx
    rw [h, if_neg (by decide)]
    exact ⟨hx, by linarith⟩
  · rw [h, bitR, Fin.val_one, Nat.cast_one] at hx
    rw [h, if_pos rfl]
    exact ⟨by linarith, by linarith⟩

/-! ## Lemma 6.3 and Proposition 6.4 -/

lemma parity_deg_ge (hSV : SymValue) (hL : SYMMPOLY.Lemma32) {N : ℕ}
    (p : MvPolynomial (Fin N) ℝ) (hml : IsMultilinear p) (happ : Approximates p (parityFun N)) :
    N ≤ p.totalDegree := by
  obtain ⟨q, hq, hqx⟩ := sym_avg hSV hL p hml
  have hval : ∀ k ≤ N, (Even k → q.eval (k : ℝ) ≤ 1 / 3) ∧ (Odd k → 2 / 3 ≤ q.eval (k : ℝ)) := by
    intro k hk
    have hb : ∀ π : Equiv.Perm (Fin N),
        |eval (cube ℝ (ptW N k ∘ π)) p - (if Odd k then 1 else 0)| ≤ 1 / 3 := by
      intro π
      have h1 := happ (ptW N k ∘ π)
      have hpar : bitR (parityFun N (ptW N k ∘ π)) = if Odd k then 1 else 0 := by
        rw [parityFun, weight_comp, weight_ptW hk, bitR]
        split_ifs <;> simp
      rwa [hpar] at h1
    have havg := avg_mem_Icc (g := fun π => eval (cube ℝ (ptW N k ∘ π)) p)
      (a := (if Odd k then 1 else 0) - 1 / 3) (b := (if Odd k then 1 else 0) + 1 / 3)
      (fun π => by
        have := abs_le.1 (hb π)
        constructor <;> linarith [this.1, this.2])
    rw [← hqx, weight_ptW hk] at havg
    constructor
    · intro he
      rw [if_neg (Nat.not_odd_iff_even.2 he)] at havg
      linarith [havg.2]
    · intro ho
      rw [if_pos ho] at havg
      linarith [havg.1]
  obtain ⟨s, hs⟩ : ∃ s : Polynomial ℝ, s = q - Polynomial.C (1 / 2) := ⟨_, rfl⟩
  have hseval : ∀ t, s.eval t = q.eval t - 1 / 2 := fun t => by
    rw [hs, Polynomial.eval_sub, Polynomial.eval_C]
  have hroot : ∀ k : Fin N, ∃ r ∈ Set.Ioo ((k : ℕ) : ℝ) ((k : ℕ) + 1), s.eval r = 0 := by
    intro k
    have hk : (k : ℕ) + 1 ≤ N := k.isLt
    have hcont : ContinuousOn (fun t => s.eval t) (Set.Icc ((k : ℕ) : ℝ) ((k : ℕ) + 1)) :=
      s.continuous.continuousOn
    have hle : ((k : ℕ) : ℝ) ≤ (k : ℕ) + 1 := by linarith
    rcases Nat.even_or_odd (k : ℕ) with he | ho
    · have h1 : s.eval ((k : ℕ) : ℝ) < 0 := by
        rw [hseval]
        linarith [(hval k (by omega)).1 he]
      have h2 : 0 < s.eval (((k : ℕ) : ℝ) + 1) := by
        have := (hval ((k : ℕ) + 1) hk).2 he.add_one
        push_cast at this
        rw [hseval]
        linarith
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hle hcont ⟨h1, h2⟩
      exact ⟨r, hr, hr0⟩
    · have h1 : 0 < s.eval ((k : ℕ) : ℝ) := by
        rw [hseval]
        linarith [(hval k (by omega)).2 ho]
      have h2 : s.eval (((k : ℕ) : ℝ) + 1) < 0 := by
        have := (hval ((k : ℕ) + 1) hk).1 ho.add_one
        push_cast at this
        rw [hseval]
        linarith
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hle hcont ⟨h2, h1⟩
      exact ⟨r, hr, hr0⟩
  choose r hr hr0 using hroot
  have hinj : Function.Injective r := by
    intro a b hab
    have ha := hr a
    have hb := hr b
    rw [hab] at ha
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast h
      linarith [ha.2, hb.1]
    · have : ((b : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast h
      linarith [ha.1, hb.2]
  have hs0 : s ≠ 0 := by
    intro h
    have h1 := hseval 0
    rw [h, Polynomial.eval_zero] at h1
    have h2 := (hval 0 (Nat.zero_le _)).1 ⟨0, rfl⟩
    push_cast at h2
    linarith
  have hcard := card_le_natDegree hs0 (Finset.univ.image r) (by
    intro t ht
    obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    exact hr0 k)
  rw [card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hs,
    Polynomial.natDegree_sub_C] at hcard
  omega

/-- **Lemma 6.3**: `deg~(PARITY) = N`. -/
theorem lemma63_of (hSV : SymValue) (hL : SYMMPOLY.Lemma32) : Lemma63 := by
  intro N
  have happ : Approximates (parityPoly N) (parityFun N) := fun x => by
    rw [parityPoly_rep N x, sub_self, abs_zero]
    norm_num
  apply le_antisymm
  · exact Nat.sInf_le ⟨parityPoly N, parityPoly_ml N, parityPoly_deg N, happ⟩
  · unfold degApprox
    refine le_csInf ?_ ?_
    · exact ⟨N, parityPoly N, parityPoly_ml N, parityPoly_deg N, happ⟩
    · rintro d ⟨p, hml, hd, hp⟩
      exact (parity_deg_ge hSV hL p hml hp).trans hd

lemma half_le_of_approx (hSV : SymValue) (hL : SYMMPOLY.Lemma32) {N T : ℕ}
    (Q : MvPolynomial (Fin N) ℝ) (hml : IsMultilinear Q) (hdeg : Q.totalDegree ≤ 2 * T)
    (happ : Approximates Q (parityFun N)) : (N : ℝ) / 2 ≤ T := by
  have h1 := (parity_deg_ge hSV hL Q hml happ).trans hdeg
  have h2 : (N : ℝ) ≤ 2 * T := by exact_mod_cast h1
  linarith

/-- **Proposition 6.4**, the lower bound: PARITY needs `N/2` queries exactly, with zero error, or
with bounded error. -/
theorem prop64_of (hSV : SymValue) (hL : SYMMPOLY.Lemma32) : Prop64 := by
  intro N Z _ _ A
  refine ⟨fun B hA => ?_, fun B₀ B₁ hA => ?_, fun B hA => ?_⟩
  · obtain ⟨Q, hml, hdeg, hQ⟩ := lemma42_fin A B
    refine half_le_of_approx hSV hL Q hml hdeg fun x => ?_
    rw [hQ x, hA x, sub_self, abs_zero]
    norm_num
  · obtain ⟨-, hA⟩ := hA
    obtain ⟨Q₀, hml₀, hdeg₀, hQ₀⟩ := lemma42_fin A B₀
    obtain ⟨Q₁, hml₁, hdeg₁, hQ₁⟩ := lemma42_fin A B₁
    refine half_le_of_approx hSV hL (C (1 / 2) * (1 + Q₁ - Q₀))
      (ml_C_mul (ml_sub (ml_add ml_one hml₁) hml₀) _) ?_ ?_
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans
        (max_le ((totalDegree_add _ _).trans (max_le (by simp) hdeg₁)) hdeg₀)
    · intro x
      rw [map_mul, map_sub, map_add, map_one, eval_C, hQ₀, hQ₁]
      have h1 := (hA x).1
      have h2 := (hA x).2
      have l0 := accProb_le_one A B₀ x
      have l1 := accProb_le_one A B₁ x
      have n0 := accProb_nonneg A B₀ x
      have n1 := accProb_nonneg A B₁ x
      rcases fin_two_cases (parityFun N x) with h | h
      · rw [h, if_neg (by decide)] at h1
        rw [h, bitR, abs_le, Fin.val_zero, Nat.cast_zero, sub_zero]
        constructor <;> linarith
      · rw [h, if_pos rfl] at h1
        rw [h, bitR, abs_le, Fin.val_one, Nat.cast_one]
        constructor <;> linarith
  · have h1 := theorem48 N Z A B (parityFun N) hA
    rw [lemma63_of hSV hL N] at h1
    have h2 : (N : ℝ) ≤ 2 * A.queries := by exact_mod_cast h1
    linarith

end

end QCertBench.POLYMETHOD
