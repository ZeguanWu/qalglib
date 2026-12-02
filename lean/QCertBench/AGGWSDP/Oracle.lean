import QCertBench.AGGWSDP.Plane

/-!
# AGGWSDP: AGGW17 Lemma 16 (simple version) with its classical cost

The algorithm `oracle2` (`Defs.lean`) on the points `p_j = (b_j, ã_j)`:
* step 1 (`0 ≤ α`, `c' ≤ 0`) returns `q = 0`;
* step 2 returns `q = e_i` for the first `p_i ∈ G` (step 2's test is membership in `G`, `inGTest_iff_mem`);
* step 3 runs when no `p_j` is in `G`: with `j` minimizing `a_x = ∠(L₁, ℓ_x)` and `k` minimizing `∠(ℓ_x, L₂) =
  2π − φ − a_x` (so maximizing `a_x`), the test `∠ℓ_jL₁ + ∠L₁L₂ + ∠L₂ℓ_k ≤ π` reads `a_k − a_j ≥ π`. Then the point of
  `[p_j, p_k]` on the line of `L₁` is in `G` (`step3_sound`); otherwise every `a_x` is in `[a_j, a_k]`, an interval
  shorter than `π`, and no point of a segment between two `p_x` is in `G` (`spread_contra`).

The cost is counted along the same program: at most `m` queries and `m` operations in the search, `m` queries and
`2m` operations in each minimization, and at most `5` further operations, so `C = 5`.
-/

namespace QCertBench.AGGWSDP

open Real

noncomputable section

/-! ## 2-sparse vectors -/

section Sparse2

variable {κ : Type*} [Fintype κ]

open Classical in
lemma twoSparse_of (q : κ → ℝ) (j k : κ) (h : ∀ x, x ≠ j → x ≠ k → q x = 0) : TwoSparse q := by
  rw [twoSparse_iff]
  calc (supp q).card ≤ ({j, k} : Finset κ).card := Finset.card_le_card fun x hx => by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hc
        push Not at hc
        exact hx (h x hc.1 hc.2)
    _ ≤ 2 := Finset.card_le_two

open Classical in
lemma exists_pair_of_twoSparse (q : κ → ℝ) (h2 : TwoSparse q) (h1 : ∑ x, q x = 1) :
    ∃ j k, ∀ x, x ≠ j → x ≠ k → q x = 0 := by
  have hmem : ∀ x, q x ≠ 0 → x ∈ supp q := fun x hx => by simp [supp, hx]
  obtain ⟨j, hj⟩ : (supp q).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hz : ∀ x, q x = 0 := fun x => by
      by_contra hx
      have := hmem x hx
      rw [hne] at this
      simp at this
    simp [hz] at h1
  have hc : ((supp q).erase j).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hj]
    rw [twoSparse_iff] at h2
    omega
  by_cases hne : ((supp q).erase j).Nonempty
  · obtain ⟨k, hk⟩ := hne
    refine ⟨j, k, fun x hxj hxk => ?_⟩
    by_contra hx
    exact hxk (Finset.card_le_one.1 hc x (Finset.mem_erase.2 ⟨hxj, hmem x hx⟩) k hk)
  · refine ⟨j, j, fun x hxj _ => ?_⟩
    by_contra hx
    exact hne ⟨x, Finset.mem_erase.2 ⟨hxj, hmem x hx⟩⟩

end Sparse2

/-! ## The search and the minimizations -/

section Algorithm

variable {m : ℕ} (α c' r : ℝ) (b ã : Fin m → ℝ)

lemma searchStep_some (l : List (Fin m)) :
    ∀ i, (searchStep α c' r b ã l).out = some i → inGTest α c' r (toC (b i, ã i)) := by
  induction l with
  | nil =>
    intro i h
    simp [searchStep] at h
  | cons j js ih =>
    intro i h
    by_cases hj : inGTest α c' r (toC (b j, ã j))
    · simp only [searchStep, eq_true hj, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hj
    · simp only [searchStep, eq_false hj, ↓reduceIte] at h
      exact ih i h

lemma searchStep_none (l : List (Fin m)) :
    (searchStep α c' r b ã l).out = none → ∀ j ∈ l, ¬ inGTest α c' r (toC (b j, ã j)) := by
  induction l with
  | nil =>
    intro _ j hj
    simp at hj
  | cons y ys ih =>
    intro h j hj
    by_cases hy : inGTest α c' r (toC (b y, ã y))
    · simp only [searchStep, eq_true hy, ↓reduceIte, reduceCtorEq] at h
    · simp only [searchStep, eq_false hy, ↓reduceIte] at h
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hy
      · exact ih h j hj

lemma searchStep_cost (l : List (Fin m)) :
    (searchStep α c' r b ã l).queries ≤ l.length ∧ (searchStep α c' r b ã l).ops ≤ l.length := by
  induction l with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons y ys ih =>
    by_cases hy : inGTest α c' r (toC (b y, ã y))
    · have e : searchStep α c' r b ã (y :: ys) = ⟨some y, 1, 1⟩ := by
        simp only [searchStep, eq_true hy, ↓reduceIte]
      rw [e]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _)⟩
    · have e : searchStep α c' r b ã (y :: ys) = ⟨(searchStep α c' r b ã ys).out,
          (searchStep α c' r b ã ys).queries + 1, (searchStep α c' r b ã ys).ops + 1⟩ := by
        simp only [searchStep, eq_false hy, ↓reduceIte]
      rw [e]
      exact ⟨Nat.succ_le_succ ih.1, Nat.succ_le_succ ih.2⟩

omit α c' r b ã in
lemma argminStep_isSome (key : Fin m → ℝ) (l : List (Fin m)) (hl : l ≠ []) :
    ∃ j, (argminStep key l).out = some j := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y ys =>
    rcases hk : (argminStep key ys).out with _ | k
    · exact ⟨y, by simp only [argminStep, hk]⟩
    · by_cases h : key y ≤ key k
      · exact ⟨y, by simp only [argminStep, hk, eq_true h, ↓reduceIte]⟩
      · exact ⟨k, by simp only [argminStep, hk, eq_false h, ↓reduceIte]⟩

omit α c' r b ã in
lemma argminStep_some (key : Fin m → ℝ) (l : List (Fin m)) :
    ∀ j, (argminStep key l).out = some j → j ∈ l ∧ ∀ x ∈ l, key j ≤ key x := by
  induction l with
  | nil =>
    intro j h
    simp [argminStep] at h
  | cons y ys ih =>
    intro j h
    rcases hk : (argminStep key ys).out with _ | k
    · simp only [argminStep, hk, Option.some.injEq] at h
      subst h
      have hys : ys = [] := by
        by_contra hne
        obtain ⟨k, hk'⟩ := argminStep_isSome key ys hne
        rw [hk] at hk'
        simp at hk'
      subst hys
      refine ⟨List.mem_cons.2 (Or.inl rfl), fun x hx => ?_⟩
      obtain rfl := List.mem_singleton.1 hx
      exact le_rfl
    · simp only [argminStep, hk] at h
      obtain ⟨hkm, hkmin⟩ := ih k hk
      by_cases hyk : key y ≤ key k
      · simp only [eq_true hyk, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons.2 (Or.inl rfl), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact hyk.trans (hkmin x hx)
      · simp only [eq_false hyk, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons.2 (Or.inr hkm), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · push Not at hyk
          exact hyk.le
        · exact hkmin x hx

omit α c' r b ã in
lemma argminStep_cost (key : Fin m → ℝ) (l : List (Fin m)) :
    (argminStep key l).queries = l.length ∧ (argminStep key l).ops = 2 * l.length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons y ys ih =>
    refine ⟨?_, ?_⟩
    · show (argminStep key ys).queries + 1 = ys.length + 1
      omega
    · show (argminStep key ys).ops + 2 = 2 * (ys.length + 1)
      omega

/-! ## The cost -/

/-- **The cost of Lemma 16 (simple version)**: at most `5m` queries and `5(m + 1)` other operations. -/
theorem oracle2_cost :
    (oracle2 b ã α c' r).queries ≤ 5 * m ∧ (oracle2 b ã α c' r).ops ≤ 5 * (m + 1) := by
  have hS := searchStep_cost α c' r b ã (List.finRange m)
  have hA1 := argminStep_cost (fun j => ccwAngle (edgeL1 α c') (dir α c' r b ã j)) (List.finRange m)
  have hA2 := argminStep_cost (fun k => ccwAngle (dir α c' r b ã k) (edgeL2 α c')) (List.finRange m)
  rw [List.length_finRange] at hS hA1 hA2
  unfold oracle2
  by_cases h1 : 0 ≤ α ∧ c' ≤ 0
  · rw [ite_eq_left h1]
    show 0 ≤ 5 * m ∧ 1 ≤ 5 * (m + 1)
    omega
  · rw [ite_eq_right h1]
    dsimp only
    split
    · dsimp only
      omega
    · split
      · split_ifs
        · dsimp only
          omega
        · dsimp only
          omega
      · dsimp only
        omega

/-! ## Correctness -/

omit α c' r in
/-- `Σ_x (s e_j + t e_k)_x p_x = s p_j + t p_k`. -/
lemma combo_pair (j k : Fin m) (s t : ℝ) :
    combo b ã (s • Pi.single j 1 + t • Pi.single k 1) = (s * b j + t * b k, s * ã j + t * ã k) := by
  simp only [combo, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

omit α c' r b ã in
lemma sum_pair (j k : Fin m) (s t : ℝ) :
    ∑ x, (s • Pi.single j 1 + t • Pi.single k 1 : Fin m → ℝ) x = s + t := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]

omit α c' r b ã in
lemma single_nonneg' (j x : Fin m) : 0 ≤ (Pi.single j 1 : Fin m → ℝ) x := by
  rw [Pi.single_apply]
  split_ifs <;> norm_num

omit α c' r in
lemma combo_single (i : Fin m) : combo b ã (Pi.single i 1) = (b i, ã i) := by
  simp only [combo, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

omit b ã in
/-- `toC((s x₁ + t x₂, s y₁ + t y₂)) − g = s (toC(x₁, y₁) − g) + t (toC(x₂, y₂) − g)` when `s + t = 1`. -/
lemma toC_sub_corner (x1 y1 x2 y2 s t : ℝ) (hst : s + t = 1) :
    toC (s * x1 + t * x2, s * y1 + t * y2) - corner α c' r =
      (s : ℂ) * (toC (x1, y1) - corner α c' r) + (t : ℂ) * (toC (x2, y2) - corner α c' r) := by
  apply Complex.ext
  · simp only [toC, corner, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (α / r) * hst
  · simp only [toC, corner, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (c' / r) * hst

/-- Step 2's answer `q = e_i`, for `p_i ∈ G`. -/
lemma step2_sound (hr : 0 < r) (hcase : α < 0 ∨ 0 < c') {i : Fin m}
    (hi : inGTest α c' r (toC (b i, ã i))) :
    (∀ x, 0 ≤ (Pi.single i 1 : Fin m → ℝ) x) ∧ ∑ x, (Pi.single i 1 : Fin m → ℝ) x = 1 ∧
      TwoSparse (Pi.single i 1 : Fin m → ℝ) ∧ combo b ã (Pi.single i 1) ∈ regionG α c' r := by
  refine ⟨single_nonneg' i, ?_, twoSparse_of _ i i (fun x hx _ => Pi.single_eq_of_ne hx 1), ?_⟩
  · simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
  · rw [combo_single, ← inGTest_iff_mem hr hcase]
    exact hi

/-- Step 3's answer: if `∠ℓ_jL₁ + ∠L₁L₂ + ∠L₂ℓ_k ≤ π` for `p_j, p_k ∉ G`, the convex combination `q` of `e_j`, `e_k`
whose point is on the line of `L₁` is 2-sparse, and its point is in `G`. -/
lemma step3_sound (hr : 0 < r) (hcase : α < 0 ∨ 0 < c') {j k : Fin m}
    (hj : ¬ inGTest α c' r (toC (b j, ã j))) (hk : ¬ inGTest α c' r (toC (b k, ã k)))
    (hcrit : ccwAngle (edgeL1 α c') (dir α c' r b ã j) + ccwAngle (edgeL2 α c') (edgeL1 α c') +
      ccwAngle (dir α c' r b ã k) (edgeL2 α c') ≤ π) :
    (∀ x, 0 ≤ comboTwo α c' r b ã j k x) ∧ ∑ x, comboTwo α c' r b ã j k x = 1 ∧
      TwoSparse (comboTwo α c' r b ã j k) ∧ combo b ã (comboTwo α c' r b ã j k) ∈ regionG α c' r := by
  obtain ⟨hu1, hu2, h21⟩ := edge_facts hcase
  have hj' : ¬ InCone (edgeL2 α c') (edgeL1 α c') (dir α c' r b ã j) := hj
  have hk' : ¬ InCone (edgeL2 α c') (edgeL1 α c') (dir α c' r b ã k) := hk
  have hwj := ne_zero_of_not_inCone hj'
  have hwk := ne_zero_of_not_inCone hk'
  rw [ccw_key2 hu1 hu2 h21 hwk hk'] at hcrit
  have hπ : ccwAngle (edgeL1 α c') (dir α c' r b ã j) + π ≤
      ccwAngle (edgeL1 α c') (dir α c' r b ã k) := by
    linarith
  obtain ⟨hcj, hck, -⟩ := wide_signs hu1 hu2 h21 hwj hwk hj' hk' hπ
  have hD : 0 < cross (edgeL1 α c') (dir α c' r b ã j) - cross (edgeL1 α c') (dir α c' r b ã k) := by
    linarith
  set t := cross (edgeL1 α c') (dir α c' r b ã j) /
    (cross (edgeL1 α c') (dir α c' r b ã j) - cross (edgeL1 α c') (dir α c' r b ã k)) with htdef
  have ht : t * (cross (edgeL1 α c') (dir α c' r b ã j) - cross (edgeL1 α c') (dir α c' r b ã k)) =
      cross (edgeL1 α c') (dir α c' r b ã j) := div_mul_cancel₀ _ hD.ne'
  have ht0 : 0 < t := div_pos hcj hD
  have ht1 : t < 1 := (div_lt_one hD).2 (by linarith)
  have hq : comboTwo α c' r b ã j k = (1 - t) • Pi.single j 1 + t • Pi.single k 1 := rfl
  rw [hq]
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (single_nonneg' j x))
      (mul_nonneg ht0.le (single_nonneg' k x))
  · rw [sum_pair]
    ring
  · exact twoSparse_of _ j k (fun x hxj hxk => by simp [hxj, hxk])
  · rw [combo_pair, ← inGTest_iff_mem hr hcase]
    show InCone (edgeL2 α c') (edgeL1 α c') (toC _ - corner α c' r)
    rw [toC_sub_corner α c' r (b j) (ã j) (b k) (ã k) (1 - t) t (by ring)]
    exact inCone_of_wide hu1 hu2 h21 hwj hwk hj' hk' hπ t ht

/-- **What the algorithm returns** (Lemma 16, first half). -/
theorem oracle2_sound (hr : 0 < r) (q : Fin m → ℝ) (hq : (oracle2 b ã α c' r).out = some q) :
    (0 ≤ α ∧ c' ≤ 0 ∧ q = 0) ∨
      ((∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ TwoSparse q ∧ combo b ã q ∈ regionG α c' r) := by
  unfold oracle2 at hq
  by_cases h1 : 0 ≤ α ∧ c' ≤ 0
  · rw [ite_eq_left h1] at hq
    exact Or.inl ⟨h1.1, h1.2, (Option.some.inj hq).symm⟩
  rw [ite_eq_right h1] at hq
  have hcase : α < 0 ∨ 0 < c' := by
    by_contra hh
    push Not at hh
    exact h1 hh
  right
  rcases hs : (searchStep α c' r b ã (List.finRange m)).out with _ | i
  · have hout := searchStep_none α c' r b ã (List.finRange m) hs
    rcases hj : (argminStep (fun j => ccwAngle (edgeL1 α c') (dir α c' r b ã j))
      (List.finRange m)).out with _ | j
    · simp only [hs, hj, reduceCtorEq] at hq
    rcases hk : (argminStep (fun k => ccwAngle (dir α c' r b ã k) (edgeL2 α c'))
      (List.finRange m)).out with _ | k
    · simp only [hs, hj, hk, reduceCtorEq] at hq
    simp only [hs, hj, hk] at hq
    split_ifs at hq with hcrit
    · simp only [Option.some.injEq] at hq
      subst hq
      exact step3_sound α c' r b ã hr hcase (hout j (List.mem_finRange j))
        (hout k (List.mem_finRange k)) hcrit
  · simp only [hs, Option.some.injEq] at hq
    subst hq
    exact step2_sound α c' r b ã hr hcase (searchStep_some α c' r b ã _ i hs)

/-- **"Fail" is correct** (Lemma 16, second half): it is output only if no 2-sparse `q ≥ 0` with `‖q‖₁ = 1` has
`Σ_j q_j p_j ∈ G`. -/
theorem oracle2_complete (hr : 0 < r) (hnone : (oracle2 b ã α c' r).out = none) :
    ¬ ∃ q : Fin m → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ TwoSparse q ∧ combo b ã q ∈ regionG α c' r := by
  rintro ⟨q, hq0, hq1, hq2, hqG⟩
  unfold oracle2 at hnone
  by_cases h1 : 0 ≤ α ∧ c' ≤ 0
  · rw [ite_eq_left h1] at hnone
    exact absurd hnone (by simp)
  rw [ite_eq_right h1] at hnone
  have hcase : α < 0 ∨ 0 < c' := by
    by_contra hh
    push Not at hh
    exact h1 hh
  obtain ⟨hu1, hu2, h21⟩ := edge_facts hcase
  rcases hs : (searchStep α c' r b ã (List.finRange m)).out with _ | i
  swap
  · simp only [hs, reduceCtorEq] at hnone
  have hout := searchStep_none α c' r b ã (List.finRange m) hs
  obtain ⟨j0, k0, hsupp⟩ := exists_pair_of_twoSparse q hq2 hq1
  have hne : List.finRange m ≠ [] := List.ne_nil_of_mem (List.mem_finRange j0)
  obtain ⟨j, hj⟩ := argminStep_isSome (fun j => ccwAngle (edgeL1 α c') (dir α c' r b ã j)) _ hne
  obtain ⟨k, hk⟩ := argminStep_isSome (fun k => ccwAngle (dir α c' r b ã k) (edgeL2 α c')) _ hne
  have hjmin := (argminStep_some _ _ j hj).2
  have hkmin := (argminStep_some _ _ k hk).2
  simp only [hs, hj, hk] at hnone
  split_ifs at hnone with hcrit
  have hout' : ∀ x, ¬ InCone (edgeL2 α c') (edgeL1 α c') (dir α c' r b ã x) :=
    fun x => hout x (List.mem_finRange x)
  by_cases hjk0 : j0 = k0
  · subst hjk0
    have hqj : q j0 = 1 := by
      rw [← hq1]
      exact (Fintype.sum_eq_single j0 (fun x hx => hsupp x hx hx)).symm
    have hb : ∑ x, q x * b x = q j0 * b j0 :=
      Fintype.sum_eq_single j0 (fun x hx => by simp only [hsupp x hx hx, zero_mul])
    have ha : ∑ x, q x * ã x = q j0 * ã j0 :=
      Fintype.sum_eq_single j0 (fun x hx => by simp only [hsupp x hx hx, zero_mul])
    have hc : combo b ã q = (b j0, ã j0) := by
      simp only [combo, hb, ha, hqj, one_mul]
    rw [hc, ← inGTest_iff_mem hr hcase] at hqG
    exact hout' j0 hqG
  · have hsum : q j0 + q k0 = 1 := by
      rw [← hq1]
      exact (Fintype.sum_eq_add j0 k0 hjk0 (fun x hx => hsupp x hx.1 hx.2)).symm
    have hb : ∑ x, q x * b x = q j0 * b j0 + q k0 * b k0 :=
      Fintype.sum_eq_add j0 k0 hjk0 (fun x hx => by simp only [hsupp x hx.1 hx.2, zero_mul])
    have ha : ∑ x, q x * ã x = q j0 * ã j0 + q k0 * ã k0 :=
      Fintype.sum_eq_add j0 k0 hjk0 (fun x hx => by simp only [hsupp x hx.1 hx.2, zero_mul])
    have hc : combo b ã q = (q j0 * b j0 + q k0 * b k0, q j0 * ã j0 + q k0 * ã k0) := by
      simp only [combo, hb, ha]
    rw [hc, ← inGTest_iff_mem hr hcase] at hqG
    have hC : InCone (edgeL2 α c') (edgeL1 α c')
        (toC (q j0 * b j0 + q k0 * b k0, q j0 * ã j0 + q k0 * ã k0) - corner α c' r) := hqG
    rw [toC_sub_corner α c' r (b j0) (ã j0) (b k0) (ã k0) (q j0) (q k0) hsum] at hC
    exact spread_contra hu1 hu2 h21 (dir α c' r b ã) hout' (j := j) (k := k)
      (fun x => hjmin x (List.mem_finRange x)) (fun x => hkmin x (List.mem_finRange x)) hcrit
      (j0 := j0) (k0 := k0) (hq0 j0) (hq0 k0) hsum hC

end Algorithm

/-- **AGGW17 Lemma 16 (simple version)**, with the classical cost (`C = 5`). -/
theorem lemma16 : Lemma16 :=
  ⟨⟨5, fun _ b ã α c' r => oracle2_cost α c' r b ã⟩, fun _ b ã α c' r hr =>
    ⟨fun q hq => oracle2_sound α c' r b ã hr q hq, oracle2_complete α c' r b ã hr⟩⟩

end

end QCertBench.AGGWSDP
