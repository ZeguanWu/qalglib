import QCertBench.MARKOV.Trajectory
import QCertBench.MARKOV.Spectral

/-!
# MARKOV: the search algorithms

* `notHit_sq_le`: the probability of no mark at `0, τ, …, kτ` decays geometrically, by `contract`.
* `searchClaims_of_hyps`: the claims of MNRS Proposition 1 for a reversible chain, with the constants
  `c₁ = 1`, `c₂ = 4`, `c = 3`, `h = 2`, `K = 10`.
* `reversibleSearch`, `proposition1`: the two target forms.
-/

namespace QCertBench.MARKOV

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

universe u v

variable {X : Type u} [Fintype X] [DecidableEq X] {Ω : Type v} [MeasurableSpace Ω]
  {μ : Measure Ω} {Y : ℕ → Ω → X} {π : X → ℝ} {P : Matrix X X ℝ}

lemma pow_entry_nonneg (hP : P ∈ rowStochastic ℝ X) (k : ℕ) (x y : X) : 0 ≤ (P ^ k) x y := by
  obtain ⟨hP0, -⟩ := mem_rowStochastic_iff_sum.1 hP
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hP0 z y)

/-- An irreducible chain has a positive stationary distribution (MNRS p. 2). -/
theorem pi_pos (hP : P ∈ rowStochastic ℝ X) (hirr : P.IsIrreducible) (hs : IsStationary π P)
    (y : X) : 0 < π y := by
  obtain ⟨hP0, -⟩ := mem_rowStochastic_iff_sum.1 hP
  have hfix : ∀ k, π ᵥ* (P ^ k) = π := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hs.fixed]
  obtain ⟨x, -, hx⟩ : ∃ x ∈ Finset.univ, 0 < π x := by
    apply Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ))
    simp [hs.sum_eq_one]
  obtain ⟨k, -, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP0).1 hirr x y
  have h1 := congrFun (hfix k) y
  simp only [vecMul, dotProduct] at h1
  rw [← h1]
  exact lt_of_lt_of_le (mul_pos hx hk) (Finset.single_le_sum (f := fun z => π z * (P ^ k) z y)
    (fun z _ => mul_nonneg (hs.nonneg z) (pow_entry_nonneg hP k z y)) (Finset.mem_univ x))

/-- **The tail.** With `B = disc π (P^τ)` symmetric, fixing `√π`, and contracting `√π^⊥` by `r`: the
probability of no mark at `0, τ, …, kτ` satisfies `s² ≤ (1 − ε)² (1 − ε(1 − r²))^k`. -/
theorem notHit_sq_le [IsProbabilityMeasure μ] (h : IsChain μ Y π P) (hπ : ∀ x, 0 < π x)
    (hsum : ∑ x, π x = 1) {τ : ℕ} (hBT : (disc π (P ^ τ))ᵀ = disc π (P ^ τ))
    (hBa : disc π (P ^ τ) *ᵥ (fun x => Real.sqrt (π x)) = fun x => Real.sqrt (π x))
    {r : ℝ} (hr1 : r ^ 2 ≤ 1)
    (hr : ∀ f : X → ℝ, ∑ x, Real.sqrt (π x) * f x = 0 →
      ∑ x, (disc π (P ^ τ) *ᵥ f) x ^ 2 ≤ r ^ 2 * ∑ x, f x ^ 2)
    {M : Finset X} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hmass : ε ≤ ∑ x ∈ M, π x) (k : ℕ) :
    μ.real (evt Y (NotHit M τ k)) ^ 2 ≤ (1 - ε) ^ 2 * (1 - ε * (1 - r ^ 2)) ^ k := by
  classical
  set B := disc π (P ^ τ) with hB
  set a : X → ℝ := fun x => Real.sqrt (π x) with ha
  have ha0 : ∀ x, a x ≠ 0 := fun x => (root_pos hπ x).ne'
  have hasq : ∀ x, a x ^ 2 = π x := fun x => Real.sq_sqrt (hπ x).le
  have hasum : ∑ x, a x ^ 2 = 1 := by simp_rw [hasq]; exact hsum
  have hoff : ∑ x ∈ Finset.univ.filter (· ∉ M), a x ^ 2 ≤ 1 - ε := by
    simp_rw [hasq]
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M) π
    have h2 : Finset.univ.filter (· ∈ M) = M := by
      ext x
      simp
    rw [h2, hsum] at h1
    linarith
  set ψ : ℕ → X → ℝ := fun k x => surv μ Y M τ k x / a x with hψ
  have hψM : ∀ k, ∀ x ∈ M, ψ k x = 0 := fun k x hx => by
    simp only [hψ, surv_of_mem hx, zero_div]
  have hrec : ∀ k y, ψ (k + 1) y = if y ∈ M then 0 else (B *ᵥ ψ k) y := by
    intro k y
    simp only [hψ]
    rw [surv_succ h]
    split_ifs with hy
    · simp
    · simp only [mulVec, dotProduct]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsym : B y x = a x * (P ^ τ) x y / a y := by
        have := congrFun (congrFun hBT y) x
        rw [Matrix.transpose_apply] at this
        rw [← this]
        rfl
      rw [hsym]
      have := ha0 x
      have := ha0 y
      field_simp
  have hzero : ∀ x, ψ 0 x = if x ∈ M then 0 else a x := by
    intro x
    simp only [hψ]
    rw [surv_zero h]
    split_ifs with hx
    · simp
    · rw [← hasq, pow_two]
      exact mul_div_cancel_right₀ _ (ha0 x)
  set ρ : ℝ := 1 - ε * (1 - r ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := by
    have h1 : ε * (1 - r ^ 2) ≤ 1 * 1 :=
      mul_le_mul hε1 (by nlinarith [sq_nonneg r]) (by linarith) (by norm_num)
    rw [hρ]
    linarith
  have hN : ∀ k, ∑ x, ψ k x ^ 2 ≤ (1 - ε) * ρ ^ k := by
    intro k
    induction k with
    | zero =>
      simp_rw [hzero]
      have : ∑ x, (if x ∈ M then (0 : ℝ) else a x) ^ 2
          = ∑ x ∈ Finset.univ.filter (· ∉ M), a x ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ M <;> simp [hx]
      rw [this, pow_zero, mul_one]
      exact hoff
    | succ k ih =>
      have h1 : ∑ x, ψ (k + 1) x ^ 2 ≤ ∑ x, (B *ᵥ ψ k) x ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hrec]
        split_ifs
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact sq_nonneg _
        · exact le_rfl
      have h2 := contract hBT hBa hasum hr1 hr hoff (hψM k)
      calc _ ≤ _ := h1
        _ ≤ ρ * ∑ x, ψ k x ^ 2 := h2
        _ ≤ ρ * ((1 - ε) * ρ ^ k) := mul_le_mul_of_nonneg_left ih hρ0
        _ = (1 - ε) * ρ ^ (k + 1) := by ring
  rw [real_notHit h]
  have hs : ∑ x, surv μ Y M τ k x = ∑ x ∈ Finset.univ.filter (· ∉ M), a x * ψ k x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ M
    · simp [hx, surv_of_mem hx]
    · simp only [hx, not_false_eq_true, if_true, hψ]
      rw [mul_div_cancel₀ _ (ha0 x)]
  rw [hs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (· ∉ M)) a (ψ k)
  have h3 : ∑ x ∈ Finset.univ.filter (· ∉ M), ψ k x ^ 2 ≤ ∑ x, ψ k x ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have h4 : 0 ≤ ∑ x ∈ Finset.univ.filter (· ∉ M), ψ k x ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  calc _ ≤ _ := hcs
    _ ≤ (1 - ε) * ∑ x ∈ Finset.univ.filter (· ∉ M), ψ k x ^ 2 :=
        mul_le_mul_of_nonneg_right hoff h4
    _ ≤ (1 - ε) * ((1 - ε) * ρ ^ k) :=
        mul_le_mul_of_nonneg_left (h3.trans (hN k)) (by linarith)
    _ = _ := by ring

/-- From the square bound to `s ≤ 1/3`. -/
lemma le_third {s ε ρ κ : ℝ} {k : ℕ} (hs0 : 0 ≤ s) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 - κ) (hκ : κ ≤ 2 * ε) (h3 : 3 ≤ κ * (k + 1))
    (hs : s ^ 2 ≤ (1 - ε) ^ 2 * ρ ^ k) : s ≤ 1 / 3 := by
  have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have h2 : ρ ≤ Real.exp (-κ) := by linarith [Real.add_one_le_exp (-κ)]
  have h5 : (1 - ε) ^ 2 ≤ Real.exp (-ε) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h6 : ρ ^ k ≤ Real.exp (-κ) ^ k := pow_le_pow_left₀ hρ0 h2 k
  have h7 : (1 - ε) ^ 2 * ρ ^ k ≤ Real.exp (-3) := by
    calc _ ≤ Real.exp (-ε) ^ 2 * Real.exp (-κ) ^ k :=
          mul_le_mul h5 h6 (pow_nonneg hρ0 k) (sq_nonneg _)
      _ = Real.exp (-(2 * ε + κ * k)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp (-3) := by
          apply Real.exp_le_exp.2
          nlinarith
  have h8 : Real.exp (-3) ≤ 1 / 9 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have h9 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by
      linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
    have h10 : Real.exp 3 = Real.exp (3 / 4) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h11 : (9 : ℝ) ≤ Real.exp 3 := by
      rw [h10]
      calc (9 : ℝ) ≤ (7 / 4) ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h9 4
    exact one_div_le_one_div_of_le (by norm_num) h11
  have h12 : s ^ 2 ≤ (1 / 3) ^ 2 := by
    calc s ^ 2 ≤ _ := hs
      _ ≤ 1 / 9 := h7.trans h8
      _ = _ := by norm_num
  exact (sq_le_sq₀ hs0 (by norm_num)).1 h12

/-! ## The programs -/

omit [Fintype X] in
lemma loop_none (M : Finset X) (τ : ℕ) (y : ℕ → X) (r k : ℕ) :
    (searchLoop M τ y r k).output = none ↔ ∀ j < r, y (k + j * τ) ∉ M := by
  induction r generalizing k with
  | zero => simp [searchLoop]
  | succ r ih =>
    by_cases hk : y k ∈ M
    · simp only [searchLoop, hk, if_true]
      constructor
      · intro h
        simp at h
      · intro h
        exact absurd hk (by simpa using h 0 (Nat.succ_pos r))
    · simp only [searchLoop, hk, if_false]
      rw [ih]
      constructor
      · intro h j hj
        rcases j with _ | j
        · simpa using hk
        · have := h j (by omega)
          have e : k + τ + j * τ = k + (j + 1) * τ := by ring
          rwa [e] at this
      · intro h j hj
        have := h (j + 1) (by omega)
        have e : k + τ + j * τ = k + (j + 1) * τ := by ring
        rwa [e]

omit [Fintype X] in
lemma loop_mem (M : Finset X) (τ : ℕ) (y : ℕ → X) (r k : ℕ) {z : X}
    (h : (searchLoop M τ y r k).output = some z) : z ∈ M := by
  induction r generalizing k with
  | zero => simp [searchLoop] at h
  | succ r ih =>
    by_cases hk : y k ∈ M
    · simp only [searchLoop, hk, if_true, Option.some.injEq] at h
      rwa [← h]
    · simp only [searchLoop, hk, if_false] at h
      exact ih _ h

omit [Fintype X] in
lemma loop_counts (M : Finset X) (τ : ℕ) (y : ℕ → X) (r k : ℕ) :
    (searchLoop M τ y r k).updates ≤ τ * r ∧ (searchLoop M τ y r k).checks ≤ r := by
  induction r generalizing k with
  | zero => simp [searchLoop]
  | succ r ih =>
    by_cases hk : y k ∈ M
    · simp only [searchLoop, hk, if_true]
      omega
    · simp only [searchLoop, hk, if_false]
      have := ih (k + τ)
      constructor
      · have e : τ * (r + 1) = τ * r + τ := by ring
        omega
      · omega

/-- `searchRun` is `SearchCorrect` as soon as its failure probability is at most `1/3`. -/
lemma searchCorrect_of_tail [IsProbabilityMeasure μ] {σ : X → ℝ} (h : IsChain μ Y σ P)
    {M : Finset X} {τ r : ℕ} (hr : 0 < r)
    (ht : M.Nonempty → μ.real (evt Y (NotHit M τ (r - 1))) ≤ 1 / 3) :
    SearchCorrect μ M fun ω => searchRun M τ r fun t => Y t ω := by
  refine ⟨fun ω z hz => loop_mem M τ _ r 0 hz, fun hM => ?_⟩
  have hset : {ω | (searchRun M τ r fun t => Y t ω).output.isSome}
      = (evt Y (NotHit M τ (r - 1)))ᶜ := by
    ext ω
    have h1 := loop_none M τ (fun t => Y t ω) r 0
    have h2 : (searchRun M τ r fun t => Y t ω).output
        = (searchLoop M τ (fun t => Y t ω) r 0).output := rfl
    have h3 : (searchRun M τ r fun t => Y t ω).output = none ↔ NotHit M τ (r - 1) fun i => Y i ω := by
      rw [h2, h1]
      constructor
      · intro h4 j hj
        have := h4 j (by omega)
        simpa using this
      · intro h4 j hj
        have := h4 j (by omega)
        simpa using this
    show (searchRun M τ r fun t => Y t ω).output.isSome = true ↔ ¬ (NotHit M τ (r - 1) fun i => Y i ω)
    rw [← h3, Option.isSome_iff_ne_none]
  rw [hset, probReal_compl_eq_one_sub (measurableSet_evt h (depNotHit M τ (r - 1)))]
  linarith [ht hM]

variable {δ ε : ℝ} {M : Finset X}

/-- **MNRS Proposition 1 for a reversible chain**, on one trajectory started from `π`. -/
theorem searchClaims_of_hyps [IsProbabilityMeasure μ] (hy : ChainHyps P π δ ε M)
    (h : IsChain μ Y π P) : SearchClaims 1 4 3 2 10 δ ε μ Y M := by
  have hP := hy.stochastic
  have hirr := hy.ergodic.1
  have hs := hy.stationary
  have hrev := hy.reversible
  have hπ : ∀ x, 0 < π x := pi_pos hP hirr hs
  have hδ0 := hy.δ_pos
  have hε0 := hy.ε_pos
  have hε1 := hy.ε_le
  have hδ1 : δ ≤ 1 := hy.δ_le.trans (eigGap_le_one P)
  have hgap0 : 0 ≤ 1 - δ := by linarith
  have hBT0 := disc_transpose hπ hrev
  have hBa0 := disc_mulVec_root hπ hP
  have hr0 : ∀ f : X → ℝ, ∑ x, Real.sqrt (π x) * f x = 0 →
      ∑ x, (disc π P *ᵥ f) x ^ 2 ≤ (1 - δ) ^ 2 * ∑ x, f x ^ 2 := fun f hf =>
    disc_bound hπ hs hrev hP hirr hy.δ_le hf
  -- the tail, for every stride
  have htail : ∀ (τ k : ℕ), M.Nonempty → μ.real (evt Y (NotHit M τ k)) ^ 2
      ≤ (1 - ε) ^ 2 * (1 - ε * (1 - ((1 - δ) ^ τ) ^ 2)) ^ k := by
    intro τ k hM
    refine notHit_sq_le h hπ hs.sum_eq_one ?_ ?_ ?_ ?_ hε0.le hε1 (hy.mass hM) k
    · rw [disc_pow hπ]
      exact pow_symm hBT0 τ
    · rw [disc_pow hπ]
      exact pow_fix hBa0 τ
    · exact pow_le_one₀ (pow_nonneg hgap0 τ) (pow_le_one₀ hgap0 (by linarith))
    · intro f hf
      rw [disc_pow hπ]
      exact pow_bound hBT0 hBa0 hr0 τ hf
  have hρ0 : ∀ τ : ℕ, 0 ≤ 1 - ε * (1 - ((1 - δ) ^ τ) ^ 2) := by
    intro τ
    have h1 : 0 ≤ ((1 - δ) ^ τ) ^ 2 := sq_nonneg _
    have h2 : ε * (1 - ((1 - δ) ^ τ) ^ 2) ≤ 1 * 1 :=
      mul_le_mul hε1 (by linarith) (by
        have : ((1 - δ) ^ τ) ^ 2 ≤ 1 :=
          pow_le_one₀ (pow_nonneg hgap0 τ) (pow_le_one₀ hgap0 (by linarith))
        linarith) (by norm_num)
    linarith
  have hs0 : ∀ τ k : ℕ, 0 ≤ μ.real (evt Y (NotHit M τ k)) := fun _ _ => measureReal_nonneg
  have hδε : δ * ε ≤ 1 := by nlinarith
  have hδε0 : 0 < δ * ε := mul_pos hδ0 hε0
  have hcount : ∀ (t₁ t₂ : ℕ) (ω : Ω), (searchRun M t₁ t₂ (fun t => Y t ω)).setups = 1 ∧
      (searchRun M t₁ t₂ (fun t => Y t ω)).updates ≤ t₁ * t₂ ∧
      (searchRun M t₁ t₂ (fun t => Y t ω)).checks ≤ t₂ := fun t₁ t₂ ω =>
    ⟨rfl, (loop_counts M t₁ _ t₂ 0).1, (loop_counts M t₁ _ t₂ 0).2⟩
  refine ⟨?_, ?_, hcount, ?_, ?_, ?_⟩
  · -- Search Algorithm 1
    intro t₁ t₂ h1 h2
    have ht₁ : 1 ≤ δ * t₁ := by
      rwa [div_le_iff₀' hδ0] at h1
    have ht₂ : 4 ≤ ε * t₂ := by
      rwa [div_le_iff₀' hε0] at h2
    have hpos : 0 < t₂ := by
      rcases Nat.eq_zero_or_pos t₂ with h0 | h0
      · subst h0
        norm_num at ht₂
      · exact h0
    refine searchCorrect_of_tail h hpos fun hM => ?_
    have hr : (1 - δ) ^ t₁ ≤ 1 / 2 := by
      have e1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      have e2 : (1 - δ) ^ t₁ ≤ Real.exp (-δ) ^ t₁ := pow_le_pow_left₀ hgap0 e1 t₁
      have e3 : Real.exp (-δ) ^ t₁ = Real.exp (-(δ * t₁)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have e4 : Real.exp (-(δ * t₁)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have e5 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      linarith
    have hr2 : ((1 - δ) ^ t₁) ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (pow_nonneg hgap0 t₁) hr 2
      norm_num at this ⊢
      linarith
    refine le_third (κ := 3 / 4 * ε) (k := t₂ - 1) (hs0 _ _) hε0.le hε1 (hρ0 t₁) ?_ (by linarith) ?_
      (htail t₁ (t₂ - 1) hM)
    · nlinarith
    · have e : ((t₂ - 1 : ℕ) : ℝ) + 1 = t₂ := by
        rw [Nat.cast_sub hpos]
        push_cast
        ring
      rw [e]
      nlinarith
  · -- Search Algorithm 2
    intro t ht
    have ht2 : 3 ≤ δ * ε * t := by
      rwa [div_le_iff₀' hδε0] at ht
    have hpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0
        norm_num at ht2
      · exact h0
    refine searchCorrect_of_tail h hpos fun hM => ?_
    refine le_third (κ := δ * ε) (k := t - 1) (hs0 _ _) hε0.le hε1 (hρ0 1) ?_ (by nlinarith) ?_
      (htail 1 (t - 1) hM)
    · rw [pow_one]
      nlinarith [mul_nonneg hε0.le (mul_nonneg hδ0.le (by linarith : 0 ≤ 1 - δ))]
    · have e : ((t - 1 : ℕ) : ℝ) + 1 = t := by
        rw [Nat.cast_sub hpos]
        push_cast
        ring
      rw [e]
      exact ht2
  · -- the cost of Search Algorithm 1
    intro S U C ω hS hU hC
    obtain ⟨h1, h2, h3⟩ := hcount ⌈1 / δ⌉₊ ⌈4 / ε⌉₊ ω
    set A : ℝ := 1 / δ with hA
    set B : ℝ := 1 / ε with hB
    have hA1 : 1 ≤ A := by
      rw [hA, le_div_iff₀ hδ0]
      linarith
    have hB1 : 1 ≤ B := by
      rw [hB, le_div_iff₀ hε0]
      linarith
    have e4 : 4 / ε = 4 * B := by
      rw [hB]
      ring
    rw [e4] at h1 h2 h3 ⊢
    have ht1 : (⌈A⌉₊ : ℝ) ≤ 2 * A := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
      linarith
    have ht2 : (⌈4 * B⌉₊ : ℝ) ≤ 5 * B := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * B)
      linarith
    have hu : ((searchRun M ⌈A⌉₊ ⌈4 * B⌉₊ fun t => Y t ω).updates : ℝ) ≤ 10 * (A * B) := by
      have e : ((searchRun M ⌈A⌉₊ ⌈4 * B⌉₊ fun t => Y t ω).updates : ℝ) ≤ (⌈A⌉₊ : ℝ) * (⌈4 * B⌉₊ : ℝ) := by
        exact_mod_cast h2
      have := mul_le_mul ht1 ht2 (by positivity) (by linarith)
      linarith
    have hc : ((searchRun M ⌈A⌉₊ ⌈4 * B⌉₊ fun t => Y t ω).checks : ℝ) ≤ 5 * B := by
      have e : ((searchRun M ⌈A⌉₊ ⌈4 * B⌉₊ fun t => Y t ω).checks : ℝ) ≤ (⌈4 * B⌉₊ : ℝ) := by
        exact_mod_cast h3
      linarith
    rw [Run.cost, h1]
    have e1 := mul_le_mul_of_nonneg_left hu hU
    have e2 := mul_le_mul_of_nonneg_left hc hC
    have e3 : 0 ≤ B * C := by positivity
    push_cast
    nlinarith
  · -- the cost of Search Algorithm 2
    intro S U C ω hS hU hC
    obtain ⟨h1, h2, h3⟩ := hcount 1 ⌈3 / (δ * ε)⌉₊ ω
    set E : ℝ := 1 / (δ * ε) with hE
    have hE1 : 1 ≤ E := by
      rw [hE, le_div_iff₀ hδε0]
      linarith
    have e3 : 3 / (δ * ε) = 3 * E := by
      rw [hE]
      ring
    rw [e3] at h1 h2 h3 ⊢
    have ht : (⌈3 * E⌉₊ : ℝ) ≤ 4 * E := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 3 * E)
      linarith
    have hu : ((searchRun M 1 ⌈3 * E⌉₊ fun t => Y t ω).updates : ℝ) ≤ 4 * E := by
      have e : ((searchRun M 1 ⌈3 * E⌉₊ fun t => Y t ω).updates : ℝ) ≤ (⌈3 * E⌉₊ : ℝ) := by
        have : (searchRun M 1 ⌈3 * E⌉₊ fun t => Y t ω).updates ≤ ⌈3 * E⌉₊ := by simpa using h2
        exact_mod_cast this
      linarith
    have hc : ((searchRun M 1 ⌈3 * E⌉₊ fun t => Y t ω).checks : ℝ) ≤ 4 * E := by
      have e : ((searchRun M 1 ⌈3 * E⌉₊ fun t => Y t ω).checks : ℝ) ≤ (⌈3 * E⌉₊ : ℝ) := by
        exact_mod_cast h3
      linarith
    rw [Run.cost, h1]
    have e1 := mul_le_mul_of_nonneg_left hu hU
    have e2 := mul_le_mul_of_nonneg_left hc hC
    push_cast
    nlinarith
  · -- the average hitting time
    intro hM
    set q : ℝ := 1 - δ * ε / 2 with hq
    have hq0 : 0 ≤ q := by
      rw [hq]
      linarith
    have hq1 : q < 1 := by
      rw [hq]
      linarith
    have hsk : ∀ k, μ.real (evt Y (NotHit M 1 k)) ≤ q ^ k := by
      intro k
      have h1 := htail 1 k hM
      rw [pow_one] at h1
      have h2 : 1 - ε * (1 - (1 - δ) ^ 2) ≤ q ^ 2 := by
        rw [hq]
        nlinarith [mul_nonneg hε0.le (mul_nonneg hδ0.le (by linarith : 0 ≤ 1 - δ)),
          sq_nonneg (δ * ε)]
      have h3 : (1 - ε * (1 - (1 - δ) ^ 2)) ^ k ≤ (q ^ 2) ^ k := pow_le_pow_left₀ (by
        simpa using hρ0 1) h2 k
      have h4 : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h5 : μ.real (evt Y (NotHit M 1 k)) ^ 2 ≤ (q ^ k) ^ 2 := by
        calc _ ≤ _ := h1
          _ ≤ 1 * (1 - ε * (1 - (1 - δ) ^ 2)) ^ k :=
              mul_le_mul_of_nonneg_right h4 (pow_nonneg (by simpa using hρ0 1) k)
          _ ≤ (q ^ 2) ^ k := by simpa using h3
          _ = _ := by ring
      exact (sq_le_sq₀ (hs0 _ _) (pow_nonneg hq0 k)).1 h5
    rw [expectedHit_eq_tsum h]
    have hgeo : ∑' k : ℕ, ENNReal.ofReal (q ^ k) = ENNReal.ofReal (2 / (δ * ε)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hq0 k)
        (summable_geometric_of_lt_one hq0 hq1), tsum_geometric_of_lt_one hq0 hq1]
      congr 1
      rw [hq]
      field_simp
      ring
    rw [← hgeo]
    exact ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hsk k)

/-- **The block's first sentence.** -/
theorem reversibleSearch : ReversibleSearch.{u, v} :=
  ⟨1, 4, 3, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ _ _ _ _ _ _ hy _ _ _ _ _ h => searchClaims_of_hyps hy h⟩

/-- **MNRS Proposition 1 as printed**: the symmetric chain with the uniform start. -/
theorem proposition1 : Proposition1.{u, v} := by
  refine ⟨1, 4, 3, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro X _ _ P δ ε M hy Ω _ μ _ Y h
  have hΩ : Nonempty Ω := μ.nonempty_of_neZero
  have hX : Nonempty X := hΩ.map (Y 0)
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hP := mem_rowStochastic_iff_sum.1 hy.stochastic
  have hsym : ∀ x y, P x y = P y x := fun x y => (congrFun (congrFun hy.symmetric y) x)
  refine searchClaims_of_hyps ?_ h
  have hsum : ∑ _ : X, 1 / (Fintype.card X : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine
    { stochastic := hy.stochastic
      ergodic := hy.ergodic
      stationary := ⟨fun _ => by positivity, hsum, ?_⟩
      reversible := fun x y => by rw [hsym x y]
      δ_pos := hy.δ_pos
      δ_le := hy.δ_le
      ε_pos := hy.ε_pos
      ε_le := hy.ε_le
      mass := fun hM => ?_ }
  · funext y
    simp only [vecMul, dotProduct]
    rw [← Finset.mul_sum]
    have : ∑ x, P x y = 1 := by
      simp_rw [hsym _ y]
      exact hP.2 y
    rw [this, mul_one]
  · have := hy.mass hM
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ε ≤ (M.card : ℝ) / (Fintype.card X : ℝ) := this
      _ = _ := by ring

end

end QCertBench.MARKOV
