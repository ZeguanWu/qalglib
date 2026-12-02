import QCertBench.MARKOV.Statement

/-!
# MARKOV: the law of a trajectory

From the path law of `IsChain`:
* `evt_step_pow`: the Markov property over `s` steps, for events of the past that fix the present.
* `surv`, `surv_zero`, `surv_succ`: the mass of "no mark at `0, τ, …, kτ`, at `x` at time `kτ`" obeys
  the recursion of the chain with the marked states removed.
* `expectedHit_eq_tsum`: the expected hitting time is the sum of the survival probabilities.
-/

namespace QCertBench.MARKOV

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

universe u v

variable {X : Type u} [Fintype X] [DecidableEq X] {Ω : Type v} [MeasurableSpace Ω]
  {μ : Measure Ω} {Y : ℕ → Ω → X} {σ : X → ℝ} {P : Matrix X X ℝ}

/-- The event that the path up to time `t` is `x`. -/
def cyl (Y : ℕ → Ω → X) (t : ℕ) (x : Fin (t + 1) → X) : Set Ω :=
  {ω | ∀ i : Fin (t + 1), Y i ω = x i}

lemma measurableSet_cyl (h : IsChain μ Y σ P) (t : ℕ) (x : Fin (t + 1) → X) :
    MeasurableSet (cyl Y t x) := by
  have : cyl Y t x = ⋂ i : Fin (t + 1), {ω | Y i ω = x i} := by
    ext ω
    simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun i => h.measurable _ _

omit [Fintype X] [DecidableEq X] [MeasurableSpace Ω] in
lemma cyl_disjoint {t : ℕ} {x x' : Fin (t + 1) → X} (h : x ≠ x') :
    Disjoint (cyl Y t x) (cyl Y t x') := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact h (funext fun i => (h1 i).symm.trans (h2 i))

/-- A finite path as a path on `ℕ`, constant after time `t`. -/
def extend {t : ℕ} (x : Fin (t + 1) → X) : ℕ → X := fun i => x ⟨min i t, by omega⟩

omit [Fintype X] [DecidableEq X] in
lemma extend_apply {t : ℕ} (x : Fin (t + 1) → X) (i : Fin (t + 1)) : extend x i = x i := by
  simp only [extend]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- A property of paths that depends only on the times up to `t`. -/
def Dep (t : ℕ) (q : (ℕ → X) → Prop) : Prop :=
  ∀ y y', (∀ i ≤ t, y i = y' i) → (q y ↔ q y')

omit [Fintype X] [DecidableEq X] in
lemma Dep.mono {t t' : ℕ} {q : (ℕ → X) → Prop} (hq : Dep t q) (h : t ≤ t') : Dep t' q :=
  fun y y' hy => hq y y' fun i hi => hy i (hi.trans h)

omit [Fintype X] [DecidableEq X] in
lemma Dep.and_eval {t T : ℕ} {q : (ℕ → X) → Prop} (hq : Dep t q) (hT : T ≤ t) (x : X) :
    Dep t (fun y => q y ∧ y T = x) := by
  intro y y' hy
  show (q y ∧ y T = x) ↔ (q y' ∧ y' T = x)
  rw [hq y y' hy, hy T hT]

/-- The event of a property of paths. -/
def evt (Y : ℕ → Ω → X) (q : (ℕ → X) → Prop) : Set Ω := {ω | q (fun i => Y i ω)}

open Classical in
/-- The finite paths up to time `t` that satisfy `q`. -/
def pathsOf (t : ℕ) (q : (ℕ → X) → Prop) : Finset (Fin (t + 1) → X) :=
  Finset.univ.filter fun x => q (extend x)

omit [MeasurableSpace Ω] in
lemma evt_eq_biUnion {t : ℕ} {q : (ℕ → X) → Prop} (hq : Dep t q) :
    evt Y q = ⋃ x ∈ pathsOf t q, cyl Y t x := by
  ext ω
  simp only [evt, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, pathsOf, Finset.mem_filter,
    Finset.mem_univ, true_and, cyl]
  constructor
  · intro h
    refine ⟨fun i => Y i ω, ?_, fun _ => rfl⟩
    refine (hq _ _ fun i hi => ?_).1 h
    have := extend_apply (fun i : Fin (t + 1) => Y i ω) ⟨i, by omega⟩
    simpa using this.symm
  · rintro ⟨x, hx, hc⟩
    refine (hq _ _ fun i hi => ?_).1 hx
    have h1 := extend_apply x ⟨i, by omega⟩
    have h2 := hc ⟨i, by omega⟩
    simp only at h1 h2
    rw [h1, h2]

lemma measurableSet_evt (h : IsChain μ Y σ P) {t : ℕ} {q : (ℕ → X) → Prop} (hq : Dep t q) :
    MeasurableSet (evt Y q) := by
  rw [evt_eq_biUnion hq]
  exact Finset.measurableSet_biUnion _ fun x _ => measurableSet_cyl h t x

lemma real_evt [IsProbabilityMeasure μ] (h : IsChain μ Y σ P) {t : ℕ} {q : (ℕ → X) → Prop}
    (hq : Dep t q) : μ.real (evt Y q) = ∑ x ∈ pathsOf t q, μ.real (cyl Y t x) := by
  rw [evt_eq_biUnion hq]
  refine measureReal_biUnion_finset (fun a _ b _ hab => cyl_disjoint hab) fun x _ =>
    measurableSet_cyl h t x

/-- A finite path with one more state. -/
def snocPath {t : ℕ} (x : Fin (t + 1) → X) (z : X) : Fin (t + 2) → X :=
  fun i => if h : (i : ℕ) < t + 1 then x ⟨i, h⟩ else z

omit [Fintype X] [DecidableEq X] in
lemma snocPath_castSucc {t : ℕ} (x : Fin (t + 1) → X) (z : X) (i : Fin (t + 1)) :
    snocPath x z i.castSucc = x i :=
  dif_pos i.isLt

omit [Fintype X] [DecidableEq X] in
lemma snocPath_last {t : ℕ} (x : Fin (t + 1) → X) (z : X) :
    snocPath x z (Fin.last (t + 1)) = z := by
  simp [snocPath]

omit [Fintype X] [DecidableEq X] in
lemma snocPath_injective {t : ℕ} (z : X) : Function.Injective (snocPath (t := t) · z) := by
  intro x x' h
  funext i
  have := congrFun h i.castSucc
  simpa [snocPath_castSucc] using this

/-- One step of the path law. -/
lemma cyl_snoc_real (h : IsChain μ Y σ P) {t : ℕ} (x : Fin (t + 1) → X) (z : X) :
    μ.real (cyl Y (t + 1) (snocPath x z)) = μ.real (cyl Y t x) * P (x (Fin.last t)) z := by
  have h1 := h.law (t + 1) (snocPath x z)
  have h2 := h.law t x
  change μ.real (cyl Y (t + 1) (snocPath x z)) = _ at h1
  change μ.real (cyl Y t x) = _ at h2
  rw [h1, h2, Fin.prod_univ_castSucc]
  have e0 : snocPath x z 0 = x 0 := snocPath_castSucc x z 0
  have es : ∀ i : Fin t, snocPath x z i.castSucc.succ = x i.succ := by
    intro i
    rw [← Fin.castSucc_succ]
    exact snocPath_castSucc x z i.succ
  have ec : ∀ i : Fin t, snocPath x z i.castSucc.castSucc = x i.castSucc := fun i =>
    snocPath_castSucc x z i.castSucc
  have el : snocPath x z (Fin.last t).succ = z := by
    rw [Fin.succ_last]
    exact snocPath_last x z
  have el2 : snocPath x z (Fin.last t).castSucc = x (Fin.last t) := snocPath_castSucc x z _
  rw [e0, el, el2]
  simp_rw [es, ec]
  ring

/-- The Markov property, one step. -/
lemma evt_step [IsProbabilityMeasure μ] (h : IsChain μ Y σ P) {t : ℕ} {q : (ℕ → X) → Prop}
    (hq : Dep t q) {z : X} (hz : ∀ y, q y → y t = z) (y₁ : X) :
    μ.real (evt Y fun y => q y ∧ y (t + 1) = y₁) = μ.real (evt Y q) * P z y₁ := by
  classical
  have hset : (evt Y fun y => q y ∧ y (t + 1) = y₁)
      = ⋃ x ∈ pathsOf t q, cyl Y (t + 1) (snocPath x y₁) := by
    ext ω
    constructor
    · rintro ⟨hω, hl⟩
      have : ω ∈ evt Y q := hω
      rw [evt_eq_biUnion hq] at this
      simp only [Set.mem_iUnion, exists_prop] at this ⊢
      obtain ⟨x, hx, hc⟩ := this
      refine ⟨x, hx, fun i => ?_⟩
      induction i using Fin.lastCases with
      | last =>
        rw [snocPath_last]
        simpa using hl
      | cast i =>
        rw [snocPath_castSucc]
        simpa using hc i
    · intro hω
      simp only [Set.mem_iUnion, exists_prop] at hω
      obtain ⟨x, hx, hc⟩ := hω
      have hqω : ω ∈ evt Y q := by
        rw [evt_eq_biUnion hq]
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨x, hx, fun i => ?_⟩
        have := hc i.castSucc
        rw [snocPath_castSucc] at this
        simpa using this
      refine ⟨hqω, ?_⟩
      have := hc (Fin.last (t + 1))
      rw [snocPath_last] at this
      simpa using this
  rw [hset, measureReal_biUnion_finset, real_evt h hq, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [cyl_snoc_real h]
    have h1 : q (extend x) := by
      simpa [pathsOf] using hx
    have h2 := hz _ h1
    have h3 := extend_apply x (Fin.last t)
    simp only [Fin.val_last] at h3
    rw [← h3, h2]
  · intro a _ b _ hab
    exact cyl_disjoint fun e => hab (snocPath_injective y₁ e)
  · exact fun x _ => measurableSet_cyl h _ _

/-- Splitting an event by the state at time `T`. -/
lemma real_evt_partition [IsProbabilityMeasure μ] (h : IsChain μ Y σ P) {t : ℕ}
    {q : (ℕ → X) → Prop} (hq : Dep t q) (T : ℕ) :
    μ.real (evt Y q) = ∑ x, μ.real (evt Y fun y => q y ∧ y T = x) := by
  have hset : evt Y q = ⋃ x : X, evt Y fun y => q y ∧ y T = x := by
    ext ω
    simp [evt]
  rw [hset, measureReal_iUnion_fintype]
  · intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    exact hab (h1.symm.trans h2)
  · intro x
    exact measurableSet_evt h ((hq.mono (le_max_left t T)).and_eval (le_max_right t T) x)

/-- **The Markov property** over `s` steps, for an event of the past that fixes the present. -/
theorem evt_step_pow [IsProbabilityMeasure μ] (h : IsChain μ Y σ P) {t : ℕ} {q : (ℕ → X) → Prop}
    (hq : Dep t q) {z : X} (hz : ∀ y, q y → y t = z) (s : ℕ) (y₁ : X) :
    μ.real (evt Y fun y => q y ∧ y (t + s) = y₁) = μ.real (evt Y q) * (P ^ s) z y₁ := by
  induction s generalizing y₁ with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hzy : z = y₁
    · subst hzy
      simp only [if_true, mul_one, add_zero]
      congr 1
      ext ω
      exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hz _ h1⟩⟩
    · simp only [hzy, if_false, mul_zero, add_zero]
      have : (evt Y fun y => q y ∧ y t = y₁) = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        exact hzy ((hz _ h1).symm.trans h2)
      rw [this, measureReal_empty]
  | succ s ih =>
    have hdep : Dep (t + (s + 1)) fun y => q y ∧ y (t + (s + 1)) = y₁ :=
      (hq.mono (by omega)).and_eval le_rfl y₁
    rw [real_evt_partition h hdep (t + s), pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hq2 : Dep (t + s) fun y => q y ∧ y (t + s) = x :=
      (hq.mono (by omega)).and_eval le_rfl x
    have e := evt_step h hq2 (z := x) (fun y hy => hy.2) y₁
    have hset : (evt Y fun y => (q y ∧ y (t + (s + 1)) = y₁) ∧ y (t + s) = x)
        = evt Y fun y => (q y ∧ y (t + s) = x) ∧ y (t + s + 1) = y₁ := by
      ext ω
      simp only [evt, Set.mem_setOf_eq, add_assoc]
      tauto
    rw [hset, e, ih x]
    ring

/-! ## Survival -/

/-- No mark at the times `0, τ, …, kτ`. -/
def NotHit (M : Finset X) (τ k : ℕ) (y : ℕ → X) : Prop := ∀ j ≤ k, y (j * τ) ∉ M

omit [Fintype X] in
lemma depNotHit (M : Finset X) (τ k : ℕ) : Dep (k * τ) (NotHit M τ k) := by
  intro y y' hy
  have h : ∀ j ≤ k, y (j * τ) = y' (j * τ) := fun j hj => hy _ (Nat.mul_le_mul_right τ hj)
  simp only [NotHit]
  constructor
  · intro h1 j hj
    rw [← h j hj]
    exact h1 j hj
  · intro h1 j hj
    rw [h j hj]
    exact h1 j hj

/-- The mass of the event: no mark at `0, τ, …, kτ`, and at `x` at time `kτ`. -/
def surv (μ : Measure Ω) (Y : ℕ → Ω → X) (M : Finset X) (τ k : ℕ) (x : X) : ℝ :=
  μ.real (evt Y fun y => NotHit M τ k y ∧ y (k * τ) = x)

omit [Fintype X] [DecidableEq X] in
lemma surv_nonneg (M : Finset X) (τ k : ℕ) (x : X) : 0 ≤ surv μ Y M τ k x := measureReal_nonneg

omit [Fintype X] in
lemma surv_of_mem {M : Finset X} {x : X} (hx : x ∈ M) (τ k : ℕ) : surv μ Y M τ k x = 0 := by
  have : (evt Y fun y => NotHit M τ k y ∧ y (k * τ) = x) = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    apply h1 k le_rfl
    simp only at h2
    show Y (k * τ) ω ∈ M
    rw [h2]
    exact hx
  rw [surv, this, measureReal_empty]

/-- The start: `σ` with the marked states removed. -/
theorem surv_zero (h : IsChain μ Y σ P) (M : Finset X) (τ : ℕ) (x : X) :
    surv μ Y M τ 0 x = if x ∈ M then 0 else σ x := by
  split_ifs with hx
  · exact surv_of_mem hx τ 0
  have hset : (evt Y fun y => NotHit M τ 0 y ∧ y (0 * τ) = x) = cyl Y 0 fun _ => x := by
    ext ω
    simp only [evt, Set.mem_setOf_eq, cyl, NotHit, zero_mul, Nat.le_zero, forall_eq]
    constructor
    · rintro ⟨-, h2⟩ i
      rw [Fin.fin_one_eq_zero i]
      exact h2
    · intro h1
      have h2 := h1 0
      simp only [Fin.val_zero] at h2
      refine ⟨?_, h2⟩
      rw [h2]
      exact hx
  have h1 := h.law 0 fun _ => x
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
  rw [surv, hset]
  exact h1

/-- **The recursion:** one stride of the chain with the marked states removed. -/
theorem surv_succ [IsProbabilityMeasure μ] (h : IsChain μ Y σ P) (M : Finset X) (τ k : ℕ) (y₁ : X) :
    surv μ Y M τ (k + 1) y₁ = if y₁ ∈ M then 0 else ∑ x, surv μ Y M τ k x * (P ^ τ) x y₁ := by
  split_ifs with hy
  · exact surv_of_mem hy τ _
  have e : (k + 1) * τ = k * τ + τ := by ring
  have hdep := (depNotHit M τ k).mono (t' := k * τ + τ) (by omega)
  have hset : (evt Y fun y => NotHit M τ (k + 1) y ∧ y ((k + 1) * τ) = y₁)
      = evt Y fun y => NotHit M τ k y ∧ y (k * τ + τ) = y₁ := by
    ext ω
    simp only [evt, Set.mem_setOf_eq, e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun j hj => h1 j (by omega), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, h2⟩
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact h1 j (by omega)
      · have : j = k + 1 := by omega
        subst this
        rw [e]
        show Y (k * τ + τ) ω ∉ M
        rw [h2]
        exact hy
  rw [surv, hset, real_evt_partition h (hdep.and_eval le_rfl y₁) (k * τ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hq2 : Dep (k * τ) fun y => NotHit M τ k y ∧ y (k * τ) = x :=
    (depNotHit M τ k).and_eval le_rfl x
  have e2 := evt_step_pow h hq2 (z := x) (fun y hy => hy.2) τ y₁
  have hset2 : (evt Y fun y => (NotHit M τ k y ∧ y (k * τ + τ) = y₁) ∧ y (k * τ) = x)
      = evt Y fun y => (NotHit M τ k y ∧ y (k * τ) = x) ∧ y (k * τ + τ) = y₁ := by
    ext ω
    simp only [evt, Set.mem_setOf_eq]
    tauto
  rw [hset2, e2, surv]

/-- The probability of no mark at `0, τ, …, kτ` is the total survival mass. -/
theorem real_notHit [IsProbabilityMeasure μ] (h : IsChain μ Y σ P) (M : Finset X) (τ k : ℕ) :
    μ.real (evt Y (NotHit M τ k)) = ∑ x, surv μ Y M τ k x :=
  real_evt_partition h (depNotHit M τ k) (k * τ)

/-! ## The expected hitting time -/

omit [Fintype X] in
lemma lt_hitTime_iff (M : Finset X) (y : ℕ → X) (k : ℕ) :
    (k : ℕ∞) < hitTime M y ↔ NotHit M 1 k y := by
  constructor
  · intro h j hj hm
    have hm2 : y j ∈ M := by simpa using hm
    have : hitTime M y ≤ (j : ℕ∞) := iInf₂_le j hm2
    have h2 : (k : ℕ∞) < (j : ℕ∞) := lt_of_lt_of_le h this
    have h3 : k < j := by exact_mod_cast h2
    omega
  · intro h
    have : ((k + 1 : ℕ) : ℕ∞) ≤ hitTime M y := by
      refine le_iInf₂ fun t ht => ?_
      have : k + 1 ≤ t := by
        by_contra hlt
        exact h t (by omega) (by simpa using ht)
      exact_mod_cast this
    refine lt_of_lt_of_le ?_ this
    exact_mod_cast Nat.lt_succ_self k

/-- A number in `ℕ∞` counts the `k` below it. -/
lemma enat_eq_tsum (T : ℕ∞) : (T : ℝ≥0∞) = ∑' k : ℕ, if (k : ℕ∞) < T then 1 else 0 := by
  induction T using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top]
    have : ∀ k : ℕ, (if (k : ℕ∞) < ⊤ then (1 : ℝ≥0∞) else 0) = 1 := fun k => by
      simp [ENat.coe_lt_top]
    simp_rw [this]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe n =>
    rw [tsum_eq_sum (s := Finset.range n)]
    · have : ∀ k ∈ Finset.range n, (if ((k : ℕ∞) < (n : ℕ∞)) then (1 : ℝ≥0∞) else 0) = 1 := by
        intro k hk
        have : (k : ℕ∞) < (n : ℕ∞) := by exact_mod_cast Finset.mem_range.1 hk
        simp [this]
      rw [Finset.sum_congr rfl this]
      simp
    · intro k hk
      have : ¬ ((k : ℕ∞) < (n : ℕ∞)) := by
        intro h1
        exact hk (Finset.mem_range.2 (by exact_mod_cast h1))
      simp [this]

/-- **The expected hitting time is the sum of the survival probabilities.** -/
theorem expectedHit_eq_tsum [IsProbabilityMeasure μ] (h : IsChain μ Y σ P) (M : Finset X) :
    expectedHit μ Y M = ∑' k : ℕ, ENNReal.ofReal (μ.real (evt Y (NotHit M 1 k))) := by
  have hpt : ∀ ω, (hitTime M (fun t => Y t ω) : ℝ≥0∞)
      = ∑' k : ℕ, (evt Y (NotHit M 1 k)).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [enat_eq_tsum]
    refine tsum_congr fun k => ?_
    have hiff := lt_hitTime_iff M (fun t => Y t ω) k
    by_cases hk : NotHit M 1 k (fun t => Y t ω)
    · rw [if_pos (hiff.2 hk), Set.indicator_of_mem (show ω ∈ evt Y (NotHit M 1 k) from hk)]
    · rw [if_neg (mt hiff.1 hk), Set.indicator_of_notMem (show ω ∉ evt Y (NotHit M 1 k) from hk)]
  have hm : ∀ k, MeasurableSet (evt Y (NotHit M 1 k)) := fun k =>
    measurableSet_evt h (depNotHit M 1 k)
  rw [expectedHit, lintegral_congr hpt, lintegral_tsum fun k =>
    (measurable_const.indicator (hm k)).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_indicator (hm k), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, one_mul, ofReal_measureReal]

end

end QCertBench.MARKOV
