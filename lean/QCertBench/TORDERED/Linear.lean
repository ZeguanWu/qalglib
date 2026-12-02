import Mathlib

/-!
# TORDERED: linear ODEs `x' = L(t) x` with continuous coefficients

The ODE facts the item's proofs use, for a continuous `L : ℝ → E →L[ℝ] E` on a complete normed
space `E` (Knapp, *Basic Real Analysis*, Thms 4.1, 4.2, 4.6(a); Teschl, *ODE and Dynamical
Systems*, Thm 3.9):
* **uniqueness** on every interval `[a, b]` (`eqOn_of_solWithin`), from Mathlib's Gronwall-based
  `ODE_solution_unique_of_mem_Icc_right` and `_left`, with the Lipschitz constant
  `sup_{[a, b]} ‖L‖`;
* **existence** on every interval `[a, b]` (`exists_solWithin`): Mathlib's Picard–Lindelöf theorem
  gives a solution on `[t₀ − δ, t₀ + δ] ∩ [a, b]` from any initial value, with one step length `δ`
  for all `t₀ ∈ [a, b]` (`exists_local`), because the equation is linear; finitely many steps are
  glued (`solWithin_glue`);
* **global existence** on `ℝ` (`exists_global`), by uniqueness on nested intervals.
-/

namespace QCertBench.TORDERED.Linear

open Set Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {L : ℝ → E →L[ℝ] E}

/-- `x` solves `x'(t) = L(t) x(t)` at every `t ∈ [a, b]`, derivatives within `[a, b]`. -/
def SolWithin (L : ℝ → E →L[ℝ] E) (a b : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt x (L t (x t)) (Icc a b) t

omit [CompleteSpace E] in
theorem SolWithin.mono {a b a' b' : ℝ} {x : ℝ → E} (hx : SolWithin L a b x)
    (h : Icc a' b' ⊆ Icc a b) : SolWithin L a' b' x :=
  fun t ht => (hx t (h ht)).mono h

omit [CompleteSpace E] in
theorem SolWithin.continuousOn {a b : ℝ} {x : ℝ → E} (hx : SolWithin L a b x) :
    ContinuousOn x (Icc a b) :=
  fun t ht => (hx t ht).continuousWithinAt

omit [CompleteSpace E] in
/-- A bound for `‖L‖` on a compact interval. -/
theorem exists_bound (hL : Continuous L) (a b : ℝ) : ∃ K : ℝ≥0, ∀ t ∈ Icc a b, ‖L t‖ ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hL.norm.continuousOn)
  refine ⟨Real.toNNReal C, fun t ht => ?_⟩
  have := hC t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
  exact this.trans (Real.le_coe_toNNReal C)

omit [CompleteSpace E] in
theorem lipschitzWith_of_norm_le {K : ℝ≥0} {t : ℝ} (h : ‖L t‖ ≤ K) : LipschitzWith K (L t) :=
  (L t).lipschitzWith.weaken (by exact_mod_cast h)

omit [CompleteSpace E] in
/-- **Uniqueness** on `[a, b]`: two solutions that agree at one `s ∈ [a, b]` agree on `[a, b]`. -/
theorem eqOn_of_solWithin (hL : Continuous L) {a b s : ℝ} (hs : s ∈ Icc a b) {x y : ℝ → E}
    (hx : SolWithin L a b x) (hy : SolWithin L a b y) (h : x s = y s) : EqOn x y (Icc a b) := by
  obtain ⟨K, hK⟩ := exists_bound hL a b
  have hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun z => L t z) (univ : Set E) :=
    fun t ht => (lipschitzWith_of_norm_le (hK t ht)).lipschitzOnWith
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  refine EqOn.union ?_ ?_
  · refine ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (K := K)
      (fun t ht => hlip t ⟨ht.1.le, ht.2.trans hs.2⟩)
      (hx.continuousOn.mono (Icc_subset_Icc_right hs.2)) ?_ (fun _ _ => trivial)
      (hy.continuousOn.mono (Icc_subset_Icc_right hs.2)) ?_ (fun _ _ => trivial) h
    · intro t ht
      have htab : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hs.2⟩
      exact (hx t htab).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right (ht.2.trans hs.2)))
    · intro t ht
      have htab : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hs.2⟩
      exact (hy t htab).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right (ht.2.trans hs.2)))
  · refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := K)
      (fun t ht => hlip t ⟨hs.1.trans ht.1, ht.2.le⟩)
      (hx.continuousOn.mono (Icc_subset_Icc_left hs.1)) ?_ (fun _ _ => trivial)
      (hy.continuousOn.mono (Icc_subset_Icc_left hs.1)) ?_ (fun _ _ => trivial) h
    · intro t ht
      have htab : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2.le⟩
      exact (hx t htab).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left (hs.1.trans ht.1)))
    · intro t ht
      have htab : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2.le⟩
      exact (hy t htab).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left (hs.1.trans ht.1)))

/-- The step length `δ(K) = 1 / (2K + 1)`. -/
noncomputable def step (K : ℝ≥0) : ℝ := 1 / (2 * K + 1)

theorem step_pos (K : ℝ≥0) : 0 < step K := by
  unfold step; positivity

/-- **Local existence with a uniform step.** If `‖L‖ ≤ K` on `[a, b]`, then from every
`t₀ ∈ [a, b]` and every initial value there is a solution on `[t₀ − δ, t₀ + δ] ∩ [a, b]`,
`δ = 1 / (2K + 1)` (Picard–Lindelöf on the ball of radius `‖x₀‖ + 1` about `x₀`). -/
theorem exists_local (hL : Continuous L) {a b : ℝ} {K : ℝ≥0} (hK : ∀ t ∈ Icc a b, ‖L t‖ ≤ K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧
      SolWithin L (max a (t₀ - step K)) (min b (t₀ + step K)) x := by
  set δ := step K
  have hδ : 0 < δ := step_pos K
  set tmin := max a (t₀ - δ)
  set tmax := min b (t₀ + δ)
  have hsub : Icc tmin tmax ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have ht₀' : t₀ ∈ Icc tmin tmax :=
    ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  set R : ℝ≥0 := ‖x₀‖₊ + 1
  set Lb : ℝ≥0 := K * (2 * ‖x₀‖₊ + 1)
  have hpl : IsPicardLindelof (fun t z => L t z) (⟨t₀, ht₀'⟩ : Icc tmin tmax) x₀ R 0 Lb K := by
    refine ⟨fun t ht => (lipschitzWith_of_norm_le (hK t (hsub ht))).lipschitzOnWith,
      fun z _ => (hL.clm_apply continuous_const).continuousOn, fun t ht z hz => ?_, ?_⟩
    · have hz' : ‖z‖ ≤ 2 * ‖x₀‖ + 1 := by
        have := norm_le_of_mem_closedBall hz
        simp only [R, NNReal.coe_add, coe_nnnorm, NNReal.coe_one] at this
        linarith [norm_nonneg x₀]
      calc ‖L t z‖ ≤ ‖L t‖ * ‖z‖ := (L t).le_opNorm z
        _ ≤ K * (2 * ‖x₀‖ + 1) :=
          mul_le_mul (hK t (hsub ht)) hz' (norm_nonneg _) K.coe_nonneg
        _ = Lb := by simp [Lb]
    · have hmax : max (tmax - t₀) (t₀ - tmin) ≤ δ :=
        max_le (by linarith [min_le_right b (t₀ + δ)]) (by linarith [le_max_right a (t₀ - δ)])
      have hLb : (Lb : ℝ) * δ ≤ R := by
        simp only [Lb, R, δ, step, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
          NNReal.coe_ofNat, coe_nnnorm]
        have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg x₀]
      calc (Lb : ℝ) * max (tmax - t₀) (t₀ - tmin) ≤ Lb * δ :=
            mul_le_mul_of_nonneg_left hmax Lb.coe_nonneg
        _ ≤ R := hLb
        _ = (R : ℝ) - ((0 : ℝ≥0) : ℝ) := by simp
  obtain ⟨x, hx0, hx⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self le_rfl)
  exact ⟨x, hx0, hx⟩

omit [CompleteSpace E] in
/-- **Gluing** two solutions on adjacent intervals that agree at the common point. -/
theorem solWithin_glue {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) {x y : ℝ → E}
    (hx : SolWithin L p q x) (hy : SolWithin L q r y) (h : x q = y q) :
    SolWithin L p r (fun t => if t ≤ q then x t else y t) := by
  intro t ht
  rw [← Icc_union_Icc_eq_Icc hpq hqr]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases htq : t ≤ q
    · have hd := hx t ⟨ht.1, htq⟩
      have heq : EqOn (fun t => if t ≤ q then x t else y t) x (Icc p q) :=
        fun u hu => by simp [hu.2]
      simpa [htq] using hd.congr heq (by simp [htq])
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [closure_Icc]; exact fun hm => htq hm.2)
  · by_cases htq : q ≤ t
    · have hd := hy t ⟨htq, ht.2⟩
      have heq : EqOn (fun t => if t ≤ q then x t else y t) y (Icc q r) := by
        intro u hu
        by_cases huq : u ≤ q
        · simp only [huq, ite_true]; rw [le_antisymm huq hu.1, h]
        · simp [huq]
      have hval : (if t ≤ q then x t else y t) = y t := heq ⟨htq, ht.2⟩
      simpa [hval] using hd.congr heq hval
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [closure_Icc]; exact fun hm => htq hm.1)

/-- **Existence** on `[a, b]` from any `s ∈ [a, b]` and any initial value. -/
theorem exists_solWithin (hL : Continuous L) {a b s : ℝ} (hs : s ∈ Icc a b) (x₀ : E) :
    ∃ x : ℝ → E, x s = x₀ ∧ SolWithin L a b x := by
  obtain ⟨K, hK⟩ := exists_bound hL a b
  set δ := step K
  have hδ : 0 < δ := step_pos K
  -- `P n`: a solution on `[s − (n+1)δ, s + (n+1)δ] ∩ [a, b]`.
  have key : ∀ n : ℕ, ∃ x : ℝ → E, x s = x₀ ∧
      SolWithin L (max a (s - (n + 1) * δ)) (min b (s + (n + 1) * δ)) x := by
    intro n
    induction n with
    | zero => simpa using exists_local hL hK hs x₀
    | succ n ih =>
      obtain ⟨x, hx0, hx⟩ := ih
      set l := max a (s - (n + 1) * δ)
      set r := min b (s + (n + 1) * δ)
      set l' := max a (s - ((n + 1 : ℕ) + 1) * δ)
      set r' := min b (s + ((n + 1 : ℕ) + 1) * δ)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hls : l ≤ s := max_le hs.1 (by nlinarith)
      have hsr : s ≤ r := le_min hs.2 (by nlinarith)
      have hl : l ∈ Icc a b := ⟨le_max_left _ _, hls.trans hs.2⟩
      have hr : r ∈ Icc a b := ⟨hs.1.trans hsr, min_le_left _ _⟩
      have hrr' : r ≤ r' := min_le_min le_rfl (by push_cast; nlinarith)
      have hl'l : l' ≤ l := max_le_max le_rfl (by push_cast; nlinarith)
      -- extend to the right
      obtain ⟨y, hy0, hy⟩ := exists_local hL hK hr (x r)
      have hy' : SolWithin L r r' y := hy.mono (Icc_subset_Icc (max_le hr.1 (by linarith))
        (le_min (min_le_left _ _) (by
          have : r' ≤ s + ((n + 1 : ℕ) + 1) * δ := min_le_right _ _
          have h2 : r' ≤ b := min_le_left _ _
          rcases min_choice b (s + (n + 1) * δ) with h | h
          · rw [show r = b from h]; linarith
          · rw [show r = s + (n + 1) * δ from h]; push_cast at this; linarith)))
      have hz := solWithin_glue (hls.trans hsr) hrr' hx hy' hy0.symm
      set z := fun t => if t ≤ r then x t else y t
      -- extend to the left
      obtain ⟨w, hw0, hw⟩ := exists_local hL hK hl (z l)
      have hw' : SolWithin L l' l w := hw.mono (Icc_subset_Icc
        (max_le (le_max_left _ _) (by
          have : s - ((n + 1 : ℕ) + 1) * δ ≤ l' := le_max_right _ _
          have h2 : a ≤ l' := le_max_left _ _
          rcases max_choice a (s - (n + 1) * δ) with h | h
          · rw [show l = a from h]; linarith
          · rw [show l = s - (n + 1) * δ from h]; push_cast at this; linarith))
        (le_min hl.2 (by linarith)))
      refine ⟨fun t => if t ≤ l then w t else z t, ?_,
        solWithin_glue hl'l (hls.trans (hsr.trans hrr')) hw' hz hw0⟩
      have hzs : z s = x₀ := by simp [z, hsr, hx0]
      by_cases hsl : s ≤ l
      · have : s = l := le_antisymm hsl hls
        simp only [hsl, ite_true]; rw [this, hw0, ← this, hzs]
      · simp [hsl, hzs]
  obtain ⟨x, hx0, hx⟩ := key ⌈(b - a) / δ⌉₊
  refine ⟨x, hx0, hx.mono (Icc_subset_Icc ?_ ?_)⟩
  · have h1 : (b - a) / δ ≤ ⌈(b - a) / δ⌉₊ := Nat.le_ceil _
    have h2 : b - a ≤ ⌈(b - a) / δ⌉₊ * δ := by rwa [div_le_iff₀ hδ] at h1
    exact max_le le_rfl (by nlinarith [hs.2])
  · have h1 : (b - a) / δ ≤ ⌈(b - a) / δ⌉₊ := Nat.le_ceil _
    have h2 : b - a ≤ ⌈(b - a) / δ⌉₊ * δ := by rwa [div_le_iff₀ hδ] at h1
    exact le_min le_rfl (by nlinarith [hs.1])

/-- **Global existence** on `ℝ` from any start time and any initial value. -/
theorem exists_global (hL : Continuous L) (s : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x s = x₀ ∧ ∀ t, HasDerivAt x (L t (x t)) t := by
  have hmem : ∀ n : ℕ, s ∈ Icc (s - (n + 1)) (s + (n + 1)) := fun n =>
    ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  choose X hX0 hX using fun n : ℕ => exists_solWithin hL (hmem n) x₀
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (X m) (X n) (Icc (s - (m + 1)) (s + (m + 1))) := by
    intro m n hmn
    have hsub : Icc (s - (m + 1)) (s + (m + 1)) ⊆ Icc (s - (n + 1)) (s + (n + 1)) := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact Icc_subset_Icc (by linarith) (by linarith)
    exact eqOn_of_solWithin hL (hmem m) (hX m) ((hX n).mono hsub) ((hX0 m).trans (hX0 n).symm)
  set N : ℝ → ℕ := fun t => ⌈|t - s|⌉₊
  have hN : ∀ t, t ∈ Icc (s - (N t + 1)) (s + (N t + 1)) := by
    intro t
    have h1 : |t - s| ≤ N t := Nat.le_ceil _
    constructor <;> linarith [neg_abs_le (t - s), le_abs_self (t - s)]
  -- `X m` and `X n` agree wherever both are defined
  have hpair : ∀ m n : ℕ, ∀ u, u ∈ Icc (s - (m + 1)) (s + (m + 1)) →
      u ∈ Icc (s - (n + 1)) (s + (n + 1)) → X m u = X n u := by
    intro m n u hum hun
    rcases le_total m n with h | h
    · exact hagree m n h hum
    · exact (hagree n m h hun).symm
  refine ⟨fun t => X (N t) t, ?_, fun t => ?_⟩
  · simp [N, hX0]
  · set m := N t
    have hint : Icc (s - (m + 1)) (s + (m + 1)) ∈ 𝓝 t := by
      have h1 : |t - s| ≤ m := Nat.le_ceil _
      exact Icc_mem_nhds (by linarith [neg_abs_le (t - s)]) (by linarith [le_abs_self (t - s)])
    have hd := (hX m t (hN t)).hasDerivAt hint
    have hev : (fun u => X (N u) u) =ᶠ[𝓝 t] X m :=
      Filter.mem_of_superset hint fun u hu => hpair (N u) m u (hN u) hu
    exact hd.congr_of_eventuallyEq hev

end QCertBench.TORDERED.Linear
