import QCertBench.SSOTIME.Statement

/-!
# SSOTIME: the Riemann-sum steps (27)–(29) (Supp. p. 7; issue SSO-8)

Proves `riemannParts : RiemannParts` and `unimodalSum : UnimodalSum`, for a general function on a grid `a + jδ`.
* Left sums of an increasing function and right sums of a decreasing one are below the integral: Mathlib's
  `MonotoneOn.sum_le_integral` and `AntitoneOn.sum_le_integral` (unit step), rescaled to the step `δ` by
  `intervalIntegral.integral_comp_add_mul`.
* (27) and (28) split off the last, resp. the first, term.
* (29): `r = min(q, ⌊(m − a)/δ⌋)` is the last grid point at or before `m` (`r` may be `0` or `q`, where (27), resp.
  (28), is not used), then (27) on `[a, x_r]`, (28) on `[x_{r+1}, b]`, `f(x_r), f(x_{r+1}) ≤ f(m)`, and the two
  integrals are below `∫_a^b f` because `f ≥ 0` (`intervalIntegral.integral_mono_interval`).
-/

namespace QCertBench.SSOTIME

open MeasureTheory Set

noncomputable section

/-! ## Sums over `Icc` -/

theorem sum_Icc_add (g : ℕ → ℝ) (m n : ℕ) :
    ∑ j ∈ Finset.Icc m (m + n), g j = ∑ i ∈ Finset.range (n + 1), g (m + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m + (n + 1) = m + n + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ (n := n + 1)]
    rfl

theorem sum_Icc_split (g : ℕ → ℝ) {r q : ℕ} (hrq : r ≤ q) :
    ∑ j ∈ Finset.Icc 1 q, g j = ∑ j ∈ Finset.Icc 1 r, g j + ∑ j ∈ Finset.Icc (r + 1) q, g j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hrq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show r + (n + 1) = r + n + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    ring

/-! ## Rescaled sum–integral comparisons -/

/-- Left sums of an increasing function with step `δ`: `δ ∑_{i<n} f(x₀ + iδ) ≤ ∫_{x₀}^{x₀+nδ} f`. -/
theorem mono_sum_le (f : ℝ → ℝ) (x₀ δ : ℝ) (n : ℕ) (hδ : 0 < δ)
    (hf : MonotoneOn f (Icc x₀ (x₀ + n * δ))) :
    δ * ∑ i ∈ Finset.range n, f (x₀ + i * δ) ≤ ∫ x in x₀..x₀ + n * δ, f x := by
  have hg : MonotoneOn (fun y => f (x₀ + δ * y)) (Icc 0 (0 + (n : ℝ))) := by
    intro y hy z hz hyz
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> simp only [zero_add, mem_Icc] at hy hz <;> nlinarith
  have h := hg.sum_le_integral
  rw [intervalIntegral.integral_comp_add_mul _ hδ.ne', mul_zero, add_zero, zero_add] at h
  simp only [zero_add] at h
  have e : ∀ i : ℕ, x₀ + δ * (i : ℝ) = x₀ + i * δ := fun i => by ring
  simp only [e] at h
  rw [smul_eq_mul] at h
  calc δ * ∑ i ∈ Finset.range n, f (x₀ + i * δ) ≤ δ * (δ⁻¹ * ∫ x in x₀..x₀ + n * δ, f x) :=
        mul_le_mul_of_nonneg_left h hδ.le
    _ = ∫ x in x₀..x₀ + n * δ, f x := by field_simp

/-- Right sums of a decreasing function with step `δ`: `δ ∑_{i<n} f(x₀ + (i+1)δ) ≤ ∫_{x₀}^{x₀+nδ} f`. -/
theorem anti_sum_le (f : ℝ → ℝ) (x₀ δ : ℝ) (n : ℕ) (hδ : 0 < δ)
    (hf : AntitoneOn f (Icc x₀ (x₀ + n * δ))) :
    δ * ∑ i ∈ Finset.range n, f (x₀ + ((i + 1 : ℕ) : ℝ) * δ) ≤ ∫ x in x₀..x₀ + n * δ, f x := by
  have hg : AntitoneOn (fun y => f (x₀ + δ * y)) (Icc 0 (0 + (n : ℝ))) := by
    intro y hy z hz hyz
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> simp only [zero_add, mem_Icc] at hy hz <;> nlinarith
  have h := hg.sum_le_integral
  rw [intervalIntegral.integral_comp_add_mul _ hδ.ne', mul_zero, add_zero, zero_add] at h
  simp only [zero_add] at h
  have e : ∀ i : ℕ, x₀ + δ * ((i + 1 : ℕ) : ℝ) = x₀ + ((i + 1 : ℕ) : ℝ) * δ := fun i => by ring
  simp only [e] at h
  rw [show x₀ + δ * (n : ℝ) = x₀ + n * δ by ring, smul_eq_mul] at h
  calc δ * ∑ i ∈ Finset.range n, f (x₀ + ((i + 1 : ℕ) : ℝ) * δ)
        ≤ δ * (δ⁻¹ * ∫ x in x₀..x₀ + n * δ, f x) := mul_le_mul_of_nonneg_left h hδ.le
    _ = ∫ x in x₀..x₀ + n * δ, f x := by field_simp

/-! ## (27) and (28) -/

/-- **Eq. (27)**, general form. -/
theorem eq27 (f : ℝ → ℝ) (a δ : ℝ) (r : ℕ) (hδ : 0 < δ) (hr : 1 ≤ r)
    (hf : MonotoneOn f (Icc a (a + r * δ))) :
    δ * ∑ j ∈ Finset.Icc 1 r, f (a + j * δ) ≤
      (∫ x in a..(a + r * δ) - δ, f (x + δ)) + δ * f (a + r * δ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [sum_Icc_add, Finset.sum_range_succ, mul_add, intervalIntegral.integral_comp_add_right]
  have hm : MonotoneOn f (Icc (a + δ) (a + δ + n * δ)) := by
    refine hf.mono (Icc_subset_Icc (by linarith) (le_of_eq ?_))
    push_cast; ring
  have h := mono_sum_le f (a + δ) δ n hδ hm
  have e1 : ∀ i : ℕ, a + ((1 + i : ℕ) : ℝ) * δ = a + δ + i * δ := fun i => by push_cast; ring
  simp only [e1]
  rw [sub_add_cancel]
  linarith

/-- **Eq. (28)**, general form. -/
theorem eq28 (f : ℝ → ℝ) (a δ : ℝ) (r q : ℕ) (hδ : 0 < δ) (hrq : r + 1 ≤ q)
    (hf : AntitoneOn f (Icc (a + (r + 1 : ℕ) * δ) (a + q * δ))) :
    δ * ∑ j ∈ Finset.Icc (r + 1) q, f (a + j * δ) ≤
      δ * f (a + (r + 1 : ℕ) * δ) + ∫ x in (a + (r + 1 : ℕ) * δ)..(a + q * δ), f x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hrq
  rw [sum_Icc_add, Finset.sum_range_succ', mul_add, add_comm (δ * _) (δ * _)]
  have hq : a + ((r + 1 + n : ℕ) : ℝ) * δ = a + ((r + 1 : ℕ) : ℝ) * δ + n * δ := by push_cast; ring
  rw [hq] at hf ⊢
  have h := anti_sum_le f (a + ((r + 1 : ℕ) : ℝ) * δ) δ n hδ hf
  have e1 : ∀ i : ℕ, a + ((r + 1 + (i + 1) : ℕ) : ℝ) * δ = a + ((r + 1 : ℕ) : ℝ) * δ + ((i + 1 : ℕ) : ℝ) * δ :=
    fun i => by push_cast; ring
  simp only [e1, add_zero]
  linarith

/-- **`RiemannParts`**. -/
theorem riemannParts : RiemannParts := by
  intro f a δ r q hδ
  exact ⟨fun hr hf => eq27 f a δ r hδ hr hf, fun hrq hf => eq28 f a δ r q hδ hrq hf⟩

/-! ## (29) -/

/-- **`UnimodalSum`**: Eq. (29) for a general unimodal `f ≥ 0`. -/
theorem unimodalSum : UnimodalSum := by
  intro f a m b q hq hab hm hf0 hmono hanti
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set δ := (b - a) / q with hδdef
  have hδ : 0 < δ := div_pos (by linarith) hqR
  have hbq : a + (q : ℝ) * δ = b := by rw [hδdef]; field_simp; ring
  -- the last grid point at or before `m`
  set r := min q ⌊(m - a) / δ⌋₊ with hrdef
  have hrq : r ≤ q := min_le_left _ _
  have hrR : (r : ℝ) ≤ q := by exact_mod_cast hrq
  have hma : 0 ≤ (m - a) / δ := div_nonneg (by linarith [hm.1]) hδ.le
  have hxr : a + (r : ℝ) * δ ≤ m := by
    have h1 : (r : ℝ) ≤ (m - a) / δ :=
      le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le hma)
    have := mul_le_mul_of_nonneg_right h1 hδ.le
    rw [div_mul_cancel₀ _ hδ.ne'] at this
    linarith
  have hxr1 : r + 1 ≤ q → m < a + ((r + 1 : ℕ) : ℝ) * δ := by
    intro hr1
    have hreq : r = ⌊(m - a) / δ⌋₊ := by
      rcases min_choice q ⌊(m - a) / δ⌋₊ with h | h
      · rw [hrdef, h] at hr1; omega
      · rw [hrdef, h]
    have h1 : (m - a) / δ < (r : ℝ) + 1 := by rw [hreq]; exact Nat.lt_floor_add_one _
    have := (div_lt_iff₀ hδ).1 h1
    push_cast
    linarith
  -- integrability and nonnegativity of `f` on `[a, b]`
  have hfi : IntervalIntegrable f volume a b := by
    have h1 : IntervalIntegrable f volume a m :=
      MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hm.1])
    have h2 : IntervalIntegrable f volume m b :=
      AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hm.2])
    exact h1.trans h2
  have hf0ae : 0 ≤ᵐ[volume.restrict (Ioc a b)] f :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => hf0 x (Ioc_subset_Icc_self hx))
  have hfm0 : 0 ≤ f m := hf0 m hm
  set p := a + (r : ℝ) * δ with hpdef
  have hap : a ≤ p := by have := mul_nonneg (Nat.cast_nonneg r) hδ.le; linarith
  have hpb : p ≤ b := by rw [← hbq]; nlinarith
  -- the part up to `p`: `δ ∑_{j=1}^r f(x_j) ≤ ∫_a^p f + δ f(m)`
  have hA : δ * ∑ j ∈ Finset.Icc 1 r, f (a + j * δ) ≤ (∫ x in a..p, f x) + δ * f m := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · rw [hr0]
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero]
      have : (∫ x in a..p, f x) = 0 := by rw [hpdef, hr0]; simp
      rw [this]
      positivity
    · have hmono' : MonotoneOn f (Icc a (a + r * δ)) := hmono.mono (Icc_subset_Icc le_rfl hxr)
      have h27 := eq27 f a δ r hδ hr0 hmono'
      rw [intervalIntegral.integral_comp_add_right, sub_add_cancel] at h27
      have hI : (∫ x in a + δ..p, f x) ≤ ∫ x in a..p, f x := by
        have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
        have h2 : δ ≤ (r : ℝ) * δ := by nlinarith
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl ?_ (hfi.mono_set ?_)
        · exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hpb) hf0ae
        · rw [uIcc_of_le hap, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hpb
      have hfr : f (a + r * δ) ≤ f m :=
        hmono ⟨hap, hxr⟩ ⟨hm.1, le_rfl⟩ hxr
      have := mul_le_mul_of_nonneg_left hfr hδ.le
      linarith
  -- the part after `p`: `δ ∑_{j=r+1}^q f(x_j) ≤ ∫_p^b f + δ f(m)`
  have hB : δ * ∑ j ∈ Finset.Icc (r + 1) q, f (a + j * δ) ≤ (∫ x in p..b, f x) + δ * f m := by
    rcases Nat.lt_or_ge r q with hr1 | hr1
    · have hr1' : r + 1 ≤ q := hr1
      have hx1 := hxr1 hr1'
      have hx1b : a + ((r + 1 : ℕ) : ℝ) * δ ≤ b := by
        rw [← hbq]
        have : ((r + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hr1'
        nlinarith
      have hanti' : AntitoneOn f (Icc (a + ((r + 1 : ℕ) : ℝ) * δ) (a + q * δ)) :=
        hanti.mono (Icc_subset_Icc hx1.le (le_of_eq hbq))
      have h28 := eq28 f a δ r q hδ hr1' hanti'
      rw [hbq] at h28
      have hpx : p ≤ a + ((r + 1 : ℕ) : ℝ) * δ := by rw [hpdef]; push_cast; linarith
      have hI : (∫ x in (a + ((r + 1 : ℕ) : ℝ) * δ)..b, f x) ≤ ∫ x in p..b, f x := by
        refine intervalIntegral.integral_mono_interval hpx hx1b le_rfl ?_ (hfi.mono_set ?_)
        · exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hap le_rfl) hf0ae
        · rw [uIcc_of_le hpb, uIcc_of_le hab.le]; exact Icc_subset_Icc hap le_rfl
      have hfr : f (a + ((r + 1 : ℕ) : ℝ) * δ) ≤ f m :=
        hanti ⟨le_rfl, hm.2⟩ ⟨hx1.le, hx1b⟩ hx1.le
      have := mul_le_mul_of_nonneg_left hfr hδ.le
      linarith
    · have hrq' : r = q := le_antisymm hrq hr1
      rw [hrq', Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self q), Finset.sum_empty, mul_zero]
      have : (∫ x in p..b, f x) = 0 := by
        rw [hpdef, hrq', hbq, intervalIntegral.integral_same]
      rw [this]
      positivity
  -- together
  have hsplit := sum_Icc_split (fun j => f (a + j * δ)) hrq
  have hab' : (∫ x in a..p, f x) + (∫ x in p..b, f x) = ∫ x in a..b, f x :=
    intervalIntegral.integral_add_adjacent_intervals (hfi.mono_set (by
      rw [uIcc_of_le hap, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hpb))
      (hfi.mono_set (by rw [uIcc_of_le hpb, uIcc_of_le hab.le]; exact Icc_subset_Icc hap le_rfl))
  have htot : δ * ∑ j ∈ Finset.Icc 1 q, f (a + j * δ) ≤ (∫ x in a..b, f x) + 2 * δ * f m := by
    rw [hsplit, mul_add]
    linarith
  have key : ∑ j ∈ Finset.Icc 1 q, f (a + j * δ) ≤ δ⁻¹ * ((∫ x in a..b, f x) + 2 * δ * f m) := by
    rw [le_inv_mul_iff₀ hδ]
    exact htot
  calc ∑ j ∈ Finset.Icc 1 q, f (a + j * δ) ≤ δ⁻¹ * ((∫ x in a..b, f x) + 2 * δ * f m) := key
    _ = 1 / δ * (∫ x in a..b, f x) + 2 * f m := by field_simp

end

end QCertBench.SSOTIME
