import Mathlib

/-!
# TROTTER: order conditions and Taylor's theorem

Two facts about a smooth `f : ℝ → E` that CSTWZ's proof of Lemma 6 uses for
`f(t) = 𝒮(t) − e^{tH}`:
* **[25, Supplementary Lemma 1]** as CSTWZ use it: if `f(t) = O(t^{p+1})` as `t → 0`, then
  `f(0) = f'(0) = ⋯ = f^{(p)}(0) = 0` (`iteratedDeriv_eq_zero_of_isBigO`). CSTWZ cite it; it is
  proved here (AGENTS.md rule 4), from Mathlib's Taylor theorem with a little-o remainder and the
  fact that a polynomial that is `o(t^p)` at `0` has no terms of degree `≤ p`.
* **Taylor's theorem (19)**: if those derivatives vanish and `‖f^{(p+1)}‖ ≤ M` on `[0, t]`,
  then `‖f(t)‖ ≤ M t^{p+1}/p!` (`norm_le_of_iteratedDeriv_eq_zero`). CSTWZ's integral form gives
  `1/(p+1)!`; Mathlib's mean-value form gives `1/p!`, which only changes the constant.

The converse of the first fact (`isBigO_of_iteratedDeriv_eq_zero`) gives the order of the
Lie–Trotter formula.
-/

namespace QCertBench.TROTTER

open Filter Topology Asymptotics Set
open scoped ContDiff Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polynomial `∑_{k ≤ p} tᵏ cₖ` that is `o(tᵖ)` as `t → 0`, `t ≠ 0`, has all `cₖ = 0`. -/
theorem coeff_eq_zero_of_isLittleO :
    ∀ (p : ℕ) (c : ℕ → E),
      (fun t : ℝ => ∑ k ∈ Finset.range (p + 1), t ^ k • c k) =o[𝓝[≠] 0] (fun t : ℝ => t ^ p) →
      ∀ k ≤ p, c k = 0 := by
  intro p
  induction p with
  | zero =>
    intro c h k hk
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    simpa using h
  | succ q ih =>
    intro c h k hk
    set P : ℝ → E := fun t => ∑ k ∈ Finset.range (q + 1 + 1), t ^ k • c k with hP
    -- the constant term: `P → 0` and `P → c 0` along `𝓝[≠] 0`
    have hc0 : c 0 = 0 := by
      have hbig : (fun t : ℝ => t ^ (q + 1)) =O[𝓝[≠] 0] (fun _ : ℝ => (1 : ℝ)) := by
        exact (((continuous_pow (q + 1)).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds).isBigO_one ℝ
      have h1 : Tendsto P (𝓝[≠] 0) (𝓝 0) := (isLittleO_one_iff ℝ).1 (h.trans_isBigO hbig)
      have hcont : Continuous P := by
        simp only [hP]; fun_prop
      have h2 : Tendsto P (𝓝[≠] 0) (𝓝 (P 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hP0 : P 0 = c 0 := by
        simp only [hP]
        rw [Finset.sum_range_succ']
        simp
      rw [← hP0]
      exact tendsto_nhds_unique h2 h1
    rcases k with _ | k
    · exact hc0
    -- the rest: `P t = t • Q t` with `Q t = ∑_{k ≤ q} tᵏ c_{k+1}`, and `Q = o(t^q)`
    refine ih (fun k => c (k + 1)) ?_ k (by omega)
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [(isLittleO_iff.1 h) hε, self_mem_nhdsWithin] with t ht ht0
    have hPt : (∑ k ∈ Finset.range (q + 1 + 1), t ^ k • c k) =
        t • ∑ k ∈ Finset.range (q + 1), t ^ k • c (k + 1) := by
      rw [Finset.sum_range_succ', Finset.smul_sum]
      simp [hc0, pow_succ, mul_smul, mul_comm]
    have ht' : ‖t • ∑ k ∈ Finset.range (q + 1), t ^ k • c (k + 1)‖ ≤ ε * ‖t ^ (q + 1)‖ := by
      rw [← hPt]; exact ht
    rw [norm_smul, norm_pow] at ht'
    have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
    rw [norm_pow]
    have : ‖t‖ * ‖∑ k ∈ Finset.range (q + 1), t ^ k • c (k + 1)‖ ≤ ‖t‖ * (ε * ‖t‖ ^ q) := by
      calc _ ≤ ε * ‖t‖ ^ (q + 1) := ht'
        _ = ‖t‖ * (ε * ‖t‖ ^ q) := by ring
    exact le_of_mul_le_mul_left this htpos

/-- **CSTWZ's use of [25, Supplementary Lemma 1]**: if `f` is smooth and `f(t) = O(t^{p+1})` as
`t → 0`, then `f^{(k)}(0) = 0` for every `k ≤ p`. -/
theorem iteratedDeriv_eq_zero_of_isBigO {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {p : ℕ}
    (h : f =O[𝓝 0] fun t : ℝ => t ^ (p + 1)) : ∀ k ≤ p, iteratedDeriv k f 0 = 0 := by
  have hT := taylor_isLittleO_univ (f := f) (x₀ := 0) (n := p) (contDiff_infty.1 hf p)
  have hf' : f =o[𝓝 0] fun t : ℝ => t ^ p := h.trans_isLittleO (isLittleO_pow_pow (by omega))
  have hpoly : (fun t : ℝ => taylorWithinEval f p univ 0 t) =o[𝓝 0] fun t : ℝ => t ^ p := by
    have := hf'.sub (by simpa using hT)
    simpa using this
  have hpoly' : (fun t : ℝ => ∑ k ∈ Finset.range (p + 1),
      t ^ k • (((k ! : ℝ)⁻¹) • iteratedDeriv k f 0)) =o[𝓝[≠] 0] fun t : ℝ => t ^ p := by
    refine (hpoly.mono nhdsWithin_le_nhds).congr_left fun t => ?_
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_univ, sub_zero, mul_comm, mul_smul]
  intro k hk
  have hck := coeff_eq_zero_of_isLittleO p _ hpoly' k hk
  rwa [smul_eq_zero, or_iff_right (by positivity)] at hck

/-- **Taylor's theorem (19)**, as CSTWZ apply it: if `f^{(k)}(0) = 0` for `k ≤ p` and
`‖f^{(p+1)}‖ ≤ M` on `[0, t]`, then `‖f(t)‖ ≤ M t^{p+1}/p!`. -/
theorem norm_le_of_iteratedDeriv_eq_zero {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {p : ℕ}
    (h0 : ∀ k ≤ p, iteratedDeriv k f 0 = 0) {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ y ∈ Icc 0 t, ‖iteratedDeriv (p + 1) f y‖ ≤ M) :
    ‖f t‖ ≤ M * t ^ (p + 1) / p ! := by
  rcases ht.eq_or_lt with rfl | ht
  · have : f 0 = 0 := by simpa using h0 0 (Nat.zero_le p)
    simp [this]
  have hU : UniqueDiffOn ℝ (Icc 0 t) := uniqueDiffOn_Icc ht
  have hcd : ContDiffOn ℝ (p + 1) f (Icc 0 t) := by
    exact_mod_cast (contDiff_infty.1 hf (p + 1)).contDiffOn
  have hwithin : ∀ k : ℕ, ∀ y ∈ Icc 0 t,
      iteratedDerivWithin k f (Icc 0 t) y = iteratedDeriv k f y := fun k y hy =>
    iteratedDerivWithin_eq_iteratedDeriv hU (contDiff_infty.1 hf k).contDiffAt hy
  have hb := taylor_mean_remainder_bound (x := t) ht.le hcd (right_mem_Icc.2 ht.le)
    (fun y hy => (hwithin (p + 1) y hy).symm ▸ hM y hy)
  have hzero : taylorWithinEval f p (Icc 0 t) 0 t = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hwithin k 0 (left_mem_Icc.2 ht.le), h0 k (by simpa [Nat.lt_succ_iff] using hk),
      smul_zero]
  simpa [hzero] using hb

/-- The converse: if `f` is smooth and `f^{(k)}(0) = 0` for `k ≤ p`, then `f(t) = O(t^{p+1})` as
`t → 0` (Taylor's theorem on both sides of `0`). -/
theorem isBigO_of_iteratedDeriv_eq_zero {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {p : ℕ}
    (h0 : ∀ k ≤ p, iteratedDeriv k f 0 = 0) : f =O[𝓝 0] fun t : ℝ => t ^ (p + 1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hf.continuous_iteratedDeriv (p + 1) (by exact_mod_cast le_top)).continuousOn)
  -- the reflected function `g(s) = f(−s)` has the same vanishing derivatives
  set g : ℝ → E := fun s => f (-s) with hg
  have hgc : ContDiff ℝ ∞ g := hf.comp contDiff_neg
  have hg0 : ∀ k ≤ p, iteratedDeriv k g 0 = 0 := fun k hk => by
    rw [hg, iteratedDeriv_comp_neg, neg_zero, h0 k hk, smul_zero]
  refine IsBigO.of_bound (M / p !) ?_
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with t ht
  rw [norm_pow, Real.norm_eq_abs]
  rcases le_total 0 t with h | h
  · have := norm_le_of_iteratedDeriv_eq_zero hf h0 h
      (M := M) fun y hy => hM y ⟨by linarith [hy.1], hy.2.trans ht.2⟩
    rw [abs_of_nonneg h]
    calc _ ≤ M * t ^ (p + 1) / p ! := this
      _ = M / p ! * t ^ (p + 1) := by ring
  · have := norm_le_of_iteratedDeriv_eq_zero hgc hg0 (neg_nonneg.2 h)
      (M := M) fun y hy => by
        rw [hg, iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul]
        exact hM (-y) ⟨by linarith [hy.2, ht.1], by linarith [hy.1]⟩
    rw [abs_of_nonpos h]
    simp only [hg, neg_neg] at this
    calc _ ≤ M * (-t) ^ (p + 1) / p ! := this
      _ = M / p ! * (-t) ^ (p + 1) := by ring

end QCertBench.TROTTER
