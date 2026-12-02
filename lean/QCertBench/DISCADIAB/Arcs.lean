import QCertBench.DISCADIAB.RayComplex
import QCertBench.DISCADIAB.Statement

/-!
# DISCADIAB: the arcs of Definition 2 and the two-ray integral of a resolvent pair

The two rays at angles `θ₁ < θ₂` cut the unit circle into the `P`-arc `[θ₁ + δ, θ₂ − δ]` and the
`Q`-arc `[θ₂ + δ, θ₁ + 2π − δ]`. For points `x, y` on these arcs, the sector integral (out along
`θ₁`, back along `θ₂`) of `1/((x − z)(y − z))` is `2πi (s(x) − s(y))/(x − y)`, with `s = 1` on the
`P`-arc and `0` on the `Q`-arc: the residue computation behind CAS22 (19), (38), (B2).
-/

namespace QCertBench.DISCADIAB

open MeasureTheory Set Filter Topology Complex

/-- `z` lies on the `P`-arc. -/
def OnPArc (θ₁ θ₂ δ : ℝ) (z : ℂ) : Prop :=
  ∃ φ ∈ Icc (θ₁ + δ) (θ₂ - δ), z = exp (φ * I)

/-- `z` lies on the `Q`-arc. -/
def OnQArc (θ₁ θ₂ δ : ℝ) (z : ℂ) : Prop :=
  ∃ φ ∈ Icc (θ₂ + δ) (θ₁ + 2 * Real.pi - δ), z = exp (φ * I)

/-- The indicator `s` of the `P`-arc. -/
noncomputable def sArc (θ₁ θ₂ δ : ℝ) (z : ℂ) : ℂ := by
  classical exact if OnPArc θ₁ θ₂ δ z then 1 else 0

theorem exp_eq_exp_real {φ ψ : ℝ} (h : exp (φ * I) = exp (ψ * I)) :
    ∃ n : ℤ, ψ = φ + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.symm
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- The two arcs are disjoint. -/
theorem not_onP_onQ {θ₁ θ₂ δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hP : OnPArc θ₁ θ₂ δ z)
    (hQ : OnQArc θ₁ θ₂ δ z) : False := by
  obtain ⟨φ, hφ, rfl⟩ := hP
  obtain ⟨ψ, hψ, h⟩ := hQ
  obtain ⟨n, hn⟩ := exp_eq_exp_real h
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < n * (2 * Real.pi) := by linarith [hφ.1, hφ.2, hψ.1, hψ.2]
  have h2 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hφ.1, hφ.2, hψ.1, hψ.2]
  have h3 : (0 : ℝ) < n := by nlinarith
  have h4 : (n : ℝ) < 1 := by nlinarith
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < (1 : ℤ) := by exact_mod_cast h4
  omega

theorem sArc_of_onQ {θ₁ θ₂ δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hQ : OnQArc θ₁ θ₂ δ z) :
    sArc θ₁ θ₂ δ z = 0 := by
  unfold sArc; rw [if_neg fun hP => not_onP_onQ hδ hP hQ]

theorem sArc_of_onP {θ₁ θ₂ δ : ℝ} {z : ℂ} (hP : OnPArc θ₁ θ₂ δ z) : sArc θ₁ θ₂ δ z = 1 := by
  unfold sArc; rw [if_pos hP]

/-- `Separates` puts every eigenvalue on an arc, the `σ_P` ones on the `P`-arc. -/
theorem Separates.onArc {ι : Type*} [Fintype ι] [DecidableEq ι] {θ₁ θ₂ δ : ℝ} {σP : Set ℂ}
    {W : Matrix ι ι ℂ} (h : Separates θ₁ θ₂ δ σP W) {z : ℂ} (hz : z ∈ spectrum ℂ W) :
    (z ∈ σP → OnPArc θ₁ θ₂ δ z) ∧ (z ∉ σP → OnQArc θ₁ θ₂ δ z) :=
  h.2.2 z hz

theorem Separates.delta_le {ι : Type*} [Fintype ι] [DecidableEq ι] {θ₁ θ₂ δ : ℝ} {σP : Set ℂ}
    {W : Matrix ι ι ℂ} (h : Separates θ₁ θ₂ δ σP W) : δ ≤ Real.pi / 2 := by
  have := h.1; have := h.2.1; linarith

/-- On `Separates`, the indicator of `σ_P` is the indicator of the `P`-arc. -/
theorem Separates.indicator_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {θ₁ θ₂ δ : ℝ}
    (hδ : 0 < δ) {σP : Set ℂ} {W : Matrix ι ι ℂ} (h : Separates θ₁ θ₂ δ σP W) {z : ℂ}
    (hz : z ∈ spectrum ℂ W) : σP.indicator (fun _ => (1 : ℂ)) z = sArc θ₁ θ₂ δ z := by
  by_cases hm : z ∈ σP
  · rw [Set.indicator_of_mem hm, sArc_of_onP ((h.onArc hz).1 hm)]
  · rw [Set.indicator_of_notMem hm, sArc_of_onQ hδ ((h.onArc hz).2 hm)]

/-! ### Angles to the rays -/

/-- A point at angle `φ` with `φ − θ ∈ [δ, 2π − δ]` is at angular distance `≥ δ` from the ray `θ`. -/
def AngleOK (θ δ φ : ℝ) : Prop := δ ≤ φ - θ ∧ φ - θ ≤ 2 * Real.pi - δ

theorem AngleOK.cos_le {θ δ φ : ℝ} (hδ : 0 ≤ δ) (h : AngleOK θ δ φ) :
    Real.cos (φ - θ) ≤ Real.cos δ :=
  cos_le_of_mem hδ h.1 h.2

/-- Every point of an arc is at angular distance `≥ δ` from both rays, with the representatives
`φ` (ray `θ₁`) and `φ + 2π s` (ray `θ₂`). -/
theorem arc_angles {θ₁ θ₂ δ : ℝ} (h12 : θ₁ + δ ≤ θ₂ - δ) (h21 : θ₂ + δ ≤ θ₁ + 2 * Real.pi - δ)
    (hδ : 0 < δ) {z : ℂ} (hz : OnPArc θ₁ θ₂ δ z ∨ OnQArc θ₁ θ₂ δ z) :
    ∃ φ : ℝ, z = exp (φ * I) ∧ AngleOK θ₁ δ φ ∧
      AngleOK θ₂ δ (φ + 2 * Real.pi * (sArc θ₁ θ₂ δ z).re) := by
  rcases hz with hP | hQ
  · obtain ⟨φ, hφ, rfl⟩ := hP
    refine ⟨φ, rfl, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_⟩
    rw [sArc_of_onP ⟨φ, hφ, rfl⟩]
    simp only [one_re, mul_one]
    exact ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  · obtain ⟨φ, hφ, rfl⟩ := hQ
    refine ⟨φ, rfl, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_⟩
    rw [sArc_of_onQ hδ ⟨φ, hφ, rfl⟩]
    simp only [zero_re, mul_zero, add_zero]
    exact ⟨by linarith [hφ.1], by linarith [hφ.2]⟩

/-! ### One ray -/

theorem norm_exp_sub_ray_ge {θ δ φ : ℝ} (hδ : 0 ≤ δ) (h : AngleOK θ δ φ) {r : ℝ} (hr : 0 ≤ r) :
    √(qd (Real.cos δ) (Real.sin δ) r) ≤ ‖exp (φ * I) - (r : ℂ) * exp (θ * I)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_exp_sub_ray]
  exact Real.sqrt_le_sqrt (qd_angle_le hr (h.cos_le hδ))

theorem qd_angle_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) (r : ℝ) :
    0 < qd (Real.cos δ) (Real.sin δ) r :=
  qd_pos _ (Real.sin_pos_of_pos_of_lt_pi h0 h1) r

theorem exp_sub_ray_ne {θ δ φ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) (h : AngleOK θ δ φ) {r : ℝ}
    (hr : 0 ≤ r) : exp (φ * I) - (r : ℂ) * exp (θ * I) ≠ 0 := by
  intro h0'
  have := norm_exp_sub_ray_ge h0.le h hr
  rw [h0', norm_zero] at this
  exact (Real.sqrt_pos.mpr (qd_angle_pos h0 h1 r)).not_ge this

/-- `-(e^{iφ} e^{-iθ}) = e^{i(φ − θ − π)}`. -/
theorem neg_exp_mul_exp (φ θ : ℝ) :
    -(exp (φ * I) * exp (-(θ * I))) = exp (((φ - θ - Real.pi : ℝ)) * I) := by
  rw [← exp_add, show ((φ - θ - Real.pi : ℝ) : ℂ) * I = (φ * I + -(θ * I)) + -(Real.pi * I) by
    push_cast; ring, exp_add (φ * I + -(θ * I)), exp_neg (Real.pi * I), exp_pi_mul_I]
  ring

theorem log_neg_exp_mul_exp {θ δ φ : ℝ} (h0 : 0 < δ) (h : AngleOK θ δ φ) :
    log (-(exp (φ * I) * exp (-(θ * I)))) = ((φ - θ - Real.pi : ℝ) : ℂ) * I := by
  rw [neg_exp_mul_exp, log_exp] <;> simp <;> linarith [h.1, h.2]

theorem neg_exp_mul_exp_mem {θ δ φ : ℝ} (h0 : 0 < δ) (h : AngleOK θ δ φ) :
    -(exp (φ * I) * exp (-(θ * I))) ∈ slitPlane := by
  rw [neg_exp_mul_exp, mem_slitPlane_iff]
  simp only [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  by_cases hs : Real.sin (φ - θ - Real.pi) = 0
  · left
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
    -- `φ − θ − π ∈ (−π, π)` forces `n = 0`
    have hπ := Real.pi_pos
    have e1 : (n : ℝ) * Real.pi < Real.pi := by linarith [h.2]
    have e2 : -Real.pi < (n : ℝ) * Real.pi := by linarith [h.1]
    have : (n : ℝ) < 1 := by nlinarith
    have : -1 < (n : ℝ) := by nlinarith
    have : n = 0 := by
      have a : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
      have b : -1 < n := by exact_mod_cast ‹-1 < (n : ℝ)›
      omega
    rw [← hn, this]; simp
  · right; exact hs

/-- The integrand `e^{iθ}/((x − re^{iθ})(y − re^{iθ}))` along one ray. -/
noncomputable def pairF (θ : ℝ) (x y : ℂ) (r : ℝ) : ℂ :=
  exp (θ * I) / ((x - r * exp (θ * I)) * (y - r * exp (θ * I)))

theorem continuousOn_pairF {θ δ φ ψ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) (hφ : AngleOK θ δ φ)
    (hψ : AngleOK θ δ ψ) : ContinuousOn (pairF θ (exp (φ * I)) (exp (ψ * I))) (Ici 0) := by
  unfold pairF
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun r hr => ?_
  exact mul_ne_zero (exp_sub_ray_ne h0 h1 hφ hr) (exp_sub_ray_ne h0 h1 hψ hr)

theorem norm_pairF_le {θ δ φ ψ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) (hφ : AngleOK θ δ φ)
    (hψ : AngleOK θ δ ψ) {r : ℝ} (hr : 0 ≤ r) :
    ‖pairF θ (exp (φ * I)) (exp (ψ * I)) r‖ ≤ 1 / qd (Real.cos δ) (Real.sin δ) r := by
  unfold pairF
  have hq := qd_angle_pos h0 h1 r
  have a := norm_exp_sub_ray_ge h0.le hφ hr
  have b := norm_exp_sub_ray_ge h0.le hψ hr
  have hs : 0 < √(qd (Real.cos δ) (Real.sin δ) r) := Real.sqrt_pos.mpr hq
  rw [norm_div, norm_mul, norm_exp_ofReal_mul_I]
  rw [div_le_div_iff₀ (mul_pos (lt_of_lt_of_le hs a) (lt_of_lt_of_le hs b)) hq, one_mul, one_mul]
  calc qd (Real.cos δ) (Real.sin δ) r =
        √(qd (Real.cos δ) (Real.sin δ) r) * √(qd (Real.cos δ) (Real.sin δ) r) :=
        (Real.mul_self_sqrt hq.le).symm
    _ ≤ _ := mul_le_mul a b hs.le (norm_nonneg _)

theorem integrableOn_pairF {θ δ φ ψ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) (hφ : AngleOK θ δ φ)
    (hψ : AngleOK θ δ ψ) : IntegrableOn (pairF θ (exp (φ * I)) (exp (ψ * I))) (Ioi 0) :=
  integrableOn_Ioi_of_le (continuousOn_pairF h0 h1 hφ hψ)
    (integrableOn_inv_qd _ (Real.sin_pos_of_pos_of_lt_pi h0 h1))
    fun r hr => norm_pairF_le h0 h1 hφ hψ (le_of_lt hr)

/-- One ray: `∫₀^∞ pairF = −1/x` if `x = y`, else `i(φ − ψ)/(y − x)`, with the representatives
`φ, ψ` of the angles in `[θ + δ, θ + 2π − δ]`. -/
theorem integral_pairF {θ δ φ ψ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) (hφ : AngleOK θ δ φ)
    (hψ : AngleOK θ δ ψ) :
    ∫ r in Ioi (0 : ℝ), pairF θ (exp (φ * I)) (exp (ψ * I)) r =
      if exp (φ * I) = exp (ψ * I) then -(1 / exp (φ * I))
      else ((φ - ψ : ℝ) : ℂ) * I / (exp (ψ * I) - exp (φ * I)) := by
  set E := exp (θ * I) with hE
  have hE0 : E ≠ 0 := exp_ne_zero _
  set a := exp (φ * I) * exp (-(θ * I))
  set b := exp (ψ * I) * exp (-(θ * I))
  have haE : a * E = exp (φ * I) := by
    simp only [a, hE, ← exp_add, neg_add_cancel_right]
  have hbE : b * E = exp (ψ * I) := by
    simp only [b, hE, ← exp_add, neg_add_cancel_right]
  have hint := integrableOn_pairF h0 h1 hφ hψ
  unfold pairF at hint ⊢
  rw [← hE, ← haE, ← hbE] at hint ⊢
  split_ifs with hxy
  · have hab : a = b := mul_right_cancel₀ hE0 hxy
    rw [← hab] at hint ⊢
    exact integral_pair_self hE0 (neg_exp_mul_exp_mem h0 hφ) hint
  · have hab : a ≠ b := fun e => hxy (by rw [e])
    have la : log (-a) = ((φ - θ - Real.pi : ℝ) : ℂ) * I := log_neg_exp_mul_exp h0 hφ
    have lb : log (-b) = ((ψ - θ - Real.pi : ℝ) : ℂ) * I := log_neg_exp_mul_exp h0 hψ
    rw [integral_pair hE0 (neg_exp_mul_exp_mem h0 hφ) (neg_exp_mul_exp_mem h0 hψ) hab hint,
      la, lb]
    push_cast; ring

/-! ### Two rays -/

/-- The sector integral of `1/((x − z)(y − z))`: out along `θ₁`, back along `θ₂`. -/
theorem sector_pairF {θ₁ θ₂ δ : ℝ} (h12 : θ₁ + δ ≤ θ₂ - δ)
    (h21 : θ₂ + δ ≤ θ₁ + 2 * Real.pi - δ) (hδ : 0 < δ) {x y : ℂ}
    (hx : OnPArc θ₁ θ₂ δ x ∨ OnQArc θ₁ θ₂ δ x) (hy : OnPArc θ₁ θ₂ δ y ∨ OnQArc θ₁ θ₂ δ y) :
    (∫ r in Ioi (0 : ℝ), pairF θ₁ x y r) - ∫ r in Ioi (0 : ℝ), pairF θ₂ x y r =
      2 * Real.pi * I * (sArc θ₁ θ₂ δ x - sArc θ₁ θ₂ δ y) / (x - y) := by
  have hδπ : δ < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨φ, rfl, hφ1, hφ2⟩ := arc_angles h12 h21 hδ hx
  obtain ⟨ψ, rfl, hψ1, hψ2⟩ := arc_angles h12 h21 hδ hy
  set sx := sArc θ₁ θ₂ δ (exp (φ * I))
  set sy := sArc θ₁ θ₂ δ (exp (ψ * I))
  have e2π : ∀ (t : ℝ) (s : ℂ), (s = 0 ∨ s = 1) →
      exp (((t + 2 * Real.pi * s.re : ℝ)) * I) = exp (t * I) := by
    intro t s hs
    rcases hs with rfl | rfl
    · simp
    · simp only [one_re, mul_one]
      rw [ofReal_add, add_mul, exp_add, show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by
        push_cast; ring, exp_two_pi_mul_I, mul_one]
  have hs01 : ∀ z, sArc θ₁ θ₂ δ z = 0 ∨ sArc θ₁ θ₂ δ z = 1 := by
    intro z; unfold sArc; split_ifs <;> simp
  have i1 := integral_pairF hδ hδπ hφ1 hψ1
  have i2 := integral_pairF hδ hδπ hφ2 hψ2
  rw [e2π φ sx (hs01 _), e2π ψ sy (hs01 _)] at i2
  rw [i1, i2]
  split_ifs with hxy
  · rw [hxy, sub_self, sub_self, div_zero]
  · have hne : exp (ψ * I) - exp (φ * I) ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hne' : exp (φ * I) - exp (ψ * I) ≠ 0 := sub_ne_zero.mpr hxy
    have hsx : (sx.re : ℂ) = sx := by rcases hs01 (exp (φ * I)) with h | h <;> simp [sx, h]
    have hsy : (sy.re : ℂ) = sy := by rcases hs01 (exp (ψ * I)) with h | h <;> simp [sy, h]
    rw [show exp (ψ * I) - exp (φ * I) = -(exp (φ * I) - exp (ψ * I)) by ring, div_neg, div_neg]
    push_cast
    rw [hsx, hsy]
    ring

end QCertBench.DISCADIAB
