import QCertBench.SSOPATH.Deriv

/-!
# SSOPATH: the bound (17), the natural parametrization and the path length (23)–(25)

Supp. p. 6 and p. 3 of SSO19, for any family `M` with `∂_s M(s) = −G`, `M(s)` invertible with
`‖M(s)⁻¹‖ ≤ 1/√Δ*(s)` on `[0, 1]`, `‖G‖ ≤ √2` and a unit `c`:
* `Qb_xdot`: Eq. (16) with the sign of (15) (issue SSO-6), from `P_x^⊥ x = 0`;
* `rateS_le`, `sqrt_two_mul_le`: Eq. (17), `‖P_x^⊥ ∂_s x‖ ≤ ‖P_x^⊥‖ ‖M(s)⁻¹‖ ‖G‖ ‖x‖ ≤ √2 ‖M(s)⁻¹‖ ≤ √(2/Δ*(s))`;
* `rateV_eq`: `‖P_x^⊥ ∂_v x(s(v))‖ = √(Δ*(s(v))/2) ‖P_x^⊥ ∂_s x‖`, hence `≤ 1` (Eq. (18));
* the path length: the change of variable `s = s(v)` (Mathlib's `intervalIntegral.integral_comp_mul_deriv'`) gives
  Eq. (23), the bound `≤ 1` gives Eq. (24), and SSOHAM's `v_b − v_a ≤ L*` gives Eq. (25);
* `tensor0`, `norm_Qb_tensor0`: `|0⟩ ⊗ ·` is a real isometry with `P^⊥_{|0⟩x}(|0⟩w) = |0⟩P_x^⊥ w` (p. 3);
* `pathFacts_of`: `PathFacts` for such a family;
* `PathFacts.integral_rateV_le`, `PathFacts.integral_step_le`: for item `SSOQLSP`, `∫_a^b ‖P_x^⊥ ∂_v x‖ ≤ b − a` on
  `[v_a, v_b]`, and `≤ δ` between consecutive grid points `v^j`, `v^{j+1}`.
-/

namespace QCertBench.SSOPATH

open Matrix Set QCertBench.CIRCUIT QCertBench.SSOHAM
open QCertBench.LTQLSP (Qb act_Qb)
open QCertBench.QLSP (solState)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ}

/-- `P_x^⊥ x = 0` for a unit `x`. -/
theorem act_Qb_self {x : State N} (hx : ‖x‖ = 1) : act (Qb x) x = 0 := by
  rw [act_Qb, inner_self_eq_norm_sq_to_K, hx]
  simp

/-- **Eq. (16)**, with the sign of Eq. (15): `P_x^⊥ ∂_s x = P_x^⊥ M(s)⁻¹G x` (issue SSO-6). -/
theorem Qb_xdot (M : ℝ → Op N) (G : Op N) (c : State N) (s : ℝ) (hx : ‖solState (M s) c‖ = 1) :
    act (Qb (solState (M s) c)) (xdot M G c s) =
      act (Qb (solState (M s) c)) (act (M s)⁻¹ (act G (solState (M s) c))) := by
  rw [xdot, map_add, ← Complex.coe_smul, map_smul, act_Qb_self hx, smul_zero, add_zero]

/-- **Eq. (17)**, first inequality: `‖P_x^⊥ ∂_s x‖ ≤ √2 ‖M(s)⁻¹‖` when `‖G‖ ≤ √2`. -/
theorem rateS_le (M : ℝ → Op N) (G : Op N) (c : State N) (s : ℝ) (hx : ‖solState (M s) c‖ = 1)
    (hG : ‖G‖ ≤ Real.sqrt 2) : rateS M G c s ≤ Real.sqrt 2 * ‖(M s)⁻¹‖ := by
  rw [rateS, Qb_xdot M G c s hx]
  have h1 := norm_act_le (Qb (solState (M s) c)) (act (M s)⁻¹ (act G (solState (M s) c)))
  have h2 := norm_act_le (M s)⁻¹ (act G (solState (M s) c))
  have h3 := norm_act_le G (solState (M s) c)
  have hQ := norm_Qb_le hx
  rw [hx, mul_one] at h3
  have hR := norm_nonneg (M s)⁻¹
  calc _ ≤ ‖Qb (solState (M s) c)‖ * ‖act (M s)⁻¹ (act G (solState (M s) c))‖ := h1
    _ ≤ 1 * (‖(M s)⁻¹‖ * Real.sqrt 2) := by
        refine mul_le_mul hQ ?_ (norm_nonneg _) zero_le_one
        exact h2.trans (mul_le_mul_of_nonneg_left (h3.trans hG) hR)
    _ = Real.sqrt 2 * ‖(M s)⁻¹‖ := by ring

/-- **Eq. (17)**, second inequality: `√2 ‖M(s)⁻¹‖ ≤ √(2/Δ*(s))` from `‖M(s)⁻¹‖ ≤ 1/√Δ*(s)`. -/
theorem sqrt_two_mul_le {κ s R : ℝ} (hκ : 0 < κ) (hR : R ≤ (Real.sqrt (gapStar κ s))⁻¹) :
    Real.sqrt 2 * R ≤ Real.sqrt (2 / gapStar κ s) := by
  rw [Real.sqrt_div zero_le_two, div_eq_mul_inv]
  have := gapStar_pos hκ s
  exact mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg 2)

/-- `‖P_x^⊥ ∂_v x(s(v))‖ = √(Δ*(s(v))/2) ‖P_x^⊥ ∂_s x(s(v))‖`. -/
theorem rateV_eq (κ : ℝ) (M : ℝ → Op N) (G : Op N) (c : State N) (v : ℝ) :
    rateV κ M G c v = Real.sqrt (gapStar κ (sNat κ v) / 2) * rateS M G c (sNat κ v) := by
  rw [rateV, rateS, xvel, ← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `√(g/2) √(2/g) = 1` for `g > 0`. -/
theorem sqrt_half_mul_sqrt {g : ℝ} (hg : 0 < g) : Real.sqrt (g / 2) * Real.sqrt (2 / g) = 1 := by
  rw [← Real.sqrt_mul (by positivity), show g / 2 * (2 / g) = 1 by field_simp, Real.sqrt_one]

/-! ### `|0⟩ ⊗ ·` -/

/-- `v ↦ |0⟩ ⊗ v` as a real continuous linear map. -/
def tensor0 (N : ℕ) : State N →L[ℝ] State (1 + N) :=
  LinearMap.mkContinuous
    { toFun := fun v => tensor (ket (0 : Qubits 1)) v
      map_add' := fun u v => ONEBITTELE.tensor_add_right _ u v
      map_smul' := fun r v => by
        rw [RingHom.id_apply, ← Complex.coe_smul, tensor_smul_right, Complex.coe_smul] }
    1 fun v => by
      show ‖tensor (ket (0 : Qubits 1)) v‖ ≤ 1 * ‖v‖
      rw [norm_tensor, norm_ket]

theorem tensor0_apply (v : State N) : tensor0 N v = tensor (ket (0 : Qubits 1)) v :=
  rfl

/-- `‖P^⊥_{|0⟩x}(|0⟩w)‖ = ‖P_x^⊥ w‖` (p. 3). -/
theorem norm_Qb_tensor0 (x w : State N) :
    ‖act (Qb (tensor (ket (0 : Qubits 1)) x)) (tensor (ket (0 : Qubits 1)) w)‖ = ‖act (Qb x) w‖ := by
  have hk : ⟪ket (0 : Qubits 1), ket (0 : Qubits 1)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ket]
    simp
  rw [act_Qb, act_Qb, QLSP.inner_tensor, hk, one_mul, ← tensor_smul_right, ← ONEBITTELE.tensor_sub_right,
    norm_tensor, norm_ket, one_mul]

/-- `s ↦ ‖P^⊥_{f(s)} w(s)‖` is continuous on a set where `f` and `w` are. -/
theorem continuousOn_norm_Qb {f w : ℝ → State N} {S : Set ℝ} (hf : ContinuousOn f S)
    (hw : ContinuousOn w S) : ContinuousOn (fun s => ‖act (Qb (f s)) (w s)‖) S := by
  have e : (fun s => ‖act (Qb (f s)) (w s)‖) = fun s => ‖w s - ⟪f s, w s⟫_ℂ • f s‖ :=
    funext fun s => by rw [act_Qb]
  rw [e]
  have h1 : ContinuousOn (fun s => ⟪f s, w s⟫_ℂ) S := ContinuousOn.inner (𝕜 := ℂ) hf hw
  have h2 : ContinuousOn (fun s => ⟪f s, w s⟫_ℂ • f s) S := h1.smul hf
  exact (hw.sub h2).norm

/-! ### `PathFacts` -/

/-- **The block's (1)–(4)** for a family `M` with `∂_s M(s) = −G` on `[0, 1]`, `M(s)` invertible with
`‖M(s)⁻¹‖ ≤ 1/√Δ*(s)`, `‖G‖ ≤ √2` and a unit `c`. -/
theorem pathFacts_of {κ : ℝ} {M : ℝ → Op N} {G : Op N} {c : State N} (hκ : 1 ≤ κ)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt M (-G) s) (hU : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (M s))
    (hinv : ∀ s ∈ Icc (0 : ℝ) 1, ‖(M s)⁻¹‖ ≤ (Real.sqrt (gapStar κ s))⁻¹)
    (hG : ‖G‖ ≤ Real.sqrt 2) (hc : ‖c‖ = 1) : PathFacts κ M G c := by
  have hκ0 : 0 < κ := by linarith
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    exact zero_ne_one hc
  obtain ⟨hsd, hsmono, hsa, hsb, hab, -, hLs, -⟩ := schedule κ hκ
  have hsI : MapsTo (sNat κ) (Icc (va κ) (vb κ)) (Icc 0 1) := fun v hv =>
    ⟨hsa ▸ hsmono.monotone hv.1, hsb ▸ hsmono.monotone hv.2⟩
  have hsc : Continuous (sNat κ) := continuous_iff_continuousAt.2 fun v => (hsd v).continuousAt
  have hf'c : Continuous fun v => Real.sqrt (gapStar κ (sNat κ v) / 2) := by
    unfold gapStar
    exact Real.continuous_sqrt.comp
      ((((continuous_const.sub hsc).pow 2).add ((hsc.div_const κ).pow 2)).div_const 2)
  -- (1): Eq. (15), and `‖x(s)‖ = 1`
  have hD : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => Real.log ‖act (M u)⁻¹ c‖) (-beta M G c s) s ∧
      HasDerivAt (fun u => solState (M u) c) (xdot M G c s) s := fun s hs =>
    hasDerivAt_xs (hd s hs) (hU s hs) hc0
  have hx1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖solState (M s) c‖ = 1 := fun s hs => norm_solState (hU s hs) hc0
  have hcont : ContinuousOn (xdot M G c) (Icc 0 1) := fun s hs =>
    (continuousAt_xdot (hd s hs) (hU s hs) hc0).continuousWithinAt
  have hxc : ContinuousOn (fun s => solState (M s) c) (Icc 0 1) := fun s hs =>
    (hD s hs).2.continuousAt.continuousWithinAt
  -- (2): Eq. (17)
  have h17 : ∀ s ∈ Icc (0 : ℝ) 1,
      rateS M G c s ≤ Real.sqrt 2 * ‖(M s)⁻¹‖ ∧
      Real.sqrt 2 * ‖(M s)⁻¹‖ ≤ Real.sqrt (2 / gapStar κ s) := fun s hs =>
    ⟨rateS_le M G c s (hx1 s hs) hG, sqrt_two_mul_le hκ0 (hinv s hs)⟩
  -- (3): the natural parametrization
  have hV : ∀ v ∈ Icc (va κ) (vb κ),
      HasDerivAt (fun w => solState (M (sNat κ w)) c) (xvel κ M G c v) v ∧
      rateV κ M G c v ≤ 1 := by
    intro v hv
    have hsv := hsI hv
    refine ⟨(hD _ hsv).2.scomp v (hsd v), ?_⟩
    rw [rateV_eq]
    have hle := ((h17 _ hsv).1.trans (h17 _ hsv).2)
    calc Real.sqrt (gapStar κ (sNat κ v) / 2) * rateS M G c (sNat κ v)
        ≤ Real.sqrt (gapStar κ (sNat κ v) / 2) * Real.sqrt (2 / gapStar κ (sNat κ v)) :=
          mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      _ = 1 := sqrt_half_mul_sqrt (gapStar_pos hκ0 _)
  have hcV : ContinuousOn (xvel κ M G c) (Icc (va κ) (vb κ)) :=
    hf'c.continuousOn.smul (hcont.comp hsc.continuousOn hsI)
  -- the path length
  have hcS : ContinuousOn (rateS M G c) (Icc 0 1) := continuousOn_norm_Qb hxc hcont
  have hcR : ContinuousOn (rateV κ M G c) (Icc (va κ) (vb κ)) := by
    rw [show rateV κ M G c = fun v => Real.sqrt (gapStar κ (sNat κ v) / 2) * rateS M G c (sNat κ v) from
      funext (rateV_eq κ M G c)]
    exact hf'c.continuousOn.mul (hcS.comp hsc.continuousOn hsI)
  have huI : uIcc (va κ) (vb κ) = Icc (va κ) (vb κ) := uIcc_of_le hab.le
  have hEq : pathLength M G c = ∫ v in va κ..vb κ, rateV κ M G c v := by
    have h := intervalIntegral.integral_comp_mul_deriv' (a := va κ) (b := vb κ) (f := sNat κ)
      (f' := fun v => Real.sqrt (gapStar κ (sNat κ v) / 2)) (g := rateS M G c)
      (fun v _ => hsd v) hf'c.continuousOn (by rw [huI]; exact hcS.mono hsI.image_subset)
    rw [hsa, hsb] at h
    rw [pathLength, ← h]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [rateV_eq, Function.comp_apply, mul_comm]
  have hle : (∫ v in va κ..vb κ, rateV κ M G c v) ≤ vb κ - va κ := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le (hcR.intervalIntegrable_of_Icc hab.le)
      ((continuousOn_const (c := (1 : ℝ))).intervalIntegrable_of_Icc hab.le) (fun v hv => (hV v hv).2)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  -- (4): `|0⟩|x(s)⟩`
  unfold PathFacts
  refine ⟨hD, hcont, fun s hs => Qb_xdot M G c s (hx1 s hs), h17, hV, hcV, hEq, hle, ?_, ?_, ?_, ?_⟩
  · rw [hEq]
    exact hle.trans hLs
  · intro s hs
    have h := (tensor0 N).hasFDerivAt.comp_hasDerivAt s (hD s hs).2
    simp only [Function.comp_def, tensor0_apply] at h
    exact ⟨h, norm_Qb_tensor0 _ _⟩
  · intro v hv
    have h := (tensor0 N).hasFDerivAt.comp_hasDerivAt v (hV v hv).1
    simp only [Function.comp_def, tensor0_apply] at h
    exact ⟨h, norm_Qb_tensor0 _ _⟩
  · have h := (tensor0 N).continuous.comp_continuousOn hcV
    simp only [Function.comp_def, tensor0_apply] at h
    exact h

/-! ### For item `SSOQLSP`: the integral between grid points -/

/-- `∫_a^b ‖P_x^⊥ ∂_v x(s(v))‖ dv ≤ b − a` for `v_a ≤ a ≤ b ≤ v_b`. -/
theorem PathFacts.integral_rateV_le {κ : ℝ} {M : ℝ → Op N} {G : Op N} {c : State N}
    (h : PathFacts κ M G c) {a b : ℝ} (hab : a ≤ b) (ha : va κ ≤ a) (hb : b ≤ vb κ) :
    (∫ v in a..b, rateV κ M G c v) ≤ b - a := by
  have hV := h.2.2.2.2.1
  have hcV := h.2.2.2.2.2.1
  have hsub : Icc a b ⊆ Icc (va κ) (vb κ) := Icc_subset_Icc ha hb
  have hxc : ContinuousOn (fun w => solState (M (sNat κ w)) c) (Icc a b) := fun v hv =>
    (hV v (hsub hv)).1.continuousAt.continuousWithinAt
  have hcR : ContinuousOn (rateV κ M G c) (Icc a b) := continuousOn_norm_Qb hxc (hcV.mono hsub)
  have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab (hcR.intervalIntegrable_of_Icc hab)
    ((continuousOn_const (c := (1 : ℝ))).intervalIntegrable_of_Icc hab) (fun v hv => (hV v (hsub hv)).2)
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1

/-- `∫_{v^j}^{v^{j+1}} ‖P_x^⊥ ∂_v x(s(v))‖ dv ≤ δ` for `j < q`, with SSOHAM's grid `v^j = v_a + jδ`,
`δ = (v_b − v_a)/q`, `q = ⌈4(L*)²/ε⌉`. -/
theorem PathFacts.integral_step_le {κ ε : ℝ} {M : ℝ → Op N} {G : Op N} {c : State N}
    (h : PathFacts κ M G c) (hκ : 1 ≤ κ) (hε : 0 < ε) {j : ℕ} (hj : j < qSteps κ ε) :
    (∫ v in vGrid κ ε j..vGrid κ ε (j + 1), rateV κ M G c v) ≤ delta κ ε := by
  obtain ⟨-, hδ, -, h0, hq, -, -, hmono, -⟩ := grid κ ε hκ hε
  have hstep : vGrid κ ε (j + 1) - vGrid κ ε j = delta κ ε := by
    unfold vGrid
    push_cast
    ring
  have ha : va κ ≤ vGrid κ ε j := h0 ▸ hmono.monotone (Nat.zero_le j)
  have hb : vGrid κ ε (j + 1) ≤ vb κ := hq ▸ hmono.monotone hj
  have hab : vGrid κ ε j ≤ vGrid κ ε (j + 1) := hmono.monotone (Nat.le_succ j)
  exact hstep ▸ h.integral_rateV_le hab ha hb

end

end QCertBench.SSOPATH
