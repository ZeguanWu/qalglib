import QCertBench.QHDGLOBAL.Statement

/-!
# QHDGLOBAL: proof

Proofs of the claims in `Statement.lean`, by LHLW23's steps (`ITEM.md`, R9):
* Lemma 3: (B.47) from the definitions (B.45) (`I_smul_p_eq`, `x_eq`), hence
  `K̂ = −(ħω/4)(â₋ − â₊)²` and `V̂ = (ħω/4)(â₊ + â₋)²` (`kinetic_eq`, `potential_eq`); the matrix elements of
  `â_±â_±` between oscillator states (`inner_AA`, `inner_BB`, `inner_AB`, `inner_BA`);
* (B.29)–(B.31): `⟨u|u⟩ = 1` differentiated; `|c|²` and `c·e^{i∫𝒜}` have derivative 0
  (`const_of_hasDerivAt_zero`);
* (B.33) by expanding the inner product; (B.38) by Cauchy–Schwarz for `⟨x̂u, x̂w⟩` with Lemma 3;
* (B.40)–(B.41): `|c_m| ≤ 1`, `Σ_{m<N}(m + ½) = N²/2` and `(Σ√(m + ½))² ≤ N·Σ(m + ½)`; the limit by squeezing.
-/

namespace QCertBench.QHDGLOBAL

open Complex Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## Lemma 3 -/

section Oscillator

variable (x p : Module.End ℂ E) {ħ ω : ℝ}

theorem sqrt_two_hbar_omega_ne (hħ : 0 < ħ) (hω : 0 < ω) :
    ((Real.sqrt (2 * ħ * ω) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'

theorem sqrt_two_hbar_omega_sq (hħ : 0 < ħ) (hω : 0 < ω) :
    ((Real.sqrt (2 * ħ * ω) : ℝ) : ℂ) * ((Real.sqrt (2 * ħ * ω) : ℝ) : ℂ) = 2 * ħ * ω := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast; ring

/-- (B.47), the momentum: `ip̂ = (√(2ħω)/2)(â₋ − â₊)`. -/
theorem I_smul_p_eq (hħ : 0 < ħ) (hω : 0 < ω) :
    I • p = ((Real.sqrt (2 * ħ * ω) / 2 : ℝ) : ℂ) •
      (ladderDown x p ħ ω - ladderUp x p ħ ω) := by
  have hr := sqrt_two_hbar_omega_ne (ħ := ħ) (ω := ω) hħ hω
  have h1 : (I • p + (ω : ℂ) • x) - (-(I • p) + (ω : ℂ) • x) = (2 : ℂ) • (I • p) := by module
  rw [ladderDown, ladderUp, ← smul_sub, h1, smul_smul, smul_smul]
  have h2 : ((Real.sqrt (2 * ħ * ω) / 2 : ℝ) : ℂ) * (((Real.sqrt (2 * ħ * ω))⁻¹ : ℝ) : ℂ) * 2 = 1 := by
    push_cast; field_simp
  rw [h2, one_smul]

/-- (B.47), the position: `x̂ = (√(2ħω)/2ω)(â₊ + â₋)`. -/
theorem x_eq (hħ : 0 < ħ) (hω : 0 < ω) :
    x = ((Real.sqrt (2 * ħ * ω) / (2 * ω) : ℝ) : ℂ) • (ladderUp x p ħ ω + ladderDown x p ħ ω) := by
  have hr := sqrt_two_hbar_omega_ne (ħ := ħ) (ω := ω) hħ hω
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have h1 : (-(I • p) + (ω : ℂ) • x) + (I • p + (ω : ℂ) • x) = ((2 * ω : ℝ) : ℂ) • x := by
    push_cast; module
  rw [ladderUp, ladderDown, ← smul_add, h1, smul_smul, smul_smul]
  have h2 : ((Real.sqrt (2 * ħ * ω) / (2 * ω) : ℝ) : ℂ) *
      (((Real.sqrt (2 * ħ * ω))⁻¹ : ℝ) : ℂ) * ((2 * ω : ℝ) : ℂ) = 1 := by
    push_cast; field_simp
  rw [h2, one_smul]

/-- (B.48): `K̂ = p̂²/2 = −(ħω/4)(â₋ − â₊)²`. -/
theorem kinetic_eq (hħ : 0 < ħ) (hω : 0 < ω) :
    kinetic p = ((-(ħ * ω / 4) : ℝ) : ℂ) •
      ((ladderDown x p ħ ω - ladderUp x p ħ ω) * (ladderDown x p ħ ω - ladderUp x p ħ ω)) := by
  have hpp : p * p = -((I • p) * (I • p)) := by
    rw [smul_mul_smul_comm, I_mul_I, neg_one_smul, neg_neg]
  rw [kinetic, hpp, I_smul_p_eq x p hħ hω, smul_mul_smul_comm, smul_neg, smul_smul, ← neg_smul]
  congr 1
  have h := sqrt_two_hbar_omega_sq (ħ := ħ) (ω := ω) hħ hω
  push_cast
  linear_combination (-(1 : ℂ) / 8) * h

/-- (B.49): `V̂ = ω²x̂²/2 = (ħω/4)(â₊ + â₋)²`. -/
theorem potential_eq (hħ : 0 < ħ) (hω : 0 < ω) :
    potential x ω = ((ħ * ω / 4 : ℝ) : ℂ) •
      ((ladderUp x p ħ ω + ladderDown x p ħ ω) * (ladderUp x p ħ ω + ladderDown x p ħ ω)) := by
  have hx := x_eq x p hħ hω
  have hxx : x * x = (((Real.sqrt (2 * ħ * ω) / (2 * ω) : ℝ) : ℂ) *
      ((Real.sqrt (2 * ħ * ω) / (2 * ω) : ℝ) : ℂ)) •
        ((ladderUp x p ħ ω + ladderDown x p ħ ω) * (ladderUp x p ħ ω + ladderDown x p ħ ω)) := by
    rw [← smul_mul_smul_comm, ← hx]
  rw [potential, hxx, smul_smul]
  congr 1
  have h := sqrt_two_hbar_omega_sq (ħ := ħ) (ω := ω) hħ hω
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hk : ((Real.sqrt (2 * ħ * ω) / (2 * ω) : ℝ) : ℂ) * ((Real.sqrt (2 * ħ * ω) / (2 * ω) : ℝ) : ℂ) =
      (2 * ħ * ω) / ((2 * ω) * (2 * ω)) := by
    push_cast; rw [div_mul_div_comm, h]
  rw [hk]
  push_cast
  field_simp
  ring

variable {x p} {e : ℕ → E}

theorem inner_e (he : Orthonormal ℂ e) (i j : ℕ) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp he i j

theorem inner_AA (he : Orthonormal ℂ e) (hL : LadderFacts x p ħ ω e) (i j : ℕ) (hij : i ≠ j + 2) :
    ⟪e i, ladderUp x p ħ ω (ladderUp x p ħ ω (e j))⟫_ℂ = 0 := by
  obtain ⟨a, ha⟩ := hL.raise j
  obtain ⟨b, hb⟩ := hL.raise (j + 1)
  rw [ha, map_smul, hb, inner_smul_right, inner_smul_right, inner_e he]
  simp [hij]

theorem inner_BB (he : Orthonormal ℂ e) (hL : LadderFacts x p ħ ω e) (i j : ℕ) (hij : i + 2 ≠ j) :
    ⟪e i, ladderDown x p ħ ω (ladderDown x p ħ ω (e j))⟫_ℂ = 0 := by
  rcases j with _ | _ | j
  · rw [hL.lower_zero, map_zero, inner_zero_right]
  · obtain ⟨a, ha⟩ := hL.lower 0
    rw [ha, map_smul, hL.lower_zero, smul_zero, inner_zero_right]
  · obtain ⟨a, ha⟩ := hL.lower (j + 1)
    obtain ⟨b, hb⟩ := hL.lower j
    rw [ha, map_smul, hb, inner_smul_right, inner_smul_right, inner_e he]
    have : i ≠ j := by omega
    simp [this]

theorem inner_AB (he : Orthonormal ℂ e) (hL : LadderFacts x p ħ ω e) (i j : ℕ) :
    ⟪e i, ladderUp x p ħ ω (ladderDown x p ħ ω (e j))⟫_ℂ = if i = j then (j : ℂ) else 0 := by
  rw [hL.number, inner_smul_right, inner_e he]
  split_ifs <;> simp

theorem inner_BA (he : Orthonormal ℂ e) (hL : LadderFacts x p ħ ω e) (i j : ℕ) :
    ⟪e i, ladderDown x p ħ ω (ladderUp x p ħ ω (e j))⟫_ℂ = if i = j then (j : ℂ) + 1 else 0 := by
  rw [hL.number', inner_smul_right, inner_e he]
  split_ifs <;> simp

theorem inner_kinetic (hħ : 0 < ħ) (hω : 0 < ω) (i j : ℕ) :
    ⟪e i, kinetic p (e j)⟫_ℂ = ((-(ħ * ω / 4) : ℝ) : ℂ) *
      (⟪e i, ladderDown x p ħ ω (ladderDown x p ħ ω (e j))⟫_ℂ -
        ⟪e i, ladderDown x p ħ ω (ladderUp x p ħ ω (e j))⟫_ℂ -
        ⟪e i, ladderUp x p ħ ω (ladderDown x p ħ ω (e j))⟫_ℂ +
        ⟪e i, ladderUp x p ħ ω (ladderUp x p ħ ω (e j))⟫_ℂ) := by
  rw [kinetic_eq x p hħ hω, LinearMap.smul_apply, inner_smul_right, Module.End.mul_apply]
  simp only [LinearMap.sub_apply, map_sub, inner_sub_right]
  ring

theorem inner_potential (hħ : 0 < ħ) (hω : 0 < ω) (i j : ℕ) :
    ⟪e i, potential x ω (e j)⟫_ℂ = ((ħ * ω / 4 : ℝ) : ℂ) *
      (⟪e i, ladderUp x p ħ ω (ladderUp x p ħ ω (e j))⟫_ℂ +
        ⟪e i, ladderUp x p ħ ω (ladderDown x p ħ ω (e j))⟫_ℂ +
        ⟪e i, ladderDown x p ħ ω (ladderUp x p ħ ω (e j))⟫_ℂ +
        ⟪e i, ladderDown x p ħ ω (ladderDown x p ħ ω (e j))⟫_ℂ) := by
  rw [potential_eq x p hħ hω, LinearMap.smul_apply, inner_smul_right, Module.End.mul_apply]
  simp only [LinearMap.add_apply, map_add, inner_add_right]
  ring

end Oscillator

theorem lemma3 : Lemma3 := by
  intro E _ _ x p ħ ω e hħ hω he hL n
  have hn2 : n ≠ n + 2 := by omega
  have hn3 : n ≠ n + 1 + 2 := by omega
  have hn1 : n + 2 ≠ n + 1 := by omega
  have hn4 : n + 1 ≠ n + 2 := by omega
  have hn5 : n + 1 + 2 ≠ n := by omega
  have hne : n ≠ n + 1 := by omega
  have hne' : n + 1 ≠ n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_kinetic hħ hω, inner_BB he hL n n (by omega), inner_BA he hL, inner_AB he hL,
      inner_AA he hL n n hn2]
    simp only
    push_cast; ring
  · rw [inner_potential hħ hω, inner_BB he hL n n (by omega), inner_BA he hL, inner_AB he hL,
      inner_AA he hL n n hn2]
    simp only
    push_cast; ring
  · rw [inner_kinetic hħ hω, inner_BB he hL n (n + 1) (by omega), inner_BA he hL, inner_AB he hL,
      inner_AA he hL n (n + 1) hn3]
    simp
  · rw [inner_kinetic hħ hω, inner_BB he hL (n + 1) n (by omega), inner_BA he hL, inner_AB he hL,
      inner_AA he hL (n + 1) n hn4]
    simp
  · rw [inner_potential hħ hω, inner_BB he hL n (n + 1) (by omega), inner_BA he hL, inner_AB he hL,
      inner_AA he hL n (n + 1) hn3]
    simp
  · rw [inner_potential hħ hω, inner_BB he hL (n + 1) n (by omega), inner_BA he hL, inner_AB he hL,
      inner_AA he hL (n + 1) n hn4]
    simp

/-! ## (B.29)–(B.31) -/

/-- A function continuous on `[0, ∞)` with derivative `0` on `(0, ∞)` is constant there. -/
theorem const_of_hasDerivAt_zero {f : ℝ → ℂ} (hc : ContinuousOn f (Set.Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt f 0 t) : ∀ t, 0 ≤ t → f t = f 0 := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  have key : ∀ a, 0 < a → a ≤ t → f t = f a := fun a ha hat =>
    constant_of_has_deriv_right_zero (hc.mono fun s hs => le_trans ha.le hs.1)
      (fun s hs => (hd s (lt_of_lt_of_le ha hs.1)).hasDerivWithinAt) t ⟨hat, le_rfl⟩
  have h1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    ((hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
  have h2 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with a ha using key a ha.1 ha.2.le
  exact tendsto_nhds_unique h2 h1

theorem eqB29to31 : EqB29to31 := by
  intro E _ _ u u' c hu hd hc hcd
  -- (B.29)
  have h29 : ∀ t, 0 < t → (⟪u t, u' t⟫_ℂ).re = 0 := by
    intro t ht
    have hD := (hd t ht).inner ℂ (hd t ht)
    have hconst : (fun s => ⟪u s, u s⟫_ℂ) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hu s (le_of_lt hs)
    have h0 := (hD.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const t (1 : ℂ))
    have h2 : (⟪u t, u' t⟫_ℂ + ⟪u' t, u t⟫_ℂ).re = 2 * (⟪u t, u' t⟫_ℂ).re := by
      rw [← inner_conj_symm (u t) (u' t), Complex.add_re, Complex.conj_re]; ring
    rw [h0] at h2
    simp only [Complex.zero_re] at h2
    linarith
  have hw : ∀ t, 0 < t → ⟪u t, u' t⟫_ℂ = I * ((⟪u t, u' t⟫_ℂ).im : ℂ) := by
    intro t ht
    apply Complex.ext <;> simp [h29 t ht]
  -- |c| constant
  have hsq : ∀ t, 0 ≤ t → star (c t) * c t = star (c 0) * c 0 := by
    refine const_of_hasDerivAt_zero (f := fun t => star (c t) * c t) ?_ ?_
    · exact (continuous_star.comp_continuousOn hc).mul hc
    · intro t ht
      have h := ((hcd t ht).star).mul (hcd t ht)
      convert h using 1
      rw [hw t ht]
      simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]
      ring
  refine ⟨h29, fun t ht => ?_, fun hA t ht => ?_⟩
  · have h := hsq t ht
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_inj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  · -- (B.30)–(B.31): `c·e^{i∫𝒜}` has derivative 0
    set A : ℝ → ℝ := fun s => (⟪u s, u' s⟫_ℂ).im with hAdef
    set P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, A s with hPdef
    have hAi : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable A MeasureTheory.volume a b := fun a b ha hb =>
      (hA.mono fun s hs => by
        rcases le_total a b with h | h
        · rw [Set.uIcc_of_le h] at hs; exact le_trans ha hs.1
        · rw [Set.uIcc_of_ge h] at hs; exact le_trans hb hs.1).intervalIntegrable
    have hPd : ∀ t, 0 < t → HasDerivAt P (A t) t := fun t ht =>
      intervalIntegral.integral_hasDerivAt_right (hAi 0 t le_rfl ht.le)
        ((hA.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
        (hA.continuousAt (Ici_mem_nhds ht))
    have hPc : ContinuousOn P (Set.Ici 0) := by
      intro t ht
      have ht' : (0 : ℝ) ≤ t := ht
      have h1 : ContinuousOn P (Set.uIcc 0 (t + 1)) :=
        intervalIntegral.continuousOn_primitive_interval' (hAi 0 (t + 1) le_rfl (by linarith))
          Set.left_mem_uIcc
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] at h1
      refine (h1 t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin ?_
      rw [← Set.Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    set G : ℝ → ℂ := fun t => c t * Complex.exp (I * (P t : ℂ)) with hGdef
    have hG : ∀ t, 0 ≤ t → G t = G 0 := by
      refine const_of_hasDerivAt_zero ?_ ?_
      · exact hc.mul (Complex.continuous_exp.comp_continuousOn
          ((continuous_const.mul Complex.continuous_ofReal).comp_continuousOn hPc))
      · intro s hs
        have hE := ((hPd s hs).ofReal_comp.const_mul I).cexp
        have h := (hcd s hs).mul hE
        convert h using 1
        rw [hw s hs]
        ring
    have hG0 : G 0 = c 0 := by simp [hGdef, hPdef]
    have h := hG t ht
    rw [hG0] at h
    simp only [hGdef] at h
    have hexp : Complex.exp (I * (P t : ℂ)) * Complex.exp (-I * (P t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    calc c t = c t * Complex.exp (I * (P t : ℂ)) * Complex.exp (-I * (P t : ℂ)) := by
          rw [mul_assoc, hexp, mul_one]
      _ = c 0 * Complex.exp (-I * ∫ s in (0 : ℝ)..t, (⟪u s, u' s⟫_ℂ).im) := by
          rw [h]

/-! ## (B.33), (B.38), (B.40)–(B.41) -/

theorem eqB33 : EqB33 := by
  intro E _ _ F N c v
  have hexp : ⟪superpos N c v, F (superpos N c v)⟫_ℂ =
      ∑ m ∈ range N, ∑ n ∈ range N, conj (c m) * c n * ⟪v m, F (v n)⟫_ℂ := by
    rw [superpos, sum_inner]
    refine sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, map_sum, inner_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_smul, inner_smul_right]
    ring
  rw [hexp, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [← add_sum_erase _ _ hm, Complex.normSq_eq_conj_mul_self]

theorem eqB38 : EqB38 := by
  intro E _ _ x p ħ ω e hħ hω he hL hx m n
  have hV : ∀ i j, ⟪e i, potential x ω (e j)⟫_ℂ =
      ((ω ^ 2 / 2 : ℝ) : ℂ) * ⟪x (e i), x (e j)⟫_ℂ := by
    intro i j
    rw [potential, LinearMap.smul_apply, Module.End.mul_apply, inner_smul_right, hx]
  have hdiag : ∀ i : ℕ, ‖x (e i)‖ ^ 2 = ħ / ω * (i + 1 / 2) := by
    intro i
    have h1 := (lemma3 E x p ħ ω e hħ hω he hL i).2.1
    rw [hV, inner_self_eq_norm_sq_to_K] at h1
    have h1' : ω ^ 2 / 2 * ‖x (e i)‖ ^ 2 = ħ * ω / 2 * (i + 1 / 2) := by
      apply Complex.ofReal_injective
      push_cast at h1 ⊢
      exact h1
    have hωne : ω ≠ 0 := hω.ne'
    have h2 : ‖x (e i)‖ ^ 2 = (ħ * ω / 2 * (i + 1 / 2)) / (ω ^ 2 / 2) := by
      rw [← h1']; field_simp
    rw [h2]; field_simp
  rw [hV, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ω ^ 2 / 2 * ‖⟪x (e m), x (e n)⟫_ℂ‖ ≤ ω ^ 2 / 2 * (‖x (e m)‖ * ‖x (e n)‖) := by
        gcongr; exact norm_inner_le_norm _ _
    _ = ħ * ω / 2 * Real.sqrt ((m + 1 / 2) * (n + 1 / 2)) := by
        rw [← Real.sqrt_sq (norm_nonneg (x (e m))), ← Real.sqrt_sq (norm_nonneg (x (e n))), hdiag,
          hdiag, ← Real.sqrt_mul (by positivity),
          show ħ / ω * ((m : ℝ) + 1 / 2) * (ħ / ω * ((n : ℝ) + 1 / 2)) =
            (ħ / ω) ^ 2 * (((m : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 2)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        field_simp

theorem sum_half (N : ℕ) : ∑ m ∈ range N, ((m : ℝ) + 1 / 2) = (N : ℝ) ^ 2 / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_offdiag_le (N : ℕ) :
    ∑ m ∈ range N, ∑ n ∈ (range N).erase m, Real.sqrt (((m : ℝ) + 1 / 2) * (n + 1 / 2)) ≤
      (N : ℝ) ^ 3 / 2 - (N : ℝ) ^ 2 / 2 := by
  have hsplit : ∀ m ∈ range N,
      ∑ n ∈ (range N).erase m, Real.sqrt (((m : ℝ) + 1 / 2) * (n + 1 / 2)) =
        Real.sqrt ((m : ℝ) + 1 / 2) * ∑ n ∈ range N, Real.sqrt ((n : ℝ) + 1 / 2) -
          ((m : ℝ) + 1 / 2) := by
    intro m hm
    rw [← add_sum_erase _ _ hm, mul_add, Finset.mul_sum]
    have hmm : Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) = (m : ℝ) + 1 / 2 :=
      Real.mul_self_sqrt (by positivity)
    rw [hmm, add_sub_cancel_left]
    exact sum_congr rfl fun n _ => Real.sqrt_mul (by positivity) _
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← Finset.sum_mul, sum_half]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun n => Real.sqrt ((n : ℝ) + 1 / 2))
  simp only [card_range] at hcs
  have hsq : ∑ n ∈ range N, Real.sqrt ((n : ℝ) + 1 / 2) ^ 2 = (N : ℝ) ^ 2 / 2 := by
    rw [← sum_half]; exact sum_congr rfl fun n _ => Real.sq_sqrt (by positivity)
  rw [hsq] at hcs
  nlinarith [hcs]

theorem eqB41 : EqB41 := by
  intro E _ _ x p F φ χ κ e v N c hκ he hL hx hv hΨ hF
  have hħ : 0 < hbarOf φ := Real.exp_pos _
  have hω : 0 < omegaOf χ κ := Real.sqrt_pos.mpr (by positivity)
  set lam := 1 / 2 * Real.sqrt (Real.exp (φ - χ) * κ) with hlamdef
  have hlam0 : 0 ≤ lam := by positivity
  have hlam : Real.exp (-χ) * (hbarOf φ * omegaOf χ κ / 2) = lam := by
    have h1 : (Real.exp (-χ) * Real.exp (φ / 2)) ^ 2 * Real.exp χ = Real.exp (φ - χ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hlamdef, ← h1, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      hbarOf, omegaOf]
    ring
  -- the matrix elements
  have hd : ∀ m < N, ⟪v m, F (v m)⟫_ℂ = ((lam * ((m : ℝ) + 1 / 2) : ℝ) : ℂ) := by
    intro m hm
    rw [hF m hm m hm, (lemma3 E x p _ _ e hħ hω he hL m).2.1, ← hlam]
    push_cast; ring
  have ho : ∀ m < N, ∀ n < N,
      ‖⟪v m, F (v n)⟫_ℂ‖ ≤ lam * Real.sqrt (((m : ℝ) + 1 / 2) * (n + 1 / 2)) := by
    intro m hm n hn
    rw [hF m hm n hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← hlam,
      mul_assoc]
    gcongr
    exact eqB38 E x p _ _ e hħ hω he hL hx m n
  -- the coefficients
  have hnorm : ∑ m ∈ range N, Complex.normSq (c m) = 1 := by
    have h := eqB33 E 1 N c v
    simp only [Module.End.one_apply] at h
    have h0 : ∀ m ∈ range N, ∑ n ∈ (range N).erase m, conj (c m) * c n * ⟪v m, v n⟫_ℂ = 0 := by
      intro m _
      exact sum_eq_zero fun n hn => by
        rw [orthonormal_iff_ite.mp hv, ite_eq_right (Finset.ne_of_mem_erase hn).symm, mul_zero]
    rw [sum_congr rfl h0, sum_const_zero, add_zero] at h
    have h1 : ∀ m, ⟪v m, v m⟫_ℂ = 1 := fun m => by rw [orthonormal_iff_ite.mp hv, ite_eq_left rfl]
    simp only [h1, mul_one] at h
    rw [inner_self_eq_norm_sq_to_K, hΨ] at h
    have h2 : ((∑ m ∈ range N, Complex.normSq (c m) : ℝ) : ℂ) = 1 := by
      push_cast; rw [← h]; norm_num
    exact_mod_cast h2
  have hc1 : ∀ m ∈ range N, Complex.normSq (c m) ≤ 1 := fun m hm =>
    hnorm ▸ single_le_sum (fun i _ => Complex.normSq_nonneg (c i)) hm
  have hc1' : ∀ m ∈ range N, ‖c m‖ ≤ 1 := by
    intro m hm
    have h1 := hc1 m hm
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (c m)]
  -- (B.40)
  have h40 : ‖⟪superpos N c v, F (superpos N c v)⟫_ℂ‖ ≤
      lam * (∑ m ∈ range N, ((m : ℝ) + 1 / 2) +
        ∑ m ∈ range N, ∑ n ∈ (range N).erase m, Real.sqrt (((m : ℝ) + 1 / 2) * (n + 1 / 2))) := by
    rw [eqB33 E F N c v, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      rw [hd m (mem_range.mp hm), norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Complex.normSq_nonneg _), Real.norm_of_nonneg (by positivity)]
      have h1 := hc1 m hm
      have h2 : 0 ≤ lam * ((m : ℝ) + 1 / 2) := by positivity
      nlinarith [h1, Complex.normSq_nonneg (c m)]
    · refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have h1 := hc1' m hm
      have h2 := hc1' n (mem_of_mem_erase hn)
      have h3 := ho m (mem_range.mp hm) n (mem_range.mp (mem_of_mem_erase hn))
      calc ‖c m‖ * ‖c n‖ * ‖⟪v m, F (v n)⟫_ℂ‖
          ≤ 1 * 1 * (lam * Real.sqrt (((m : ℝ) + 1 / 2) * (n + 1 / 2))) := by
            gcongr
        _ = lam * Real.sqrt (((m : ℝ) + 1 / 2) * (n + 1 / 2)) := by ring
  refine ⟨h40, h40.trans ?_⟩
  rw [sum_half]
  have h := sum_offdiag_le N
  calc lam * ((N : ℝ) ^ 2 / 2 + ∑ m ∈ range N, ∑ n ∈ (range N).erase m,
        Real.sqrt (((m : ℝ) + 1 / 2) * (n + 1 / 2)))
      ≤ lam * ((N : ℝ) ^ 2 / 2 + ((N : ℝ) ^ 3 / 2 - (N : ℝ) ^ 2 / 2)) := by gcongr
    _ = (N : ℝ) ^ 3 / 4 * Real.sqrt (Real.exp (φ - χ) * κ) := by rw [hlamdef]; ring

theorem limitB41 : LimitB41 := by
  intro g φ χ κ N t₀ hb hlim
  have hT : Tendsto (fun t => (N : ℝ) ^ 3 / 4 * Real.sqrt (Real.exp (φ t - χ t) * κ)) atTop
      (𝓝 0) := by
    have := ((hlim.mul_const κ).sqrt).const_mul ((N : ℝ) ^ 3 / 4)
    simpa using this
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨t₀, hb⟩) hT

end QCertBench.QHDGLOBAL
