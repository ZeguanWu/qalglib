import QCertBench.CARLEMAN.Solution

/-!
# CARLEMAN: LKK20 Lemma 8

The proof on pp. 24–26, for `R ≥ √2` and `0 < ε < 1 − 3/√10`, with `c = 1 − ε = cos θ` and
`s = √(2ε − ε²) = sin θ`:
* the states (5.5)–(5.8): `φ = (1, 1)/√2` and `ψ = (v₀, w₀)` with `v₀ = (c − s)/√2 = cos(θ + π/4)`,
  `w₀ = (c + s)/√2 = sin(θ + π/4)`; overlap `c = 1 − ε`;
* `w₀R > 1`, so `w` blows up at `t* = log(w₀R/(w₀R − 1))` (5.3);
* (5.13) and footnote 2: a time `T < t*` with `K(T) = w(T)/v(T) ≥ 2`. Here `T` is explicit:
  `K(T) ≥ 2` is linear in `e^T`, `e^T ≥ v₀w₀R/(w₀ − 2v₀ + v₀w₀R)`, and `T = log x_T` with `x_T` the
  midpoint of `max(that, 1)` and `e^{t*}`;
* (5.14)–(5.15): the final overlap `(K + 1)/√(2K² + 2) ≤ 3/√10`;
* (5.16)–(5.17): `T < t* ≤ log(1 + 1/(s − ε)) ≤ log(1/ε)`.
-/

namespace QCertBench.CARLEMAN

open QCertBench.CARLEMANLIN Set
open scoped RealInnerProductSpace

noncomputable section

/-- A vector of `ℝ²` from its two coordinates. -/
def vec2 (a b : ℝ) : Vec 2 :=
  WithLp.toLp 2 ![a, b]

lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a :=
  rfl

lemma vec2_one (a b : ℝ) : vec2 a b 1 = b :=
  rfl

lemma norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 a b)), norm_sq_vec, vec2_zero, vec2_one]

lemma inner_vec2 (a b c d : ℝ) : ⟪vec2 a b, vec2 c d⟫ = a * c + b * d := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, vec2_zero, vec2_one, RCLike.inner_apply,
    conj_trivial]
  ring

lemma usol_vec2 (R a b t : ℝ) : usol R (vec2 a b) t = vec2 (ric R a t) (ric R b t) := by
  ext i
  fin_cases i <;> rfl

/-- **(5.14)–(5.15)**: for final states `(X, X)` and `(V, W)` with `X, V > 0` and `W ≥ 2V`, the
overlap of the normalized states is at most `3/√10`. -/
lemma overlap_le {X V W : ℝ} (hX : 0 < X) (hV : 0 < V) (hW : 2 * V ≤ W) :
    |⟪‖vec2 X X‖⁻¹ • vec2 X X, ‖vec2 V W‖⁻¹ • vec2 V W⟫| ≤ 3 / Real.sqrt 10 := by
  have hW0 : 0 < W := by linarith
  have hp : 0 < ‖vec2 X X‖ := by
    rw [norm_vec2]
    positivity
  have hq : 0 < ‖vec2 V W‖ := by
    rw [norm_vec2]
    positivity
  rw [real_inner_smul_left, real_inner_smul_right, inner_vec2]
  set A := ‖vec2 X X‖⁻¹ * (‖vec2 V W‖⁻¹ * (X * V + X * W)) with hA
  have hA0 : 0 ≤ A := by positivity
  rw [abs_of_nonneg hA0]
  have hp2 : ‖vec2 X X‖ ^ 2 = 2 * X ^ 2 := by
    rw [norm_sq_vec, vec2_zero, vec2_one]
    ring
  have hq2 : ‖vec2 V W‖ ^ 2 = V ^ 2 + W ^ 2 := by
    rw [norm_sq_vec, vec2_zero, vec2_one]
  have hA2 : A ^ 2 * (2 * (V ^ 2 + W ^ 2)) = (V + W) ^ 2 := by
    rw [hA]
    field_simp
    rw [hp2, hq2]
    ring
  have hkey : 10 * (V + W) ^ 2 ≤ 18 * (V ^ 2 + W ^ 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ W - 2 * V) (by linarith : 0 ≤ 2 * W - V)]
  have hsq : A ^ 2 ≤ (3 / Real.sqrt 10) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    have hpos : 0 < 2 * (V ^ 2 + W ^ 2) := by positivity
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    nlinarith [hA2, hkey]
  exact (pow_le_pow_iff_left₀ hA0 (by positivity) two_ne_zero).1 hsq

/-- `3/√10 > 9/10`, so the range `ε < 1 − 3/√10` gives `ε < 1/10`. -/
lemma nine_tenths_lt : (9 / 10 : ℝ) < 3 / Real.sqrt 10 := by
  have h : Real.sqrt 10 < 10 / 3 := by
    rw [show (10 / 3 : ℝ) = Real.sqrt ((10 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : 0 < Real.sqrt 10 := by positivity
  rw [lt_div_iff₀ h0]
  linarith

/-- **LKK20 Lemma 8** for one `R ≥ √2` and one `ε` in the range. -/
theorem lemma8_at {R ε : ℝ} (hR : Real.sqrt 2 ≤ R) (hε0 : 0 < ε) (hε1 : ε < 1 - 3 / Real.sqrt 10) :
    ∃ (φ ψ : Vec 2) (T : ℝ), ‖φ‖ = 1 ∧ ‖ψ‖ = 1 ∧ ⟪φ, ψ⟫ = 1 - ε ∧
      0 < T ∧ T < Real.log (1 + 1 / (Real.sqrt (2 * ε - ε ^ 2) - ε)) ∧
      T ≤ 1 * Real.log (1 / ε) ∧
      (∃ uφ uψ : ℝ → Vec 2, SolvesQuad (F2r R) F1neg (fun _ => 0) φ T uφ ∧
        SolvesQuad (F2r R) F1neg (fun _ => 0) ψ T uψ) ∧
      ∀ uφ uψ : ℝ → Vec 2, SolvesQuad (F2r R) F1neg (fun _ => 0) φ T uφ →
        SolvesQuad (F2r R) F1neg (fun _ => 0) ψ T uψ →
          uφ T ≠ 0 ∧ uψ T ≠ 0 ∧
            |⟪‖uφ T‖⁻¹ • uφ T, ‖uψ T‖⁻¹ • uψ T⟫| ≤ 3 / Real.sqrt 10 := by
  -- the numbers of the proof
  have hε10 : ε < 1 / 10 := by linarith [nine_tenths_lt]
  set s := Real.sqrt (2 * ε - ε ^ 2) with hs
  have hs2 : s ^ 2 = 2 * ε - ε ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hsε : ε < s := by nlinarith
  have hsc : s < 1 - ε := by nlinarith
  set r := Real.sqrt 2 with hr
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hR
  set a := 1 / r with ha
  set v0 := (1 - ε - s) / r with hv0
  set w0 := (1 - ε + s) / r with hw0
  have ha0 : 0 < a := by positivity
  have hv00 : 0 < v0 := div_pos (by linarith) hr0
  have hvw : v0 ≤ w0 := div_le_div_of_nonneg_right (by linarith) hr0.le
  have haw : a ≤ w0 := div_le_div_of_nonneg_right (by linarith) hr0.le
  have hwr : w0 * r = 1 - ε + s := by
    rw [hw0]
    field_simp
  have hwR : 1 < w0 * R := by
    have : w0 * r ≤ w0 * R := mul_le_mul_of_nonneg_left hR (hv00.le.trans hvw)
    linarith
  -- the blow-up point `x* = e^{t*}` and the time `T`
  set xs := w0 * R / (w0 * R - 1) with hxs
  have hxs1 : 1 < xs := by
    rw [hxs, one_lt_div (by linarith)]
    linarith
  set c0 := w0 - 2 * v0 + v0 * (w0 * R) with hc0
  have hc00 : 0 < c0 := by
    have h1 := mul_pos hv00 (sub_pos.2 hwR)
    rw [hc0]
    nlinarith [hvw]
  have hne : w0 * R - 1 ≠ 0 := by linarith
  have exs : xs = 1 + 1 / (w0 * R - 1) := by
    rw [hxs, one_add_div hne]
    ring_nf
  set xK := v0 * (w0 * R) / c0 with hxK
  have hxKs : xK < xs := by
    rw [hxK, hxs, div_lt_div_iff₀ hc00 (by linarith)]
    have hvw' : v0 < w0 := div_lt_div_of_pos_right (by linarith) hr0
    have h1 := mul_pos (by linarith : (0 : ℝ) < w0 * R) (sub_pos.2 hvw')
    have e : w0 * R * c0 - v0 * (w0 * R) * (w0 * R - 1) = w0 * R * (w0 - v0) := by
      rw [hc0]
      ring
    linarith
  set xT := (max xK 1 + xs) / 2 with hxT
  have hxT1 : 1 < xT := by
    have := le_max_right xK 1
    rw [hxT]
    linarith
  have hxTK : xK ≤ xT := by
    have := le_max_left xK 1
    rw [hxT]
    linarith [max_lt hxKs hxs1]
  have hxTs : xT < xs := by
    rw [hxT]
    linarith [max_lt hxKs hxs1]
  set T := Real.log xT with hT
  have hxT0 : 0 < xT := by linarith
  have hexpT : Real.exp T = xT := Real.exp_log hxT0
  have hT0 : 0 < T := Real.log_pos hxT1
  -- the denominators stay positive on `[0, T]`
  have hdenw : ∀ t ∈ Icc 0 T, 0 < den R w0 t := by
    intro t ht
    rw [den_pos_iff]
    have het : Real.exp t ≤ xT := hexpT ▸ Real.exp_le_exp.2 ht.2
    have : xT * (w0 * R - 1) < w0 * R := by
      rw [hxs, lt_div_iff₀ (by linarith)] at hxTs
      exact hxTs
    nlinarith
  have hdenv : ∀ t ∈ Icc 0 T, 0 < den R v0 t := fun t ht =>
    den_pos_of_le ht.1 hv00 hvw (hdenw t ht)
  have hdena : ∀ t ∈ Icc 0 T, 0 < den R a t := fun t ht =>
    den_pos_of_le ht.1 ha0 haw (hdenw t ht)
  -- the states and their solutions
  refine ⟨vec2 a a, vec2 v0 w0, T, ?_, ?_, ?_, hT0, ?_, ?_, ?_, ?_⟩
  · rw [norm_vec2, ha, div_pow, hr2]
    norm_num
  · rw [norm_vec2, hv0, hw0, div_pow, div_pow, hr2, ← add_div]
    rw [show (1 - ε - s) ^ 2 + (1 - ε + s) ^ 2 = 2 * ((1 - ε) ^ 2 + s ^ 2) by ring, hs2]
    rw [show 2 * ((1 - ε) ^ 2 + (2 * ε - ε ^ 2)) / 2 = 1 by ring, Real.sqrt_one]
  · rw [inner_vec2, ha, hv0, hw0]
    field_simp
    rw [hr2]
    ring
  · -- (5.16)–(5.17)
    have hlt : T < Real.log xs := Real.log_lt_log hxT0 hxTs
    refine lt_of_lt_of_le hlt (Real.log_le_log (by linarith) ?_)
    rw [exs]
    have : s - ε ≤ w0 * R - 1 := by
      have : w0 * r ≤ w0 * R := mul_le_mul_of_nonneg_left hR (hv00.le.trans hvw)
      linarith
    have hse : 0 < s - ε := by linarith
    gcongr
  · -- `T ≤ log(1/ε)`
    have hlt : T < Real.log xs := Real.log_lt_log hxT0 hxTs
    rw [one_mul]
    refine (lt_of_lt_of_le hlt (Real.log_le_log (by linarith) ?_)).le
    rw [exs]
    have h1 : s - ε ≤ w0 * R - 1 := by
      have : w0 * r ≤ w0 * R := mul_le_mul_of_nonneg_left hR (hv00.le.trans hvw)
      linarith
    have hse : 0 < s - ε := by linarith
    have h2 : 1 + 1 / (w0 * R - 1) ≤ 1 + 1 / (s - ε) := by gcongr
    refine h2.trans ?_
    rw [one_add_div hse.ne', div_le_div_iff₀ hse hε0]
    nlinarith
  · exact ⟨usol R (vec2 a a), usol R (vec2 v0 w0),
      solves_usol fun t ht i => by fin_cases i <;> exact (hdena t ht).ne',
      solves_usol fun t ht i => by
        fin_cases i
        · exact (hdenv t ht).ne'
        · exact (hdenw t ht).ne'⟩
  · intro uφ uψ hφ hψ
    have hTmem : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
    have eφ : uφ T = vec2 (ric R a T) (ric R a T) := by
      rw [eqOn_solves hR0.le hφ (solves_usol fun t ht i => by
        fin_cases i <;> exact (hdena t ht).ne') hTmem, usol_vec2]
    have eψ : uψ T = vec2 (ric R v0 T) (ric R w0 T) := by
      rw [eqOn_solves hR0.le hψ (solves_usol fun t ht i => by
        fin_cases i
        · exact (hdenv t ht).ne'
        · exact (hdenw t ht).ne') hTmem, usol_vec2]
    have hX := ric_pos ha0 (hdena T hTmem)
    have hV := ric_pos hv00 (hdenv T hTmem)
    -- (5.13): `K(T) = w(T)/v(T) ≥ 2`
    have hK : 2 * ric R v0 T ≤ ric R w0 T := by
      have hDv := hdenv T hTmem
      have hDw := hdenw T hTmem
      rw [ric, ric, ← mul_div_assoc, div_le_div_iff₀ hDv hDw]
      have hc : v0 * (w0 * R) ≤ xT * c0 := by
        rw [hxK, div_le_iff₀ hc00] at hxTK
        linarith
      have e : w0 * den R v0 T - 2 * v0 * den R w0 T = xT * c0 - v0 * (w0 * R) := by
        simp only [den, hexpT, hc0]
        ring
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [eφ]
      intro h
      have := congrArg (fun v : Vec 2 => v 0) h
      simp only [vec2_zero, PiLp.zero_apply] at this
      exact hX.ne' this
    · rw [eψ]
      intro h
      have := congrArg (fun v : Vec 2 => v 0) h
      simp only [vec2_zero, PiLp.zero_apply] at this
      exact hV.ne' this
    · rw [eφ, eψ]
      exact overlap_le hX hV hK

end

end QCertBench.CARLEMAN
