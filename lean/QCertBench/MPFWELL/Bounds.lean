import QCertBench.MPFWELL.Vandermonde
import QCertBench.MPFWELL.Chebyshev

/-!
# MPFWELL: the bounds, the half-node solution, the rounding (10) and Theorem 1 (real exponents)

* `|a″_j^{(M)}| = cot θ_j/M ≤ 1/(Mθ_j) = 4/(π(2j + 1))` (`θ < tan θ`) and
  `k″_j = 1/sin θ_j ≤ π/(2θ_j) = 2M/(2j + 1)` (`sin θ ≥ 2θ/π`), with `∑_{j<m} 1/(2j + 1) ≤ 1 + log m`.
* Half nodes: `a″^{(2m)} = (5)` for the `2m` points (uniqueness in `Eq5`), and its product splits into
  the `m` half-node factors times factors `1/(1 − (k_q/k_j)²) > 1` for `q ≥ m`, so `|a′_j| ≤ |a″_j^{(2m)}|`.
* The gap: `θ ↦ 1/sin θ + √2θ` is non-increasing on `(0, π/4]` (`cos θ ≥ √2/2 ≥ √2 sin²θ`), so
  `k′_j − k′_{j+1} ≥ √2·π/(4m) = π/(√8m)`.
* (10): for `K ≥ √8m/π`, `K k′` decreases by at least `1` per step, so the roundings are distinct.
-/

namespace QCertBench.MPFWELL

open Real Finset

/-! ## Elementary bounds -/

lemma sum_inv_odd_le (m : ℕ) : ∑ j ∈ range m, 1 / (2 * (j : ℝ) + 1) ≤ 1 + log m := by
  have h := harmonic_le_one_add_log m
  have hh : ((harmonic m : ℚ) : ℝ) = ∑ j ∈ range m, 1 / ((j : ℝ) + 1) := by
    rw [harmonic]; push_cast; simp [one_div]
  rw [hh] at h
  refine le_trans (sum_le_sum fun j _ => ?_) h
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) ≤ j := by positivity
  linarith

lemma one_le_two_log {m : ℕ} (hm : 2 ≤ m) : 1 ≤ 2 * log m := by
  have h2 : log 2 ≤ log m := log_le_log (by norm_num) (by exact_mod_cast hm)
  have := log_two_gt_d9
  linarith

lemma log_nonneg' {m : ℕ} (hm : 2 ≤ m) : 0 ≤ log m := by
  have := one_le_two_log hm; linarith

lemma abs_chebCoeff_le {M j : ℕ} (hj : j < M) :
    |cc M j| ≤ 4 / (π * (2 * j + 1)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hθ := chebAngle_pos (m := M) (j := j) (by omega)
  have hθ2 := chebAngle_lt hj
  have hsin := sin_chebAngle_pos hj
  have hcos : 0 < cos (chebAngle M j) := cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have htan := lt_tan hθ hθ2
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
  have hcot : cot (chebAngle M j) ≤ 1 / chebAngle M j := by
    rw [cot_eq_cos_div_sin, div_le_div_iff₀ hsin hθ]
    linarith
  rw [cc, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hM,
    abs_of_pos (by rw [cot_eq_cos_div_sin]; positivity)]
  calc 1 / (M : ℝ) * cot (chebAngle M j) ≤ 1 / M * (1 / chebAngle M j) :=
        mul_le_mul_of_nonneg_left hcot (by positivity)
    _ = 4 / (π * (2 * j + 1)) := by
        unfold chebAngle
        field_simp

lemma inv_sin_le {M j : ℕ} (hj : j < M) :
    1 / sin (chebAngle M j) ≤ 2 * M / (2 * j + 1) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hθ := chebAngle_pos (m := M) (j := j) (by omega)
  have hsin := sin_chebAngle_pos hj
  have hJ := mul_le_sin hθ.le (chebAngle_lt hj).le
  rw [div_le_div_iff₀ hsin (by positivity)]
  calc 1 * (2 * (j : ℝ) + 1) = 2 * M * (2 / π * chebAngle M j) := by
        unfold chebAngle; field_simp; ring
    _ ≤ 2 * M * sin (chebAngle M j) := mul_le_mul_of_nonneg_left hJ (by positivity)

/-! ## `Eq9Bounds` -/

theorem eq9Bounds : Eq9Bounds := by
  refine ⟨6, fun m hm => ⟨?_, ?_⟩⟩
  · have hl := one_le_two_log hm
    calc ∑ j, |chebCoeff m j| = ∑ j ∈ range m, |cc m j| := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => |cc m j|)]; rfl
      _ ≤ ∑ j ∈ range m, 4 / (π * (2 * j + 1)) :=
          sum_le_sum fun j hj => abs_chebCoeff_le (mem_range.1 hj)
      _ = 4 / π * ∑ j ∈ range m, 1 / (2 * (j : ℝ) + 1) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; field_simp
      _ ≤ 4 / π * (1 + log m) :=
          mul_le_mul_of_nonneg_left (sum_inv_odd_le m) (by positivity)
      _ ≤ 6 * log m := by
          have hπ : 3 < π := pi_gt_three
          have h4 : 4 / π ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπ.le
          nlinarith [log_nonneg' hm]
  · calc ∑ j, chebExp m j = ∑ j ∈ range m, 1 / sin (chebAngle m j) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => 1 / sin (chebAngle m j))]; rfl
      _ ≤ ∑ j ∈ range m, 2 * m / (2 * (j : ℝ) + 1) :=
          sum_le_sum fun j hj => inv_sin_le (mem_range.1 hj)
      _ = 2 * m * ∑ j ∈ range m, 1 / (2 * (j : ℝ) + 1) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; field_simp
      _ ≤ 2 * m * (1 + log m) := mul_le_mul_of_nonneg_left (sum_inv_odd_le m) (by positivity)
      _ ≤ 6 * m * log m := by
          have hl := one_le_two_log hm
          have hm0 : (0 : ℝ) ≤ m := by positivity
          nlinarith

/-! ## Monotonicity of the exponents -/

lemma sin_chebAngle_lt {M i j : ℕ} (hij : i < j) (hj : j < M) :
    sin (chebAngle M i) < sin (chebAngle M j) := by
  have hθi := chebAngle_pos (m := M) (j := i) (by omega)
  apply sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (chebAngle_lt hj).le
  unfold chebAngle
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  have : (i : ℝ) < j := by exact_mod_cast hij
  nlinarith [pi_pos]

lemma chebExp_strictAnti (M : ℕ) : StrictAnti (chebExp M) := by
  intro i j hij
  exact one_div_lt_one_div_of_lt (sin_chebAngle_pos i.isLt) (sin_chebAngle_lt hij j.isLt)

lemma chebExp_pos {M : ℕ} (j : Fin M) : 0 < chebExp M j := by
  rw [chebExp]; exact one_div_pos.2 (sin_chebAngle_pos j.isLt)

lemma halfExp_eq (m : ℕ) (j : Fin m) : halfExp m j = chebExp (2 * m) ⟨j, by omega⟩ := rfl

lemma halfExp_strictAnti (m : ℕ) : StrictAnti (halfExp m) := by
  intro i j hij
  rw [halfExp_eq, halfExp_eq]
  exact chebExp_strictAnti (2 * m) (show (⟨i, _⟩ : Fin (2 * m)) < ⟨j, _⟩ from hij)

lemma halfExp_pos {m : ℕ} (j : Fin m) : 0 < halfExp m j := by
  rw [halfExp_eq]; exact chebExp_pos _

/-! ## The half-node coefficients -/

/-- A product over `univ.erase j` in `Fin N` as a product over `range N`. -/
lemma prod_erase_eq_range {N : ℕ} (j : Fin N) (F : ℕ → ℝ) :
    ∏ q ∈ univ.erase j, F q = ∏ n ∈ range N, (if n = j then 1 else F n) := by
  rw [← Fin.prod_univ_eq_prod_range (fun n => if n = (j : ℕ) then (1 : ℝ) else F n) N,
    ← prod_erase univ (a := j) (f := fun q : Fin N => if (q : ℕ) = j then (1 : ℝ) else F q)
      (by simp)]
  refine prod_congr rfl fun q hq => ?_
  rw [ite_eq_right (fun h => ne_of_mem_erase hq (Fin.ext h))]

/-- The same, for an index given by its value. -/
lemma prod_erase_eq_range' {N : ℕ} (j : ℕ) (hj : j < N) (F : ℕ → ℝ) :
    ∏ q ∈ univ.erase (⟨j, hj⟩ : Fin N), F q = ∏ n ∈ range N, (if n = j then 1 else F n) :=
  prod_erase_eq_range ⟨j, hj⟩ F

/-- `|a′_j^{(m)}| ≤ |a″_j^{(2m)}|`. -/
lemma abs_halfCoeff_le {m : ℕ} (j : Fin m) :
    |halfCoeff m j| ≤ |chebCoeff (2 * m) ⟨j, by omega⟩| := by
  have hm : 0 < m := by have := j.isLt; omega
  -- `a″^{(2m)}` is the coefficient (5) of the `2m` points
  have huniq := ((eq5 (2 * m) (chebExp (2 * m)) chebExp_pos (chebExp_strictAnti _).injective).2
    (chebCoeff (2 * m)) (eq9 (2 * m) (by omega)))
  rw [huniq]
  set F : ℕ → ℝ := fun n => 1 / (1 - (1 / sin (chebAngle (2 * m) n) /
    (1 / sin (chebAngle (2 * m) j))) ^ 2) with hF
  have hfull : lagrangeCoeff (chebExp (2 * m)) ⟨j, by omega⟩ =
      ∏ n ∈ range (2 * m), (if n = j then 1 else F n) :=
    prod_erase_eq_range' (N := 2 * m) (j : ℕ) (by omega) F
  have hhalf : halfCoeff m j = ∏ n ∈ range m, (if n = j then 1 else F n) :=
    prod_erase_eq_range' (N := m) (j : ℕ) j.isLt F
  rw [hfull, hhalf, ← prod_range_mul_prod_Ico _ (show m ≤ 2 * m by omega), abs_mul]
  have hrest : 1 ≤ ∏ n ∈ Ico m (2 * m), (if n = j then (1 : ℝ) else F n) := by
    refine prod_induction (fun n : ℕ => if n = (j : ℕ) then (1 : ℝ) else F n) (fun x => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun n hn => ?_)
    have hn := mem_Ico.1 hn
    have hnj : n ≠ (j : ℕ) := by have := j.isLt; omega
    rw [ite_eq_right hnj, hF]
    have hsj := sin_chebAngle_pos (m := 2 * m) (j := j) (by have := j.isLt; omega)
    have hsn := sin_chebAngle_pos (m := 2 * m) (j := n) hn.2
    have hlt := sin_chebAngle_lt (M := 2 * m) (i := j) (j := n) (by have := j.isLt; omega) hn.2
    have hr : 0 < sin (chebAngle (2 * m) j) / sin (chebAngle (2 * m) n) :=
      div_pos hsj hsn
    have hr1 : sin (chebAngle (2 * m) j) / sin (chebAngle (2 * m) n) < 1 :=
      (div_lt_one hsn).2 hlt
    have hratio : 1 / sin (chebAngle (2 * m) n) / (1 / sin (chebAngle (2 * m) j)) =
        sin (chebAngle (2 * m) j) / sin (chebAngle (2 * m) n) := by
      field_simp
    simp only
    rw [hratio]
    have hsq : (sin (chebAngle (2 * m) j) / sin (chebAngle (2 * m) n)) ^ 2 < 1 := by
      nlinarith
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith [sq_nonneg (sin (chebAngle (2 * m) j) / sin (chebAngle (2 * m) n))]
  exact le_mul_of_one_le_right (abs_nonneg _) (hrest.trans (le_abs_self _))

/-! ## The gap -/

lemma inv_sin_add_antitone :
    AntitoneOn (fun θ : ℝ => 1 / sin θ + √2 * θ) (Set.Ioc 0 (π / 4)) := by
  have hpi := pi_pos
  have hsinpos : ∀ x ∈ Set.Ioc (0 : ℝ) (π / 4), 0 < sin x := fun x hx =>
    sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 (π / 4))
    (f' := fun x => -cos x / sin x ^ 2 + √2) ?_ (fun x hx => ?_) (fun x hx => ?_)
  · intro x hx
    have := hsinpos x hx
    exact ((continuousAt_const.div continuous_sin.continuousAt this.ne').add
      (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  · rw [interior_Ioc] at hx
    have hs := hsinpos x ⟨hx.1, hx.2.le⟩
    have h1 : HasDerivAt (fun y => 1 / sin y) (-cos x / sin x ^ 2) x :=
      ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_sin x) hs.ne').congr_deriv (by ring)
    exact (h1.add ((hasDerivAt_id x).const_mul √2) |>.congr_deriv (by simp)).hasDerivWithinAt
  · rw [interior_Ioc] at hx
    have hs := hsinpos x ⟨hx.1, hx.2.le⟩
    have hcos : cos (π / 4) ≤ cos x :=
      cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2]) hx.2.le
    have hsin : sin x ≤ sin (π / 4) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) (by linarith) hx.2.le
    rw [cos_pi_div_four] at hcos
    rw [sin_pi_div_four] at hsin
    have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have hsin2 : sin x ^ 2 ≤ 1 / 2 := by nlinarith
    have hkey : √2 * sin x ^ 2 ≤ cos x := by
      have : √2 * sin x ^ 2 ≤ √2 * (1 / 2) :=
        mul_le_mul_of_nonneg_left hsin2 (sqrt_nonneg 2)
      linarith
    rw [neg_div, neg_add_le_iff_le_add, add_zero, le_div_iff₀ (by positivity)]
    linarith

lemma sqrt8_eq : √8 = 2 * √2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

/-- The gap `k′_j − k′_{j+1} ≥ π/(√8m)`. -/
lemma halfExp_gap {m j : ℕ} (hj : j + 1 < m) :
    π / (√8 * m) ≤ halfExp m ⟨j, by omega⟩ - halfExp m ⟨j + 1, hj⟩ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpi := pi_pos
  have ha : chebAngle (2 * m) j ∈ Set.Ioc 0 (π / 4) := by
    refine ⟨chebAngle_pos (by omega), ?_⟩
    unfold chebAngle
    have : (j : ℝ) + 2 ≤ m := by exact_mod_cast (show j + 2 ≤ m by omega)
    rw [div_le_div_iff₀ (by push_cast; positivity) (by norm_num)]
    push_cast; nlinarith
  have hb : chebAngle (2 * m) (j + 1) ∈ Set.Ioc 0 (π / 4) := by
    refine ⟨chebAngle_pos (by omega), ?_⟩
    unfold chebAngle
    have : (j : ℝ) + 2 ≤ m := by exact_mod_cast (show j + 2 ≤ m by omega)
    rw [div_le_div_iff₀ (by push_cast; positivity) (by norm_num)]
    push_cast; nlinarith
  have hab : chebAngle (2 * m) j ≤ chebAngle (2 * m) (j + 1) := by
    unfold chebAngle
    rw [div_le_div_iff_of_pos_right (by push_cast; positivity)]
    push_cast; nlinarith
  have h := inv_sin_add_antitone ha hb hab
  simp only at h
  have hdiff : chebAngle (2 * m) (j + 1) - chebAngle (2 * m) j = π / (4 * m) := by
    unfold chebAngle; push_cast; field_simp; ring
  show π / (√8 * m) ≤ 1 / sin (chebAngle (2 * m) j) - 1 / sin (chebAngle (2 * m) (j + 1))
  have hsq : π / (√8 * m) = √2 * (π / (4 * m)) := by
    rw [sqrt8_eq]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
    rw [sq_sqrt (by norm_num)]
    ring
  rw [hsq, ← hdiff]
  linarith

/-! ## `HalfNode` -/

theorem halfNode : HalfNode := by
  refine ⟨fun m hm => ⟨?_, fun j => abs_halfCoeff_le j, fun j hj => halfExp_gap hj⟩, ?_⟩
  · exact (eq5 m (halfExp m) halfExp_pos (halfExp_strictAnti m).injective).1
  · refine ⟨12, fun m hm => ⟨?_, ?_⟩⟩
    · have hl := one_le_two_log hm
      calc ∑ j, |halfCoeff m j| ≤ ∑ j : Fin m, 4 / (π * (2 * (j : ℕ) + 1)) :=
            sum_le_sum fun j _ => (abs_halfCoeff_le j).trans
              (abs_chebCoeff_le (M := 2 * m) (j := j) (by have := j.isLt; omega))
        _ = ∑ j ∈ range m, 4 / (π * (2 * (j : ℝ) + 1)) :=
            Fin.sum_univ_eq_sum_range (fun j : ℕ => 4 / (π * (2 * (j : ℝ) + 1))) m
        _ = 4 / π * ∑ j ∈ range m, 1 / (2 * (j : ℝ) + 1) := by
            rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; field_simp
        _ ≤ 4 / π * (1 + log m) :=
            mul_le_mul_of_nonneg_left (sum_inv_odd_le m) (by positivity)
        _ ≤ 12 * log m := by
            have hπ : 3 < π := pi_gt_three
            have h4 : 4 / π ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπ.le
            nlinarith [log_nonneg' hm]
    · calc ∑ j, halfExp m j ≤ ∑ j : Fin m, 2 * (2 * m : ℕ) / (2 * ((j : ℕ) : ℝ) + 1) :=
            sum_le_sum fun j _ => inv_sin_le (M := 2 * m) (j := j) (by have := j.isLt; omega)
        _ = ∑ j ∈ range m, 2 * (2 * m : ℕ) / (2 * (j : ℝ) + 1) :=
            Fin.sum_univ_eq_sum_range (fun j : ℕ => 2 * (2 * m : ℕ) / (2 * (j : ℝ) + 1)) m
        _ = 4 * m * ∑ j ∈ range m, 1 / (2 * (j : ℝ) + 1) := by
            rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; field_simp; ring
        _ ≤ 4 * m * (1 + log m) := mul_le_mul_of_nonneg_left (sum_inv_odd_le m) (by positivity)
        _ ≤ 12 * m * log m := by
            have hl := one_le_two_log hm
            have hm0 : (0 : ℝ) ≤ m := by positivity
            nlinarith

/-! ## `Eq10` -/

lemma roundExp_strictAnti {m : ℕ} {K : ℝ} (hm : 0 < m) (hK : √8 * m / π ≤ K) :
    StrictAnti (roundExp K m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi := pi_pos
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  intro i j hij
  -- `K k′_i − K k′_j ≥ 1`
  have hstep : K * halfExp m j + 1 ≤ K * halfExp m i := by
    have hj1 : (j : ℕ) - 1 + 1 = j := by have := Fin.lt_def.1 hij; omega
    have hprev : (j : ℕ) - 1 < m := by have := j.isLt; omega
    have hgap := halfExp_gap (m := m) (j := (j : ℕ) - 1) (by rw [hj1]; exact j.isLt)
    have hmono : halfExp m ⟨(j : ℕ) - 1, hprev⟩ ≤ halfExp m i :=
      (halfExp_strictAnti m).antitone (show i ≤ ⟨(j : ℕ) - 1, hprev⟩ from by
        rw [Fin.le_def]; have := Fin.lt_def.1 hij; simp; omega)
    have hj' : (⟨(j : ℕ) - 1 + 1, by rw [hj1]; exact j.isLt⟩ : Fin m) = j := Fin.ext hj1
    rw [hj'] at hgap
    have hKg : 1 ≤ K * (π / (√8 * m)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc √8 * m = √8 * m / π * π := by field_simp
        _ ≤ K * π := mul_le_mul_of_nonneg_right hK hpi.le
    nlinarith
  have hy : 0 ≤ K * halfExp m j := by have := halfExp_pos j; positivity
  have h1 : (roundExp K m j : ℝ) < K * halfExp m j + 1 := Nat.ceil_lt_add_one hy
  have h2 : K * halfExp m i ≤ (roundExp K m i : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (roundExp K m j : ℝ) < roundExp K m i by linarith)

theorem eq10 : Eq10 := by
  refine ⟨fun m hm K hK => ?_, ?_⟩
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hKpos : 0 < K := lt_of_lt_of_le (by have := pi_pos; positivity) hK
    have hinj := (roundExp_strictAnti hm hK).injective
    have hpos : ∀ j, 0 < roundExp K m j := fun j =>
      Nat.ceil_pos.2 (mul_pos hKpos (halfExp_pos j))
    refine ⟨hinj, hpos, ?_, ?_⟩
    · exact (eq5 m (fun j => (roundExp K m j : ℝ)) (fun j => by exact_mod_cast hpos j)
        (fun i j h => hinj (by exact_mod_cast (show (roundExp K m i : ℝ) = roundExp K m j from h)))).1
    · calc ∑ j, (roundExp K m j : ℝ) ≤ ∑ j, (K * halfExp m j + 1) :=
            sum_le_sum fun j _ =>
              (Nat.ceil_lt_add_one (by have := halfExp_pos j; positivity)).le
        _ = K * ∑ j, halfExp m j + m := by
            rw [sum_add_distrib, ← mul_sum]; simp
  · obtain ⟨C, hC⟩ := halfNode.2
    refine ⟨|C| * 1 + 1, fun m hm => ?_⟩
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hpi := pi_pos
    have hK : √8 * m / π ≤ √8 * m / π := le_rfl
    have hKpos : 0 < √8 * m / π := by positivity
    have hsum : ∑ j, (roundExp (√8 * m / π) m j : ℝ) ≤ √8 * m / π * ∑ j, halfExp m j + m := by
      calc ∑ j, (roundExp (√8 * m / π) m j : ℝ) ≤ ∑ j, (√8 * m / π * halfExp m j + 1) :=
            sum_le_sum fun j _ =>
              (Nat.ceil_lt_add_one (by have := halfExp_pos j; positivity)).le
        _ = √8 * m / π * ∑ j, halfExp m j + m := by
            rw [sum_add_distrib, ← mul_sum]; simp
    have hk := (hC m hm).2
    have hl := one_le_two_log hm
    have hlog := log_nonneg' hm
    have hs8 : √8 / π ≤ 1 := by
      rw [div_le_one hpi]
      have : √8 < 3 := by
        rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
        exact sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith [pi_gt_three]
    have hK1 : √8 * m / π ≤ m := by
      rw [show √8 * (m : ℝ) / π = m * (√8 / π) by ring]
      exact mul_le_of_le_one_right hmR.le hs8
    have hsumk : 0 ≤ ∑ j, halfExp m j := sum_nonneg fun j _ => (halfExp_pos j).le
    have hCk : C * m * log m ≤ |C| * m * log m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hmR.le) hlog
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hml : (1 : ℝ) ≤ m * log m := by
      have := mul_le_mul_of_nonneg_right hm2 hlog
      linarith
    have hm1 : (m : ℝ) ≤ m ^ 2 * log m := by
      have := mul_le_mul_of_nonneg_left hml hmR.le
      nlinarith
    calc ∑ j, (roundExp (√8 * m / π) m j : ℝ) ≤ √8 * m / π * ∑ j, halfExp m j + m := hsum
      _ ≤ m * (|C| * m * log m) + m := by
          have := mul_le_mul hK1 (hk.trans hCk) hsumk hmR.le
          linarith
      _ ≤ (|C| * 1 + 1) * m ^ 2 * log m := by
          have e1 : (m : ℝ) * (|C| * m * log m) = |C| * (m ^ 2 * log m) := by ring
          have e2 : (|C| * 1 + 1) * (m : ℝ) ^ 2 * log m = |C| * (m ^ 2 * log m) + m ^ 2 * log m := by
            ring
          rw [e1, e2]
          linarith

/-! ## Theorem 1 with real exponents -/

theorem theorem1Real : Theorem1Real := by
  obtain ⟨C, hC⟩ := halfNode.2
  refine ⟨C, fun m hm => ⟨halfExp m, halfCoeff m, halfExp_pos, (halfExp_strictAnti m).injective,
    (halfNode.1 m (by omega)).1, (hC m hm).2, (hC m hm).1⟩⟩

end QCertBench.MPFWELL
