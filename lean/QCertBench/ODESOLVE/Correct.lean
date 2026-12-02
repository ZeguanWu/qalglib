import QCertBench.ODESOLVE.Lemmas
import QCertBench.ODESOLVE.Params

/-!
# ODESOLVE: the correctness of Theorem 9's measurement step (BCOW17 pp. 14–16)

With `u = √m g`, `q = ‖x(T)‖`, `κ = κ_V`, `X = ‖x_in‖ + T‖b‖` and `D = (k+1)!`:
* the parameters: `‖hA‖ ≤ TΛ/m ≤ 1`; `Ω̄ ≥ 70` since `εν ≤ q ≤ κX ≤ ḡκ̄m^{3/2}X`; so `k ≥ 5` and `D ≥ Ω̄`
  (`parameters`), whence `70gκm√mX ≤ εqD` (`hD`), `70κmX ≤ qD` (Theorem 7's hypothesis) and `D ≥ 70m ≥ 2m`
  (Theorem 6's);
* Eq. (118): Theorem 6 at `j = m` gives `‖x(T) − |x_{m,0}⟩‖ ≤ 2.8κmX/D ≤ εq/(25u)`, and Lemma 13 gives
  `‖x̃(T) − x̃_{m,0}‖ ≤ 2ε/(25u)` (Eq. (121));
* Eq. (120): `Theorem7'` gives `α_l ≥ 1/√(m + 1 + 77mg²) ≥ 1/(9u)` for `l ∈ S`;
* Eq. (126): `‖|x̃′_l⟩‖ ≥ α_l − δ ≥ 1/(9u) − ε/(25u) ≥ 1/(11u)` (Lemma 15's step);
* Eq. (125): Lemma 13 for the blocks `l` of `|x̃⟩` and `|x̃′⟩` gives `2δ/α_l ≤ 18ε/25`; with (121) and
  `|x_l⟩ = |x_{m,0}⟩` (ODETAYLORLS's `sol_final`), the error is at most `20ε/25 ≤ ε`;
* Eq. (127): `Σ_{l∈S} ‖|x̃′_l⟩‖² ≥ (m+1)/(121mg²) ≥ 1/(121g²)`.
-/

namespace QCertBench.ODESOLVE

open Matrix QCertBench.ODETAYLORLS Finset
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

/-- `|x_{m,j}⟩ = |x_{m,0}⟩` for `j ≤ p` (ODETAYLORLS's `sol_final`). -/
lemma blk_sol_final (A : Matrix (Fin N) (Fin N) ℂ) (m k p : ℕ) (h : ℝ)
    (xin b : EuclideanSpace ℂ (Fin N)) {j : ℕ} (hj : j ≤ p) :
    blk (sol m k p A h xin b) (m * (k + 1) + j) = blk (sol m k p A h xin b) (m * (k + 1)) :=
  congrArg (WithLp.toLp 2) (sol_final A m k p h xin b j hj)

/-- Eq. (120) with `p = m`: `1/√(m + 1 + 77mg²) ≥ 1/(9√m g)`. -/
lemma alpha_lower {m g a : ℝ} (hm : 1 ≤ m) (hg : 1 ≤ g)
    (ha : 1 / √(m + 1 + 77 * m * g ^ 2) ≤ a) : 1 / (9 * (√m * g)) ≤ a := by
  have hm0 : 0 < m := by linarith
  have hg2 : 1 ≤ g ^ 2 := one_le_pow₀ hg
  have hmg : m ≤ m * g ^ 2 := le_mul_of_one_le_right hm0.le hg2
  have h81 : (9 * (√m * g)) ^ 2 = 81 * (m * g ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm0.le]; ring
  have hs : √(m + 1 + 77 * m * g ^ 2) ≤ 9 * (√m * g) :=
    calc √(m + 1 + 77 * m * g ^ 2) ≤ √((9 * (√m * g)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [h81]; linarith)
      _ = 9 * (√m * g) := Real.sqrt_sq (by positivity)
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) hs).trans ha

/-- The arithmetic of Eqs. (125)–(126), with `u = √m g`. -/
lemma arith_main {u ε δ a β : ℝ} (hu : 1 ≤ u) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ε / (25 * u)) (ha : 1 / (9 * u) ≤ a) (hβ : a - δ ≤ β) :
    1 / (11 * u) ≤ β ∧ 2 * δ / a ≤ 18 * ε / 25 := by
  have hu0 : 0 < u := by linarith
  have hδu : δ * u ≤ ε / 25 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have ha' : 1 ≤ 9 * u * a := by
    rw [div_le_iff₀ (by positivity)] at ha
    linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 11 * u)
    linarith
  · rw [div_le_iff₀ ha0]
    have h1 : 2 * δ ≤ 2 * δ * (9 * u * a) := le_mul_of_one_le_right (by positivity) ha'
    have h2 : δ * u * a ≤ ε / 25 * a := mul_le_mul_of_nonneg_right hδu ha0.le
    linarith

/-- One block `l ∈ S` (Eqs. (124)–(126)): `v = |x̃_l⟩`-block of `|x̃⟩`, `w` that of `|x̃′⟩`, `v₀ = |x_{m,0}⟩`,
`y = x(T)`. -/
lemma block_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {v w v₀ y : E} {u ε δ : ℝ}
    (hu : 1 ≤ u) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / (25 * u))
    (ha : 1 / (9 * u) ≤ ‖v‖) (hc : ‖v - w‖ ≤ δ) (hv : nrm v = nrm v₀)
    (h121 : ‖nrm y - nrm v₀‖ ≤ 2 * ε / 25) :
    1 / (11 * u) ≤ ‖w‖ ∧ ‖nrm w - nrm y‖ ≤ ε := by
  have hu0 : 0 < u := by linarith
  have hβ : ‖v‖ - δ ≤ ‖w‖ := by
    have := norm_sub_norm_le v w
    linarith
  obtain ⟨hb1, hb2⟩ := arith_main hu hε hε2 hδ0 hδ ha hβ
  refine ⟨hb1, ?_⟩
  have ha0 : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) ha
  have e1 := nrm_sub_le ha0 le_rfl hc
  rw [hv] at e1
  calc ‖nrm w - nrm y‖ ≤ ‖nrm w - nrm v₀‖ + ‖nrm v₀ - nrm y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 18 * ε / 25 + 2 * ε / 25 :=
        add_le_add (by rw [norm_sub_rev]; exact e1.trans hb2) (by rw [norm_sub_rev]; exact h121)
    _ ≤ ε := by linarith

/-- Eq. (127): `m + 1` terms of at least `1/(121mg²)`. -/
lemma prob_bound {m : ℕ} {g : ℝ} (hm : 0 < m) (hg : 1 ≤ g) (f : ℕ → ℝ)
    (hf : ∀ j ∈ range (m + 1), 1 / (11 * (√(m : ℝ) * g)) ≤ f j) :
    1 / (121 * g ^ 2) ≤ ∑ j ∈ range (m + 1), f j ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hg0 : 0 < g := by linarith
  calc 1 / (121 * g ^ 2) ≤ ∑ _j ∈ range (m + 1), (1 / (11 * (√(m : ℝ) * g))) ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, div_pow, one_pow, mul_pow, mul_pow,
          Real.sq_sqrt hmR.le, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hg2 : 0 ≤ g ^ 2 := sq_nonneg _
        push_cast
        linarith
    _ ≤ _ := sum_le_sum fun j hj => pow_le_pow_left₀ (by positivity) (hf j hj) 2

/-- **The correctness of Theorem 9's measurement step**
 (pp. 14–16, Eqs. (113)–(127)). -/
theorem correctness : Correctness := by
  intro N A V lam xin b T ε Λ κb gb ν hV hA hlam hT hε hε2 hΛ hκ hg hν hνx m k
  have hm : 0 < m := lt_of_lt_of_le one_pos (le_max_left 1 ⌈T * Λ⌉₊)
  have hmΛ : T * Λ ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (T * Λ)
    have h2 : (⌈T * Λ⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right 1 ⌈T * Λ⌉₊)
    linarith
  have hkdef : k = kOrder (omegaP gb κb m T ‖xin‖ ‖b‖ ε ν) := rfl
  clear_value m k
  intro x' hx1 hx'
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = T / m := ⟨_, rfl⟩
  rw [← hhdef] at hx'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h := hhdef ▸ div_pos hT hmR
  have hmh : (m : ℝ) * h = T := by rw [hhdef]; field_simp
  have hq : 0 < ‖odeSol A xin b T‖ := hν.trans_le hνx
  obtain ⟨hg1, -⟩ := gRatio_spec hV hA hlam xin b hT.le hq
  have hgb : 1 ≤ gb := hg1.trans hg
  -- `‖hA‖ ≤ 1`
  have hAh : ‖(h : ℂ) • A‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    calc h * ‖A‖ ≤ h * Λ := mul_le_mul_of_nonneg_left hΛ hh.le
      _ = T * Λ / m := by rw [hhdef]; ring
      _ ≤ 1 := (div_le_one hmR).2 hmΛ
  -- `q ≤ κ_V X`
  have hqX : ‖odeSol A xin b T‖ ≤ ‖V‖ * ‖V⁻¹‖ * (‖xin‖ + T * ‖b‖) := by
    have hy : ‖(WithLp.toLp 2 (V⁻¹ *ᵥ xin.ofLp) : EuclideanSpace ℂ (Fin N))‖ ≤ ‖V⁻¹‖ * ‖xin‖ :=
      Matrix.l2_opNorm_mulVec V⁻¹ xin
    have hc : ‖(WithLp.toLp 2 (V⁻¹ *ᵥ b.ofLp) : EuclideanSpace ℂ (Fin N))‖ ≤ ‖V⁻¹‖ * ‖b‖ :=
      Matrix.l2_opNorm_mulVec V⁻¹ b
    calc _ ≤ _ := norm_odeSol_le hV hA hlam xin b hT.le
      _ ≤ ‖V‖ * (‖V⁻¹‖ * ‖xin‖ + T * (‖V⁻¹‖ * ‖b‖)) := by gcongr
      _ = _ := by ring
  have hκ0 : 0 ≤ ‖V‖ * ‖V⁻¹‖ := by positivity
  have hX0 : 0 ≤ ‖xin‖ + T * ‖b‖ := by positivity
  have hsm : 1 ≤ √(m : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hm1
  have hmsm : 1 ≤ (m : ℝ) * √(m : ℝ) := one_le_mul_of_one_le_of_one_le hm1 hsm
  -- `Ω̄ ≥ 70`, so `k ≥ 5` and `(k+1)! ≥ Ω̄`
  obtain ⟨Ωb, hΩb⟩ : ∃ Ω, Ω = omegaP gb κb m T ‖xin‖ ‖b‖ ε ν := ⟨_, rfl⟩
  rw [← hΩb] at hkdef
  have hκbX : ‖V‖ * ‖V⁻¹‖ * (‖xin‖ + T * ‖b‖) ≤ κb * (‖xin‖ + T * ‖b‖) :=
    mul_le_mul_of_nonneg_right hκ hX0
  have hκb0 : 0 ≤ κb := hκ0.trans hκ
  have hΩ70 : 70 ≤ Ωb := by
    rw [hΩb, omegaP, le_div_iff₀ (by positivity)]
    have h1 : ε * ν ≤ ν := by
      have := mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1) hν.le
      linarith
    have h3 : κb * (‖xin‖ + T * ‖b‖) ≤ gb * κb * ((m : ℝ) * √(m : ℝ)) * (‖xin‖ + T * ‖b‖) := by
      have hgm : 1 ≤ gb * ((m : ℝ) * √(m : ℝ)) := one_le_mul_of_one_le_of_one_le hgb hmsm
      have := le_mul_of_one_le_left (by positivity : 0 ≤ κb * (‖xin‖ + T * ‖b‖)) hgm
      linarith
    linarith
  obtain ⟨hk5, hkΩ⟩ : 5 ≤ k ∧ Ωb ≤ ((k + 1)! : ℝ) := by rw [hkdef]; exact parameters Ωb hΩ70
  have hD0 : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
  have hD : 70 * gRatio A xin b T * (‖V‖ * ‖V⁻¹‖) * ((m : ℝ) * √(m : ℝ)) * (‖xin‖ + T * ‖b‖) ≤
      ε * ‖odeSol A xin b T‖ * (k + 1)! := by
    have h1 : 70 * gb * κb * ((m : ℝ) * √(m : ℝ)) * (‖xin‖ + T * ‖b‖) ≤ (k + 1)! * (ε * ν) := by
      have := hkΩ
      rwa [hΩb, omegaP, div_le_iff₀ (by positivity)] at this
    have h2 : 70 * gRatio A xin b T * (‖V‖ * ‖V⁻¹‖) * ((m : ℝ) * √(m : ℝ)) * (‖xin‖ + T * ‖b‖) ≤
        70 * gb * κb * ((m : ℝ) * √(m : ℝ)) * (‖xin‖ + T * ‖b‖) := by
      gcongr
    have h3 := mul_le_mul_of_nonneg_left hνx (by positivity : (0 : ℝ) ≤ (k + 1)! * ε)
    linarith
  -- Theorem 7's hypothesis and Theorem 6's
  have h70 : 70 * (‖V‖ * ‖V⁻¹‖) * m * (‖xin‖ + T * ‖b‖) ≤ (k + 1)! * ‖odeSol A xin b T‖ := by
    have hgs : 1 ≤ gRatio A xin b T * √(m : ℝ) := one_le_mul_of_one_le_of_one_le hg1 hsm
    have h1 := mul_le_mul_of_nonneg_left hgs
      (by positivity : (0 : ℝ) ≤ 70 * (‖V‖ * ‖V⁻¹‖) * m * (‖xin‖ + T * ‖b‖))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1)
      (by positivity : (0 : ℝ) ≤ ‖odeSol A xin b T‖ * (k + 1)!)
    linarith
  have h2m : 2 * m ≤ (k + 1)! := by
    have h1 := mul_le_mul_of_nonneg_left hqX (by positivity : (0 : ℝ) ≤ 70 * m)
    have h3 : (70 * m : ℝ) ≤ (k + 1)! := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.mp hc) hq
      linarith
    have h4 : ((2 * m : ℕ) : ℝ) ≤ (k + 1)! := by push_cast; linarith
    exact_mod_cast h4
  -- Eq. (118) and Eq. (121)
  have h6 := theorem6 N A V lam h xin b m k m hV hA hlam hh hAh hm hk5 hm h2m m le_rfl
  rw [hmh] at h6
  have hu : 1 ≤ √(m : ℝ) * gRatio A xin b T := one_le_mul_of_one_le_of_one_le hsm hg1
  have hu0 : 0 < √(m : ℝ) * gRatio A xin b T := by linarith
  have h118 : ‖odeSol A xin b T - blk (sol m k m A h xin b) (m * (k + 1))‖ ≤
      ε * ‖odeSol A xin b T‖ / (25 * (√(m : ℝ) * gRatio A xin b T)) := by
    refine h6.trans ?_
    rw [div_le_div_iff₀ hD0 (by positivity)]
    linarith
  have h121 : ‖nrm (odeSol A xin b T) - nrm (blk (sol m k m A h xin b) (m * (k + 1)))‖ ≤
      2 * ε / 25 := by
    refine (nrm_sub_le hq le_rfl h118).trans ?_
    rw [show 2 * (ε * ‖odeSol A xin b T‖ / (25 * (√(m : ℝ) * gRatio A xin b T))) /
        ‖odeSol A xin b T‖ = 2 * ε / 25 / (√(m : ℝ) * gRatio A xin b T) by field_simp]
    exact div_le_self (by positivity) hu
  -- Eq. (120)
  have h7 := theorem7' N A V lam h xin b m k m hV hA hlam hh hAh hm hk5 hm (by rwa [hmh])
    (by rw [hmh, div_le_iff₀ hq]; linarith)
  obtain ⟨h7a, -⟩ := h7
  rw [hmh] at h7a
  have hsol : 0 < ‖sol m k m A h xin b‖ := by
    rcases (norm_nonneg (sol m k m A h xin b)).lt_or_eq with hs | hs
    · exact hs
    · have := h7a 0 (Nat.zero_le _)
      rw [← hs, div_zero] at this
      have : 0 < 1 / √((m : ℝ) + 1 + 77 * m * gRatio A xin b T ^ 2) := by positivity
      linarith
  have hbn : ∀ l, ‖blk (nrm (sol m k m A h xin b)) l‖ = ‖blk (sol m k m A h xin b) l‖ /
      ‖sol m k m A h xin b‖ := by
    intro l
    rw [nrm_eq (sol m k m A h xin b), blk_smul, norm_real_smul (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_eq_div]
  have hbnrm : ∀ l, nrm (blk (nrm (sol m k m A h xin b)) l) = nrm (blk (sol m k m A h xin b) l) := by
    intro l
    rw [nrm_eq (sol m k m A h xin b), blk_smul, nrm_real_smul (inv_pos.2 hsol)]
  -- `δ ≤ ε/(25u)`
  have hδ0 : 0 ≤ deltaP ε gb m := div_nonneg hε.le (mul_nonneg (by positivity) (by linarith))
  have hδ : deltaP ε gb m ≤ ε / (25 * (√(m : ℝ) * gRatio A xin b T)) := by
    refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 25 * √(m : ℝ))
    linarith
  -- each `l ∈ S`
  have hS : ∀ j ≤ m, 1 / (11 * (√(m : ℝ) * gRatio A xin b T)) ≤ ‖blk x' (m * (k + 1) + j)‖ ∧
      ‖nrm (blk x' (m * (k + 1) + j)) - nrm (odeSol A xin b T)‖ ≤ ε := by
    intro j hj
    have hc : ‖blk (nrm (sol m k m A h xin b)) (m * (k + 1) + j) - blk x' (m * (k + 1) + j)‖ ≤
        deltaP ε gb m := by
      rw [← blk_sub]
      exact (norm_blk_le _ _).trans (by rw [norm_sub_rev]; exact hx')
    exact block_step hu hε hε2 hδ0 hδ (by rw [hbn]; exact alpha_lower hm1 hg1 (h7a j hj)) hc
      (by rw [hbnrm, blk_sol_final A m k m h xin b hj]) h121
  refine ⟨?_, fun j hj => ⟨?_, (hS j hj).2⟩⟩
  · -- Eq. (127)
    rw [finalProb, hx1, one_pow, div_one]
    exact prob_bound hm hg1 _ fun j hj => (hS j (Nat.lt_succ_iff.1 (mem_range.1 hj))).1
  · have hpos : 0 < ‖blk x' (m * (k + 1) + j)‖ := lt_of_lt_of_le (by positivity) (hS j hj).1
    exact norm_pos_iff.mp hpos

end

end QCertBench.ODESOLVE
