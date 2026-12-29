import QAlgLib.SVROBUST.Lemma22

/-!
# LIUQSVTSIM: robustness of the singular value transformation (GSLW Lemma 23)

GSLW (arXiv:1806.01838v1) Lemma 23, pp. 24–26: if `‖A − Ã‖ + ‖(A + Ã)/2‖² ≤ 1`, then
`‖P^{(SV)}(A) − P^{(SV)}(Ã)‖ ≤ n √(2/(1 − ‖(A + Ã)/2‖²)) ‖A − Ã‖`. Theorem 28 uses it.

The printed proof, on the enlarged space `F E` of item `SVROBUST` (four copies of `E`), with
`s = ‖(A + Ã)/2‖` and `q = ‖A − Ã‖`:
* `B = (A + Ã)/‖A + Ã‖` and `B̃ = (A − Ã)/‖A − Ã‖` are contractions, and for `x > 1` some unitary has
  the top block row `(√((x−1)/x) B, √(1/x) B̃, ·, ·)`. Here it is `rotInv e' * dil B B̃` with
  `e' = 1/(x − 1)` (item `SVROBUST`'s unitary with two given blocks, then a rotation);
* (36): `x s²/(x − 1) + x q²/4 = 1`, so `W_± = ` the rotation by `(√(x/(x−1)) s, ±√x q/2)` is unitary.
  Here `W_+ = rot e` and `W_− = rotInv e` with `e = q²(x − 1)/(4s²)`;
* the top left blocks of the two products are `A` and `Ã`, and `‖W_+ − W_−‖ = √x q`;
* `x` is the smaller root of (36), so `x ≤ 2/(1 − s²)` (`exists_scale`);
* Theorem 17 for both unitaries, and `‖U⁺_Φ − U⁻_Φ‖ ≤ n ‖U⁺ − U⁻‖` (item `SVROBUST`, `Hybrid`).

The proof divides by `‖A + Ã‖`, so `A + Ã ≠ 0` is a hypothesis here, and the bound needs
`‖(A + Ã)/2‖ < 1`. At `A = Ã` the print's `B̃` is read as `0`, and the same proof runs.
-/

namespace QAlgLib.LIUQSVTSIM

open Polynomial QAlgLib.QSVT QAlgLib.SVROBUST
open QAlgLib.QSPREAL (Achieves)

noncomputable section

set_option linter.unusedSectionVars false

/-! ### The number `x` of (36) -/

/-- **(36) and the bound on its smaller root** (GSLW p. 26). With `S = q² + 4(1 − s²)` the smaller root
of `q²x² − Sx + 4 = 0` is `x = 8/(S + √(S² − 16q²))`. -/
theorem exists_scale {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hq : 0 ≤ q) (h : q + s ^ 2 ≤ 1) :
    ∃ x : ℝ, 1 < x ∧ x * (1 - s ^ 2) ≤ 2 ∧ 4 * x * s ^ 2 + x * (x - 1) * q ^ 2 = 4 * (x - 1) := by
  obtain ⟨S, hS⟩ : ∃ S, S = q ^ 2 + 4 * (1 - s ^ 2) := ⟨_, rfl⟩
  have hs2 : 0 < s ^ 2 := by positivity
  have hs3 : s ^ 2 < 1 := by nlinarith
  have hq1 : q ≤ 1 := by linarith
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hq3 : 0 ≤ q ^ 2 := sq_nonneg q
  have hSpos : 0 < S := by linarith
  have hS5 : S < 5 := by linarith
  have h4q : 4 * q ≤ S := by linarith
  have hdisc : 0 ≤ S ^ 2 - 16 * q ^ 2 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = √(S ^ 2 - 16 * q ^ 2) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hDD : D ^ 2 = S ^ 2 - 16 * q ^ 2 := by
    rw [hD]
    exact Real.sq_sqrt hdisc
  have hD8 : D < 8 - S := by
    rw [hD]
    refine (Real.sqrt_lt' (by linarith)).2 ?_
    nlinarith
  have hy : 0 < S + D := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = 8 / (S + D) := ⟨_, rfl⟩
  have hxy : x * (S + D) = 8 := by
    rw [hx]
    exact div_mul_cancel₀ _ hy.ne'
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [hx, lt_div_iff₀ hy]
    linarith
  · have h1 : x * (4 * (1 - s ^ 2)) ≤ x * (S + D) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    linarith
  · obtain ⟨y, hydef⟩ : ∃ y, y = S + D := ⟨_, rfl⟩
    rw [← hydef] at hxy hy
    have hy2 : y ^ 2 = 2 * S * y - 16 * q ^ 2 := by
      rw [hydef]
      linear_combination hDD
    refine mul_left_cancel₀ (pow_ne_zero 2 hy.ne') ?_
    linear_combination (4 * y * s ^ 2 + (x * y + 8) * q ^ 2 - q ^ 2 * y - 4 * y) * hxy + 4 * hy2 +
      8 * y * hS

/-! ### The two rotations -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem rs_nonneg (ε : ℝ) : 0 ≤ rs ε :=
  mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- `W_− ι y = (cy, −sy, 0, 0)`, a vector of `low`. -/
theorem rotInv_emb_mem_low {ε : ℝ} (y : E) : rotInv ε (emb y) ∈ low := by
  rw [mem_low, rotInv_apply_two, rotInv_apply_three]
  simp [emb_apply]

theorem rotInv_emb_zero {ε : ℝ} (y : E) : rotInv ε (emb y) 0 = (rc ε : ℂ) • y := by
  simp [rotInv_apply_zero, emb_apply]

theorem rotInv_emb_one {ε : ℝ} (y : E) : rotInv ε (emb y) 1 = -(rs ε : ℂ) • y := by
  simp [rotInv_apply_one, emb_apply]

/-- **`‖W_+ − W_−‖ ≤ 2 sin`**: the difference is `v ↦ (−2s v₁, 2s v₀, 0, 0)`. -/
theorem norm_rot_sub_rotInv_le (ε : ℝ) :
    ‖(rot ε : F E →L[ℂ] F E) - rotInv ε‖ ≤ 2 * rs ε := by
  have hs := rs_nonneg ε
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_four]
  have e : ∀ i, ((rot ε - rotInv ε : F E →L[ℂ] F E) v) i = rot ε v i - rotInv ε v i :=
    fun i => rfl
  have e0 : rot ε v 0 - rotInv ε v 0 = ((-(2 * rs ε) : ℝ) : ℂ) • v 1 := by
    rw [rot_apply_zero, rotInv_apply_zero]
    push_cast
    module
  have e1 : rot ε v 1 - rotInv ε v 1 = ((2 * rs ε : ℝ) : ℂ) • v 0 := by
    rw [rot_apply_one, rotInv_apply_one]
    push_cast
    module
  rw [e, e, e, e, e0, e1, rot_apply_two, rot_apply_three, rotInv_apply_two, rotInv_apply_three,
    sub_self, sub_self, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, norm_zero,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, mul_pow, mul_pow, sq_abs]
  have h2 : 0 ≤ (2 * rs ε) ^ 2 * ‖v 2‖ ^ 2 := by positivity
  have h3 : 0 ≤ (2 * rs ε) ^ 2 * ‖v 3‖ ^ 2 := by positivity
  linarith

/-! ### Lemma 23 -/

/-- The first block of `rotInv e' (dil w)` when `w = (cy, c'y, 0, 0)`. -/
theorem pr_rotInv_dil {T₀ T₁ : E →L[ℂ] E} (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) (e' : ℝ) {w : F E}
    (hw : w ∈ low) {c c' : ℂ} {y : E} (h0 : w 0 = c • y) (h1 : w 1 = c' • y) :
    pr (rotInv e' (dil h₀ h₁ w)) =
      ((rc e' : ℂ) * c) • T₀ y + ((rs e' : ℂ) * c') • T₁ y := by
  rw [pr_apply, rotInv_apply_zero, dil_apply h₀ h₁ hw, colMap_apply_zero, colMap_apply_one, h0, h1,
    map_smul, map_smul, smul_smul, smul_smul]

/-- **GSLW Lemma 23** for `Φ`, `P` related by (14), both parities. -/
theorem lemma23_of_achieves {n : ℕ} {Φ : Fin n → ℝ} {P : ℂ[X]} (hA : Achieves Φ P)
    {Pi Pit A At : E →L[ℂ] E} (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (h0 : A + At ≠ 0) (h1 : ‖(1 / 2 : ℂ) • (A + At)‖ < 1)
    (hq : ‖A - At‖ + ‖(1 / 2 : ℂ) • (A + At)‖ ^ 2 ≤ 1)
    {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E} (h : IsSVD Pi Pit A d dt ς ψ ψt)
    {d' dt' : ℕ} {ς' : ℕ → ℝ} {ψ' ψt' : ℕ → E} (h' : IsSVD Pi Pit At d' dt' ς' ψ' ψt') :
    (Odd n → ‖svOdd (polyFun P) d dt ς ψ ψt - svOdd (polyFun P) d' dt' ς' ψ' ψt'‖ ≤
      n * (√(2 / (1 - ‖(1 / 2 : ℂ) • (A + At)‖ ^ 2)) * ‖A - At‖)) ∧
    (Even n → ‖svEven (polyFun P) d ς ψ - svEven (polyFun P) d' ς' ψ'‖ ≤
      n * (√(2 / (1 - ‖(1 / 2 : ℂ) • (A + At)‖ ^ 2)) * ‖A - At‖)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = ‖(1 / 2 : ℂ) • (A + At)‖ := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖A - At‖ := ⟨_, rfl⟩
  rw [← hs] at h1 hq ⊢
  rw [← hqd] at hq ⊢
  have hq0 : 0 ≤ q := hqd ▸ norm_nonneg _
  have hs0 : 0 < s := by
    rw [hs, norm_pos_iff]
    exact smul_ne_zero (by norm_num) h0
  have hs2 : s ^ 2 < 1 := by nlinarith
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_scale hs0 h1 hq0 hq
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 1 := by linarith
  -- the contractions `B` and `B̃`
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : E →L[ℂ] E, T₀ = ((s⁻¹ : ℝ) : ℂ) • ((1 / 2 : ℂ) • (A + At)) := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : E →L[ℂ] E, T₁ = ((q⁻¹ : ℝ) : ℂ) • (A - At) := ⟨_, rfl⟩
  have n0 : ‖T₀‖ ≤ 1 := by
    rw [hT₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le), ← hs,
      inv_mul_cancel₀ hs0.ne']
  have n1 : ‖T₁‖ ≤ 1 := by
    rw [hT₁, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq0), ← hqd]
    exact inv_mul_le_one
  have eT₀ : (s : ℂ) • T₀ = (1 / 2 : ℂ) • (A + At) := by
    rw [hT₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0.ne', Complex.ofReal_one, one_smul]
  have eT₁ : ((q / 2 : ℝ) : ℂ) • T₁ = (1 / 2 : ℂ) • (A - At) := by
    rcases eq_or_lt_of_le hq0 with h00 | h00
    · have hAA : A - At = 0 := norm_eq_zero.mp (by rw [← hqd, ← h00])
      rw [hT₁, hAA, smul_zero, smul_zero, smul_zero]
    · rw [hT₁, smul_smul, ← Complex.ofReal_mul, show q / 2 * q⁻¹ = 1 / 2 by field_simp]
      norm_num
  -- the parameters of the rotations
  obtain ⟨e', he'⟩ : ∃ e' : ℝ, e' = (x - 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = q ^ 2 * (x - 1) / (4 * s ^ 2) := ⟨_, rfl⟩
  have he'0 : 0 ≤ e' := by
    rw [he']
    positivity
  have he0 : 0 ≤ e := by
    rw [he]
    positivity
  have hx' := hx0.ne'
  have hxm' := hxm.ne'
  have hs' := hs0.ne'
  have he4 : e * (4 * s ^ 2) = q ^ 2 * (x - 1) := by
    rw [he]
    exact div_mul_cancel₀ _ (by positivity)
  have f1 : (1 + e')⁻¹ = (x - 1) / x := by
    have : 1 + e' = x / (x - 1) := by
      rw [he', eq_div_iff hxm', add_mul, one_mul, inv_mul_cancel₀ hxm', sub_add_cancel]
    rw [this, inv_div]
  have f2 : 1 + e = (x - 1) / (x * s ^ 2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (1 / 4) * hx3 + (x / 4) * he4
  have g1 : rc e' * rc e = s := by
    refine (sq_eq_sq₀ (mul_nonneg rc_nonneg rc_nonneg) hs0.le).mp ?_
    rw [show (rc e' * rc e) ^ 2 = (rc e' * rc e') * (rc e * rc e) by ring, rc_mul_rc he'0,
      rc_mul_rc he0, f1, f2, inv_div]
    field_simp
  have r1 : rs e * rs e = x * q ^ 2 / 4 := by
    rw [rs_mul_rs he0, f2, he, inv_div]
    field_simp
  have g2 : rs e' * rs e = q / 2 := by
    refine (sq_eq_sq₀ (mul_nonneg (rs_nonneg _) (rs_nonneg _)) (by positivity)).mp ?_
    have hxi : x⁻¹ * x = 1 := inv_mul_cancel₀ hx'
    rw [show (rs e' * rs e) ^ 2 = (rs e' * rs e') * (rs e * rs e) by ring, rs_mul_rs he'0, f1, r1,
      he', div_eq_mul_inv (x - 1), ← mul_assoc (x - 1)⁻¹, inv_mul_cancel₀ hxm', one_mul]
    linear_combination (q ^ 2 / 4) * hxi
  have g3 : 2 * rs e ≤ √(2 / (1 - s ^ 2)) * q := by
    have hb : 0 ≤ √(2 / (1 - s ^ 2)) * q := mul_nonneg (Real.sqrt_nonneg _) hq0
    refine (sq_le_sq₀ (mul_nonneg zero_le_two (rs_nonneg _)) hb).mp ?_
    have hd : 0 < 1 - s ^ 2 := by linarith
    rw [mul_pow √(2 / (1 - s ^ 2)), Real.sq_sqrt (by positivity),
      show (2 * rs e) ^ 2 = 4 * (rs e * rs e) by ring, r1,
      show 4 * (x * q ^ 2 / 4) = x * q ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).mpr hx2) (sq_nonneg q)
  -- the two unitaries and their first blocks
  have hD := dil_mem_unitary n0 n1
  have hUp : rotInv e' * dil n0 n1 * rot e ∈ unitary (F E →L[ℂ] F E) :=
    mul_mem (mul_mem (rotInv_mem_unitary he'0) hD) (rot_mem_unitary he0)
  have hUm : rotInv e' * dil n0 n1 * rotInv e ∈ unitary (F E →L[ℂ] F E) :=
    mul_mem (mul_mem (rotInv_mem_unitary he'0) hD) (rotInv_mem_unitary he0)
  have g1' : (rc e' : ℂ) * (rc e : ℂ) = (s : ℂ) := by exact_mod_cast g1
  have g2' : (rs e' : ℂ) * (rs e : ℂ) = ((q / 2 : ℝ) : ℂ) := by exact_mod_cast g2
  have bp : ∀ y, pr ((rotInv e' * dil n0 n1 * rot e : F E →L[ℂ] F E) (emb y)) = A y := by
    intro y
    show pr (rotInv e' (dil n0 n1 (rot e (emb y)))) = A y
    rw [pr_rotInv_dil n0 n1 e' (rot_emb_mem_low y) (rot_emb_zero y) (rot_emb_one y), g1', g2']
    have : ((s : ℂ) • T₀ + ((q / 2 : ℝ) : ℂ) • T₁) y = A y := by
      rw [eT₀, eT₁, ← smul_add, show A + At + (A - At) = (2 : ℂ) • A by rw [two_smul]; abel,
        smul_smul]
      norm_num
    exact this
  have bm : ∀ y, pr ((rotInv e' * dil n0 n1 * rotInv e : F E →L[ℂ] F E) (emb y)) = At y := by
    intro y
    show pr (rotInv e' (dil n0 n1 (rotInv e (emb y)))) = At y
    rw [pr_rotInv_dil n0 n1 e' (rotInv_emb_mem_low y) (rotInv_emb_zero y) (rotInv_emb_one y), g1',
      mul_neg, g2']
    have : ((s : ℂ) • T₀ - ((q / 2 : ℝ) : ℂ) • T₁) y = At y := by
      rw [eT₀, eT₁, ← smul_sub, show A + At - (A - At) = (2 : ℂ) • At by rw [two_smul]; abel,
        smul_smul]
      norm_num
    rw [neg_smul, ← sub_eq_add_neg]
    exact this
  have hLP := isStarProjection_lift hP
  have hLPt := isStarProjection_lift hPt
  have Hp : IsSVD (lift Pi) (lift Pit) (lift Pit * (rotInv e' * dil n0 n1 * rot e) * lift Pi)
      d dt ς (fun i => emb (ψ i)) (fun i => emb (ψt i)) := by
    rw [compress_lift bp, isSVD_compress hP hPt h]
    exact isSVD_lift h
  have Hm : IsSVD (lift Pi) (lift Pit) (lift Pit * (rotInv e' * dil n0 n1 * rotInv e) * lift Pi)
      d' dt' ς' (fun i => emb (ψ' i)) (fun i => emb (ψt' i)) := by
    rw [compress_lift bm, isSVD_compress hP hPt h']
    exact isSVD_lift h'
  -- the distance of the two unitaries
  have hdist : ‖rotInv e' * dil n0 n1 * rot e - rotInv e' * dil n0 n1 * rotInv e‖ ≤
      √(2 / (1 - s ^ 2)) * q := by
    rw [← mul_sub]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((norm_rot_sub_rotInv_le e).trans g3))
    exact norm_le_one_of_mem_unitary (mul_mem (rotInv_mem_unitary he'0) hD)
  have hbound : ‖Uphi (rotInv e' * dil n0 n1 * rot e) (lift Pi) (lift Pit) Φ -
      Uphi (rotInv e' * dil n0 n1 * rotInv e) (lift Pi) (lift Pit) Φ‖ ≤
      n * (√(2 / (1 - s ^ 2)) * q) :=
    (norm_Uphi_sub_le hUp hUm hLP hLPt Φ).trans (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg n))
  constructor
  · intro hn
    have t1 := theorem17_odd hUp hLP hLPt Hp hA hn
    have t2 := theorem17_odd hUm hLP hLPt Hm hA hn
    rw [svOdd_emb] at t1 t2
    rw [← norm_lift, lift_sub, t1, t2, ← sub_mul, ← mul_sub]
    exact (norm_proj_mul_mul_proj_le hLPt hLP).trans hbound
  · intro hn
    have t1 := theorem17_even hUp hLP hLPt Hp hA hn
    have t2 := theorem17_even hUm hLP hLPt Hm hA hn
    rw [svEven_emb] at t1 t2
    rw [← norm_lift, lift_sub, t1, t2, ← sub_mul, ← mul_sub]
    exact (norm_proj_mul_mul_proj_le hLP hLP).trans hbound

end

end QAlgLib.LIUQSVTSIM
