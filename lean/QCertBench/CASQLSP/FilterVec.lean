import QCertBench.CASQLSP.AdStage
import QCertBench.EIGFILTER.Main

/-!
# CASQLSP: the eigenstate filter on the final Hamiltonian, on vectors

LT20's filter `R_ℓ(H(1); Δ̃)` (item `EIGFILTER`) with `ℓ = ⌈3κ log(6/ε)⌉` and `Δ̃ = 1/(4κ)`, applied to
`H(1) = H̃(π/2)`, whose nonzero eigenvalues have `|μ| ≥ 1/(√2κ)` (`gap_Htil`):
* `filter_bound`: `‖R_ℓ(H(1)) − P₀‖ ≤ ε/3`, `P₀` the projection onto the kernel (`filterBound`);
* `filter_vec`: for a vector `k` fixed by `σ_z` on `a₄` with `‖k − c·kEnd‖ ≤ 1/8`, `‖R_ℓ k‖ ≥ 13/16`, and
  `R_ℓ k/‖R_ℓ k‖` is within `ε` of `u·kEnd` for a phase `u`. `σ_z` anticommutes with `H(1)`, so it
  commutes with the even `R_ℓ`; the zero-energy vectors fixed by it are multiples of `kEnd`
  (`Htil_pi2_unique`). This is where the symmetry replaces CAS22 App. G for the filter.
-/

namespace QCertBench.CASQLSP

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.EIGFILTER (Rpoly eigProj shifted filterBound lemma2ii)
open QCertBench.QSPCHAR (IsEvenPoly)
open QCertBench.AA (act_mul_apply)
open QCertBench.QSP (anc anc_mul)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-! ## The final Hamiltonian -/

/-- `H(1) = H̃(π/2)` on `a₄, a₁, sys`. -/
abbrev Hfin (A : Op n) (b' : State n) : Op (Sy n) := Htil (Real.pi / 2) A (Pb b')

lemma Htil_isHermitian (φ : ℝ) (A : Op n) {P : Op n} (hP : Pᴴ = P) : (Htil φ A P).IsHermitian := by
  unfold Htil
  rw [IsHermitian, conjTranspose_add, anc_conjTranspose, anc_conjTranspose, E10_ct, E01_ct,
    conjTranspose_mul, conjTranspose_mul, Qb_ct hP, Atil_ct]
  exact add_comm _ _

lemma Zm_mul_E10 : Zm * E10 = -E10 := by m2
lemma E10_mul_Zm : E10 * Zm = E10 := by m2
lemma Zm_mul_E01 : Zm * E01 = E01 := by m2
lemma E01_mul_Zm : E01 * Zm = -E01 := by m2

/-- `σ_z` on `a₄` anticommutes with `H̃`. -/
lemma Z_mul_Htil (φ : ℝ) (A P : Op n) :
    anc Zm 1 * Htil φ A P = -(Htil φ A P * anc Zm 1) := by
  unfold Htil
  rw [Matrix.mul_add, Matrix.add_mul, anc_mul, anc_mul, anc_mul, anc_mul, Zm_mul_E10, E10_mul_Zm,
    Zm_mul_E01, E01_mul_Zm, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    anc_neg_left, anc_neg_left]
  abel

lemma Zs_sq : anc Zm (1 : Op n) * anc Zm 1 = 1 := by
  rw [anc_mul, Zm_mul_Zm, Matrix.one_mul, QSP.anc_one]

lemma Zs_ct : (anc Zm (1 : Op n))ᴴ = anc Zm 1 := by
  rw [anc_conjTranspose, Zm_ct, conjTranspose_one]

lemma Z_pow_Htil (φ : ℝ) (A P : Op n) (j : ℕ) :
    anc Zm 1 * Htil φ A P ^ j = (-1 : ℂ) ^ j • (Htil φ A P ^ j * anc Zm 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, Z_mul_Htil,
      Matrix.mul_neg, pow_succ, ← Matrix.mul_assoc]
    rw [mul_neg_one, neg_smul, smul_neg]

/-- `σ_z` on `a₄` commutes with an even polynomial of `H̃`. -/
lemma Z_mul_aeval_even (φ : ℝ) (A P : Op n) {p : ℝ[X]} (hp : IsEvenPoly p) :
    anc Zm 1 * aeval (Htil φ A P) p = aeval (Htil φ A P) p * anc Zm 1 := by
  rw [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Z_pow_Htil, Matrix.smul_mul]
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow, one_smul]
  · rw [hp j ho, zero_smul, zero_smul]

/-- An operator applied to a null vector of `H`: `p(H)v = p(0)v`. -/
lemma act_aeval_of_null {k : ℕ} {H : Op k} {v : State k} (hv : act H v = 0) (p : ℝ[X]) :
    act (aeval H p) v = ((p.eval 0 : ℝ) : ℂ) • v := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, act_smul, act_one]
    rfl
  | add p q hp hq =>
    rw [map_add, act_add, ContinuousLinearMap.add_apply, hp, hq, eval_add, Complex.ofReal_add, add_smul]
  | monomial j a _ =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, act_mul_apply, hv, map_zero]
    simp

lemma norm_kEnd' {A : Op n} (hA : IsUnit A) {b' : State n} (hb : ‖b'‖ = 1) : ‖kEnd A b'‖ = 1 :=
  norm_kEnd hA (by intro h; rw [h, norm_zero] at hb; exact zero_ne_one hb)

lemma zero_mem_realSpectrum {A : Op n} (hA : IsUnit A) {b' : State n} (hb : ‖b'‖ = 1) :
    (0 : ℝ) ∈ ADIABATIC.realSpectrum (Hfin A b') := by
  show ((0 : ℝ) : ℂ) ∈ spectrum ℂ (Hfin A b')
  rw [mem_spectrum_iff_eigen]
  refine ⟨kEnd A b', fun h => ?_, ?_⟩
  · have := norm_kEnd' hA hb; rw [h, norm_zero] at this; exact zero_ne_one this
  · show act (Hfin A b') (kEnd A b') = _
    rw [Htil_pi2_kEnd hA hb, Complex.ofReal_zero, zero_smul]

lemma gap_Hfin {A : Op n} (hA : IsUnit A) {b' : State n} (hb : ‖b'‖ = 1) {κ : ℝ} (hκ : 1 ≤ κ)
    (hAinv : ‖A⁻¹‖ ≤ κ) :
    ∀ μ ∈ ADIABATIC.realSpectrum (Hfin A b'), μ ≠ 0 → 1 / (2 * κ) ≤ |μ - 0| := by
  intro μ hμ hμ0
  have hμ' : (μ : ℂ) ∈ spectrum ℂ (Hfin A b') := hμ
  rw [mem_spectrum_iff_eigen] at hμ'
  obtain ⟨v, hv, hev⟩ := hμ'
  have hg := gap_Htil (Real.pi / 2) hA (by linarith) hAinv (Pb_sq hb) (Pb_ct b') hμ0 hv hev
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at hg
  rw [sub_zero]
  have hκ0 : 0 < κ := by linarith
  have h1 : (1 / (2 * κ)) ^ 2 ≤ |μ| ^ 2 := by
    rw [sq_abs]
    have : (1 / (2 * κ)) ^ 2 = 1 / (4 * κ ^ 2) := by ring
    rw [this]
    have h2 : 1 / (4 * κ ^ 2) ≤ (0 ^ 2 + 1 ^ 2 / κ ^ 2) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      field_simp
      nlinarith
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by norm_num)).1 h1

/-! ## The filter -/

/-- `ℓ = ⌈3κ log(6/ε)⌉`. -/
def ellF (κ ε : ℝ) : ℕ := ⌈3 * κ * Real.log (6 / ε)⌉₊

/-- `Δ̃ = 1/(4κ)`. -/
def dtF (κ : ℝ) : ℝ := 1 / (4 * κ)

/-- The filter `R_ℓ(H(1); Δ̃)`. -/
def Rfil (A : Op n) (b' : State n) (κ ε : ℝ) : Op (Sy n) :=
  aeval (Hfin A b') (Rpoly (ellF κ ε) (dtF κ))

lemma dtF_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < dtF κ := by
  unfold dtF
  have : 0 < κ := by linarith
  positivity

lemma dtF_le {κ : ℝ} (hκ : 1 ≤ κ) : dtF κ ≤ 1 / √12 := by
  unfold dtF
  have h12 : √(12 : ℝ) ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma filter_bound {A : Op n} (hA : IsUnit A) {b' : State n} (hb : ‖b'‖ = 1) {κ ε : ℝ} (hκ : 1 ≤ κ)
    (hAinv : ‖A⁻¹‖ ≤ κ) (hHn : ‖Hfin A b'‖ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ‖Rfil A b' κ ε - eigProj (Hfin A b') 0‖ ≤ ε / 3 := by
  have hκ0 : 0 < κ := by linarith
  have hH := Htil_isHermitian (Real.pi / 2) A (Pb_ct b')
  have hdt : dtF κ ≤ 1 / (2 * κ) / (2 * 1) := by unfold dtF; rw [div_div]; ring_nf; rfl
  have hfb := filterBound (Qubits (Sy n)) (Hfin A b') 1 0 (1 / (2 * κ)) (dtF κ) (ellF κ ε) hH one_pos
    hHn (zero_mem_realSpectrum hA hb) (gap_Hfin hA hb hκ hAinv) (dtF_pos hκ) hdt (dtF_le hκ)
  have hsh : shifted (Hfin A b') 1 0 = Hfin A b' := by
    simp [shifted]
  rw [hsh] at hfb
  refine hfb.trans ?_
  have hκ0 : 0 < κ := by linarith
  have h6 : 1 ≤ 6 / ε := by rw [le_div_iff₀ hε]; linarith
  have hlog : 0 ≤ Real.log (6 / ε) := Real.log_nonneg h6
  have hℓ : 3 * κ * Real.log (6 / ε) ≤ ellF κ ε := Nat.le_ceil _
  have hs : (4 : ℝ) / 3 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hkey : Real.log (6 / ε) ≤ √2 * ellF κ ε * dtF κ := by
    unfold dtF
    have h1 : √2 * (3 * κ * Real.log (6 / ε)) * (1 / (4 * κ)) ≤ √2 * ellF κ ε * (1 / (4 * κ)) := by
      gcongr
    have e : √2 * (3 * κ * Real.log (6 / ε)) * (1 / (4 * κ)) = (3 * √2 / 4) * Real.log (6 / ε) := by
      field_simp
    nlinarith
  calc 2 * Real.exp (-(√2 * ellF κ ε * dtF κ)) ≤ 2 * Real.exp (-Real.log (6 / ε)) := by
        gcongr
    _ = ε / 3 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
        ring

/-! ## Normalizing a vector near a line -/

/-- If `w = βe + r` with `‖e‖ = 1` and `‖r‖ < ‖w‖`, then `w/‖w‖` is within `2‖r‖/‖w‖` of `ue` for a
phase `u`. -/
lemma normalize_near {k : ℕ} {w e r : State k} {β : ℂ} (he : ‖e‖ = 1) (hw : w = β • e + r)
    (hr : ‖r‖ < ‖w‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖((‖w‖ : ℝ) : ℂ)⁻¹ • w - u • e‖ ≤ 2 * ‖r‖ / ‖w‖ := by
  have hwn : 0 < ‖w‖ := (norm_nonneg r).trans_lt hr
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hw
    rw [hw] at hr
    exact lt_irrefl _ hr
  have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ
  set s : ℂ := ((‖w‖ : ℝ) : ℂ) with hs
  set t : ℂ := ((‖β‖ : ℝ) : ℂ) with ht
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast hwn.ne'
  have ht0 : t ≠ 0 := by rw [ht]; exact_mod_cast hβn.ne'
  set u : ℂ := β * t⁻¹ with hu
  have hβu : β = t * u := by rw [hu]; field_simp
  refine ⟨u, ?_, ?_⟩
  · rw [hu, norm_mul, norm_inv, ht, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      mul_inv_cancel₀ hβn.ne']
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_mul, norm_inv, ht, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      mul_inv_cancel₀ hβn.ne']
  have e1 : s⁻¹ • w - u • e = s⁻¹ • (r + (t - s) • (u • e)) := by
    have : w - s • (u • e) = r + (t - s) • (u • e) := by
      rw [hw, hβu, mul_smul, sub_smul]; abel
    rw [← this, smul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have hts : ‖t - s‖ ≤ ‖r‖ := by
    have e2 : t - s = (((‖β‖ - ‖w‖ : ℝ)) : ℂ) := by rw [ht, hs]; push_cast; ring
    rw [e2, Complex.norm_real, Real.norm_eq_abs]
    have h3 := abs_norm_sub_norm_le (β • e) w
    rw [norm_smul, he, mul_one] at h3
    have : β • e - w = -r := by rw [hw]; abel
    rw [this, norm_neg] at h3
    exact h3
  rw [e1, norm_smul, norm_inv, hs, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have h4 : ‖r + (t - s) • (u • e)‖ ≤ 2 * ‖r‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hu1, he, mul_one, mul_one]
    linarith
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h4 hwn.le

/-! ## The filter on the output of the adiabatic stage -/

set_option synthInstance.maxHeartbeats 400000 in
open Submodule in
lemma eigProj_isStarProjection {k : ℕ} (H : Op k) (lam : ℝ) : IsStarProjection (eigProj H lam) := by
  have h : IsStarProjection (RIESZ.spectralSubspace H (Set.Icc lam lam)).starProjection :=
    isStarProjection_starProjection
  refine ⟨?_, ?_⟩
  · show eigProj H lam * eigProj H lam = eigProj H lam
    unfold eigProj ADIABATIC.bandProjection
    rw [← map_mul, h.isIdempotentElem.eq]
  · show star (eigProj H lam) = eigProj H lam
    unfold eigProj ADIABATIC.bandProjection
    rw [← map_star, h.isSelfAdjoint.star_eq]

lemma H_mul_eigProj_zero {k : ℕ} {H : Op k} (hH : H.IsHermitian) : H * eigProj H 0 = 0 := by
  rw [eigProj, ADIABATIC.bandProjection_eq hH]
  have e : H * CAUCHY.hermFun hH (RIESZ.ind (Set.Icc 0 0)) =
      CAUCHY.hermFun hH (fun u => u) * CAUCHY.hermFun hH (RIESZ.ind (Set.Icc 0 0)) := by
    rw [CAUCHY.hermFun_id hH]
  rw [e, CAUCHY.hermFun_mul, CAUCHY.hermFun_congr hH (g' := fun _ => 0), CAUCHY.hermFun_const, zero_smul]
  intro j
  by_cases hj : hH.eigenvalues j ∈ Set.Icc (0 : ℝ) 0
  · have : hH.eigenvalues j = 0 := le_antisymm hj.2 hj.1
    rw [this]; simp
  · rw [RIESZ.ind_ofReal_of_notMem hj, mul_zero]

/-- **The filter on a vector near `c·kEnd` fixed by `σ_z` on `a₄`.** -/
theorem filter_vec {A : Op n} (hA : IsUnit A) {b' : State n} (hb : ‖b'‖ = 1) {κ ε : ℝ} (hκ : 1 ≤ κ)
    (hAinv : ‖A⁻¹‖ ≤ κ) (hHn : ‖Hfin A b'‖ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {k : State (Sy n)} (hk : act (anc Zm 1) k = k) {c : ℂ} (hc : ‖c‖ = 1)
    (hkc : ‖k - c • kEnd A b'‖ ≤ 1 / 8) :
    13 / 16 ≤ ‖act (Rfil A b' κ ε) k‖ ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
      ‖((‖act (Rfil A b' κ ε) k‖ : ℝ) : ℂ)⁻¹ • act (Rfil A b' κ ε) k - u • kEnd A b'‖ ≤ ε := by
  set R := Rfil A b' κ ε with hRdef
  set P0 := eigProj (Hfin A b') 0 with hP0def
  set e := kEnd A b' with hedef
  set Z : Op (Sy n) := anc Zm 1 with hZdef
  have hH := Htil_isHermitian (Real.pi / 2) A (Pb_ct b')
  have he1 : ‖e‖ = 1 := norm_kEnd' hA hb
  have hRP := filter_bound hA hb hκ hAinv hHn hε hε1
  have hP0n : ‖P0‖ ≤ 1 := norm_starProj_le (eigProj_isStarProjection _ _)
  have hHP0 : Hfin A b' * P0 = 0 := H_mul_eigProj_zero hH
  have hRn : ‖R‖ ≤ 7 / 6 := by
    have : ‖R‖ ≤ ‖P0‖ + ‖R - P0‖ := by
      have := norm_add_le P0 (R - P0); rwa [add_sub_cancel] at this
    linarith
  have hdt0 := dtF_pos hκ
  have hdt1 : dtF κ < 1 := (dtF_le hκ).trans_lt (by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) < √12 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact this)
  have hRe : act R e = e := by
    rw [hRdef, Rfil, act_aeval_of_null (Htil_pi2_kEnd hA hb),
      (lemma2ii _ _ hdt0 (dtF_le hκ)).2, Complex.ofReal_one, one_smul]
  have hZR : Z * R = R * Z :=
    Z_mul_aeval_even _ _ _ (EIGFILTER.shape _ _ hdt0 hdt1).2
  have hZn : ‖Z‖ ≤ 1 := norm_le_one_of_inv Zs_ct Zs_sq
  -- the output and its symmetry
  set w := act R k with hwdef
  have hZw : act Z w = w := by rw [hwdef, ← act_mul_apply, hZR, act_mul_apply, hk]
  have hkn : ‖k‖ ≤ 9 / 8 := by
    have := norm_add_le (c • e) (k - c • e)
    rw [add_sub_cancel, norm_smul, hc, he1, one_mul] at this
    linarith
  -- the kernel part, symmetrized
  set v := act P0 k with hvdef
  have hHv : act (Hfin A b') v = 0 := by rw [hvdef, ← act_mul_apply, hHP0]; simp [act]
  have hHZv : act (Hfin A b') (act Z v) = 0 := by
    have hHZ : Hfin A b' * Z = -(Z * Hfin A b') := by rw [Z_mul_Htil, neg_neg]
    rw [← act_mul_apply, hHZ, show -(Z * Hfin A b') = (-1 : ℂ) • (Z * Hfin A b') by rw [neg_one_smul],
      act_smul, ContinuousLinearMap.smul_apply, act_mul_apply, hHv, map_zero, smul_zero]
  set v' := (1 / 2 : ℂ) • (v + act Z v) with hv'def
  have hHv' : act (Hfin A b') v' = 0 := by
    rw [hv'def, map_smul, map_add, hHv, hHZv, add_zero, smul_zero]
  have hZv' : act Z v' = v' := by
    rw [hv'def, map_smul, map_add, ← act_mul_apply Z Z, Zs_sq, act_one, ContinuousLinearMap.one_apply,
      add_comm]
  obtain ⟨β, hβ⟩ := Htil_pi2_unique hA hb hHv' hZv'
  -- `w` is near `v'`
  have hwv : ‖w - v‖ ≤ ε / 3 * (9 / 8) := by
    have : w - v = act (R - P0) k := by rw [hwdef, hvdef, act_sub_apply]
    rw [this]
    refine (norm_act_le _ _).trans ?_
    exact mul_le_mul hRP hkn (norm_nonneg _) (by linarith)
  have hwv' : ‖w - v'‖ ≤ ε / 3 * (9 / 8) := by
    have e1 : w - v' = (1 / 2 : ℂ) • ((w - v) + act Z (w - v)) := by
      rw [map_sub, hZw, hv'def]
      have : w = (1 / 2 : ℂ) • (w + w) := by
        rw [← two_smul ℂ w, smul_smul]; norm_num
      conv_lhs => rw [this]
      rw [← smul_sub]; congr 1; abel
    rw [e1, norm_smul]
    have h2 : ‖act Z (w - v)‖ ≤ ‖w - v‖ := (norm_act_le _ _).trans (by nlinarith [norm_nonneg (w - v)])
    have h3 := norm_add_le (w - v) (act Z (w - v))
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    linarith
  -- the norm of `w`
  have hwn : 13 / 16 ≤ ‖w‖ := by
    have e2 : w = c • e + act R (k - c • e) := by
      rw [hwdef, map_sub, map_smul, hRe]; abel
    have h1 : ‖act R (k - c • e)‖ ≤ 7 / 6 * (1 / 8) :=
      (norm_act_le _ _).trans (mul_le_mul hRn hkc (norm_nonneg _) (by norm_num))
    have h2 := norm_sub_norm_le (c • e) (-act R (k - c • e))
    rw [sub_neg_eq_add, ← e2, norm_neg, norm_smul, hc, he1, one_mul] at h2
    linarith
  refine ⟨hwn, ?_⟩
  have hr : ‖w - β • e‖ < ‖w‖ := by
    rw [← hβ]; linarith
  obtain ⟨u, hu, hd⟩ := normalize_near he1 (show w = β • e + (w - β • e) by abel) hr
  refine ⟨u, hu, hd.trans ?_⟩
  rw [← hβ, div_le_iff₀ (by linarith)]
  nlinarith

end

end QCertBench.CASQLSP
