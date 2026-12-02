import QCertBench.DISCADIAB.Series

/-!
# DISCADIAB: the rotation `V_T = v⁻¹S` (CAS22 (21)–(23), Lemmas 7–9)

For orthogonal projections `P = P_T(s)`, `P' = P_T(s + 1/T)` with `D = P' − P`:
* `S = P'P + Q'Q = I + D(2P − I)` and `SS† = I − D²` ((22), (47));
* `𝓕 = (I − D²)^{−1/2}`, here `cfc (t ↦ 1/√(1 − t)) (D²)`, has the series `∑ c_k D^{2k}` (55);
* `V = v⁻¹S = 𝓕[I + D(2P − I)]` (Lemma 7), unitary, with `VP = P'V`;
* `‖V − I‖ ≤ ‖𝓕 − I‖ + ‖D‖‖𝓕‖` (Lemma 8) and `‖𝓕(D') − 𝓕(D)‖ ≤ ‖D' − D‖ 𝒟₃(r)` ((56)).
-/

namespace QCertBench.DISCADIAB

open Filter Topology
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Norm facts in the `L²` operator norm -/

theorem norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h : ‖(1 : Matrix ι ι ℂ)‖ * ‖(1 : Matrix ι ι ℂ)‖ = ‖(1 : Matrix ι ι ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
  nlinarith [norm_nonneg (1 : Matrix ι ι ℂ)]

theorem norm_pow_le_pow (A : Matrix ι ι ℂ) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using norm_one_le
  · exact norm_pow_le' A hk

theorem norm_unitary_le {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) : ‖U‖ ≤ 1 := by
  have h : ‖U‖ * ‖U‖ = ‖(1 : Matrix ι ι ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, Unitary.star_mul_self_of_mem hU]
  nlinarith [norm_nonneg U, norm_one_le (ι := ι)]

/-- `‖A^m − B^m‖ ≤ m r^{m−1}‖A − B‖` for `‖A‖, ‖B‖ ≤ r`. -/
theorem norm_pow_sub_pow_le {A B : Matrix ι ι ℂ} {r : ℝ} (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) (m : ℕ) :
    ‖A ^ m - B ^ m‖ ≤ m * r ^ (m - 1) * ‖A - B‖ := by
  have hr : 0 ≤ r := (norm_nonneg A).trans hA
  induction m with
  | zero => simp
  | succ m ih =>
    have e : A ^ (m + 1) - B ^ (m + 1) = A * (A ^ m - B ^ m) + (A - B) * B ^ m := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    have hBm : ‖B ^ m‖ ≤ r ^ m := (norm_pow_le_pow B m).trans (pow_le_pow_left₀ (norm_nonneg _) hB m)
    calc ‖A * (A ^ m - B ^ m) + (A - B) * B ^ m‖
        ≤ ‖A‖ * ‖A ^ m - B ^ m‖ + ‖A - B‖ * ‖B ^ m‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ r * (m * r ^ (m - 1) * ‖A - B‖) + ‖A - B‖ * r ^ m := by
          gcongr
      _ = ((m + 1 : ℕ) : ℝ) * r ^ (m + 1 - 1) * ‖A - B‖ := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · rw [show m + 1 - 1 = m by omega, show r ^ m = r * r ^ (m - 1) by
              rw [← pow_succ']; congr 1; omega]
            push_cast; ring

/-! ### Projections -/

theorem idem_word {R : Type*} [Ring R] {p : R} (hp : p * p = p) (x : R) : x * p * p = x * p := by
  rw [mul_assoc, hp]

section Proj

variable {P P' : Matrix ι ι ℂ} (hP : IsStarProjection P) (hP' : IsStarProjection P')
include hP hP'

theorem sub_isSelfAdjoint : IsSelfAdjoint (P' - P) :=
  hP'.isSelfAdjoint.sub hP.isSelfAdjoint

/-- CAS22 (47): `S = I + D(2P − I)`. -/
theorem overlap_eq : overlap P P' = 1 + (P' - P) * (2 * P - 1) := by
  have h := hP.isIdempotentElem.eq
  have e : (P' - P) * (2 * P - 1) = 2 * (P' * P) - P' - 2 * (P * P) + P := by noncomm_ring
  rw [e, h]
  unfold overlap
  noncomm_ring

/-- CAS22 (22): `SS† = I − D²`. -/
theorem overlap_mul_star : overlap P P' * star (overlap P P') = 1 - (P' - P) * (P' - P) := by
  have h := hP.isIdempotentElem.eq
  have h' := hP'.isIdempotentElem.eq
  have s := hP.isSelfAdjoint.star_eq
  have s' := hP'.isSelfAdjoint.star_eq
  unfold overlap
  simp only [star_add, star_mul, star_sub, star_one, s, s']
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h, h',
    idem_word h, idem_word h']
  noncomm_ring

theorem commute_sq_left : Commute ((P' - P) * (P' - P)) P := by
  have h := hP.isIdempotentElem.eq
  have h' := hP'.isIdempotentElem.eq
  unfold Commute SemiconjBy
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h, h',
    idem_word h, idem_word h']
  noncomm_ring

theorem commute_sq_right : Commute ((P' - P) * (P' - P)) P' := by
  have h := hP.isIdempotentElem.eq
  have h' := hP'.isIdempotentElem.eq
  unfold Commute SemiconjBy
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h, h',
    idem_word h, idem_word h']
  noncomm_ring

/-- `S P = P' S` (both are `P'P`). -/
theorem overlap_mul_proj : overlap P P' * P = P' * overlap P P' := by
  have h := hP.isIdempotentElem.eq
  have h' := hP'.isIdempotentElem.eq
  unfold overlap
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h, h',
    idem_word h, idem_word h']
  noncomm_ring

end Proj

/-- `‖2P − I‖ ≤ 1` for an orthogonal projection (a reflection). -/
theorem norm_two_mul_sub_one_le {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    ‖2 * P - 1‖ ≤ 1 := by
  have h := hP.isIdempotentElem.eq
  have e : (2 : Matrix ι ι ℂ) * P - 1 = P - (1 - P) := by noncomm_ring
  have hs : star (P - (1 - P)) = P - (1 - P) := by
    rw [star_sub, star_sub, star_one, hP.isSelfAdjoint.star_eq]
  have hsq : (P - (1 - P)) * (P - (1 - P)) = 1 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, h]
    noncomm_ring
  have : ‖P - (1 - P)‖ * ‖P - (1 - P)‖ = ‖(1 : Matrix ι ι ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, hs, hsq]
  rw [e]
  nlinarith [norm_nonneg (P - (1 - P)), norm_one_le (ι := ι)]

/-! ### `𝓕 = (I − B)^{−1/2}` for `B = D²` -/

/-- `𝓕 = cfc (t ↦ 1/√(1 − t)) B`; with `B = D²` this is CAS22 (46). -/
noncomputable def Fop (B : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc (fun t : ℝ => 1 / √(1 - t)) B

section Fop

variable {B : Matrix ι ι ℂ}

theorem spectrum_abs_le (hB : IsSelfAdjoint B) {t : ℝ} (ht : t ∈ spectrum ℝ B) : |t| ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    rw [spectrum.of_subsingleton] at ht
    exact ht
  · haveI : NormOneClass (Matrix ι ι ℂ) := ⟨CStarRing.norm_one⟩
    simpa using spectrum.norm_le_norm_of_mem ht

/-- CAS22 (55): `𝓕 = ∑ c_k B^k`. -/
theorem hasSum_Fop (hB : IsSelfAdjoint B) (h1 : ‖B‖ < 1) :
    HasSum (fun k => cser k • B ^ k) (Fop B) := by
  have hsum : Summable (fun k => cser k • B ^ k) := by
    refine Summable.of_norm_bounded (g := fun k => cser k * ‖B‖ ^ k) ?_ fun k => ?_
    · exact (hasSum_cser (x := ‖B‖) (by rwa [abs_of_nonneg (norm_nonneg B)])).summable
    · rw [norm_smul, Real.norm_of_nonneg (cser_nonneg k)]
      exact mul_le_mul_of_nonneg_left (norm_pow_le_pow B k) (cser_nonneg k)
  -- the partial sums are `cfc` of the scalar partial sums, which converge uniformly on `σ(B)`
  have hpart : ∀ N, ∑ k ∈ Finset.range N, cser k • B ^ k =
      cfc (fun t : ℝ => ∑ k ∈ Finset.range N, cser k * t ^ k) B := by
    intro N
    have e : (fun t : ℝ => ∑ k ∈ Finset.range N, cser k * t ^ k) =
        ∑ k ∈ Finset.range N, (fun t : ℝ => cser k * t ^ k) := by
      ext t; simp [Finset.sum_apply]
    rw [e, cfc_sum (hf := fun k _ => (by fun_prop : Continuous fun t : ℝ => cser k * t ^ k).continuousOn)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cfc_const_mul (cser k) (fun t => t ^ k) B, cfc_pow_id B k hB]
  have htail : Tendsto (fun N => ∑' k, cser (k + N) * ‖B‖ ^ (k + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add fun k => cser k * ‖B‖ ^ k
  have hlim : Tendsto (fun N => ∑ k ∈ Finset.range N, cser k • B ^ k) atTop (𝓝 (Fop B)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    rw [hpart, Fop, ← cfc_sub (hf := by fun_prop) (hg := ?_)]
    · refine norm_cfc_le (tsum_nonneg fun k => mul_nonneg (cser_nonneg _)
        (pow_nonneg (norm_nonneg _) _)) fun t ht => ?_
      have hta := (spectrum_abs_le hB ht)
      have hts : |t| < 1 := hta.trans_lt h1
      have hs := hasSum_cser hts
      rw [← (hs.tsum_eq), ← Summable.sum_add_tsum_nat_add N hs.summable, sub_add_cancel_left,
        norm_neg]
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact (hs.summable.norm.comp_injective (add_left_injective N))
      · refine Summable.tsum_le_tsum (fun k => ?_) ?_ ?_
        · rw [norm_mul, Real.norm_of_nonneg (cser_nonneg _), norm_pow, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hta _)
            (cser_nonneg _)
        · exact (hs.summable.norm.comp_injective (add_left_injective N)).congr fun k => by
            simp [norm_mul, Real.norm_of_nonneg (cser_nonneg _)]
        · exact ((hasSum_cser (x := ‖B‖) (by rwa [abs_of_nonneg (norm_nonneg B)])).summable.comp_injective
            (add_left_injective N))
    · refine ContinuousOn.div continuousOn_const ?_ fun t ht => ?_
      · fun_prop
      · have := (spectrum_abs_le hB ht).trans_lt h1
        have : 0 < 1 - t := by linarith [le_abs_self t]
        positivity
  have := hsum.hasSum
  rwa [tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim] at this

theorem isSelfAdjoint_Fop (B : Matrix ι ι ℂ) : IsSelfAdjoint (Fop B) := cfc_predicate _ _

theorem commute_Fop {X : Matrix ι ι ℂ} (h : Commute B X) : Commute (Fop B) X :=
  h.cfc_real _

/-- `‖𝓕‖ ≤ (1 − ‖B‖)^{−1/2}`. -/
theorem norm_Fop_le (hB : IsSelfAdjoint B) (h1 : ‖B‖ < 1) : ‖Fop B‖ ≤ 1 / √(1 - ‖B‖) := by
  have hs := hasSum_cser (x := ‖B‖) (by rwa [abs_of_nonneg (norm_nonneg B)])
  refine (hasSum_Fop hB h1).norm_le_of_bounded hs fun k => ?_
  rw [norm_smul, Real.norm_of_nonneg (cser_nonneg k)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_pow B k) (cser_nonneg k)

/-- CAS22 (D6): `‖𝓕 − I‖ ≤ (1 − ‖B‖)^{−1/2} − 1`. -/
theorem norm_Fop_sub_one_le (hB : IsSelfAdjoint B) (h1 : ‖B‖ < 1) :
    ‖Fop B - 1‖ ≤ 1 / √(1 - ‖B‖) - 1 := by
  have hs := hasSum_cser (x := ‖B‖) (by rwa [abs_of_nonneg (norm_nonneg B)])
  have hF := hasSum_Fop hB h1
  -- drop the `k = 0` term, which is `1` on both sides
  have hF' := (hasSum_nat_add_iff' 1).mpr hF
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, cser_zero, one_smul, mul_one]
    at hF' hs'
  refine hF'.norm_le_of_bounded hs' fun k => ?_
  rw [norm_smul, Real.norm_of_nonneg (cser_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_pow B _) (cser_nonneg _)

/-- `𝓕 · √(1 − B) = 1`. -/
theorem Fop_mul_sqrt (hB : IsSelfAdjoint B) (h1 : ‖B‖ < 1) :
    Fop B * cfc (fun t : ℝ => √(1 - t)) B = 1 := by
  rw [Fop, ← cfc_mul (hf := ?_) (hg := by fun_prop), ← cfc_const_one ℝ B]
  · refine cfc_congr fun t ht => ?_
    have := (spectrum_abs_le hB ht).trans_lt h1
    have h0 : 0 < 1 - t := by linarith [le_abs_self t]
    have : 0 < √(1 - t) := Real.sqrt_pos.mpr h0
    field_simp
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
    have := (spectrum_abs_le hB ht).trans_lt h1
    have : 0 < 1 - t := by linarith [le_abs_self t]
    positivity

/-- `𝓕²(1 − B) = 1`. -/
theorem Fop_mul_Fop_mul (hB : IsSelfAdjoint B) (h1 : ‖B‖ < 1) :
    Fop B * Fop B * (1 - B) = 1 := by
  have e : (1 : Matrix ι ι ℂ) - B = cfc (fun t : ℝ => 1 - t) B := by
    rw [cfc_sub (hf := by fun_prop) (hg := by fun_prop), cfc_const_one ℝ B, cfc_id' ℝ B]
  have hc : ContinuousOn (fun t : ℝ => 1 / √(1 - t)) (spectrum ℝ B) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
    have := (spectrum_abs_le hB ht).trans_lt h1
    have : 0 < 1 - t := by linarith [le_abs_self t]
    positivity
  rw [e, Fop, ← cfc_mul (hf := hc) (hg := hc), ← cfc_mul (hf := by fun_prop) (hg := by fun_prop),
    ← cfc_const_one ℝ B]
  refine cfc_congr fun t ht => ?_
  have := (spectrum_abs_le hB ht).trans_lt h1
  have h0 : 0 < 1 - t := by linarith [le_abs_self t]
  have hs : √(1 - t) * √(1 - t) = 1 - t := Real.mul_self_sqrt h0.le
  have : 0 < √(1 - t) := Real.sqrt_pos.mpr h0
  field_simp
  linarith

/-- CAS22 (56): `‖𝓕(D'²) − 𝓕(D²)‖ ≤ ‖D' − D‖ 𝒟₃(r)` for `‖D‖, ‖D'‖ ≤ r < 1`. -/
theorem norm_Fop_sub_le {D D' : Matrix ι ι ℂ} (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D')
    {r : ℝ} (hr : ‖D‖ ≤ r) (hr' : ‖D'‖ ≤ r) (h1 : r < 1) :
    ‖Fop (D' * D') - Fop (D * D)‖ ≤ ‖D' - D‖ * D₃ r := by
  have hr0 : 0 ≤ r := (norm_nonneg D).trans hr
  have hsq : ∀ {E : Matrix ι ι ℂ}, IsSelfAdjoint E → ‖E‖ ≤ r →
      IsSelfAdjoint (E * E) ∧ ‖E * E‖ < 1 := by
    intro E hE hEr
    refine ⟨by simpa [sq] using hE.pow 2, ?_⟩
    calc ‖E * E‖ ≤ ‖E‖ * ‖E‖ := norm_mul_le _ _
      _ ≤ r * r := by gcongr
      _ < 1 := by nlinarith
  obtain ⟨hB, hB1⟩ := hsq hD hr
  obtain ⟨hB', hB1'⟩ := hsq hD' hr'
  have hdiff := (hasSum_Fop hB' hB1').sub (hasSum_Fop hB hB1)
  have hmaj := (hasSum_D₃ hr0 h1).mul_left ‖D' - D‖
  refine hdiff.norm_le_of_bounded hmaj fun k => ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (cser_nonneg k), ← sq, ← sq, ← pow_mul, ← pow_mul]
  have := norm_pow_sub_pow_le hr' hr (2 * k)
  calc cser k * ‖D' ^ (2 * k) - D ^ (2 * k)‖
      ≤ cser k * (((2 * k : ℕ) : ℝ) * r ^ (2 * k - 1) * ‖D' - D‖) :=
        mul_le_mul_of_nonneg_left this (cser_nonneg k)
    _ = ‖D' - D‖ * (cser k * (2 * k) * r ^ (2 * k - 1)) := by push_cast; ring

end Fop

end QCertBench.DISCADIAB
