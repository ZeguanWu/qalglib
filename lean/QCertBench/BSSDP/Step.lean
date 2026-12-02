import QCertBench.BSSDP.Statement
import QCertBench.MMW.RunTools
import QCertBench.TRACEDIST.Basic

/-!
# BSSDP: one round of Algorithm 3

The facts about a single round that the proof of Theorem 4 (BS16 pp. 16–18) uses, on the events of
`Run.Succeeds` (`ITEM.md`, the route of the proof):
* Hölder's inequality `|tr(HX)| ≤ w‖X‖₁` for `−wI ⪯ H ⪯ wI` and a Hermitian `X`, through the eigenbasis
  of `X` (the Gibbs sampler's error, step 7);
* Loewner bounds of sums, and `M^{(t)}` in `[0, I]` when `εN_t + 1 ≤ 2α` (Eq. (59));
* `y^{(t)} ≥ 0` with `Σ_i y^{(t)}_i = εN_t < α + ε` (step 2, `N_t ≤ ⌈α/ε⌉`);
* `b · y^{(t)} ≤ α + (α + ε)(R + 1)ε` (step 2's second test and the event (43));
* `Σ_i y^{(t)}_i tr(A_iρ^{(t)}) − tr(Cρ^{(t)}) ≥ −ε/2 − 2ε(α + ε)` (step 2's first test, the accuracy of `f`
  and the event (42)), hence `tr(M̂^{(t)}ρ^{(t)}) ≥ 1/2 − 3ε/4` for `α ≥ 1` and `ε ≤ 1/28`;
* the first iterate is `I/n`, the start `ρ^{(1)}` of Algorithm 3.
-/

namespace QCertBench.BSSDP

open Matrix QCertBench.MMW QCertBench.DENSITY QCertBench.TRACEDIST
open scoped ComplexOrder

noncomputable section

/-! ## Matrices -/

section Mat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eWeight_add {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (Y Z : Matrix ι ι ℂ) (i : ι) :
    eWeight hA (Y + Z) i = eWeight hA Y i + eWeight hA Z i := by
  simp [eWeight, Matrix.mul_add, Matrix.add_mul]

lemma eWeight_sub {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (Y Z : Matrix ι ι ℂ) (i : ι) :
    eWeight hA (Y - Z) i = eWeight hA Y i - eWeight hA Z i := by
  simp [eWeight, Matrix.mul_sub, Matrix.sub_mul]

lemma eWeight_smul_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) (i : ι) :
    eWeight hA (((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) i = c := by
  simp [eWeight, star_mul_eU]

/-- `|w_i(H)| ≤ w` for the weights of `H` in any eigenbasis when `−wI ⪯ H ⪯ wI`. -/
lemma abs_eWeight_le {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) {w : ℝ} (hH : NormLE H w) (i : ι) :
    |eWeight hA H i| ≤ w := by
  have h1 := eWeight_nonneg hA hH.1 i
  have h2 := eWeight_nonneg hA hH.2 i
  rw [eWeight_sub, eWeight_smul_one] at h1
  rw [eWeight_add, eWeight_smul_one] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Hölder's inequality** `|tr(HX)| ≤ w‖X‖₁` for `−wI ⪯ H ⪯ wI` and a Hermitian `X`: in the eigenbasis
of `X`, `tr(HX) = Σ_k λ_k(X) ⟨v_k, Hv_k⟩` with `|⟨v_k, Hv_k⟩| ≤ w`, and `‖X‖₁ = Σ_k |λ_k(X)|`. -/
lemma abs_ip_le {H X : Matrix ι ι ℂ} (hX : X.IsHermitian) {w : ℝ} (hH : NormLE H w) :
    |ip H X| ≤ w * traceNorm X := by
  rw [ip_comm, ip_eq_sum hX, traceNorm_of_isHermitian hX, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, mul_comm w]
  exact mul_le_mul_of_nonneg_left (abs_eWeight_le hX hH k) (abs_nonneg _)

/-- `tr(DX) ≤ w tr X` for `−wI ⪯ D ⪯ wI` and `X ⪰ 0`. -/
lemma ip_le_of_normLE {D X : Matrix ι ι ℂ} {w : ℝ} (hD : NormLE D w) (hX : X.PosSemidef) :
    ip D X ≤ w * X.trace.re := by
  have h := ip_nonneg hD.1 hX
  rw [ip_sub, ip_real_smul, ip_one] at h
  linarith

omit [DecidableEq ι] in
lemma ip_sub_right (A X Y : Matrix ι ι ℂ) : ip A (X - Y) = ip A X - ip A Y := by
  simp [ip, Matrix.mul_sub, Matrix.trace_sub]

/-! ### Loewner bounds -/

omit [Fintype ι] in
lemma normLE_zero : NormLE (0 : Matrix ι ι ℂ) 0 := by
  refine ⟨?_, ?_⟩ <;> simpa using PosSemidef.zero

omit [Fintype ι] in
lemma normLE_add {A B : Matrix ι ι ℂ} {a b : ℝ} (hA : NormLE A a) (hB : NormLE B b) :
    NormLE (A + B) (a + b) := by
  refine ⟨?_, ?_⟩
  · convert hA.1.add hB.1 using 1
    push_cast
    rw [add_smul]
    abel
  · convert hA.2.add hB.2 using 1
    push_cast
    rw [add_smul]
    abel

omit [Fintype ι] in
lemma normLE_smul {A : Matrix ι ι ℂ} {a : ℝ} (hA : NormLE A a) {c : ℝ} (hc : 0 ≤ c) :
    NormLE (((c : ℝ) : ℂ) • A) (c * a) := by
  have hc' : (0 : ℂ) ≤ ((c : ℝ) : ℂ) := Complex.zero_le_real.2 hc
  refine ⟨?_, ?_⟩
  · convert hA.1.smul hc' using 1
    rw [Complex.ofReal_mul, smul_sub, smul_smul]
  · convert hA.2.smul hc' using 1
    rw [Complex.ofReal_mul, smul_add, smul_smul]

omit [Fintype ι] in
lemma normLE_neg {A : Matrix ι ι ℂ} {a : ℝ} (hA : NormLE A a) : NormLE (-A) a := by
  refine ⟨?_, ?_⟩
  · convert hA.2 using 1
    abel
  · convert hA.1 using 1
    abel

omit [Fintype ι] in
/-- Loewner bounds add up: `‖Σ_j B_j‖ ≤ Σ_j w_j`. -/
lemma normLE_sum {α : Type*} (s : Finset α) (B : α → Matrix ι ι ℂ) (w : α → ℝ)
    (h : ∀ j ∈ s, NormLE (B j) (w j)) : NormLE (∑ j ∈ s, B j) (∑ j ∈ s, w j) := by
  have := Finset.sum_induction (fun j => (B j, w j)) (fun x : Matrix ι ι ℂ × ℝ => NormLE x.1 x.2)
    (fun _ _ ha hb => normLE_add ha hb) normLE_zero h
  simpa [Prod.fst_sum, Prod.snd_sum] using this

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_sum' {α : Type*} (s : Finset α) (B : α → Matrix ι ι ℂ)
    (h : ∀ j ∈ s, (B j).IsHermitian) : (∑ j ∈ s, B j).IsHermitian :=
  Finset.sum_induction B IsHermitian (fun _ _ ha hb => ha.add hb) isHermitian_zero h

omit [Fintype ι] in
/-- `0 ⪯ H ⪯ I` gives `−I ⪯ H ⪯ I`. -/
lemma normLE_of_inInterval {H : Matrix ι ι ℂ} (h : InInterval H 0 1) : NormLE H 1 := by
  refine ⟨h.2, ?_⟩
  have h1 : ((((1 : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    PosSemidef.one.smul (Complex.zero_le_real.2 zero_le_one)
  convert h.1.add h1 using 1
  simp

omit [Fintype ι] in
/-- `(H + 2αI)/4α` lies in `[0, I]` when `−wI ⪯ H ⪯ wI` with `w ≤ 2α`. -/
lemma inInterval_quarter {H : Matrix ι ι ℂ} {w α : ℝ} (hH : NormLE H w) (hα : 0 < α)
    (hw : w ≤ 2 * α) :
    InInterval (((1 / (4 * α) : ℝ) : ℂ) • (H + ((2 * α : ℝ) : ℂ) • 1)) 0 1 := by
  have hc : (0 : ℂ) ≤ ((1 / (4 * α) : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  have hI : ((((2 * α - w : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  refine ⟨?_, ?_⟩
  · convert (hH.2.add hI).smul hc using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, smul_eq_mul]
    push_cast
    split_ifs <;> ring
  · convert (hH.1.add hI).smul hc using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, smul_eq_mul]
    push_cast
    split_ifs
    · field_simp
      ring
    · ring

/-- The first iterate is `I/n`. -/
lemma mmwIterate_zero_eq (η : ℝ) (L : ℕ → Matrix ι ι ℂ) :
    mmwIterate η L 0 = ((1 / Fintype.card ι : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  simp [mmwIterate, mmwWeight, accLoss, Matrix.trace_one]

end Mat

/-! ## A round of the run -/

namespace Run

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {M Q : ℕ} (r : Run ι κ M Q)
  (P : SDP ι κ)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma y_apply (ε : ℝ) (t : ℕ) (j : κ) : r.y ε t j = ε * r.N t * r.q t j := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma sum_y {ε : ℝ} {t : ℕ} (hq : ∑ j, r.q t j = 1) : ∑ j, r.y ε t j = ε * r.N t := by
  simp only [y_apply, ← Finset.mul_sum, hq, mul_one]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma y_nonneg {ε : ℝ} (hε : 0 ≤ ε) {t : ℕ} (hq : ∀ j, 0 ≤ r.q t j) (j : κ) : 0 ≤ r.y ε t j := by
  rw [y_apply]
  exact mul_nonneg (mul_nonneg hε (Nat.cast_nonneg _)) (hq j)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma epsN_pos {ε : ℝ} (hε : 0 < ε) {t : ℕ} (hN1 : 1 ≤ r.N t) : 0 < ε * r.N t :=
  mul_pos hε (Nat.cast_pos.2 (by omega))

omit [Fintype ι] [DecidableEq ι] in
/-- `b · y^{(t)} ≤ α + (α + ε)(R + 1)ε`: step 2's second test with the event (43). -/
lemma dualValue_y_le {R α ε : ℝ} {t : ℕ} (hε : 0 < ε) (hN1 : 1 ≤ r.N t) (hR : 0 ≤ R)
    (htest2 : (1 / M : ℝ) * ∑ j, P.b (r.smp t j) ≤ α / (ε * r.N t) + R * ε)
    (hbacc : |(∑ i, r.q t i * P.b i) - (1 / M : ℝ) * ∑ j, P.b (r.smp t j)| ≤ ε)
    (hNα : ε * r.N t < α + ε) :
    P.dualValue (r.y ε t) ≤ α + (α + ε) * (R + 1) * ε := by
  have e : P.dualValue (r.y ε t) = ε * r.N t * ∑ i, r.q t i * P.b i := by
    simp only [SDP.dualValue, y_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hN := r.epsN_pos hε hN1
  have h1 := (abs_le.1 hbacc).2
  have h3 : ∑ i, r.q t i * P.b i ≤ α / (ε * r.N t) + R * ε + ε := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hN.le
  have h5 : ε * r.N t * (α / (ε * r.N t)) = α := by
    rw [mul_div_assoc']
    exact mul_div_cancel_left₀ _ hN.ne'
  have h6 : ε * r.N t * ((R + 1) * ε) ≤ (α + ε) * ((R + 1) * ε) :=
    mul_le_mul_of_nonneg_right hNα.le (by positivity)
  linarith

omit [DecidableEq ι] in
/-- `Σ_i y^{(t)}_i tr(A_iρ^{(t)}) − tr(Cρ^{(t)}) ≥ −ε/2 − 2ε(α + ε)`: step 2's first test, the accuracy
`ε/2` of `f` and the event (42). -/
lemma gap_y_ge {ε α : ℝ} {t : ℕ} (hε : 0 < ε) (hN1 : 1 ≤ r.N t)
    (htest1 : r.f t / (ε * r.N t) - ε ≤ (1 / M : ℝ) * ∑ j, r.est t j)
    (hf : |r.f t - ip P.C (r.ρ t)| ≤ ε / 2)
    (hest : |(∑ i, r.q t i * ip (P.A i) (r.ρ t)) - (1 / M : ℝ) * ∑ j, r.est t j| ≤ ε)
    (hNα : ε * r.N t < α + ε) :
    -(ε / 2 + 2 * ε * (α + ε)) ≤ P.gap (r.y ε t) (r.ρ t) := by
  have e : P.gap (r.y ε t) (r.ρ t) =
      ε * r.N t * ∑ i, r.q t i * ip (P.A i) (r.ρ t) - ip P.C (r.ρ t) := by
    simp only [SDP.gap, y_apply, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hN := r.epsN_pos hε hN1
  have h1 := (abs_le.1 hest).1
  have h2 := (abs_le.1 hf).1
  have h3 : r.f t / (ε * r.N t) - 2 * ε ≤ ∑ i, r.q t i * ip (P.A i) (r.ρ t) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hN.le
  have h5 : ε * r.N t * (r.f t / (ε * r.N t)) = r.f t := by
    rw [mul_div_assoc']
    exact mul_div_cancel_left₀ _ hN.ne'
  have h6 : ε * r.N t * ε ≤ (α + ε) * ε := mul_le_mul_of_nonneg_right hNα.le hε.le
  linarith

/-- `tr(M̂^{(t)}ρ^{(t)}) ≥ 1/2 − 3ε/4` (Eq. (57) with this route's constants). -/
lemma ip_lossHat_ge {ε α : ℝ} {t : ℕ} (hα : 1 ≤ α) (hε : 0 < ε) (hε1 : ε ≤ 1 / 28)
    (hden : IsDensity (r.ρ t)) (hgap : -(ε / 2 + 2 * ε * (α + ε)) ≤ P.gap (r.y ε t) (r.ρ t)) :
    1 / 2 - 3 * ε / 4 ≤ ip (r.lossHat P ε α t) (r.ρ t) := by
  rw [Run.lossHat, ip_real_smul, ip_add, ip_real_smul, ip_one, hden.2, Complex.one_re,
    ← SDP.gap_eq_ip]
  set g := P.gap (r.y ε t) (r.ρ t)
  have hα0 : 0 < α := by linarith
  have e1 : 1 / (4 * α) * g = g / (4 * α) := by rw [div_mul_eq_mul_div, one_mul]
  have e2 : 1 / (4 * α) * (2 * α * 1) = 1 / 2 := by
    rw [mul_one, div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
    ring
  rw [mul_add, e1, e2]
  have h1 : -(3 * ε / 4) ≤ g / (4 * α) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 1 / 2 + 2 * ε ≤ α by linarith) hε.le
    linarith
  linarith

omit [Fintype ι] [Fintype κ] in
/-- `−‖Σ_j A_{i'_j}‖ ≤ Q`: the matrix inside `M^{(t)}` has `‖εN_t/Q Σ_j A_{i'_j} − C‖ ≤ εN_t + 1`. -/
lemma normLE_lossCore (hA : ∀ j, NormLE (P.A j) 1) (hC : NormLE P.C 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : 1 ≤ Q) (t : ℕ) :
    NormLE ((((ε * r.N t / Q : ℝ)) : ℂ) • ∑ j, P.A (r.smp' t j) - P.C) (ε * r.N t + 1) := by
  have hs : NormLE (∑ j, P.A (r.smp' t j)) (∑ _j : Fin Q, (1 : ℝ)) :=
    normLE_sum _ _ _ fun j _ => hA _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have h1 := normLE_smul hs (c := ε * r.N t / Q) (by positivity)
  rw [div_mul_cancel₀ _ hQ0.ne'] at h1
  rw [sub_eq_add_neg]
  exact normLE_add h1 (normLE_neg hC)

omit [Fintype ι] [Fintype κ] in
/-- **`M^{(t)}` lies in `[0, I]`** (Eq. (59)) when `εN_t + 1 ≤ 2α`. -/
lemma inInterval_loss (hA : ∀ j, NormLE (P.A j) 1) (hC : NormLE P.C 1) {ε α : ℝ} (hε : 0 ≤ ε)
    (hQ : 1 ≤ Q) (hα : 0 < α) {t : ℕ} (h : ε * r.N t + 1 ≤ 2 * α) :
    InInterval (r.loss P ε α t) 0 1 :=
  inInterval_quarter (r.normLE_lossCore P hA hC hε hQ t) hα h

omit [Fintype ι] [Fintype κ] in
lemma isHermitian_loss (hP : P.IsHermitianData) (ε α : ℝ) (t : ℕ) : (r.loss P ε α t).IsHermitian := by
  unfold Run.loss
  exact isHermitian_real_smul (((isHermitian_real_smul
    (isHermitian_sum' _ _ fun j _ => hP.2 _) _).sub hP.1).add
    (isHermitian_real_smul isHermitian_one _)) _

omit [Fintype ι] in
lemma isHermitian_lossHat [DecidableEq κ] (hP : P.IsHermitianData) (ε α : ℝ) (t : ℕ) :
    (r.lossHat P ε α t).IsHermitian := by
  unfold Run.lossHat
  exact isHermitian_real_smul ((P.isHermitian_slack hP _).add
    (isHermitian_real_smul isHermitian_one _)) _

omit [Fintype ι] in
/-- `Σ_i y_i A_i − C = 4α M̂^{(t)} − 2αI`. -/
lemma slack_y_eq {ε α : ℝ} (hα : 0 < α) (t : ℕ) :
    P.slack (r.y ε t) = ((4 * α : ℝ) : ℂ) • r.lossHat P ε α t - ((2 * α : ℝ) : ℂ) • 1 := by
  rw [Run.lossHat, smul_smul, ← Complex.ofReal_mul,
    show 4 * α * (1 / (4 * α)) = 1 by field_simp, Complex.ofReal_one, one_smul,
    add_sub_cancel_right]

end Run

end

end QCertBench.BSSDP
