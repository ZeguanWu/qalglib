import QCertBench.MMW.Spectral
import QCertBench.MMW.Iterate
import QCertBench.MMW.Statement2

/-!
# MMW: the regret bounds, given Golden–Thompson

Kale07's proof of Theorem 10 (printed pp. 24–25), with one core lemma for all three conventions
(`ITEM.md`, R12, R13, R15). The potential `Φ_t = Tr W_t` satisfies, for any `Q_t ⪰ exp(−ηM_t)`:
* `Φ_{t+1} ≤ Tr(W_t e^{−ηM_t})` (Golden–Thompson, the explicit hypothesis `hGT`);
* `Tr(W_t e^{−ηM_t}) ≤ Tr(W_t Q_t) = Φ_t (Q_t • ρ_t) ≤ Φ_t exp(Q_t • ρ_t − 1)`;
* so `Φ_T ≤ n exp(Σ_{t<T} (Q_t • ρ_t − 1))`, while `Φ_T ≥ e^{−ηλ_i(Σ_{t<T} M_t)}` for every eigenvalue.

Hence `Σ_{t<T} (1 − Q_t • ρ_t) ≤ ηλ_i + ln n` (`regret_core`). The conventions choose `Q_t`:
`I − ε₁M_t` or `I − ε₂M_t` (Kale07, by Corollary 2), `I − εM_t` with `η = −ln(1 − ε)` (BS16), and
`I − ηM_t + η²M_t²` (AGGW17).
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY QCertBench.FLAGGED
open scoped ComplexOrder

universe u

noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ## The potential -/

/-- The potential `Φ_t = Re Tr W_t`. -/
def potential (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (t : ℕ) : ℝ := (mmwWeight η M t).trace.re

lemma weight_psd {M : ℕ → Matrix ι ι ℂ} (hM : ∀ t, (M t).IsHermitian) (η : ℝ) (t : ℕ) :
    (mmwWeight η M t).PosSemidef :=
  posSemidef_exp (isHermitian_weightExponent η M hM t)

lemma trace_weight {M : ℕ → Matrix ι ι ℂ} (hM : ∀ t, (M t).IsHermitian) (η : ℝ) (t : ℕ) :
    (mmwWeight η M t).trace = ((potential η M t : ℝ) : ℂ) := by
  obtain ⟨-, him⟩ := Complex.nonneg_iff.1 (weight_psd hM η t).trace_nonneg
  exact Complex.ext rfl (by simpa using him.symm)

lemma potential_pos [Nonempty ι] {M : ℕ → Matrix ι ι ℂ} (hM : ∀ t, (M t).IsHermitian) (η : ℝ)
    (t : ℕ) : 0 < potential η M t := by
  have hnn : 0 ≤ potential η M t := (Complex.nonneg_iff.1 (weight_psd hM η t).trace_nonneg).1
  refine lt_of_le_of_ne hnn fun h => exp_ne_zero ((-(η : ℂ)) • accLoss M t) ?_
  have := (weight_psd hM η t).trace_eq_zero_iff.1 (by rw [trace_weight hM, ← h, Complex.ofReal_zero])
  exact this

lemma ip_weight [Nonempty ι] {M : ℕ → Matrix ι ι ℂ} (hM : ∀ t, (M t).IsHermitian) (η : ℝ)
    (Q : Matrix ι ι ℂ) (t : ℕ) :
    ip Q (mmwWeight η M t) = potential η M t * ip Q (mmwIterate η M t) := by
  have hΦ := (potential_pos hM η t).ne'
  rw [mmwIterate, trace_weight hM, ← Complex.ofReal_inv]
  simp only [ip, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  field_simp

lemma potential_zero (η : ℝ) (M : ℕ → Matrix ι ι ℂ) : potential η M 0 = Fintype.card ι := by
  simp [potential, mmwWeight, accLoss, Matrix.trace_one]

/-- **One Golden–Thompson step**: `Φ_{t+1} ≤ Tr(W_t e^{−ηM_t})`. -/
lemma potential_succ_le (hGT : GoldenThompson.{u}) {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t, (M t).IsHermitian) (η : ℝ) (t : ℕ) :
    potential η M (t + 1) ≤ ip (NormedSpace.exp ((-(η : ℂ)) • M t)) (mmwWeight η M t) := by
  have hA : ((-(η : ℂ)) • accLoss M t).IsHermitian := isHermitian_weightExponent η M hM t
  have hB : ((-(η : ℂ)) • M t).IsHermitian := by
    simpa using isHermitian_real_smul (hM t) (-η)
  have h := (Complex.le_def.1 (hGT ι _ _ hA hB)).1
  have hsum : mmwWeight η M (t + 1) =
      NormedSpace.exp ((-(η : ℂ)) • accLoss M t + (-(η : ℂ)) • M t) := by
    rw [mmwWeight, accLoss, Finset.sum_range_succ, smul_add]
    rfl
  rw [potential, hsum]
  refine h.trans (le_of_eq ?_)
  rw [ip, Matrix.trace_mul_comm]
  rfl

/-- `Φ_{t+1} ≤ Φ_t exp(Q_t • ρ_t − 1)` when `Q_t ⪰ exp(−ηM_t)`. -/
lemma potential_succ_le_exp [Nonempty ι] (hGT : GoldenThompson.{u}) {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t, (M t).IsHermitian) (η : ℝ) (Q : Matrix ι ι ℂ) (t : ℕ)
    (hQ : (Q - NormedSpace.exp ((-(η : ℂ)) • M t)).PosSemidef) :
    potential η M (t + 1) ≤
      potential η M t * Real.exp (ip Q (mmwIterate η M t) - 1) := by
  have h1 := potential_succ_le hGT hM η t
  have h2 : 0 ≤ ip (Q - NormedSpace.exp ((-(η : ℂ)) • M t)) (mmwWeight η M t) :=
    ip_nonneg hQ (weight_psd hM η t)
  rw [ip_sub, ip_weight hM] at h2
  have h3 : ip Q (mmwIterate η M t) ≤ Real.exp (ip Q (mmwIterate η M t) - 1) := by
    have := Real.add_one_le_exp (ip Q (mmwIterate η M t) - 1)
    linarith
  have hΦ := (potential_pos hM η t).le
  nlinarith [mul_le_mul_of_nonneg_left h3 hΦ]

lemma potential_le [Nonempty ι] (hGT : GoldenThompson.{u}) {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t, (M t).IsHermitian) (η : ℝ) (Q : ℕ → Matrix ι ι ℂ) (T : ℕ)
    (hQ : ∀ t < T, (Q t - NormedSpace.exp ((-(η : ℂ)) • M t)).PosSemidef) :
    potential η M T ≤
      Fintype.card ι * Real.exp (∑ t ∈ Finset.range T, (ip (Q t) (mmwIterate η M t) - 1)) := by
  induction T with
  | zero => simp [potential_zero]
  | succ T ih =>
    have hstep := potential_succ_le_exp hGT hM η (Q T) T (hQ T (Nat.lt_succ_self T))
    have ih' := ih fun t ht => hQ t (Nat.lt_succ_of_lt ht)
    rw [Finset.sum_range_succ, Real.exp_add]
    have hpos := (Real.exp_pos (ip (Q T) (mmwIterate η M T) - 1)).le
    calc potential η M (T + 1)
        ≤ potential η M T * Real.exp (ip (Q T) (mmwIterate η M T) - 1) := hstep
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ih' hpos

/-- **The core lemma**: `Σ_{t<T} (1 − Q_t • ρ_t) ≤ ηλ_i(Σ_{t<T} M_t) + ln n` for every eigenvalue,
when `Q_t ⪰ exp(−ηM_t)` for `t < T`. -/
theorem regret_core [Nonempty ι] (hGT : GoldenThompson.{u}) {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t, (M t).IsHermitian) (η : ℝ) (Q : ℕ → Matrix ι ι ℂ) (T : ℕ)
    (hQ : ∀ t < T, (Q t - NormedSpace.exp ((-(η : ℂ)) • M t)).PosSemidef)
    (hS : (accLoss M T).IsHermitian) (i : ι) :
    ∑ t ∈ Finset.range T, (1 - ip (Q t) (mmwIterate η M t)) ≤
      η * hS.eigenvalues i + Real.log (Fintype.card ι) := by
  have hup := potential_le hGT hM η Q T hQ
  have hlow := exp_eigenvalue_le_trace_exp hS (-η) i
  have hlow' : Real.exp (-η * hS.eigenvalues i) ≤ potential η M T := by
    simpa [potential, mmwWeight] using hlow
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set s := ∑ t ∈ Finset.range T, (ip (Q t) (mmwIterate η M t) - 1)
  have h : Real.exp (-η * hS.eigenvalues i) ≤ Real.exp (Real.log (Fintype.card ι) + s) := by
    rw [Real.exp_add, Real.exp_log hn]
    exact hlow'.trans hup
  have h2 := Real.exp_le_exp.1 h
  have h3 : ∑ t ∈ Finset.range T, (1 - ip (Q t) (mmwIterate η M t)) = -s := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h3]
  linarith

/-! ## Helpers -/

omit [Fintype ι] in
lemma isHermitian_of_inInterval {A : Matrix ι ι ℂ} {a b : ℝ} (h : InInterval A a b) :
    A.IsHermitian := by
  have := h.1.1.add (isHermitian_real_smul isHermitian_one a)
  simpa using this

omit [Fintype ι] in
lemma psd_of_inInterval_zero_one {A : Matrix ι ι ℂ} (h : InInterval A 0 1) : A.PosSemidef := by
  simpa using h.1

omit [Fintype ι] in
lemma psd_neg_of_inInterval_neg_one_zero {A : Matrix ι ι ℂ} (h : InInterval A (-1) 0) :
    (-A).PosSemidef := by
  simpa using h.2

lemma iterate_density [Nonempty ι] {M : ℕ → Matrix ι ι ℂ} (hM : ∀ t, (M t).IsHermitian) (η : ℝ)
    (t : ℕ) : IsDensity (mmwIterate η M t) :=
  iterateDensity ι M η hM t

lemma ip_iterate_one [Nonempty ι] {M : ℕ → Matrix ι ι ℂ} (hM : ∀ t, (M t).IsHermitian) (η : ℝ)
    (t : ℕ) : ip 1 (mmwIterate η M t) = 1 := by
  rw [ip_one, (iterate_density hM η t).2, Complex.one_re]

/-- `1 − (I − cM) • ρ = c (M • ρ)` for a density matrix `ρ`. -/
lemma one_sub_ip_linear [Nonempty ι] {M : ℕ → Matrix ι ι ℂ} (hM : ∀ t, (M t).IsHermitian) (η c : ℝ)
    (t : ℕ) :
    1 - ip (1 - ((c : ℝ) : ℂ) • M t) (mmwIterate η M t) = c * ip (M t) (mmwIterate η M t) := by
  rw [ip_sub, ip_real_smul, ip_iterate_one hM]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma accLoss_psd {M : ℕ → Matrix ι ι ℂ} (T : ℕ) (h : ∀ t < T, (M t).PosSemidef) :
    (accLoss M T).PosSemidef := by
  induction T with
  | zero => simpa [accLoss] using PosSemidef.zero
  | succ T ih =>
    rw [accLoss, Finset.sum_range_succ]
    exact (ih fun t ht => h t (Nat.lt_succ_of_lt ht)).add (h T (Nat.lt_succ_self T))

lemma one_sub_exp_neg_ge (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ε * (1 - ε) ≤ 1 - Real.exp (-ε) := by
  have := Real.abs_exp_sub_one_sub_id_le (x := -ε) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 this).2
  nlinarith

lemma exp_sub_one_le (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Real.exp ε - 1 ≤ ε * (1 + ε) := by
  have := Real.abs_exp_sub_one_sub_id_le (x := ε) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 this).2
  nlinarith

/-! ## Kale07 Theorem 10 and Corollary 3 -/

section Kale

variable [Nonempty ι]

open Classical in
/-- Kale07 (3.3), for every eigenvalue. -/
theorem kale_eigen (hGT : GoldenThompson.{u}) (M : ℕ → Matrix ι ι ℂ)
    (hMI : ∀ t, InInterval (M t) 0 1 ∨ InInterval (M t) (-1) 0) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) (T : ℕ) (hS : (accLoss M T).IsHermitian) (i : ι) :
    kaleLHS ε M T ≤ hS.eigenvalues i + Real.log (Fintype.card ι) / ε := by
  have hM : ∀ t, (M t).IsHermitian := fun t =>
    (hMI t).elim isHermitian_of_inInterval isHermitian_of_inInterval
  let c : ℕ → ℝ := fun t =>
    if InInterval (M t) 0 1 then 1 - Real.exp (-ε) else Real.exp ε - 1
  let Q : ℕ → Matrix ι ι ℂ := fun t => 1 - ((c t : ℝ) : ℂ) • M t
  have hQ : ∀ t < T, (Q t - NormedSpace.exp ((-(ε : ℂ)) • M t)).PosSemidef := by
    intro t _
    show (1 - ((c t : ℝ) : ℂ) • M t - NormedSpace.exp ((-(ε : ℂ)) • M t)).PosSemidef
    by_cases h : InInterval (M t) 0 1
    · have hc : c t = 1 - Real.exp (-ε) := by simp only [c, eq_true h, ↓reduceIte]
      rw [hc]
      exact (expBounds ι (M t) (hM t) ε (by linarith)).1
        fun k => eigenvalues_mem_of_inInterval (hM t) h k
    · have hc : c t = Real.exp ε - 1 := by simp only [c, eq_false h, ↓reduceIte]
      rw [hc]
      exact (expBounds ι (M t) (hM t) ε (by linarith)).2
        fun k => eigenvalues_mem_of_inInterval (hM t) ((hMI t).resolve_left h) k
  have hcore := regret_core hGT hM ε Q T hQ hS i
  have hlin : ∀ t, 1 - ip (Q t) (mmwIterate ε M t) = c t * roundLoss ε M t := fun t =>
    one_sub_ip_linear hM ε (c t) t
  simp only [hlin] at hcore
  have hε1 := one_sub_exp_neg_ge ε hε0.le (by linarith)
  have hε2 := exp_sub_one_le ε hε0.le (by linarith)
  -- the termwise bound
  have hterm : ∀ t, (1 - ε) * (if (M t).PosSemidef then roundLoss ε M t else 0) +
      (1 + ε) * (if (-M t).PosSemidef then roundLoss ε M t else 0) ≤
        c t * roundLoss ε M t / ε := by
    intro t
    have hρ := (iterate_density hM ε t).1
    rw [le_div_iff₀ hε0]
    by_cases h : InInterval (M t) 0 1
    · have hc : c t = 1 - Real.exp (-ε) := by simp only [c, eq_true h, ↓reduceIte]
      have hp := psd_of_inInterval_zero_one h
      have hl : 0 ≤ roundLoss ε M t := ip_nonneg hp hρ
      rw [hc]
      simp only [eq_true hp, ↓reduceIte]
      by_cases hq : (-M t).PosSemidef
      · have hl' : roundLoss ε M t ≤ 0 := by
          have := ip_nonneg hq hρ
          simpa [roundLoss, ip] using this
        have h0 : roundLoss ε M t = 0 := le_antisymm hl' hl
        simp [h0]
      · simp only [eq_false hq, ↓reduceIte, mul_zero, add_zero]
        nlinarith
    · have hc : c t = Real.exp ε - 1 := by simp only [c, eq_false h, ↓reduceIte]
      have hq := psd_neg_of_inInterval_neg_one_zero ((hMI t).resolve_left h)
      have hl' : roundLoss ε M t ≤ 0 := by
        have := ip_nonneg hq hρ
        simpa [roundLoss, ip] using this
      rw [hc]
      simp only [eq_true hq, ↓reduceIte]
      by_cases hp : (M t).PosSemidef
      · have hl : 0 ≤ roundLoss ε M t := ip_nonneg hp hρ
        have h0 : roundLoss ε M t = 0 := le_antisymm hl' hl
        simp [h0]
      · simp only [eq_false hp, ↓reduceIte, mul_zero, zero_add]
        nlinarith
  have hsplit : kaleLHS ε M T = ∑ t ∈ Finset.range T,
      ((1 - ε) * (if (M t).PosSemidef then roundLoss ε M t else 0) +
        (1 + ε) * (if (-M t).PosSemidef then roundLoss ε M t else 0)) := by
    rw [kaleLHS, lossPos, lossNeg, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  calc _ ≤ ∑ t ∈ Finset.range T, c t * roundLoss ε M t / ε := Finset.sum_le_sum fun t _ => hterm t
    _ = (∑ t ∈ Finset.range T, c t * roundLoss ε M t) / ε := by rw [Finset.sum_div]
    _ ≤ (ε * hS.eigenvalues i + Real.log (Fintype.card ι)) / ε :=
        div_le_div_of_nonneg_right hcore hε0.le
    _ = hS.eigenvalues i + Real.log (Fintype.card ι) / ε := by field_simp

omit [DecidableEq ι] [Nonempty ι] in
/-- `Tr(M vv*) = v*Mv`. -/
lemma ip_vecMulVec (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ip A (vecMulVec v (star v)) = (star v ⬝ᵥ (A *ᵥ v)).re := by
  unfold ip
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

omit [DecidableEq ι] [Nonempty ι] in
lemma isDensity_vecMulVec (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1) :
    IsDensity (vecMulVec v (star v)) := by
  refine ⟨posSemidef_vecMulVec_self_star v, ?_⟩
  rw [← hv]
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem kaleCorollary3 (hGT : GoldenThompson.{u}) : KaleCorollary3.{u} := by
  intro ι _ _ _ M hMI ε hε0 hε T
  have hM : ∀ t, (M t).IsHermitian := fun t =>
    (hMI t).elim isHermitian_of_inInterval isHermitian_of_inInterval
  have hS : (accLoss M T).IsHermitian := isHermitian_accLoss M hM T
  refine ⟨fun Q hQ => ?_, fun hS i => kale_eigen hGT M hMI ε hε0 hε T hS i⟩
  obtain ⟨i, hi⟩ := exists_eigenvalue_le_ip hS hQ
  have := kale_eigen hGT M hMI ε hε0 hε T hS i
  have hsum : ip (accLoss M T) Q = ∑ t ∈ Finset.range T, ip (M t) Q := ip_sum _ _ _
  linarith

theorem kaleTheorem10 (hGT : GoldenThompson.{u}) : KaleTheorem10.{u} := by
  intro ι _ _ _ M hMI ε hε0 hε T v hv
  have h := (kaleCorollary3 hGT ι M hMI ε hε0 hε T).1 _ (isDensity_vecMulVec v hv)
  simpa only [ip_vecMulVec] using h

end Kale

/-! ## BS16 Lemma 7 -/

lemma neg_log_one_sub_le (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    -Real.log (1 - ε) ≤ ε * (1 + ε) := by
  have hpos : 0 < 1 - ε := by linarith
  set x := ε * (1 + ε)
  have hx : 0 ≤ x := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hpoly : 1 ≤ (1 - ε) * (1 + x + x ^ 2 / 2) := by
    have h3 : 0 ≤ 1 - ε - ε ^ 2 - ε ^ 3 := by nlinarith
    have : (1 - ε) * (1 + x + x ^ 2 / 2) - 1 = ε ^ 2 / 2 * (1 - ε - ε ^ 2 - ε ^ 3) := by
      simp only [x]
      ring
    nlinarith [mul_nonneg (sq_nonneg ε) h3]
  have hmain : Real.exp (-x) ≤ 1 - ε := by
    have h1' : 1 ≤ (1 - ε) * Real.exp x := hpoly.trans (mul_le_mul_of_nonneg_left hq hpos.le)
    have := Real.exp_pos (-x)
    calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-x) * ((1 - ε) * Real.exp x) := mul_le_mul_of_nonneg_left h1' this.le
      _ = (1 - ε) * (Real.exp (-x) * Real.exp x) := by ring
      _ = 1 - ε := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have := (Real.le_log_iff_exp_le hpos).2 hmain
  linarith

/-- BS16 Lemma 7 for `t < T` (the run's rounds). -/
theorem bs_lemma7 [Nonempty ι] (hGT : GoldenThompson.{u}) {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t, (M t).IsHermitian) (T : ℕ) (hMI : ∀ t < T, InInterval (M t) 0 1) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε < 1 / 2) (hS : (accLoss M T).IsHermitian) (i : ι) :
    ∑ t ∈ Finset.range T, ip (M t) (mmwIterate (-Real.log (1 - ε)) M t) ≤
      (1 + ε) * hS.eigenvalues i + Real.log (Fintype.card ι) / ε := by
  set η := -Real.log (1 - ε)
  have hpos : 0 < 1 - ε := by linarith
  have hη : η ≤ ε * (1 + ε) := neg_log_one_sub_le ε hε0.le hε.le
  have hη1 : η ≤ 1 := by nlinarith
  have hexp : 1 - Real.exp (-η) = ε := by
    simp only [η, neg_neg, Real.exp_log hpos]
    ring
  let Q : ℕ → Matrix ι ι ℂ := fun t => 1 - ((ε : ℝ) : ℂ) • M t
  have hQ : ∀ t < T, (Q t - NormedSpace.exp ((-(η : ℂ)) • M t)).PosSemidef := by
    intro t ht
    have := (expBounds ι (M t) (hM t) η hη1).1
      fun k => eigenvalues_mem_of_inInterval (hM t) (hMI t ht) k
    rw [hexp] at this
    exact this
  have hcore := regret_core hGT hM η Q T hQ hS i
  simp only [Q, one_sub_ip_linear hM, ← Finset.mul_sum] at hcore
  have hlam : 0 ≤ hS.eigenvalues i :=
    (accLoss_psd T fun t ht => psd_of_inInterval_zero_one (hMI t ht)).eigenvalues_nonneg i
  have h2 : η * hS.eigenvalues i ≤ ε * (1 + ε) * hS.eigenvalues i :=
    mul_le_mul_of_nonneg_right hη hlam
  rw [← sub_nonneg]
  have : (1 + ε) * hS.eigenvalues i + Real.log (Fintype.card ι) / ε -
      ∑ t ∈ Finset.range T, ip (M t) (mmwIterate η M t) =
      ((ε * (1 + ε) * hS.eigenvalues i + Real.log (Fintype.card ι)) -
        ε * ∑ t ∈ Finset.range T, ip (M t) (mmwIterate η M t)) / ε := by
    field_simp
  rw [this]
  exact div_nonneg (by linarith) hε0.le

theorem bsLemma7 (hGT : GoldenThompson.{u}) : BSLemma7.{u} := by
  intro ι _ _ _ M hMI ε hε0 hε T hS i
  exact bs_lemma7 hGT (fun t => isHermitian_of_inInterval (hMI t)) T (fun t _ => hMI t) ε hε0 hε
    hS i

/-! ## AGGW17 Theorem 2 -/

lemma exp_neg_le_quadratic (y : ℝ) (hy : |y| ≤ 1) : Real.exp (-y) ≤ 1 - y + y ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rwa [abs_neg])
  have := (abs_le.1 this).2
  nlinarith

/-- `I − ηA + η²A² − exp(−ηA) ⪰ 0` when the eigenvalues of `A` are in `[−1, 1]` and `0 ≤ η ≤ 1`. -/
lemma quadratic_psd {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hI : InInterval A (-1) 1) :
    ((1 - ((η : ℝ) : ℂ) • A + ((η ^ 2 : ℝ) : ℂ) • A ^ 2) -
      NormedSpace.exp ((-(η : ℂ)) • A)).PosSemidef := by
  have e : (1 - ((η : ℝ) : ℂ) • A + ((η ^ 2 : ℝ) : ℂ) • A ^ 2) -
      NormedSpace.exp ((-(η : ℂ)) • A) =
      specFun hA (fun x => (1 - η * x + η ^ 2 * x ^ 2) - Real.exp (-η * x)) := by
    rw [specFun_sub hA (fun x => 1 - η * x + η ^ 2 * x ^ 2) (fun x => Real.exp (-η * x)),
      specFun_add hA (fun x => 1 - η * x) (fun x => η ^ 2 * x ^ 2),
      specFun_sub hA (fun _ => 1) (fun x => η * x), specFun_const, specFun_smul hA η (fun x => x),
      specFun_smul hA (η ^ 2) (fun x => x ^ 2), specFun_id, specFun_sq,
      ← exp_smul_eq_specFun hA (-η)]
    push_cast
    simp
  rw [e]
  refine specFun_psd hA _ fun i => ?_
  obtain ⟨ha, hb⟩ := eigenvalues_mem_of_inInterval hA hI i
  have hy : |η * hA.eigenvalues i| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    have : |hA.eigenvalues i| ≤ 1 := abs_le.2 ⟨ha, hb⟩
    nlinarith [abs_nonneg (hA.eigenvalues i)]
  have := exp_neg_le_quadratic (η * hA.eigenvalues i) hy
  have e2 : -η * hA.eigenvalues i = -(η * hA.eigenvalues i) := by ring
  rw [e2]
  nlinarith

/-- AGGW17 Theorem 2 for `t < T` (the run's rounds). -/
theorem aggw_theorem2 [Nonempty ι] (hGT : GoldenThompson.{u}) {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t, (M t).IsHermitian) (T : ℕ) (hMI : ∀ t < T, InInterval (M t) (-1) 1) (η : ℝ)
    (hη0 : 0 < η) (hη : η ≤ 1) (hS : (accLoss M T).IsHermitian) (i : ι) :
    ∑ t ∈ Finset.range T, ip (M t) (mmwIterate η M t) ≤
      hS.eigenvalues i + η * (∑ t ∈ Finset.range T, ip (M t ^ 2) (mmwIterate η M t)) +
        Real.log (Fintype.card ι) / η := by
  let Q : ℕ → Matrix ι ι ℂ := fun t => 1 - ((η : ℝ) : ℂ) • M t + ((η ^ 2 : ℝ) : ℂ) • M t ^ 2
  have hQ : ∀ t < T, (Q t - NormedSpace.exp ((-(η : ℂ)) • M t)).PosSemidef := fun t ht =>
    quadratic_psd (hM t) η hη0.le hη (hMI t ht)
  have hcore := regret_core hGT hM η Q T hQ hS i
  have hlin : ∀ t, 1 - ip (Q t) (mmwIterate η M t) =
      η * ip (M t) (mmwIterate η M t) - η ^ 2 * ip (M t ^ 2) (mmwIterate η M t) := by
    intro t
    simp only [Q, ip_add, ip_sub, ip_real_smul, ip_iterate_one hM]
    ring
  simp only [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcore
  rw [← sub_nonneg]
  have : hS.eigenvalues i + η * (∑ t ∈ Finset.range T, ip (M t ^ 2) (mmwIterate η M t)) +
      Real.log (Fintype.card ι) / η - ∑ t ∈ Finset.range T, ip (M t) (mmwIterate η M t) =
      ((η * hS.eigenvalues i + Real.log (Fintype.card ι)) -
        (η * ∑ t ∈ Finset.range T, ip (M t) (mmwIterate η M t) -
          η ^ 2 * ∑ t ∈ Finset.range T, ip (M t ^ 2) (mmwIterate η M t))) / η := by
    field_simp
    ring
  rw [this]
  exact div_nonneg (by linarith) hη0.le

theorem aggwTheorem2 (hGT : GoldenThompson.{u}) : AGGWTheorem2.{u} := by
  intro ι _ _ _ M hMI η hη0 hη T hS i
  exact aggw_theorem2 hGT (fun t => isHermitian_of_inInterval (hMI t)) T (fun t _ => hMI t) η hη0
    hη hS i

end

end QCertBench.MMW
