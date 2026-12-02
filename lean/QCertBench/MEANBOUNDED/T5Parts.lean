import QCertBench.MEANBOUNDED.L2Main
import QCertBench.MEANBOUNDED.Median

/-!
# MEANBOUNDED: the parts of Theorem 5's proof

* `sampleProb_eq`: the sample's law is the law of the value, `∑_{ℓ : code ℓ = v} p(ℓ)`.
* `chebyshev`: `Pr[|m̃ − μ′| > 3] ≤ Var(v′) / 9 ≤ 1/9`, as a sum over the outcomes.
* `secondMoment_part_le`: on `|m̃ − μ′| ≤ 3`, both parts `−𝓑_{<0}/4`, `𝓑_{≥0}/4` have `‖·‖₂ ≤ 1`.
* `mean_eq_parts`: `𝔼[v] = σ(m̃ − 4𝔼[−𝓑_{<0}/4] + 4𝔼[𝓑_{≥0}/4])`.
* `varEst_close`: if both parts' estimates are within `ε/(8σ)`, the output is within `ε`.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix MeasureTheory ProbabilityTheory

noncomputable section

variable {a g b c : ℕ}

/-! ## The law of the sample -/

lemma eval_sampleProg (P : Op (a + g)) (Y : Op (a + (b + c))) :
    (sampleProg a g b c).eval (boxes a g b c P Y) =
      embed (yW a g b c) Y * embed (codeW a g b c) P := by
  unfold sampleProg Program.eval
  simp only [Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

lemma run_sampleProg {P : Op (a + g)} {p : Qubits a → ℝ} {garb : Qubits a → State g}
    {Y : Op (a + (b + c))} {code : Qubits a → Qubits b} (hP : SynthWith a g P p garb)
    (hY : IsValueOracle a b c Y code) :
    (sampleProg a g b c).run (boxes a g b c P Y) (ket 0) =
      ∑ ℓ, ((Real.sqrt (p ℓ) : ℝ) : ℂ) • st ℓ (garb ℓ) (code ℓ) 0 (ket ![0]) := by
  rw [Program.run, eval_sampleProg, act_mul, mul_apply_eq_comp, stage_P hP, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_smul, stage_Y hY]

/-- **The law of the sample**: the value bits are `v` with the probability `∑_{ℓ : code ℓ = v} p(ℓ)`. -/
theorem sampleProb_eq {P : Op (a + g)} {p : Qubits a → ℝ} {Y : Op (a + (b + c))}
    {code : Qubits a → Qubits b} (hP : IsSynthesizer a g P p) (hY : IsValueOracle a b c Y code)
    (v : Qubits b) : sampleProb a g b c P Y v = ∑ ℓ, if code ℓ = v then p ℓ else 0 := by
  obtain ⟨garb, hPg⟩ := hP
  unfold sampleProb
  rw [(register_measurement _ _ (valW a g b c)).2, run_sampleProg hPg hY, Finset.sum_filter, sum_lab]
  simp only [lab_comp_valW]
  have hval : ∀ (ℓ' : Qubits a) (z : Qubits g) (v' : Qubits b) (u : Qubits c) (r : Fin 2),
      (∑ ℓ, ((Real.sqrt (p ℓ) : ℝ) : ℂ) • st ℓ (garb ℓ) (code ℓ) 0 (ket ![0])) (lab ℓ' z v' u r) =
        ((Real.sqrt (p ℓ') : ℝ) : ℂ) * garb ℓ' z *
          ((if Fin.append v' u = Fin.append (code ℓ') (0 : Qubits c) then 1 else 0) *
            (ket ![0] : State 1) ![r]) := by
    intro ℓ' z v' u r
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single ℓ']
    · rw [PiLp.smul_apply, st_apply, ite_eq_left rfl, smul_eq_mul]
      ring
    · intro ℓ _ hℓ
      rw [PiLp.smul_apply, st_apply, ite_eq_right (Ne.symm hℓ)]
      simp
    · simp
  simp only [hval]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hg : ∑ z, ‖garb ℓ z‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hPg.2.2.2.1 ℓ, one_pow]
  have hz : ∀ z : Qubits g, ∑ v' : Qubits b, ∑ u : Qubits c, ∑ r : Fin 2,
      (if v' = v then ‖((Real.sqrt (p ℓ) : ℝ) : ℂ) * garb ℓ z *
        ((if Fin.append v' u = Fin.append (code ℓ) (0 : Qubits c) then 1 else 0) *
          (ket ![0] : State 1) ![r])‖ ^ 2 else 0) =
      (if code ℓ = v then p ℓ else 0) * ‖garb ℓ z‖ ^ 2 := by
    intro z
    rw [Finset.sum_eq_single (code ℓ), Finset.sum_eq_single (0 : Qubits c)]
    · have hne : (![1] : Qubits 1) ≠ ![0] := fun h => by
        have := congrFun h 0
        simp at this
      by_cases hv : code ℓ = v
      · simp only [hv, ite_true, Fin.sum_univ_two, ket_apply, hne, ite_false,
          norm_zero, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (hPg.2.1 ℓ)]
        simp
      · simp only [hv, ite_false, Finset.sum_const_zero, zero_mul]
    · intro u _ hu
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [ite_eq_right (fun h => hu (append_inj' h).2)]
      simp
    · simp
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun r _ => ?_
      rw [ite_eq_right (fun h => hv' (append_inj' h).1)]
      simp
    · simp
  simp only [hz]
  rw [← Finset.mul_sum, hg, mul_one]

/-! ## Chebyshev for the sample -/

/-- **Chebyshev's inequality** for one sample of `v′ = v/σ`: `Pr[|v′ − μ′| > 3] ≤ Var(v′)/9 ≤ 1/9`. -/
theorem chebyshev {p v : Qubits a → ℝ} (hp0 : ∀ ℓ, 0 ≤ p ℓ) {σ : ℝ} (hσ : 0 < σ)
    (hvar : var p v ≤ σ ^ 2) :
    ∑ ℓ, (if 3 < |v ℓ / σ - mean p v / σ| then p ℓ else 0) ≤ 1 / 9 := by
  have hterm : ∀ ℓ, (if 3 < |v ℓ / σ - mean p v / σ| then p ℓ else 0) ≤
      p ℓ * (v ℓ - mean p v) ^ 2 / (9 * σ ^ 2) := by
    intro ℓ
    split_ifs with h
    · have h1 : 9 < ((v ℓ - mean p v) / σ) ^ 2 := by
        rw [sub_div] at *
        have := sq_lt_sq' (by linarith [abs_nonneg (v ℓ / σ - mean p v / σ)]) h
        nlinarith [sq_abs (v ℓ / σ - mean p v / σ)]
      rw [div_pow] at h1
      rw [le_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith [hp0 ℓ]
    · exact div_nonneg (mul_nonneg (hp0 ℓ) (sq_nonneg _)) (by positivity)
  calc ∑ ℓ, (if 3 < |v ℓ / σ - mean p v / σ| then p ℓ else 0)
      ≤ ∑ ℓ, p ℓ * (v ℓ - mean p v) ^ 2 / (9 * σ ^ 2) := Finset.sum_le_sum fun ℓ _ => hterm ℓ
    _ = var p v / (9 * σ ^ 2) := by rw [var, Finset.sum_div]
    _ ≤ 1 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-! ## The parts after a good sample -/

lemma varDec_nonneg {b : ℕ} (dec : Qubits b → ℝ) (σ : ℝ) (y₀ : Qubits b) (s : Bool) (y : Qubits b) :
    0 ≤ varDec dec σ y₀ s y := by
  unfold varDec
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> linarith

lemma varDec_sq_le {b : ℕ} (dec : Qubits b → ℝ) (σ : ℝ) (y₀ : Qubits b) (s : Bool) (y : Qubits b) :
    varDec dec σ y₀ s y ^ 2 ≤ (dec y / σ - dec y₀ / σ) ^ 2 / 16 := by
  unfold varDec
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> nlinarith

/-- **`‖v(𝓑)/4‖₂ ≤ 1`** on a good sample: each part has second moment at most `1`. -/
theorem secondMoment_part_le {p v : Qubits a → ℝ} (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1)
    {σ : ℝ} (hσ : 0 < σ) (hvar : var p v ≤ σ ^ 2) {dec : Qubits b → ℝ} {code : Qubits a → Qubits b}
    (hv : v = value dec code) {y₀ : Qubits b} (hgood : |dec y₀ / σ - mean p v / σ| ≤ 3) (s : Bool) :
    secondMoment p (value (varDec dec σ y₀ s) code) ≤ 1 := by
  subst hv
  set μ := mean p (value dec code)
  have hcross : ∑ ℓ, p ℓ * (dec (code ℓ) / σ - μ / σ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hp1, one_mul]
    simp only [mul_div_assoc']
    rw [← Finset.sum_div, show (∑ ℓ, p ℓ * dec (code ℓ)) = μ from rfl, sub_self]
  have hw : ∑ ℓ, p ℓ * (dec (code ℓ) / σ - dec y₀ / σ) ^ 2 =
      var p (value dec code) / σ ^ 2 + (μ / σ - dec y₀ / σ) ^ 2 := by
    have : ∀ ℓ, p ℓ * (dec (code ℓ) / σ - dec y₀ / σ) ^ 2 =
        p ℓ * (dec (code ℓ) - μ) ^ 2 / σ ^ 2 + 2 * (μ / σ - dec y₀ / σ) *
          (p ℓ * (dec (code ℓ) / σ - μ / σ)) + (μ / σ - dec y₀ / σ) ^ 2 * p ℓ := by
      intro ℓ
      field_simp
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, hp1]
    rw [var, Finset.sum_div]
    simp [value, μ]
  have hvar' : var p (value dec code) / σ ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hvar
  have hc : (μ / σ - dec y₀ / σ) ^ 2 ≤ 9 := by
    have := abs_le.1 hgood
    nlinarith
  calc secondMoment p (value (varDec dec σ y₀ s) code)
      ≤ ∑ ℓ, p ℓ * ((dec (code ℓ) / σ - dec y₀ / σ) ^ 2 / 16) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (varDec_sq_le dec σ y₀ s (code ℓ)) (hp0 ℓ)
    _ = (∑ ℓ, p ℓ * (dec (code ℓ) / σ - dec y₀ / σ) ^ 2) / 16 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        ring
    _ ≤ 1 := by
        rw [hw]
        linarith

/-- **`𝔼[v] = σ(m̃ − 4𝔼[−𝓑_{<0}/4] + 4𝔼[𝓑_{≥0}/4])`.** -/
theorem mean_eq_parts {p : Qubits a → ℝ} (hp1 : ∑ ℓ, p ℓ = 1) {σ : ℝ} (hσ : 0 < σ)
    (dec : Qubits b → ℝ) (code : Qubits a → Qubits b) (y₀ : Qubits b) :
    mean p (value dec code) = σ * (dec y₀ / σ - 4 * mean p (value (varDec dec σ y₀ false) code) +
      4 * mean p (value (varDec dec σ y₀ true) code)) := by
  have hpt : ∀ y, 4 * varDec dec σ y₀ true y - 4 * varDec dec σ y₀ false y =
      dec y / σ - dec y₀ / σ := by
    intro y
    unfold varDec
    simp only [ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> linarith
  have h : 4 * mean p (value (varDec dec σ y₀ true) code) -
      4 * mean p (value (varDec dec σ y₀ false) code) =
      mean p (value dec code) / σ - dec y₀ / σ := by
    unfold mean value
    calc 4 * ∑ ℓ, p ℓ * varDec dec σ y₀ true (code ℓ) - 4 * ∑ ℓ, p ℓ * varDec dec σ y₀ false (code ℓ)
        = ∑ ℓ, (p ℓ * dec (code ℓ) / σ - p ℓ * (dec y₀ / σ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ℓ _ => by linear_combination (p ℓ) * hpt (code ℓ)
      _ = (∑ ℓ, p ℓ * dec (code ℓ)) / σ - dec y₀ / σ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, Finset.sum_div]
  rw [show dec y₀ / σ - 4 * mean p (value (varDec dec σ y₀ false) code) +
      4 * mean p (value (varDec dec σ y₀ true) code) = mean p (value dec code) / σ by linarith [h]]
  field_simp

/-- If both parts' estimates are within `ε/(8σ)` of their means, the output is within `ε`. -/
theorem varEst_close {p : Qubits a → ℝ} (hp1 : ∑ ℓ, p ℓ = 1) {σ ε : ℝ} (hσ : 0 < σ)
    (dec : Qubits b → ℝ) (code : Qubits a → Qubits b) (y₀ : Qubits b) (μm μp : ℝ)
    (hm : |μm - mean p (value (varDec dec σ y₀ false) code)| ≤ ε / (8 * σ))
    (hp : |μp - mean p (value (varDec dec σ y₀ true) code)| ≤ ε / (8 * σ)) :
    |σ * (dec y₀ / σ - 4 * μm + 4 * μp) - mean p (value dec code)| ≤ ε := by
  rw [mean_eq_parts hp1 hσ dec code y₀]
  have : σ * (dec y₀ / σ - 4 * μm + 4 * μp) -
      σ * (dec y₀ / σ - 4 * mean p (value (varDec dec σ y₀ false) code) +
        4 * mean p (value (varDec dec σ y₀ true) code)) =
      4 * σ * (-(μm - mean p (value (varDec dec σ y₀ false) code)) +
        (μp - mean p (value (varDec dec σ y₀ true) code))) := by ring
  rw [this, abs_mul, abs_of_pos (by positivity)]
  have h1 := abs_add_le (-(μm - mean p (value (varDec dec σ y₀ false) code)))
    (μp - mean p (value (varDec dec σ y₀ true) code))
  rw [abs_neg] at h1
  have h2 : 4 * σ * (ε / (8 * σ) + ε / (8 * σ)) = ε := by
    field_simp
    ring
  calc 4 * σ * |-(μm - mean p (value (varDec dec σ y₀ false) code)) +
        (μp - mean p (value (varDec dec σ y₀ true) code))|
      ≤ 4 * σ * (ε / (8 * σ) + ε / (8 * σ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = ε := h2

end

end QCertBench.MEANBOUNDED
