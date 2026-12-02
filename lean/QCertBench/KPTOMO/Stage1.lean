import QCertBench.KPTOMO.Signs

/-!
# KPTOMO: the stage-1 events of the proof of Theorem 4.3

With `q₁ = dist₁ = (x_i²)_i`, `N` runs, `p = empirical ω₁` and `S = bigSet d δ x`:

* `A₀`: every stage-1 outcome has `x ≠ 0` — probability `1` (`fail0`);
* `A₁`: `|x_i² − p_i| < x_i²/2` for all `i ∈ S` — fails with probability at most `2/d²` (`fail1`;
  Fact 4.1 with `β = 1/2`, `2/d³` each, as Lemma 4.2's proof with the factor `2` of KPTOMO-1);
* `A₂`: `||x_i| − √p_i| < δ/√d` for all `i ∈ S` — fails with probability at most `2/d^{11}`
  (`fail2`; `β_i = δ/(√d|x_i|) ≤ 1`, `2/d^{12}` each);
* `A₃`: `∑_{i∉S} n_i < N(∑_{i∉S} x_i² + δ²)` — fails with probability at most `1/d^{12d}` (`fail3`;
  Fact 4.1 part 2 with `β = δ²/∑_{i∉S} x_i² ≥ 1`, or directly when that sum is `0`).
-/

set_option linter.unusedSectionVars false

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix Finset Real

noncomputable section

variable {n d : ℕ} {δ : ℝ} {U : Op n} {x : Qubits n → ℝ}

/-- The stage-1 distribution and its basic facts. -/
lemma stage1_facts (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hx : act U (ket 0) = realState x) :
    (∀ a, 0 ≤ dist₁ (kpAlg n d δ) U a) ∧ ∑ a, dist₁ (kpAlg n d δ) U a = 1 ∧
      ∀ T : Finset (Qubits n), ∑ a ∈ T, dist₁ (kpAlg n d δ) U a = ∑ a ∈ T, x a ^ 2 :=
  ⟨dist₁_nonneg _ U, sum_dist₁ d δ hU hx, fun _ => sum_congr rfl fun a _ => dist₁_eq d δ hx a⟩

lemma fail0 (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hx : act U (ket 0) = realState x) :
    sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) {ω₁ | ∃ j, x (ω₁ j) = 0} = 0 := by
  obtain ⟨hq, hsum, -⟩ := stage1_facts (d := d) (δ := δ) hU hx
  exact sampleProb_exists_zero hq hsum (fun a => x a = 0) fun a ha => by
    rw [dist₁_eq d δ hx, ha]; norm_num

lemma fail1 (hd : 1 ≤ d) (hδ : 0 < δ) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hx : act U (ket 0) = realState x) (hsupp : ∀ i, d ≤ toNat i → x i = 0) :
    sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ)
      {ω₁ | ∃ i ∈ bigSet d δ x, x i ^ 2 / 2 ≤ |x i ^ 2 - empirical ω₁ i|} ≤ 2 / (d : ℝ) ^ 2 := by
  obtain ⟨hq, hsum, hT⟩ := stage1_facts (d := d) (δ := δ) hU hx
  have hN1 := one_le_sampleCount d δ
  have hNr : (0 : ℝ) < sampleCount d δ := by exact_mod_cast hN1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set F : Qubits n → Set (Fin (sampleCount d δ) → Qubits n) := fun i =>
    {ω | (1 / 2) * ((sampleCount d δ : ℝ) * ∑ a ∈ ({i} : Finset (Qubits n)), dist₁ (kpAlg n d δ) U a) ≤
      |(countIn {i} ω : ℝ) - (sampleCount d δ : ℝ) *
        ∑ a ∈ ({i} : Finset (Qubits n)), dist₁ (kpAlg n d δ) U a|} with hF
  have hsub : {ω₁ : Fin (sampleCount d δ) → Qubits n |
      ∃ i ∈ bigSet d δ x, x i ^ 2 / 2 ≤ |x i ^ 2 - empirical ω₁ i|} ⊆
      {ω | ∃ i ∈ bigSet d δ x, ω ∈ F i} := by
    rintro ω ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    simp only [hF, Set.mem_ofPred_eq, hT, sum_singleton]
    rw [← empirical_mul hN1 ω i]
    have : |empirical ω i * sampleCount d δ - sampleCount d δ * x i ^ 2| =
        sampleCount d δ * |x i ^ 2 - empirical ω i| := by
      rw [show empirical ω i * sampleCount d δ - sampleCount d δ * x i ^ 2 =
        -(sampleCount d δ * (x i ^ 2 - empirical ω i)) by ring, abs_neg, abs_mul,
        abs_of_pos hNr]
    rw [this]
    nlinarith
  refine (sampleProb_mono hq hsub).trans ((sampleProb_iUnion_le hq _ F).trans ?_)
  have heach : ∀ i ∈ bigSet d δ x, sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) (F i) ≤
      2 * exp (-((3 : ℕ) * log d)) := by
    intro i hi
    have hi' : δ ^ 2 / d ≤ x i ^ 2 := (mem_filter.mp hi).2
    refine (combined_tail hq hsum {i} (by norm_num) (by norm_num)).trans ?_
    rw [hT, sum_singleton]
    have hxN := sq_mul_N_ge hd hδ hi'
    have := Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) ^ 2 * ((sampleCount d δ : ℝ) * x i ^ 2) / 3) ≤
      -(((3 : ℕ) : ℝ) * log d) by push_cast; nlinarith)
    linarith
  calc ∑ i ∈ bigSet d δ x, sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) (F i)
      ≤ ∑ _i ∈ bigSet d δ x, 2 * exp (-((3 : ℕ) * log d)) := sum_le_sum heach
    _ = ((bigSet d δ x).card : ℝ) * (2 * exp (-((3 : ℕ) * log d))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ d * (2 * exp (-((3 : ℕ) * log d))) :=
        mul_le_mul_of_nonneg_right (card_bigSet_le hδ hd hsupp) (by positivity)
    _ = 2 / (d : ℝ) ^ 2 := by
        rw [← one_div_pow_eq_exp hd 3]
        field_simp

lemma fail2 (hd : 1 ≤ d) (hδ : 0 < δ) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hx : act U (ket 0) = realState x) (hsupp : ∀ i, d ≤ toNat i → x i = 0) :
    sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ)
      {ω₁ | ∃ i ∈ bigSet d δ x, δ / Real.sqrt d ≤ |(|x i| - Real.sqrt (empirical ω₁ i))|} ≤
        2 / (d : ℝ) ^ 11 := by
  obtain ⟨hq, hsum, hT⟩ := stage1_facts (d := d) (δ := δ) hU hx
  have hN1 := one_le_sampleCount d δ
  have hNr : (0 : ℝ) < sampleCount d δ := by exact_mod_cast hN1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hxpos : ∀ i ∈ bigSet d δ x, 0 < |x i| := by
    intro i hi
    have hi' : δ ^ 2 / d ≤ x i ^ 2 := (mem_filter.mp hi).2
    have : 0 < x i ^ 2 := lt_of_lt_of_le (by positivity) hi'
    exact abs_pos.mpr (fun h => by rw [h] at this; norm_num at this)
  -- `β_i = δ/(√d |x_i|)`
  set β : Qubits n → ℝ := fun i => δ / (Real.sqrt d * |x i|) with hβ
  set F : Qubits n → Set (Fin (sampleCount d δ) → Qubits n) := fun i =>
    {ω | β i * ((sampleCount d δ : ℝ) * ∑ a ∈ ({i} : Finset (Qubits n)), dist₁ (kpAlg n d δ) U a) ≤
      |(countIn {i} ω : ℝ) - (sampleCount d δ : ℝ) *
        ∑ a ∈ ({i} : Finset (Qubits n)), dist₁ (kpAlg n d δ) U a|} with hF
  have hsub : {ω₁ : Fin (sampleCount d δ) → Qubits n |
      ∃ i ∈ bigSet d δ x, δ / Real.sqrt d ≤ |(|x i| - Real.sqrt (empirical ω₁ i))|} ⊆
      {ω | ∃ i ∈ bigSet d δ x, ω ∈ F i} := by
    rintro ω ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    have hxi := hxpos i hi
    simp only [hF, Set.mem_ofPred_eq, hT, sum_singleton]
    rw [← empirical_mul hN1 ω i]
    have hp0 := empirical_nonneg ω i
    have hsq : Real.sqrt (empirical ω i) ^ 2 = empirical ω i := Real.sq_sqrt hp0
    have h1 : |x i| ^ 2 = x i ^ 2 := sq_abs _
    have e : empirical ω i * sampleCount d δ - sampleCount d δ * x i ^ 2 =
        -((sampleCount d δ : ℝ) * ((|x i| - Real.sqrt (empirical ω i)) *
          (|x i| + Real.sqrt (empirical ω i)))) := by
      linear_combination (sampleCount d δ : ℝ) * h1 - (sampleCount d δ : ℝ) * hsq
    have hb : 0 ≤ |x i| + Real.sqrt (empirical ω i) := by positivity
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos hNr, abs_of_nonneg hb]
    have hβx : β i * ((sampleCount d δ : ℝ) * x i ^ 2) =
        (sampleCount d δ : ℝ) * (δ / Real.sqrt d * |x i|) := by
      simp only [hβ]
      rw [← h1]
      field_simp
    rw [hβx]
    refine mul_le_mul_of_nonneg_left ?_ hNr.le
    exact mul_le_mul h (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (abs_nonneg _)
      (abs_nonneg _)
  refine (sampleProb_mono hq hsub).trans ((sampleProb_iUnion_le hq _ F).trans ?_)
  have hNδ : 36 * log d ≤ (sampleCount d δ : ℝ) * δ ^ 2 / d := by
    have h := mul_le_mul_of_nonneg_right (le_sampleCount d δ) (show 0 ≤ δ ^ 2 / d by positivity)
    have e : 36 * (d : ℝ) * log d / δ ^ 2 * (δ ^ 2 / d) = 36 * log d := by field_simp
    rw [e] at h
    calc 36 * log d ≤ (sampleCount d δ : ℝ) * (δ ^ 2 / d) := h
      _ = _ := by ring
  have heach : ∀ i ∈ bigSet d δ x, sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) (F i) ≤
      2 * exp (-((12 : ℝ) * log d)) := by
    intro i hi
    have hi' : δ ^ 2 / d ≤ x i ^ 2 := (mem_filter.mp hi).2
    have hxi := hxpos i hi
    have hx2 : 0 < x i ^ 2 := by rw [← sq_abs]; positivity
    have hβ0 : 0 < β i := by simp only [hβ]; positivity
    have hβ1 : β i ≤ 1 := by
      simp only [hβ]
      rw [div_le_one (by positivity)]
      by_contra hc
      push Not at hc
      have h2 : (Real.sqrt d * |x i|) ^ 2 < δ ^ 2 := by
        exact pow_lt_pow_left₀ hc (by positivity) (by norm_num)
      rw [mul_pow, hsd2, sq_abs] at h2
      have : δ ^ 2 ≤ d * x i ^ 2 := by
        have := mul_le_mul_of_nonneg_left hi' hd0.le
        rwa [mul_div_cancel₀ _ hd0.ne'] at this
      linarith
    refine (combined_tail hq hsum {i} hβ0 hβ1).trans ?_
    rw [hT, sum_singleton]
    have hb2 : β i ^ 2 * ((sampleCount d δ : ℝ) * x i ^ 2) = sampleCount d δ * δ ^ 2 / d := by
      have hxne : x i ≠ 0 := abs_pos.mp hxi
      simp only [hβ]
      rw [div_pow, mul_pow, hsd2, sq_abs]
      field_simp
    rw [hb2]
    have := Real.exp_le_exp.mpr (show -((sampleCount d δ : ℝ) * δ ^ 2 / d / 3) ≤
      -((12 : ℝ) * log d) by linarith)
    linarith
  calc ∑ i ∈ bigSet d δ x, sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) (F i)
      ≤ ∑ _i ∈ bigSet d δ x, 2 * exp (-((12 : ℝ) * log d)) := sum_le_sum heach
    _ = ((bigSet d δ x).card : ℝ) * (2 * exp (-((12 : ℝ) * log d))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ d * (2 * exp (-((12 : ℝ) * log d))) :=
        mul_le_mul_of_nonneg_right (card_bigSet_le hδ hd hsupp) (by positivity)
    _ = 2 * ((d : ℝ) * exp (-((12 : ℝ) * log d))) := by ring
    _ = 2 / (d : ℝ) ^ 11 := by
        rw [d_mul_exp hd, div_eq_mul_one_div (2 : ℝ), one_div_pow_eq_exp hd 11]
        norm_num

lemma fail3 (hd : 1 ≤ d) (hδ : 0 < δ) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hx : act U (ket 0) = realState x) (hsupp : ∀ i, d ≤ toNat i → x i = 0) :
    sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ)
      {ω₁ | (sampleCount d δ : ℝ) * (∑ i ∈ (bigSet d δ x)ᶜ, x i ^ 2 + δ ^ 2) ≤
        (countIn (bigSet d δ x)ᶜ ω₁ : ℝ)} ≤ 1 / (d : ℝ) ^ (12 * d) := by
  obtain ⟨hq, hsum, hT⟩ := stage1_facts (d := d) (δ := δ) hU hx
  have hN1 := one_le_sampleCount d δ
  have hNr : (0 : ℝ) < sampleCount d δ := by exact_mod_cast hN1
  set s := ∑ i ∈ (bigSet d δ x)ᶜ, x i ^ 2 with hs
  have hs0 : 0 ≤ s := sum_nonneg fun i _ => sq_nonneg _
  have hsδ : s ≤ δ ^ 2 := sum_small_le hδ hd hsupp
  -- `exp(−Nδ²/3) ≤ 1/d^{12d}`
  have hfinal : exp (-((sampleCount d δ : ℝ) * δ ^ 2 / 3)) ≤ 1 / (d : ℝ) ^ (12 * d) := by
    rw [one_div_pow_eq_exp hd]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (le_sampleCount d δ) (show 0 ≤ δ ^ 2 by positivity)
    have e : 36 * (d : ℝ) * log d / δ ^ 2 * δ ^ 2 = 36 * d * log d := by field_simp
    rw [e] at h
    push_cast
    nlinarith
  refine le_trans ?_ hfinal
  rcases hs0.lt_or_eq with hpos | hzero
  · -- `β = δ²/s ≥ 1`
    set β := δ ^ 2 / s with hβ
    have hβ1 : 1 ≤ β := by rw [hβ, le_div_iff₀ hpos]; linarith
    have hset : {ω₁ : Fin (sampleCount d δ) → Qubits n | (sampleCount d δ : ℝ) * (s + δ ^ 2) ≤
        (countIn (bigSet d δ x)ᶜ ω₁ : ℝ)} =
        {ω₁ | (1 + β) * ((sampleCount d δ : ℝ) * s) ≤ (countIn (bigSet d δ x)ᶜ ω₁ : ℝ)} := by
      have e : (1 + β) * ((sampleCount d δ : ℝ) * s) = (sampleCount d δ : ℝ) * (s + δ ^ 2) := by
        rw [hβ]; field_simp
      rw [e]
    rw [hset]
    refine (upper_tail hq hsum (le_of_eq (hT _)) (by linarith)).trans ?_
    apply Real.exp_le_exp.mpr
    have hβs : β * s = δ ^ 2 := by rw [hβ]; field_simp
    have h2β : 0 < 2 + β := by linarith
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) h2β]
    have e : β ^ 2 * ((sampleCount d δ : ℝ) * s) = β * (sampleCount d δ : ℝ) * δ ^ 2 := by
      rw [← hβs]; ring
    rw [e]
    have h3 := mul_nonneg (sub_nonneg.mpr hβ1) (show 0 ≤ (sampleCount d δ : ℝ) * δ ^ 2 by positivity)
    nlinarith
  · -- `∑_{i∉S} x_i² = 0`: the samples avoid `Sᶜ` with probability `1`
    have hq0 : ∑ a ∈ (bigSet d δ x)ᶜ, dist₁ (kpAlg n d δ) U a ≤ 0 := by rw [hT, ← hs, ← hzero]
    refine (upper_mgf hq hsum hq0 _ (1 / 3) (by norm_num)).trans ?_
    apply Real.exp_le_exp.mpr
    rw [← hzero]
    nlinarith

end

end QCertBench.KPTOMO
