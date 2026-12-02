import QCertBench.KPTOMO.Prob

/-!
# KPTOMO: the sign stage, one coordinate (proof of Lemma 4.2)

Fix the stage-1 outcomes `ω₁`, so `p = empirical ω₁`, and a coordinate `i ∈ S` on the event `A₁`
(`|x_i² − p_i| < x_i²/2`). Then `2p_i/3 < x_i² < 2p_i` and `p_i N ≥ x_i² N/2 ≥ 18 ln d`.

* **`x_i > 0`** (KP18's case). The outcome `|0, i⟩` has probability `(x_i + √p_i)²/4 ≥ 0.82 p_i`
  (`pos_amp_ge`), and `σ_i` is wrong only if `n(0, i) ≤ 0.4 p_i N ≤ (1/2)(0.82 p_i N)`. Fact 4.1
  part 1 with `β = 1/2`: probability at most `e^{−0.82 p_i N/8} ≤ e^{−1.83 ln d}`.
* **`x_i < 0`** (KPTOMO-3: KP18 say "similar with `E[n(0, i)]` replaced by `E[n(1, i)]`", but the
  rule reads `n(0, i)`). The outcome `|0, i⟩` has probability `(√p_i − |x_i|)²/4 ≤ 0.05 p_i`
  (`neg_amp_le`), and `σ_i` is wrong only if `n(0, i) > 0.4 p_i N = (1 + 7)(0.05 p_i N)`. Fact 4.1
  part 2 with `β = 7` and the mean bound `0.05 p_i`: at most `e^{−49 · 0.05 p_i N/9} ≤ e^{−1.83 ln d}`.
-/

set_option linter.unusedSectionVars false

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix Finset Real

noncomputable section

/-! ## Two real inequalities -/

/-- `(x + √p)²/4 ≥ 0.82 p` for `x > 0` with `x² > 2p/3`. -/
lemma pos_amp_ge {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (h : 2 * p / 3 < x ^ 2) :
    0.82 * p ≤ (x + Real.sqrt p) ^ 2 / 4 := by
  have hr0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hrr : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have hx1 : 0.8111 * Real.sqrt p ≤ x := by
    by_contra hc
    push Not at hc
    have : x ^ 2 < (0.8111 * Real.sqrt p) ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- `(x + √p)²/4 ≤ 0.05 p` for `x < 0` with `2p/3 < x² < 2p`. -/
lemma neg_amp_le {x p : ℝ} (hx : x < 0) (hp : 0 ≤ p) (h1 : 2 * p / 3 < x ^ 2)
    (h2 : x ^ 2 < 2 * p) : (x + Real.sqrt p) ^ 2 / 4 ≤ 0.05 * p := by
  have hr0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hrr : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have ha0 : 0 < -x := by linarith
  have ha1 : 0.6 * Real.sqrt p ≤ -x := by
    by_contra hc
    push Not at hc
    have : (-x) ^ 2 < (0.6 * Real.sqrt p) ^ 2 := by nlinarith
    nlinarith
  have ha2 : -x ≤ 1.42 * Real.sqrt p := by
    by_contra hc
    push Not at hc
    have : (1.42 * Real.sqrt p) ^ 2 < (-x) ^ 2 := by nlinarith
    nlinarith
  have hprod : (-x - 0.6 * Real.sqrt p) * (-x - 1.42 * Real.sqrt p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

/-! ## One coordinate of the sign stage -/

variable {n : ℕ}

/-- `x_i² N ≥ 36 ln d` for `i ∈ S`. -/
lemma sq_mul_N_ge {d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) {xi : ℝ} (hi : δ ^ 2 / d ≤ xi ^ 2) :
    36 * log d ≤ xi ^ 2 * sampleCount d δ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hN := le_sampleCount d δ
  have h0 : 0 ≤ δ ^ 2 / d := by positivity
  calc 36 * log d = δ ^ 2 / d * (36 * d * log d / δ ^ 2) := by field_simp
    _ ≤ xi ^ 2 * sampleCount d δ :=
        mul_le_mul hi hN (by have := log_d_nonneg hd; positivity) (sq_nonneg _)

/-- **Lemma 4.2 for one coordinate.** Given stage-1 outcomes `ω₁` on the event `A₁` at `i ∈ S`,
and a QRAM box `Q` that prepares `|p⟩` for `p = empirical ω₁`: the sign `σ_i` differs from
`sgn(x_i)` with probability at most `e^{−1.83 ln d}`. -/
lemma sign_wrong_le {d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) {U Q : Op n} {x : Qubits n → ℝ}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hx : act U (ket 0) = realState x)
    (ω₁ : Fin (sampleCount d δ) → Qubits n) (hp : act Q (ket 0) = GR.grState (empirical ω₁))
    {i : Qubits n} (hi : δ ^ 2 / d ≤ x i ^ 2) (hA1 : |x i ^ 2 - empirical ω₁ i| < x i ^ 2 / 2) :
    sampleProb (dist₂ (kpAlg n d δ) U Q) (sampleCount d δ)
        {ω₂ | kpSign ω₁ ω₂ i ≠ Real.sign (x i)} ≤ exp (-(1.83 * log d)) := by
  have hN1 : 1 ≤ sampleCount d δ := one_le_sampleCount d δ
  have hpd : GR.IsDist (empirical ω₁) := empirical_isDist hN1 ω₁
  have hq := dist₂_nonneg (kpAlg n d δ) U Q
  have hsum := sum_dist₂ d δ hU hx hp hpd.1 hpd.2
  have hqT : ∑ a ∈ ({Fin.append ![0] i} : Finset (Qubits (1 + n))), dist₂ (kpAlg n d δ) U Q a =
      (x i + Real.sqrt (empirical ω₁ i)) ^ 2 / 4 := by
    rw [sum_singleton, dist₂_zero d δ hx hp]
  have hpi0 : 0 ≤ empirical ω₁ i := empirical_nonneg ω₁ i
  have hlow : x i ^ 2 / 2 < empirical ω₁ i := by
    have := (abs_lt.mp hA1).2; linarith
  have hhigh : empirical ω₁ i < 3 * x i ^ 2 / 2 := by
    have := (abs_lt.mp hA1).1; linarith
  have hxN := sq_mul_N_ge hd hδ hi
  have hNr : (0 : ℝ) ≤ sampleCount d δ := Nat.cast_nonneg _
  have hpN : 18 * log d ≤ empirical ω₁ i * sampleCount d δ := by nlinarith
  have hlog := log_d_nonneg hd
  have hxi0 : x i ≠ 0 := by
    intro h0
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have : 0 < δ ^ 2 / d := by positivity
    rw [h0] at hi
    norm_num at hi
    linarith
  rcases lt_or_gt_of_ne hxi0 with hneg | hpos
  · -- `x_i < 0`: the upper tail of `n(0, i)` (KPTOMO-3)
    rw [Real.sign_of_neg hneg]
    have hamp := neg_amp_le hneg hpi0 (by linarith) (by linarith)
    have hsub : {ω₂ : Fin (sampleCount d δ) → Qubits (1 + n) | kpSign ω₁ ω₂ i ≠ -1} ⊆
        {ω₂ | (1 + 7) * ((sampleCount d δ : ℝ) * (0.05 * empirical ω₁ i)) ≤
          (countIn ({Fin.append ![0] i} : Finset (Qubits (1 + n))) ω₂ : ℝ)} := by
      intro ω₂ hω
      simp only [Set.mem_ofPred_eq, kpSign] at hω ⊢
      split_ifs at hω with h
      · linarith
      · exact absurd rfl hω
    refine (sampleProb_mono hq hsub).trans
      ((upper_tail hq hsum (hqT ▸ hamp) (by norm_num)).trans ?_)
    apply Real.exp_le_exp.mpr
    nlinarith
  · -- `x_i > 0`: KP18's case, the lower tail of `n(0, i)`
    rw [Real.sign_of_pos hpos]
    have hamp := pos_amp_ge hpos hpi0 (by linarith)
    have hsub : {ω₂ : Fin (sampleCount d δ) → Qubits (1 + n) | kpSign ω₁ ω₂ i ≠ 1} ⊆
        {ω₂ | (countIn ({Fin.append ![0] i} : Finset (Qubits (1 + n))) ω₂ : ℝ) ≤
          (1 - 1 / 2) * ((sampleCount d δ : ℝ) * (0.82 * empirical ω₁ i))} := by
      intro ω₂ hω
      simp only [Set.mem_ofPred_eq, kpSign] at hω ⊢
      split_ifs at hω with h
      · exact absurd rfl hω
      · push Not at h; nlinarith
    refine (sampleProb_mono hq hsub).trans
      ((lower_tail hq hsum (by positivity) (hqT ▸ hamp) (by norm_num) (by norm_num)).trans ?_)
    apply Real.exp_le_exp.mpr
    nlinarith

end

end QCertBench.KPTOMO
