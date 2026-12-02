import QCertBench.MEDMEANS.Statement

/-!
# MEDMEANS: at least half of `K` independent events

For independent events `A_k = f_k⁻¹(B)` with `Pr[A_k] ≤ p`, the probability that at least half of them
occur is at most `(K choose r) p^r` with `r = ⌈K/2⌉`. If at least `K/2` occur, some `r` of them occur; a
union bound over the `r`-subsets `S`, and `Pr[⋂_{k∈S} A_k] = ∏_{k∈S} Pr[A_k] ≤ p^r` by independence
(`prob_half_le`).

For `p ≤ 1/34` (Chebyshev with HKP's `N ≥ 34σ²/ε²`):
`(K choose r) p^r ≤ 2^K (1/34)^r ≤ (4/34)^r ≤ e^{−r} ≤ e^{−K/2} ≤ 2e^{−K/2}`, using
`2/17 ≤ e^{−1}` (`choose_mul_pow_le`).
-/

namespace QCertBench.MEDMEANS

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Union bound over half-size subsets.** -/
theorem prob_half_le {K : ℕ} {f : Fin K → Ω → ℝ} (hf : iIndepFun f P) (q : ℝ → Prop)
    [DecidablePred q] (hB : MeasurableSet {y | q y}) {p : ℝ}
    (hp : ∀ k, P (f k ⁻¹' {y | q y}) ≤ ENNReal.ofReal p) :
    P {ω | K ≤ 2 * (univ.filter fun k => q (f k ω)).card} ≤
      (K.choose ((K + 1) / 2)) * ENNReal.ofReal p ^ ((K + 1) / 2) := by
  set B := {y | q y} with hBdef
  set r := (K + 1) / 2 with hr
  have hsub : {ω | K ≤ 2 * (univ.filter fun k => q (f k ω)).card} ⊆
      ⋃ S ∈ powersetCard r (univ : Finset (Fin K)), ⋂ k ∈ S, f k ⁻¹' B := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have hcard : r ≤ (univ.filter fun k => q (f k ω)).card := by omega
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
    refine ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, fun k hk => ?_⟩
    exact (mem_filter.mp (hS hk)).2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ S ∈ powersetCard r (univ : Finset (Fin K)),
      P (⋂ k ∈ S, f k ⁻¹' B) ≤ ENNReal.ofReal p ^ r := by
    intro S hS
    rw [hf.meas_biInter fun k _ => ⟨B, hB, rfl⟩]
    calc ∏ k ∈ S, P (f k ⁻¹' B) ≤ ∏ _k ∈ S, ENNReal.ofReal p :=
          Finset.prod_le_prod' fun k _ => hp k
      _ = ENNReal.ofReal p ^ r := by rw [prod_const, (mem_powersetCard.mp hS).2]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `2/17 ≤ e^{−1}`. -/
lemma two_div_seventeen_le : (2 / 17 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith

/-- **The numbers**: for `0 ≤ p ≤ 1/34`, `(K choose ⌈K/2⌉) p^{⌈K/2⌉} ≤ 2e^{−K/2}`. -/
theorem choose_mul_pow_le (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 34) :
    (K.choose ((K + 1) / 2) : ℝ) * p ^ ((K + 1) / 2) ≤ 2 * Real.exp (-(K : ℝ) / 2) := by
  set r := (K + 1) / 2 with hr
  have hKr : K ≤ 2 * r := by omega
  have h1 : (K.choose r : ℝ) ≤ 4 ^ r := by
    have : K.choose r ≤ 2 ^ K := Nat.choose_le_two_pow K r
    have h2 : (2 : ℕ) ^ K ≤ 4 ^ r := by
      calc (2 : ℕ) ^ K ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) hKr
        _ = 4 ^ r := by rw [pow_mul]; norm_num
    exact_mod_cast this.trans h2
  have h3 : p ^ r ≤ (1 / 34 : ℝ) ^ r := pow_le_pow_left₀ hp0 hp r
  have h4 : (4 : ℝ) ^ r * (1 / 34) ^ r ≤ Real.exp (-1) ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [two_div_seventeen_le]) r
  have h5 : Real.exp (-1) ^ r ≤ Real.exp (-(K : ℝ) / 2) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (K : ℝ) ≤ 2 * r := by exact_mod_cast hKr
    linarith
  have h6 : 0 ≤ (K.choose r : ℝ) := by positivity
  calc (K.choose r : ℝ) * p ^ r ≤ 4 ^ r * (1 / 34) ^ r :=
        mul_le_mul h1 h3 (pow_nonneg hp0 r) (by positivity)
    _ ≤ Real.exp (-(K : ℝ) / 2) := h4.trans h5
    _ ≤ 2 * Real.exp (-(K : ℝ) / 2) := by linarith [Real.exp_pos (-(K : ℝ) / 2)]

end QCertBench.MEDMEANS
