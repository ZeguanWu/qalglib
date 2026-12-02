import QCertBench.CIRCUIT.Measure

/-!
# CIRCUIT: repeating until success

Proves the claims `RepeatUntilSuccess` and `FlagMeasurement` of
`QCertBench.CIRCUIT.Statement`. The number of runs up to and including the first success is
geometric, and its mean is `1/q` in `[0, ∞]` (`∞` when `q = 0`). The route is the layer-cake
sum `E[N] = ∑_k P(N > k)` with `P(N > k) = (1 - q)^k`, then the geometric series in `[0, ∞]`.
-/

namespace QCertBench.CIRCUIT

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

section Runs

variable {Ω : Type*} (S : ℕ → Set Ω)

lemma runsUntil_le {ω : Ω} {i : ℕ} (h : ω ∈ S i) : runsUntil S ω ≤ ((i + 1 : ℕ) : ℕ∞) :=
  iInf₂_le i h

lemma le_runsUntil {ω : Ω} {c : ℕ∞} (h : ∀ i, ω ∈ S i → c ≤ ((i + 1 : ℕ) : ℕ∞)) :
    c ≤ runsUntil S ω :=
  le_iInf₂ h

/-- More than `k` runs are needed exactly when none of the first `k` runs succeeds. -/
lemma lt_runsUntil_iff (ω : Ω) (k : ℕ) : (k : ℕ∞) < runsUntil S ω ↔ ∀ i < k, ω ∉ S i := by
  constructor
  · intro h i hi hω
    have h' : (k : ℕ∞) < ((i + 1 : ℕ) : ℕ∞) := lt_of_lt_of_le h (runsUntil_le S hω)
    rw [Nat.cast_lt] at h'
    omega
  · intro h
    have h' : ((k + 1 : ℕ) : ℕ∞) ≤ runsUntil S ω := le_runsUntil S fun i hω => by
      rw [Nat.cast_le]
      by_contra hlt
      exact h i (by omega) hω
    exact lt_of_lt_of_le (by rw [Nat.cast_lt]; omega) h'

/-- Exactly `k + 1` runs are needed when the first `k` fail and run `k` succeeds. -/
lemma runsUntil_eq_iff (ω : Ω) (k : ℕ) :
    runsUntil S ω = ((k + 1 : ℕ) : ℕ∞) ↔ (∀ i < k, ω ∉ S i) ∧ ω ∈ S k := by
  constructor
  · intro h
    have h1 : ∀ i < k, ω ∉ S i := (lt_runsUntil_iff S ω k).1 (by rw [h, Nat.cast_lt]; omega)
    refine ⟨h1, ?_⟩
    by_contra hk
    have h2 : ((k + 2 : ℕ) : ℕ∞) ≤ runsUntil S ω := le_runsUntil S fun i hω => by
      rw [Nat.cast_le]
      by_contra hlt
      rcases Nat.lt_or_ge i k with hik | hik
      · exact h1 i hik hω
      · have hik' : i = k := by omega
        exact hk (hik' ▸ hω)
    rw [h, Nat.cast_le] at h2
    omega
  · rintro ⟨h1, h2⟩
    refine le_antisymm (runsUntil_le S h2) (le_runsUntil S fun i hω => ?_)
    rw [Nat.cast_le]
    by_contra hlt
    exact h1 i (by omega) hω

end Runs

/-- Layer cake for `ℕ∞`: `t = ∑_k [k < t]`. -/
lemma coe_eq_tsum (t : ℕ∞) : (t : ℝ≥0∞) = ∑' k : ℕ, if (k : ℕ∞) < t then 1 else 0 := by
  induction t using ENat.recTopCoe with
  | top =>
    simp only [ENat.natCast_lt_top, ite_true, ENat.toENNReal_top]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range n) fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      rw [ite_eq_right]
      rw [Nat.cast_lt]
      omega]
    rw [Finset.sum_congr rfl fun k hk => ite_eq_left (Nat.cast_lt.2 (Finset.mem_range.1 hk)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem repeat_until_success : RepeatUntilSuccess.{u} := by
  intro q hq0 hq1 Ω _ P _ S hS hind hP
  have hiI := hind.iIndep_comap_mem
  have hmS : ∀ i, MeasurableSet[MeasurableSpace.comap (fun x => x ∈ S i) ⊤] (S i) := fun i =>
    ⟨{True}, MeasurableSpace.measurableSet_top, by ext x; simp⟩
  have hPc : ∀ i, P (S i)ᶜ = ENNReal.ofReal (1 - q) := fun i => by
    rw [measure_compl (hS i) (measure_ne_top _ _), measure_univ, hP, ENNReal.ofReal_sub 1 hq0,
      ENNReal.ofReal_one]
  have hnone : ∀ k, P (⋂ i ∈ Finset.range k, (S i)ᶜ) = ENNReal.ofReal (1 - q) ^ k := fun k => by
    rw [hiI.meas_biInter fun i _ => (hmS i).compl, Finset.prod_congr rfl fun i _ => hPc i,
      Finset.prod_const, Finset.card_range]
  refine ⟨fun k => ?_, ?_⟩
  · let s : ℕ → Set Ω := fun i => if i = k then S i else (S i)ᶜ
    have hset : {ω | runsUntil S ω = ((k + 1 : ℕ) : ℕ∞)} = ⋂ i ∈ Finset.range (k + 1), s i := by
      ext ω
      simp only [Set.mem_ofPred_eq, runsUntil_eq_iff, Set.mem_iInter, Finset.mem_range, s]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases hik : i = k
        · rw [ite_eq_left hik]
          exact hik ▸ h2
        · rw [ite_eq_right hik]
          exact h1 i (by omega)
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i (by omega)
          rwa [ite_eq_right (by omega : i ≠ k)] at this
        · have := h k (by omega)
          rwa [ite_eq_left rfl] at this
    have hms : ∀ i ∈ Finset.range (k + 1),
        MeasurableSet[MeasurableSpace.comap (fun x => x ∈ S i) ⊤] (s i) := fun i _ => by
      simp only [s]
      split_ifs
      · exact hmS i
      · exact (hmS i).compl
    have hsk : s k = S k := ite_eq_left rfl
    have hsi : ∀ i ∈ Finset.range k, P (s i) = ENNReal.ofReal (1 - q) := fun i hi => by
      rw [show s i = (S i)ᶜ from ite_eq_right (by rw [Finset.mem_range] at hi; omega)]
      exact hPc i
    rw [hset, hiI.meas_biInter hms, Finset.prod_range_succ, Finset.prod_congr rfl hsi,
      Finset.prod_const, Finset.card_range, hsk, hP,
      ENNReal.ofReal_mul (pow_nonneg (by linarith) k), ENNReal.ofReal_pow (by linarith)]
  · have hlt : ∀ k : ℕ, {ω | (k : ℕ∞) < runsUntil S ω} = ⋂ i ∈ Finset.range k, (S i)ᶜ :=
      fun k => by
        ext ω
        simp only [Set.mem_ofPred_eq, lt_runsUntil_iff, Set.mem_iInter, Finset.mem_range,
          Set.mem_compl_iff]
    have hmeas : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < runsUntil S ω} := fun k => by
      rw [hlt]
      exact Finset.measurableSet_biInter _ fun i _ => (hS i).compl
    calc ∫⁻ ω, (runsUntil S ω : ℝ≥0∞) ∂P
        = ∫⁻ ω, ∑' k : ℕ, {ω | (k : ℕ∞) < runsUntil S ω}.indicator 1 ω ∂P := by
          congr 1
          funext ω
          rw [coe_eq_tsum]
          congr 1
          funext k
          simp [Set.indicator_apply]
      _ = ∑' k : ℕ, P {ω | (k : ℕ∞) < runsUntil S ω} := by
          rw [lintegral_tsum fun k => (measurable_one.indicator (hmeas k)).aemeasurable]
          congr 1
          funext k
          exact lintegral_indicator_one (hmeas k)
      _ = ∑' k : ℕ, ENNReal.ofReal (1 - q) ^ k := by
          congr 1
          funext k
          rw [hlt, hnone]
      _ = (ENNReal.ofReal q)⁻¹ := by
          rw [ENNReal.tsum_geometric, ENNReal.ofReal_sub 1 hq0, ENNReal.ofReal_one,
            ENNReal.sub_sub_cancel ENNReal.one_ne_top
              (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1)]

theorem flag_measurement : FlagMeasurement.{u} := by
  intro k p ψ₀ ψ₁ hp0 hp1 hψ₀ hψ₁
  have hout := flag_measurement_outcomes k p ψ₀ ψ₁ hp0 hp1 hψ₀ hψ₁
  dsimp only at hout ⊢
  obtain ⟨h1, h2, h3⟩ := hout
  refine ⟨h1, h2, h3, fun Ω _ P _ S hS hind hP => ?_⟩
  rw [h1] at hP
  exact (repeat_until_success p hp0 hp1 Ω P S hS hind hP).2

end

end QCertBench.CIRCUIT
