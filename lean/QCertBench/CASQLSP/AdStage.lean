import QCertBench.CASQLSP.Bound3Est2
import QCertBench.CASQLSP.AdOut

/-!
# CASQLSP: the adiabatic stage with `T = O(κ)` steps

`adiabatic_stage`: with `a = √κ − 1`, the schedule angles `phis a T` and the even number of steps
`Tad κ = 2⌈8 Kb κ⌉`, the walk takes `|0^m⟩|0⟩|1⟩|b⟩` to a state fixed by `Z` and within `1/8` of
`c|0^m⟩|0⟩|0⟩|x̂⟩` for a phase `c` (CAS22 Theorem 19's proof: "the discrete adiabatic theorem … for
fixed precision"; Theorem 18 at `p = 3/2`, through item `DISCADIAB`'s Theorem 3).
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- `a = √κ − 1`, so that `(a + 1)² = κ`. -/
def aκ (κ : ℝ) : ℝ := Real.sqrt κ - 1

/-- Half the number of steps: `⌈8 Kb κ⌉`. -/
def Nad (κ : ℝ) : ℕ := ⌈8 * Kb * κ⌉₊

/-- The number of walk steps, `2⌈8 Kb κ⌉` (even). -/
def Tad (κ : ℝ) : ℕ := 2 * Nad κ

lemma aκ_nonneg {κ : ℝ} (hκ : 1 ≤ κ) : 0 ≤ aκ κ := by
  unfold aκ; have := Real.one_le_sqrt.2 hκ; linarith

lemma aκ_sq {κ : ℝ} (hκ : 1 ≤ κ) : (aκ κ + 1) ^ 2 = κ := by
  unfold aκ; rw [sub_add_cancel, Real.sq_sqrt (by linarith)]

lemma Kb_pos : (0 : ℝ) < Kb := by unfold Kb; norm_num

lemma Tad_ge {κ : ℝ} : 16 * Kb * κ ≤ Tad κ := by
  unfold Tad Nad
  push_cast
  have := Nat.le_ceil (8 * Kb * κ)
  linarith

lemma Tad_le {κ : ℝ} (hκ : 1 ≤ κ) : (Tad κ : ℝ) ≤ 18 * Kb * κ := by
  unfold Tad Nad
  push_cast
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 8 * Kb * κ by have := Kb_pos; positivity)
  have : (1 : ℝ) ≤ Kb * κ := by unfold Kb; nlinarith
  linarith

lemma Tad_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < Tad κ := by
  have h := (Tad_ge (κ := κ))
  have : (0 : ℝ) < 16 * Kb * κ := by have := Kb_pos; positivity
  exact_mod_cast this.trans_le h

lemma Tad_even (κ : ℝ) : Even (Tad κ) := ⟨Nad κ, by unfold Tad; ring⟩

lemma angle_zero (a : ℝ) : angle a 0 = 0 := by
  unfold angle; simp only [show sched a 0 = 0 by simp [sched]]; norm_num [Real.arctan_neg, Real.arctan_one]

lemma angle_one {a : ℝ} (ha : 0 ≤ a) : angle a 1 = Real.pi / 2 := by
  unfold angle; rw [sched_one ha]; norm_num [Real.arctan_one]; ring

lemma phis_zero (a : ℝ) (T : ℕ) : phis a T 0 = 0 := by
  simp [phis, tj, angle_zero]

lemma phis_last {a : ℝ} (ha : 0 ≤ a) {T : ℕ} (hT : 0 < T) : phis a T T = Real.pi / 2 := by
  have : tj T T = 1 := by unfold tj; rw [div_self (by exact_mod_cast hT.ne')]
  simp only [phis, this, angle_one ha]

variable {s n : ℕ}

/-- **The adiabatic stage.** -/
theorem adiabatic_stage {UA : Op (s + n)} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ) {b' : State n}
    (hb : ‖b'‖ = 1) (hA : IsUnit (block UA)) {κ : ℝ} (hκ : 1 ≤ κ) (hAinv : ‖(block UA)⁻¹‖ ≤ κ) :
    act (Zbe s n) (act (evolution (walk (Rw s n) (Vw UA b' (phis (aκ κ) (Tad κ)))) (Tad κ))
        (lift0 (kStart b'))) =
      act (evolution (walk (Rw s n) (Vw UA b' (phis (aκ κ) (Tad κ)))) (Tad κ)) (lift0 (kStart b')) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖act (evolution (walk (Rw s n) (Vw UA b' (phis (aκ κ) (Tad κ)))) (Tad κ)) (lift0 (kStart b')) -
        c • lift0 (kEnd (block UA) b')‖ ≤ 1 / 8 := by
  set a := aκ κ with ha_def
  set T := Tad κ with hT_def
  have ha := aκ_nonneg hκ
  have hsq := aκ_sq hκ
  have hT := Tad_pos hκ
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hTge : 16 * Kb * κ ≤ T := Tad_ge
  have hKb : (2 : ℝ) ^ 10 ≤ Kb := by unfold Kb; norm_num
  have ha1 : a + 1 ≤ κ := by rw [← hsq]; nlinarith
  have hTa : 4 * a ≤ T := by nlinarith
  have hTb : 256 * (a + 1) ≤ T := by nlinarith
  have hAinv' : ‖(block UA)⁻¹‖ ≤ (a + 1) ^ 2 := by rw [hsq]; exact hAinv
  have H := hyp3_sched hUA hb hA ha hAinv' hT hTa hTb
  obtain ⟨hZ, c, hc, hd⟩ := adiabatic_out hUA hb hA (phis a T) (phis_zero a T) (phis_last ha hT)
    (Tad_even κ) H
  refine ⟨hZ, c, hc, hd.trans ?_⟩
  have hB := bound3_le ha hT hTa
  rw [hsq] at hB
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hk : Kb * κ / T ≤ 1 / 16 := by
    rw [div_le_iff₀ hTr]; linarith
  have hB0 : 0 ≤ bound3 T (c1s a T) (c2s a T) (gaps a T) T := by
    have := norm_nonneg (act (evolution (walk (Rw s n) (Vw UA b' (phis a T))) T)
      (lift0 (kStart b')) - c • lift0 (kEnd (block UA) b'))
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  calc Real.sqrt 2 * bound3 T (c1s a T) (c2s a T) (gaps a T) T ≤ 2 * (Kb * κ / T) := by
        refine mul_le_mul hs2 hB (hB0) (by norm_num)
    _ ≤ 1 / 8 := by linarith

end

end QCertBench.CASQLSP
