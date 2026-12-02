import QCertBench.VTAAPORT.Good2
import QCertBench.VTAAPORT.Loop
import QCertBench.VTAAPORT.Statement2

/-!
# Main theorem, version 2: `VTAA.Statement2`

Constants `C = 10^13`, `κ = 4`.  With `Btot = Btot2 U t τ` and `E` the least
exponent with `Btot ≤ 2^E t_m`:
* attempts `e ≥ E` succeed with probability `≥ 4/5` (`attempt_good`);
* every run of attempt `e` costs at most `2^e t_m`, and every flagged output is
  `|succ⟩` (`Sure_attempt`);
* every attempt halts with probability one (`attempt_halts`).

The restart loop (`Loop.lean`) then gives success by attempt `E` with cost
`≤ 2^(E+1) t_m` and probability `≥ 2/3`, almost-sure termination, and expected
cost `≤ (8/3) 2^E t_m`.  Finally `2^E t_m ≤ max(t_m, 2 Btot)` and
`4 max(t_m, 2 Btot) ≤ bound`.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

attribute [local irreducible] numBlocks

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
variable {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} {t : Fin m → ℕ}

lemma D2_nonneg (τ : ℝ) (hτ0 : 0 ≤ τ) : 0 ≤ D2 U t τ := by
  unfold D2; split_ifs <;> positivity

lemma Btot2_eq_zero (τ : ℝ) (hT : tMax t = 0) : Btot2 U t τ = 0 := by
  simp [Btot2, SC2, D2, hT]

/-- `Btot ≤ 5·10^11 log(t_m+2)^4 (t_m + τ/√p)`. -/
lemma Btot2_le (hp : 0 < pSucc U) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    Btot2 U t τ ≤ 5 * 10 ^ 11 * Real.log ((tMax t : ℝ) + 2) ^ 4 * ((tMax t : ℝ) + τ / √(pSucc U)) := by
  set n := numBlocks t with hn
  have hn1 : 1 ≤ n := one_le_numBlocks t
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsqn : √(n : ℝ) ≤ n := sqrt_le_self' hnr
  have hsp : 0 < √(pSucc U) := Real.sqrt_pos.2 hp
  set T : ℝ := (tMax t : ℝ) with hT
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hq : 0 ≤ τ / √(pSucc U) := by positivity
  set A := T + τ / √(pSucc U) with hA
  have hA0 : 0 ≤ A := by positivity
  have hD0 : 0 ≤ D2 U t τ := D2_nonneg τ hτ0
  have hD : D2 U t τ ≤ 480 * n * A := by
    unfold D2; split_ifs
    · positivity
    · have e1 : 240 * √(n : ℝ) * (T + 2 * √(n : ℝ) * τ / √(pSucc U)) =
          240 * √(n : ℝ) * T + 480 * (√(n : ℝ) * √(n : ℝ)) * (τ / √(pSucc U)) := by ring
      rw [e1, Real.mul_self_sqrt (by linarith)]
      have h1 : √(n : ℝ) * T ≤ n * T := mul_le_mul_of_nonneg_right hsqn hT0
      have h2 : (0 : ℝ) ≤ n * T := by positivity
      have e2 : 480 * (n : ℝ) * A = 480 * n * T + 480 * n * (τ / √(pSucc U)) := by
        simp only [A]; ring
      rw [e2]
      linarith
  have hSC : SC2 U t τ ≤ 72000 * (n : ℝ) ^ 2 * D2 U t τ := by
    unfold SC2
    have : √(n : ℝ) * (120 * n) * D2 U t τ ≤ (n : ℝ) * (120 * n) * D2 U t τ := by gcongr
    nlinarith
  have hlog := numBlocks_le_log t
  have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hn4 : (n : ℝ) ^ 4 ≤ 1296 * Real.log (T + 2) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hlog 4
    calc (n : ℝ) ^ 4 ≤ (6 * Real.log (T + 2)) ^ 4 := this
      _ = 1296 * Real.log (T + 2) ^ 4 := by ring
  unfold Btot2
  have hR : (nOut n : ℝ) = 720000 * n := by simp [nOut]
  rw [hR]
  have h1 : (n : ℝ) * SC2 U t τ ≤ 72000 * (n : ℝ) ^ 3 * D2 U t τ := by
    calc (n : ℝ) * SC2 U t τ ≤ n * (72000 * (n : ℝ) ^ 2 * D2 U t τ) :=
          mul_le_mul_of_nonneg_left hSC (by positivity)
      _ = 72000 * (n : ℝ) ^ 3 * D2 U t τ := by ring
  have h2 : 720000 * (n : ℝ) * D2 U t τ ≤ 720000 * (n : ℝ) ^ 3 * D2 U t τ := by
    have : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) hD0
  have h3 : (n : ℝ) ^ 3 * D2 U t τ ≤ 480 * (n : ℝ) ^ 4 * A := by
    calc (n : ℝ) ^ 3 * D2 U t τ ≤ (n : ℝ) ^ 3 * (480 * n * A) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 480 * (n : ℝ) ^ 4 * A := by ring
  have h4 : (n : ℝ) ^ 4 * A ≤ 1296 * Real.log (T + 2) ^ 4 * A := mul_le_mul_of_nonneg_right hn4 hA0
  have h5 : 0 ≤ Real.log (T + 2) ^ 4 * A := by positivity
  linarith

/-- The four conclusions of `Statement2` for the algorithm `vtaa2 t`, with `C = 10^13` and `κ = 4`.
The algorithm uses the public `t` only, not `τ` (port, item `VTAAPORT`: the body of VTAA's
`statement2`, moved into this lemma unchanged). -/
theorem vtaa2_spec :
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W] (m : ℕ) (t : Fin m → ℕ) (τ : ℝ),
    Monotone t →
    ∀ U : Fin m → Matrix.unitaryGroup (LocalIdx W) ℂ,
      let U' : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ := fun j => U j
      (∑ j, haltProb U' j = 1) →
      tAvg U' t ≤ τ →
      0 < pSucc U' →
      let bound : ℝ :=
        10 ^ 13 * ((tMax t : ℝ) + τ / √(pSucc U')) * Real.log ((tMax t : ℝ) + 2) ^ 4
      (∃ n, (2 / 3 : ℝ) ≤ wp U' t n (vtaa2 t)
          (fun flag last cost =>
            if flag = true ∧ (cost : ℝ) ≤ bound ∧ IsSucc U' last then 1 else 0)
          none 0) ∧
      (∀ n, wp U' t n (vtaa2 t)
          (fun flag last _ => if flag = true ∧ ¬ IsSucc U' last then 1 else 0)
          none 0 = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n, 1 - ε ≤ wp U' t n (vtaa2 t) (fun _ _ _ => 1) none 0) ∧
      (∀ n, wp U' t n (vtaa2 t) (fun _ _ cost => (cost : ℝ)) none 0 ≤ bound) := by
  intro W _ _ _ m t τ ht U U' hhalt hτ hp bound
  have hU : Unitaries U' := fun j => (U j).2
  set T : ℝ := (tMax t : ℝ) with hT
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have htavg0 : 0 ≤ tAvg U' t := Real.sqrt_nonneg _
  have hτ0 : 0 ≤ τ := htavg0.trans hτ
  set Bt := Btot2 U' t τ with hBt
  have hBt0 : 0 ≤ Bt := by
    simp only [Bt, Btot2, SC2]
    have := D2_nonneg (U := U') (t := t) τ hτ0
    positivity
  -- the budget exponent `E`
  have hex : ∃ E : ℕ, Bt ≤ 2 ^ E * T := by
    by_cases hT0' : tMax t = 0
    · refine ⟨0, ?_⟩
      rw [show Bt = 0 from Btot2_eq_zero τ hT0']
      positivity
    · obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt Bt (by norm_num : (1 : ℝ) < 2)
      refine ⟨E, ?_⟩
      have hT1 : (1 : ℝ) ≤ T := by simp only [T]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hT0'
      have : (0 : ℝ) ≤ 2 ^ E := by positivity
      nlinarith
  set E := Nat.find hex with hEdef
  have hE : Bt ≤ 2 ^ E * T := Nat.find_spec hex
  have hEe : ∀ e, E ≤ e → Bt ≤ 2 ^ e * T := fun e he =>
    hE.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) hT0)
  have h2E : 2 ^ E * T ≤ max T (2 * Bt) := by
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · rw [h0]; simp
    · obtain ⟨E', hE'⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
      have hmin := Nat.find_min hex (show E' < Nat.find hex by omega)
      push Not at hmin
      rw [hE', pow_succ]
      have : 2 ^ E' * 2 * T = 2 * (2 ^ E' * T) := by ring
      rw [this]
      exact le_max_of_le_right (by linarith)
  -- the bound absorbs `4 max(t_m, 2 Btot)`
  have hbound : 4 * max T (2 * Bt) ≤ bound := by
    show 4 * max T (2 * Bt) ≤ 10 ^ 13 * (T + τ / √(pSucc U')) * Real.log (T + 2) ^ 4
    by_cases hT0' : tMax t = 0
    · have hTz : T = 0 := by simp [T, hT0']
      have hBz : Bt = 0 := Btot2_eq_zero τ hT0'
      rw [hTz, hBz]
      simp only [mul_zero, max_self]
      positivity
    · have hT1 : (1 : ℝ) ≤ T := by simp only [T]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hT0'
      have hlog1 : 1 ≤ Real.log (T + 2) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9
        linarith
      have hL4 : 1 ≤ Real.log (T + 2) ^ 4 := one_le_pow₀ hlog1
      have hq : 0 ≤ τ / √(pSucc U') := by positivity
      have hB := Btot2_le (U := U') (t := t) hp hτ0
      have hP : 0 ≤ (T + τ / √(pSucc U')) * Real.log (T + 2) ^ 4 := by positivity
      have hTP : T ≤ (T + τ / √(pSucc U')) * Real.log (T + 2) ^ 4 := by
        have : T + τ / √(pSucc U') ≤ (T + τ / √(pSucc U')) * Real.log (T + 2) ^ 4 :=
          le_mul_of_one_le_right (by positivity) hL4
        linarith
      rcases le_total T (2 * Bt) with h | h
      · rw [max_eq_right h]
        change Bt ≤ _ at hB
        linarith
      · rw [max_eq_left h]
        linarith
  have hmax0 : 0 ≤ max T (2 * Bt) := le_max_of_le_left hT0
  -- the attempts
  have hS : ∀ e l c, Sure U' t (attempt t e)
      (fun r l' c' => c' ≤ c + 2 ^ e * tMax t ∧ (r = some () → IsSucc U' l')) l c :=
    fun e l c => Sure_attempt hU hhalt ht e l c
  have hTm : ∀ e δ, 0 < δ → ∃ F, ∀ l c, 1 - δ ≤ wp U' t F (attempt t e) (fun _ _ _ => 1) l c :=
    fun e δ hδ => attempt_halts hU hp e hδ
  set FG := fuelG U' t hp (numBlocks t) with hFG
  have hG : ∀ e, E ≤ e → ∀ n l c, FG ≤ n → 4 / 5 ≤ wp U' t n (attempt t e) succP l c := by
    intro e he n l c hn
    exact (attempt_good hU hhalt hp ht hτ (hEe e he) l c).trans
      (wp_fuel_le hU hn _ _ succP_nonneg l c)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- success with probability `≥ 2/3`, within the bound, with output `|succ⟩`
    set δ : ℝ := 1 / (6 * ((E : ℝ) + 1)) with hδ
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
    obtain ⟨n, hn⟩ := loop_joint (attempt t) (tMax t) E FG hU hS hTm hG hδ0 hδ1 E 0 (by simp)
    refine ⟨n, ?_⟩
    have h1 : (1 - δ) ^ E * (4 / 5) ≤ wp U' t n (vtaa2 t)
        (fun flag l' c' => if flag = true ∧ (c' : ℝ) ≤ 2 ^ (E + 1) * (tMax t : ℝ) ∧ IsSucc U' l'
          then 1 else 0) none 0 := hn none 0 (by simp)
    have hb : 1 + (E : ℝ) * (-δ) ≤ (1 + -δ) ^ E := one_add_mul_le_pow (by linarith) E
    rw [← sub_eq_add_neg] at hb
    have hEδ : (E : ℝ) * δ ≤ 1 / 6 := by
      rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hprob : (2 / 3 : ℝ) ≤ (1 - δ) ^ E * (4 / 5) := by nlinarith
    have hcostE : (2 : ℝ) ^ (E + 1) * T ≤ bound := by
      rw [pow_succ]
      have : (2 : ℝ) ^ E * 2 * T = 2 * (2 ^ E * T) := by ring
      rw [this]
      linarith
    refine hprob.trans (h1.trans (wp_mono hU n _ _ _ (fun flag l' c' => ?_) none 0))
    split_ifs with hg ht'
    · exact le_rfl
    · exact absurd ⟨hg.1, hg.2.1.trans hcostE, hg.2.2⟩ ht'
    · norm_num
    · exact le_rfl
  · -- never a wrong flagged output
    intro n
    exact Sure_restart hU hhalt ht 0 none 0 n _ (fun a l' c' => by split_ifs <;> norm_num)
      (fun a l' c' h => ite_eq_right (fun h' => h'.2 (h h'.1)))
  · -- halts with probability one
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 5 : ℝ) < 1)
    set η : ℝ := ε / (2 * ((E : ℝ) + 2)) with hη
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    have hη0 : 0 < η := by positivity
    obtain ⟨n, hn⟩ := loop_term2 (attempt t) E FG hU hTm hG hη0 K E 0 (by simp)
    refine ⟨n, ?_⟩
    have h1 : 1 - ((E : ℝ) * η + 5 / 4 * η + (1 / 5) ^ K) ≤
        wp U' t n (vtaa2 t) (fun _ _ _ => 1) none 0 := hn none 0
    have e : ((E : ℝ) + 2) * η = ε / 2 := by rw [hη]; field_simp
    have h2 : (E : ℝ) * η + 5 / 4 * η ≤ ((E : ℝ) + 2) * η := by nlinarith
    linarith
  · -- expected cost within the bound
    intro n
    have h1 : wp U' t n (vtaa2 t) (fun _ _ c' => (c' : ℝ)) none 0 ≤
        ((0 : ℕ) : ℝ) + Kc E 0 * (tMax t : ℝ) :=
      loop_cost (attempt t) (tMax t) E FG hU hS hG n 0 none 0
    have h2 : Kc E 0 * T ≤ 8 / 3 * 2 ^ E * T := mul_le_mul_of_nonneg_right (Kc_zero_le E) hT0
    push_cast at h1
    linarith

/-- **VTAA, version 2** (CKS17 Theorem 21 with almost-sure termination and
expected cost). -/
theorem statement2 : Statement2 := by
  refine ⟨10 ^ 13, 4, by norm_num, ?_⟩
  intro W _ _ _ m t τ ht
  exact ⟨vtaa2 t, vtaa2_spec W m t τ ht⟩

end

end QCertBench.VTAAPORT
