import QCertBench.ELECWALK.Detect
import QCertBench.MARKOV.Main

/-!
# ELECWALK: main theorem

`statement` is the theorem of item `ELECWALK`: the frozen `Statement` (`Statement.lean`, SHA-256 in
`items/ELECWALK/FROZEN.sha256`). The constant of the step bound is `74`: `2^m - 1 < 2 · 37√(RW)` once
`9RW ≥ 1`. The positive case uses `(1 + t)/(1 + 2t) ≥ 2/3`, the negative case `11π²/1369 ≤ 1/12`.
-/

namespace QCertBench.ELECWALK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE QCertBench.JORDANROT
open QCertBench.MARKOV Matrix

universe u

noncomputable section

/-! ## The precision -/

section Bits

variable {R W : ℝ}

lemma sqrt_ge_third (h : 1 ≤ 9 * R * W) : 1 / 3 ≤ Real.sqrt (R * W) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

lemma two_pow_bits_ge (h : 1 ≤ 9 * R * W) : 37 * Real.sqrt (R * W) ≤ 2 ^ qpeBits R W := by
  have hx : 0 < 37 * Real.sqrt (R * W) := by
    have := sqrt_ge_third h
    linarith
  have h1 : Real.logb 2 (37 * Real.sqrt (R * W)) ≤ qpeBits R W := Nat.le_ceil _
  have h2 := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) h1
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hx, Real.rpow_natCast] at h2

lemma two_pow_bits_lt (h : 1 ≤ 9 * R * W) : (2 : ℝ) ^ qpeBits R W < 74 * Real.sqrt (R * W) := by
  have hge := sqrt_ge_third h
  have hx1 : 1 ≤ 37 * Real.sqrt (R * W) := by linarith
  have hx : 0 < 37 * Real.sqrt (R * W) := by linarith
  have hlog : 0 ≤ Real.logb 2 (37 * Real.sqrt (R * W)) :=
    Real.logb_nonneg (by norm_num) hx1
  have h1 : (qpeBits R W : ℝ) < Real.logb 2 (37 * Real.sqrt (R * W)) + 1 := Nat.ceil_lt_add_one hlog
  have h2 := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) h1
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx,
    Real.rpow_one] at h2
  linarith

/-- The arithmetic of the negative case. -/
lemma neg_arith (hW : 0 ≤ W) (h : 1 ≤ 9 * R * W) :
    (Real.pi / 2 ^ qpeBits R W) ^ 2 * (1 + scale R * W) + 1 / 4 ≤ 1 / 3 := by
  have hRW : 1 / 9 ≤ R * W := by nlinarith
  have hsq : Real.sqrt (R * W) ^ 2 = R * W := Real.sq_sqrt (by linarith)
  have hp := two_pow_bits_ge h
  have hge := sqrt_ge_third h
  set P : ℝ := 2 ^ qpeBits R W with hP
  have hP0 : 0 < P := by positivity
  have hP2 : 1369 * (R * W) ≤ P ^ 2 := by
    have : (37 * Real.sqrt (R * W)) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
    rw [mul_pow, hsq] at this
    linarith
  have hpi : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2
    have h0 := Real.pi_pos
    nlinarith
  have hbound : (Real.pi / P) ^ 2 * (1 + scale R * W) ≤ 1 / 12 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : 1 + scale R * W ≤ 11 * (R * W) := by
      unfold scale
      nlinarith
    have h2 : 0 ≤ 1 + scale R * W := by
      unfold scale
      nlinarith
    calc Real.pi ^ 2 * (1 + scale R * W) ≤ 10 * (11 * (R * W)) := by
          exact mul_le_mul hpi h1 h2 (by norm_num)
      _ ≤ 1 / 12 * P ^ 2 := by nlinarith
  linarith

end Bits

/-! ## The theorem -/

/-- **Item `ELECWALK`**: `Bel13` Theorem 4. -/
theorem statement : Statement.{u} := by
  refine ⟨74, fun V _ w partA σ R hw hσ q enc => ⟨rfl, ?_, fun M U Chk hU hC => ?_⟩⟩
  · -- the step count
    have hW := totalWeight_nonneg hw
    unfold walkSteps
    split_ifs with h
    · have hq := queries_phaseProgram (m := qpeBits R (totalWeight w)) (q := q)
      have hlt := two_pow_bits_lt h
      have hc : (((phaseProgram (qpeBits R (totalWeight w)) q).queries : ℕ) : ℝ) + 1 =
          2 ^ qpeBits R (totalWeight w) := by exact_mod_cast hq
      push_cast
      linarith
    · push_cast
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · have hW := totalWeight_nonneg hw
    intro P
    have hstep2 : prob (measProj (Fin.castAddEmb q))
        ((checkProgram q).run (fun _ => Chk)
          (tensor (ket ![0]) (encode enc (initState w σ partA)))) ![1] = markedMass σ M := by
      rw [run_check hC, prob_flag_one, norm_encode, norm_sq_marked hσ]
    have hmass := mass_add hσ M
    have hpos : (∃ p, IsFlow w σ M p ∧ energy w p ≤ R) → 2 / 3 ≤ P := by
      rintro ⟨p, hp, hE⟩
      have ht0 := unmarkedMass_nonneg hσ M
      have hm0 := markedMass_nonneg hσ M
      show 2 / 3 ≤ acceptProb _ _ _ _ _ _
      rw [acceptProb]
      rw [hstep2]
      split_ifs with h
      · have hR : 0 < R := by
          by_contra hR
          have : 9 * R * totalWeight w ≤ 0 := by
            have : R ≤ 0 := not_lt.1 hR
            nlinarith
          have h' : (1 : ℝ) ≤ 9 * R * totalWeight w := h
          linarith
        have hs : 0 < scale R := by unfold scale; linarith
        obtain ⟨-, hflow, -⟩ := detect_param (qpeBits R (totalWeight w)) hw hσ hs hU hC
        have hA := hflow p hp
        set A := prob (measProj (Fin.castAddEmb q)) ((phaseProgram (qpeBits R (totalWeight w)) q).run
          (fun _ => U) (tensor (ket 0) (notMarked ((checkProgram q).run (fun _ => Chk)
            (tensor (ket ![0]) (encode enc (initState w σ partA))))))) 0 with hAdef
        have hA0 : 0 ≤ A := sq_nonneg _
        set t := unmarkedMass σ M with ht
        have ht1 : t ≤ 1 := by linarith
        have hE0 := energy_nonneg hw hp
        unfold scale at hA
        have h1 : 2 * R * t ^ 2 ≤ A * (2 * R * t + R) :=
          hA.trans (mul_le_mul_of_nonneg_left (by linarith) hA0)
        have h2 : 2 * t ^ 2 ≤ A * (2 * t + 1) := by
          have : R * (2 * t ^ 2) ≤ R * (A * (2 * t + 1)) := by linarith [h1]
          exact le_of_mul_le_mul_left this hR
        have h3 : 2 / 3 * (2 * t + 1) ≤ (markedMass σ M + A) * (2 * t + 1) := by
          have hmm : markedMass σ M = 1 - t := by linarith
          rw [hmm]
          nlinarith
        exact le_of_mul_le_mul_right h3 (by linarith)
      · have hbound := flow_bound hw hσ hp
        have hE0 := energy_nonneg hw hp
        have h' : 9 * R * totalWeight w < 1 := not_le.1 h
        have hEW : energy w p * totalWeight w ≤ R * totalWeight w :=
          mul_le_mul_of_nonneg_right hE hW
        have ht3 : unmarkedMass σ M < 1 / 3 := by
          by_contra hc
          have hc' : 1 / 3 ≤ unmarkedMass σ M := not_lt.1 hc
          have : (1 / 3 : ℝ) ^ 2 ≤ unmarkedMass σ M ^ 2 := pow_le_pow_left₀ (by norm_num) hc' 2
          nlinarith
        linarith
    refine ⟨hpos, fun hV hconn hne hres => ?_, fun hM => ?_⟩
    · have hle := (resistanceAttained2.{u} V w hconn σ M hne hσ.nonneg hσ.sum_one).1
      obtain ⟨p, hp, hE⟩ := hle
      exact hpos ⟨p, hp, by rw [hE]; exact hres⟩
    · subst hM
      show acceptProb _ _ _ _ _ _ ≤ 1 / 3
      rw [acceptProb]
      rw [hstep2]
      have hm0 : markedMass σ ∅ = 0 := by simp [markedMass]
      rw [hm0, zero_add]
      split_ifs with h
      · have hh : (1 : ℝ) ≤ 9 * R * totalWeight w := h
        have hR : 0 < R := by
          by_contra hR
          have : 9 * R * totalWeight w ≤ 0 := by
            have : R ≤ 0 := not_lt.1 hR
            nlinarith
          linarith
        have hs : 0 < scale R := by unfold scale; linarith
        obtain ⟨-, -, hneg⟩ := detect_param (qpeBits R (totalWeight w)) hw hσ hs hU hC
        exact (hneg rfl).trans (neg_arith hW hh)
      · norm_num

end

end QCertBench.ELECWALK
