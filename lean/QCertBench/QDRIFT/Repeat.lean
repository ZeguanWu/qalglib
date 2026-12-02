import QCertBench.QDRIFT.Step
import QCertBench.QDRIFT.Channels

/-!
# QDRIFT: `N` repetitions (claims `Repetitions`, Eq. (11), (B13), and `GateCount`)

* `𝒰 = 𝒰_N^N` (the group law `e^{itH} = (e^{itH/N})^N`), and `ℰ^N` is the chain of `N` copies of `ℰ`;
  all are channels, so DIAMOND's subadditivity (`diamondNorm_chain_sub_le`, TQI (3.306), the
  source's "[34]") gives `d_⋄(𝒰, ℰ^N) ≤ N d_⋄(𝒰_N, ℰ)`, and `StepBound` gives `(2λ²t²/N) e^{2λt/N}`.
* The exact `N` of `GateCount`: with `a = 2λ²t²/ε`, `b = 2λt`, `N ≥ a + b` and `u = b/(a + b)`, the
  bound is `ε (a/N) e^{b/N} ≤ ε (1 − u) eᵘ < ε`, since `1 − u < e^{−u}` for `u ≠ 0`.
-/

namespace QCertBench.QDRIFT

open Matrix QCertBench.CPTP QCertBench.DIAMOND
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **The claim `Repetitions`.** -/
theorem repetitions : Repetitions := by
  intro X ι _ _ _ _ h Hs hd t ht N hN
  have hch := channels X ι h Hs hd t N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hU : expI (ham h Hs) t = expI (ham h Hs) (t / N) ^ N := by
    rw [← expI_nat_mul]
    congr 1
    field_simp
  have htarget : targetChannel h Hs t = chain fun _ : Fin N => stepChannel h Hs t N := by
    rw [targetChannel, hU, conjMap_pow]
    rfl
  have hchain : diamondNorm (targetChannel h Hs t - chain fun _ : Fin N => qdriftChannel h Hs t N) ≤
      N * diamondNorm (stepChannel h Hs t N - qdriftChannel h Hs t N) := by
    rw [htarget]
    calc _ ≤ ∑ _i : Fin N, diamondNorm (stepChannel h Hs t N - qdriftChannel h Hs t N) :=
          diamondNorm_chain_sub_le _ _ (fun _ => diamondNorm_channel_le_one hch.2.1)
            (fun _ => diamondNorm_channel_le_one hch.1)
      _ = N * diamondNorm (stepChannel h Hs t N - qdriftChannel h Hs t N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : diamondDist (targetChannel h Hs t) (chain fun _ : Fin N => qdriftChannel h Hs t N) ≤
      N * diamondDist (stepChannel h Hs t N) (qdriftChannel h Hs t N) := by
    rw [diamondDist, diamondDist]
    linarith
  refine ⟨h1, h1.trans ?_⟩
  have h2 := (stepBound X ι h Hs hd t ht N hN).2
  calc (N : ℝ) * diamondDist (stepChannel h Hs t N) (qdriftChannel h Hs t N)
      ≤ N * (2 * lam h ^ 2 * t ^ 2 / N ^ 2 * Real.exp (2 * lam h * t / N)) :=
        mul_le_mul_of_nonneg_left h2 hNpos.le
    _ = 2 * lam h ^ 2 * t ^ 2 / N * Real.exp (2 * lam h * t / N) := by
        field_simp

/-- `(1 − u) eᵘ < 1` for `0 < u`. -/
lemma one_sub_mul_exp_lt {u : ℝ} (hu : 0 < u) : (1 - u) * Real.exp u < 1 := by
  have h := Real.add_one_lt_exp (x := -u) (by linarith)
  calc (1 - u) * Real.exp u = (-u + 1) * Real.exp u := by ring
    _ < Real.exp (-u) * Real.exp u := mul_lt_mul_of_pos_right h (Real.exp_pos u)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **The claim `GateCount`.** -/
theorem gateCount : GateCount := by
  refine ⟨gateList, ?_⟩
  intro X ι _ _ _ _ h Hs hd t ht ε hε N hN hNε
  refine lt_of_le_of_lt (repetitions X ι h Hs hd t ht N hN).2 ?_
  have hl := lam_pos hd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    simpa using hε
  · set a := 2 * lam h ^ 2 * t ^ 2 / ε with hadef
    set b := 2 * lam h * t with hbdef
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hab : 0 < a + b := by positivity
    set u := b / (a + b) with hudef
    have hu0 : 0 < u := by positivity
    have h1 : a / N ≤ 1 - u := by
      have e : a / (a + b) = 1 - u := by
        rw [hudef]
        field_simp
        ring
      rw [← e]
      exact div_le_div_of_nonneg_left ha.le hab hNε
    have h2 : b / N ≤ u := div_le_div_of_nonneg_left hb.le hab hNε
    have h1u : 0 ≤ 1 - u := by
      rw [hudef, sub_nonneg, div_le_one hab]
      linarith
    calc 2 * lam h ^ 2 * t ^ 2 / N * Real.exp (2 * lam h * t / N)
        = ε * (a / N * Real.exp (b / N)) := by
          rw [hadef, hbdef]
          field_simp
      _ ≤ ε * ((1 - u) * Real.exp u) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le h1u) hε.le
      _ < ε * 1 := mul_lt_mul_of_pos_left (one_sub_mul_exp_lt hu0) hε
      _ = ε := mul_one ε

end

end QCertBench.QDRIFT
