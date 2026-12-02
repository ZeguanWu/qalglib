import QCertBench.APPROXTAYLOR.ExpPoly
import QCertBench.APPROXSIGN.Main

/-!
# APPROXTAYLOR: the rectangle window and the shifted sign function

Corollary 66's proof takes "an approximation polynomial of the rectangle function that is `ε/(3B)`-close
to `1` on `[x₀ − r, x₀ + r]`, and is `ε/(3B)`-close to `0` on `[−1, 1] ∖ [x₀ − r − δ/2, x₀ + r + δ/2]` …
bounded by `1` … By Lemma 29". `GSLW` Lemma 29 (`APPROXSIGN.Lemma29`) is centred at `0`; the window at
`x₀` is `P'((x − x₀)/2)` with `t = r/2 + δ/8` and `δ' = δ/8` (APPROXTAYLOR-8). Theorem 68's proof takes a
shifted sign polynomial; it is `GSLW` Lemma 25 (`APPROXSIGN.Lemma25`) at `x − g`.
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial

noncomputable section

/-- The body of `APPROXSIGN.Lemma29` (`GSLW` Lemma 29) for a fixed constant `K`. -/
def Window29 (K : ℝ) : Prop :=
  ∀ δ' ε' t : ℝ, 0 < δ' → δ' < 1 / 2 → 0 < ε' → ε' < 1 / 2 → t ∈ Set.Icc (-1 : ℝ) 1 →
    ∃ P : ℝ[X], QSPCHAR.IsEvenPoly P ∧ (P.natDegree : ℝ) ≤ K * (Real.log (1 / ε') / δ') ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (-t - δ') ∪ Set.Icc (t + δ') 1, P.eval x ∈ Set.Icc 0 ε') ∧
      ∀ x ∈ Set.Icc (-t + δ') (t - δ'), P.eval x ∈ Set.Icc (1 - ε') 1

/-- The body of `APPROXSIGN.Lemma25` (`GSLW` Lemma 25) for a fixed constant `K`. -/
def Sign25 (K : ℝ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε < 1 / 2 →
    ∃ P : ℝ[X], QSPCHAR.IsOddPoly P ∧ (P.natDegree : ℝ) ≤ K * (Real.log (1 / ε) / δ) ∧
      (∀ x ∈ Set.Icc (-2 : ℝ) 2, |P.eval x| ≤ 1) ∧
      ∀ x ∈ Set.Icc (-2 : ℝ) 2 \ Set.Ioo (-δ) δ, |P.eval x - Real.sign x| ≤ ε

theorem window29 : ∃ K, Window29 K := APPROXSIGN.statement.lemma29

theorem sign25 : ∃ K, Sign25 K := APPROXSIGN.statement.lemma25

/-- The window of Corollary 66's proof, centred at `x₀`: bounded by `1` on `[−1, 1]`, within `η` of `1` on
`[x₀ − r, x₀ + r]` and of `0` on `[−1, 1] ∖ [x₀ − r − δ/2, x₀ + r + δ/2]`. -/
theorem exists_shifted_window {K : ℝ} (h29 : Window29 K) {x₀ r δ η : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) (hδ : 0 < δ) (hδr : δ ≤ r) (hrd : r + δ ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ W : ℝ[X], (W.natDegree : ℝ) ≤ max K 0 * (Real.log (1 / η) / (δ / 8)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |W.eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), |W.eval x - 1| ≤ η) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), |W.eval x| ≤ η := by
  obtain ⟨P, -, hdeg, hbd, hout, hin⟩ := h29 (δ / 8) η (r / 2 + δ / 8) (by positivity) (by linarith)
    hη0 hη1 ⟨by linarith, by linarith⟩
  have hX : 0 ≤ Real.log (1 / η) / (δ / 8) :=
    div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)) (by positivity)
  have hev : ∀ x : ℝ, (P.comp (C (1 / 2 : ℝ) * (X - C x₀))).eval x = P.eval (1 / 2 * (x - x₀)) := by
    intro x
    simp [eval_comp]
  refine ⟨P.comp (C (1 / 2 : ℝ) * (X - C x₀)), ?_, ?_, ?_, ?_⟩
  · have h1 : (P.comp (C (1 / 2 : ℝ) * (X - C x₀))).natDegree ≤ P.natDegree := by
      refine natDegree_comp_le.trans ?_
      have : (C (1 / 2 : ℝ) * (X - C x₀)).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
      calc P.natDegree * (C (1 / 2 : ℝ) * (X - C x₀)).natDegree ≤ P.natDegree * 1 :=
            Nat.mul_le_mul_left _ this
        _ = P.natDegree := mul_one _
    calc ((P.comp (C (1 / 2 : ℝ) * (X - C x₀))).natDegree : ℝ) ≤ P.natDegree := by exact_mod_cast h1
      _ ≤ K * (Real.log (1 / η) / (δ / 8)) := hdeg
      _ ≤ max K 0 * (Real.log (1 / η) / (δ / 8)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · intro x hx
    rw [hev]
    exact hbd _ ⟨by linarith [hx.1, hx₀.2], by linarith [hx.2, hx₀.1]⟩
  · intro x hx
    rw [hev]
    have h := hin (1 / 2 * (x - x₀)) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro x hx
    rw [hev]
    obtain ⟨hx1, hx2⟩ := hx
    have h : P.eval (1 / 2 * (x - x₀)) ∈ Set.Icc 0 η := by
      apply hout
      by_cases hlt : x < x₀ - r - δ / 2
      · exact Or.inl ⟨by linarith [hx1.1, hx₀.2], by linarith⟩
      · have hgt : x₀ + r + δ / 2 < x := by
          by_contra hle
          exact hx2 ⟨not_lt.mp hlt, not_lt.mp hle⟩
        exact Or.inr ⟨by linarith, by linarith [hx1.2, hx₀.1]⟩
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

end

end QCertBench.APPROXTAYLOR
