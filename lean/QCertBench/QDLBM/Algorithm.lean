import QCertBench.QDLBM.Core

/-!
# QDLBM: Theorem 3.8, the classical outer loop of Algorithm 2

* `alg2Step_s`: Algorithm 2's step `s + λ*(−AᵀΔȳ)` is item DLBMINEXACT's inexact step
  `s + Δs + E^C_{Δs}` with `E^C_{Δy} = λ*Δȳ − Δy`;
* `alg2Step_dual`: `Aᵀy + s = c` is kept;
* `thm38Loop`: Proposition 3.4 (`prop34`) gives Theorem 3.3's error hypothesis in every iteration the
  loop takes, so item DLBMINEXACT's invariant (`step_inv`) keeps strict feasibility and `δ ≤ 0.5`;
  the count follows from `nμ = (1 − θ)^k nμ⁰ ≤ e^{−θk} nμ⁰`, and the output gap from RTV
  Theorem II.23 (item CENTRALPATH's `dualityGap`).
-/

namespace QCertBench.QDLBM

open Matrix QCertBench.CENTRALPATH QCertBench.DLBMINEXACT

noncomputable section

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}

lemma alg2Step_s (θ : ℝ) (solve : Solver m) (k : ℕ) (p : Alg2State m n) :
    (alg2Step A b θ solve k p).s =
      inexStep A b p.μ p.s (lamStar A b p.μ p.s (dybOf A b solve k p) • dybOf A b solve k p -
        newtonDy A b p.μ p.s) := by
  funext j
  simp only [alg2Step, inexStep, newtonDs, errS, mulVec_sub, mulVec_smul, Pi.add_apply,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma alg2Step_mu (θ : ℝ) (solve : Solver m) (k : ℕ) (p : Alg2State m n) :
    (alg2Step A b θ solve k p).μ = (1 - θ) * p.μ := rfl

lemma alg2Step_dual (θ : ℝ) (solve : Solver m) (k : ℕ) {p : Alg2State m n}
    (h : Aᵀ *ᵥ p.y + p.s = c) :
    Aᵀ *ᵥ (alg2Step A b θ solve k p).y + (alg2Step A b θ solve k p).s = c := by
  simp only [alg2Step, mulVec_add, mulVec_smul, smul_neg]
  rw [← h]
  abel

lemma alg2Run_succ (θ : ℝ) (solve : Solver m) (y0 : Fin m → ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ)
    (k : ℕ) :
    alg2Run A b θ solve y0 s0 μ0 (k + 1) =
      alg2Step A b θ solve k (alg2Run A b θ solve y0 s0 μ0 k) := rfl

lemma alg2Run_mu (θ : ℝ) (solve : Solver m) (y0 : Fin m → ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ)
    (k : ℕ) : (alg2Run A b θ solve y0 s0 μ0 k).μ = (1 - θ) ^ k * μ0 := by
  induction k with
  | zero => simp [alg2Run]
  | succ k ih => rw [alg2Run_succ, alg2Step_mu, ih]; ring

/-- **The claim `Thm38Loop`.** -/
theorem thm38Loop : Thm38Loop := by
  intro m n A b c ζ μ0 τ θ y0 s0 solve hA hn hζ hμ0 hθ hτ hc hs0 hδ0 hacc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn'
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ4 : θ ≤ 1 / 4 := by
    rw [hθ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hθ1 : θ < 1 := by linarith
  have hθsqn : θ * Real.sqrt n = 1 / 4 := by rw [hθ]; field_simp
  have hmupos : ∀ k, 0 < (alg2Run A b θ solve y0 s0 μ0 k).μ := fun k => by
    rw [alg2Run_mu]; exact mul_pos (pow_pos (by linarith) k) hμ0
  -- the count
  have hnμ0 : 0 < (n : ℝ) * μ0 := mul_pos (by linarith) hμ0
  set J := ⌈4 * Real.sqrt n * Real.log (n * μ0 / ζ)⌉₊ with hJ
  have hJle : 4 * Real.sqrt n * Real.log (n * μ0 / ζ) ≤ J := Nat.le_ceil _
  have hθJ : Real.log (n * μ0 / ζ) ≤ θ * (J : ℝ) := by
    have e : Real.log (n * μ0 / ζ) = θ * (4 * Real.sqrt n * Real.log (n * μ0 / ζ)) := by
      rw [show θ * (4 * Real.sqrt n * Real.log (n * μ0 / ζ)) =
        4 * (θ * Real.sqrt n) * Real.log (n * μ0 / ζ) by ring, hθsqn]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hJle hθ0.le
  have hJmu : (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 J).μ ≤ ζ := by
    rw [alg2Run_mu]
    have h1 := one_sub_pow_le_exp hθ1.le J
    have h2 : Real.exp (-θ * (J : ℝ)) ≤ ζ / (n * μ0) := by
      have he : ζ / (n * μ0) = Real.exp (-Real.log (n * μ0 / ζ)) := by
        rw [Real.exp_neg, Real.exp_log (div_pos hnμ0 hζ), inv_div]
      rw [he]
      exact Real.exp_le_exp.2 (by linarith)
    calc (n : ℝ) * ((1 - θ) ^ J * μ0) = (1 - θ) ^ J * (n * μ0) := by ring
      _ ≤ ζ / (n * μ0) * (n * μ0) := mul_le_mul_of_nonneg_right (h1.trans h2) hnμ0.le
      _ = ζ := div_mul_cancel₀ _ hnμ0.ne'
  classical
  have hex : ∃ k, (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 k).μ ≤ ζ := ⟨J, hJmu⟩
  set K := Nat.find hex with hKdef
  have hloop : ∀ k < K, ζ < (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 k).μ :=
    fun k hk => not_le.1 (Nat.find_min hex hk)
  -- the invariant
  have hinv : ∀ k ≤ K,
      Aᵀ *ᵥ (alg2Run A b θ solve y0 s0 μ0 k).y + (alg2Run A b θ solve y0 s0 μ0 k).s = c ∧
      EntrywisePos (alg2Run A b θ solve y0 s0 μ0 k).s ∧
      proximity A b (alg2Run A b θ solve y0 s0 μ0 k).μ (alg2Run A b θ solve y0 s0 μ0 k).s ≤
        1 / 2 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hc, hs0, hδ0.trans hτ⟩
    | succ k ih =>
      intro hk
      have hkK : k < K := by omega
      obtain ⟨hdual, hpos, hδ⟩ := ih hkK.le
      have hE := (prop34 A b _ _ _ hA (hmupos k) hpos (hacc k (hloop k hkK))).2
      have hstep := step_inv hA hn hθ (hmupos k) ⟨⟨_, hdual⟩, hpos⟩ hδ hE
      rw [alg2Run_succ]
      refine ⟨alg2Step_dual θ solve k hdual, ?_, ?_⟩
      · rw [alg2Step_s]; exact hstep.1.2
      · rw [alg2Step_s, alg2Step_mu]; exact hstep.2
  have hK := hinv K le_rfl
  have hsf : StrictDualFeasible A c (alg2Run A b θ solve y0 s0 μ0 K).s := ⟨⟨_, hK.1⟩, hK.2.1⟩
  have hδK : proximity A b (alg2Run A b θ solve y0 s0 μ0 K).μ (alg2Run A b θ solve y0 s0 μ0 K).s ≤
      1 := by linarith [hK.2.2]
  refine ⟨K, hloop, Nat.find_spec hex, Nat.find_min' hex hJmu, hinv, ?_, ?_⟩
  · exact (quadraticConvergence A b c _ _ hA (hmupos _) hsf hδK).1
  · have hgap := ((dualityGap A b c _ _ hA (hmupos _) hsf).1 hδK).2
    have hspec := Nat.find_spec hex
    have hnμK : 0 ≤ (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 K).μ :=
      mul_nonneg (by linarith) (hmupos _).le
    have hprod := mul_le_mul_of_nonneg_left hK.2.2 hnμK
    nlinarith

end

end QCertBench.QDLBM
