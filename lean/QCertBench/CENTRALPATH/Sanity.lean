import QCertBench.CENTRALPATH.Main

/-!
# CENTRALPATH: sanity checks

* `n = 1`, `A = (1)`, `b = 1`, `c = 2`: the interior point condition, a point on the central path
  (`δ = 0`), and one explicit Newton step (`µ = 1`, `s = 1/2`: `Δs = 1/4`, `δ = 1/2`,
  `x(s, µ) = 1`, `s⁺ = 3/4`, `δ(s⁺, 1) = 1/4 = δ²`). The hypotheses of every claim of `Statement`
  hold together at these points.
* `n = 2`, `A = (1 1)`, `b = 2`, `s = (1, 2)`, `µ = 1`: a step where `x(s, µ) = (7/5, 3/5)` is not
  forced by `Ax = b`.
* R5: at `δ(s, µ) = 1` the new point can lie on the boundary (`s = 2µ` gives `s⁺ = 0`).
* **CENTRALPATH-1**: RTV Theorem II.25's printed count `⌈3√n log(nµ⁰/ε)⌉` (and QDLBM24 Lemma 2.4's
  `3√n log(nµ⁰/ε)`) is false: `n = 1`, `µ⁰ = 11/10`, `ε = 1`, `s⁰` on the central path; the loop
  runs twice, `⌈3 log(11/10)⌉ = 1`. The corrected count `⌊3√n log(nµ⁰/ε)⌋₊ + 2` is attained there and
  at `nµ⁰ = ε`.
-/

namespace QCertBench.CENTRALPATH

open Matrix

noncomputable section

/-! ## Matrices of full row rank -/

theorem rank_of_surjective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ v : Fin m → ℝ, ∃ x : Fin n → ℝ, A *ᵥ x = v) : A.rank = m := by
  unfold Matrix.rank
  have : LinearMap.range A.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 fun v => by
      obtain ⟨x, hx⟩ := h v
      exact ⟨x, by rw [Matrix.mulVecLin_apply, hx]⟩
  rw [this, finrank_top, Module.finrank_fin_fun]

theorem norm2_fin_one (v : Fin 1 → ℝ) : norm2 v = |v 0| := by
  simp [norm2, Real.sqrt_sq_eq_abs]

/-! ## `n = 1`: `A = (1)`, `b = 1`, `c = 2` -/

/-- `A = (1)`. -/
abbrev A1 : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- `b = 1`. -/
abbrev b1 : Fin 1 → ℝ := fun _ => 1
/-- `c = 2`. -/
abbrev c1 : Fin 1 → ℝ := fun _ => 2

theorem rank_A1 : A1.rank = 1 := rank_of_surjective fun v => ⟨v, by simp [A1]⟩

/-- The Newton step for `n = 1`: `Δs = s − s²/µ`. -/
theorem newtonDs_A1 {μ : ℝ} (hμ : 0 < μ) {s : Fin 1 → ℝ} (hs : EntrywisePos s) :
    newtonDs A1 b1 μ s = fun _ => s 0 - s 0 ^ 2 / μ := by
  have hdy : newtonDy A1 b1 μ s = fun _ => s 0 ^ 2 / μ - s 0 := by
    symm
    rw [← nes_iff rank_A1 hs]
    funext i
    fin_cases i
    have hs0 : s 0 ≠ 0 := (hs 0).ne'
    simp [nesMatrix_mulVec, rp, A1, b1]
    field_simp
  funext i
  fin_cases i
  simp [newtonDs, hdy, A1]

theorem proximity_A1 {μ : ℝ} (hμ : 0 < μ) {s : Fin 1 → ℝ} (hs : EntrywisePos s) :
    proximity A1 b1 μ s = |1 - s 0 / μ| := by
  rw [proximity, norm2_fin_one, scaledStep, newtonDs_A1 hμ hs]
  congr 1
  have hs0 : s 0 ≠ 0 := (hs 0).ne'
  field_simp

theorem ipc_1 : IPC A1 b1 c1 :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, by simp [A1], fun _ => one_pos, by
    funext i; simp [A1, c1]; norm_num, fun _ => one_pos⟩

/-- A point on the central path: `µ = 1`, `x = 1`, `y = 1`, `s = 1`. -/
theorem kkt_1 : KKT A1 b1 c1 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) :=
  ⟨by simp [A1], fun _ => one_pos, by funext i; simp [A1, c1]; norm_num, fun _ => one_pos,
    by funext i; simp⟩

/-- On the central path, `δ = 0`. -/
theorem proximity_center_1 : proximity A1 b1 1 (fun _ => 1) = 0 := by
  rw [proximity_A1 one_pos fun _ => one_pos]
  norm_num

/-- The same through `DualCenter`. -/
example : proximity A1 b1 1 (fun _ => 1) = 0 :=
  (dualCenter A1 b1 c1 1 (fun _ => 1) (fun _ => 1) rank_A1 one_pos kkt_1.2.2.1
    fun _ => one_pos).2.2.1.1 ⟨_, kkt_1⟩

/-! ### One explicit Newton step: `µ = 1`, `s = 1/2` -/

/-- `s = 1/2`. -/
abbrev sh : Fin 1 → ℝ := fun _ => 1 / 2

theorem sh_feasible : StrictDualFeasible A1 c1 sh :=
  ⟨⟨fun _ => 3 / 2, by funext i; simp [A1, c1, sh]; norm_num⟩, fun _ => by norm_num⟩

theorem newtonDs_sh : newtonDs A1 b1 1 sh = fun _ => 1 / 4 := by
  rw [newtonDs_A1 one_pos sh_feasible.2]
  funext i
  norm_num

theorem proximity_sh : proximity A1 b1 1 sh = 1 / 2 := by
  rw [proximity_A1 one_pos sh_feasible.2]
  norm_num [abs_of_pos]

theorem xOf_sh : xOf A1 b1 1 sh = fun _ => 1 := by
  funext i
  simp only [xOf, scaledStep, newtonDs_sh]
  norm_num

/-- The new point `s⁺ = 3/4`. -/
theorem step_sh : sh + newtonDs A1 b1 1 sh = fun _ => 3 / 4 := by
  rw [newtonDs_sh]
  funext i
  simp only [Pi.add_apply, sh]
  norm_num

/-- `δ(s⁺, 1) = 1/4 = δ(s, 1)²`: the quadratic decrease of Theorem II.21, here with equality. -/
theorem proximity_step_sh :
    proximity A1 b1 1 (sh + newtonDs A1 b1 1 sh) = 1 / 4 ∧ (1 / 4 : ℝ) = (1 / 2) ^ 2 := by
  rw [step_sh, proximity_A1 one_pos fun _ => by norm_num]
  norm_num [abs_of_pos]

/-- The hypotheses of Theorems II.21, II.23 and Lemma II.26 hold at `s = 1/2`, and their
conclusions are the expected numbers. -/
example : PrimalFeasible A1 b1 (xOf A1 b1 1 sh) ∧
    proximityInf A1 b1 1 (sh + newtonDs A1 b1 1 sh) ≤ 1 / 4 := by
  have h := quadraticConvergence A1 b1 c1 1 sh rank_A1 one_pos sh_feasible
    (by rw [proximity_sh]; norm_num)
  rw [proximity_sh] at h
  exact ⟨h.1, by have := h.2.2; norm_num at this ⊢; linarith⟩

example : (1 : ℝ) * 1 * (1 - 1 / 2) ≤ sh ⬝ᵥ xOf A1 b1 1 sh ∧
    sh ⬝ᵥ xOf A1 b1 1 sh ≤ (1 : ℝ) * 1 * (1 + 1 / 2) := by
  have h := (dualityGap A1 b1 c1 1 sh rank_A1 one_pos sh_feasible).1
    (by rw [proximity_sh]; norm_num)
  rw [proximity_sh] at h
  simpa using h

example : proximityInf A1 b1 ((1 - 1 / 3) * 1) (sh + newtonDs A1 b1 1 sh) ^ 2 ≤
    (1 / 2) ^ 4 + (1 / 3) ^ 2 * 1 / (1 - 1 / 3) ^ 2 := by
  have h := proximityAfterUpdate A1 b1 c1 1 (1 / 3) sh rank_A1 one_pos sh_feasible
    (by rw [proximity_sh]; norm_num) (by norm_num) (by norm_num)
  rw [proximity_sh] at h
  simpa using h

/-! ### R5: the boundary at `δ = 1` -/

/-- At `µ = 1`, `s = 2`: `δ = 1` and `s⁺ = 0`, on the boundary of the dual feasible set. -/
theorem boundary_step :
    proximity A1 b1 1 (fun _ => 2) = 1 ∧
      (fun _ => (2 : ℝ)) + newtonDs A1 b1 1 (fun _ => 2) = 0 := by
  have hs : EntrywisePos (fun _ : Fin 1 => (2 : ℝ)) := fun _ => two_pos
  refine ⟨by rw [proximity_A1 one_pos hs]; norm_num, ?_⟩
  rw [newtonDs_A1 one_pos hs]
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  norm_num

/-! ## `n = 2`: `A = (1 1)`, `b = 2`, `s = (1, 2)`, `µ = 1` -/

/-- `A = (1 1)`. -/
abbrev A2 : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
/-- `b = 2`. -/
abbrev b2 : Fin 1 → ℝ := ![2]
/-- `s = (1, 2)`. -/
abbrev s2 : Fin 2 → ℝ := ![1, 2]

theorem rank_A2 : A2.rank = 1 :=
  rank_of_surjective fun v => ⟨![v 0, 0], by
    funext i; fin_cases i; simp [A2, mulVec, dotProduct, Fin.sum_univ_two]⟩

theorem s2_pos : EntrywisePos s2 := by
  intro j; fin_cases j <;> norm_num [s2]

theorem newtonDy_2 : newtonDy A2 b2 1 s2 = ![2 / 5] := by
  symm
  rw [← nes_iff rank_A2 s2_pos]
  funext i
  fin_cases i
  rw [nesMatrix_mulVec]
  simp [rp, A2, b2, s2, mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

theorem newtonDs_2 : newtonDs A2 b2 1 s2 = ![-2 / 5, -2 / 5] := by
  funext j
  fin_cases j <;>
    simp [newtonDs, newtonDy_2, A2, mulVec, dotProduct] <;> norm_num

/-- `x(s, µ) = (7/5, 3/5)`, which satisfies `Ax = b`. -/
theorem xOf_2 : xOf A2 b2 1 s2 = ![7 / 5, 3 / 5] ∧ A2 *ᵥ ![7 / 5, 3 / 5] = b2 := by
  constructor
  · funext j
    fin_cases j <;> simp [xOf, scaledStep, newtonDs_2, s2] <;> norm_num
  · funext i
    fin_cases i
    simp [A2, b2, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- `δ(s, 1) = √(1/5) < 1`, so Theorem II.21 applies. -/
theorem proximity_2 : proximity A2 b2 1 s2 = Real.sqrt (1 / 5) := by
  rw [proximity, norm2]
  congr 1
  simp [scaledStep, newtonDs_2, s2, Fin.sum_univ_two]
  norm_num

/-! ## CENTRALPATH-1: the printed iteration count is false -/

/-- `µ` after `k` iterations, `n = 1`, `θ = 1/3`. -/
theorem mu_iter_1 (s0 : Fin 1 → ℝ) (μ0 : ℝ) (k : ℕ) :
    (dlbIter A1 b1 (1 / 3) s0 μ0 k).2 = (2 / 3) ^ k * μ0 := by
  rw [dlbIter_mu]
  norm_num

theorem theta_1 : (1 / 3 : ℝ) = 1 / (3 * Real.sqrt ((1 : ℕ) : ℝ)) := by simp

/-- The start of the counterexample: `s⁰ = µ⁰ = 11/10`, on the central path. -/
abbrev s11 : Fin 1 → ℝ := fun _ => 11 / 10

theorem s11_feasible : StrictDualFeasible A1 c1 s11 :=
  ⟨⟨fun _ => 9 / 10, by funext i; simp [A1, c1, s11]; norm_num⟩, fun _ => by norm_num⟩

theorem proximity_s11 : proximity A1 b1 (11 / 10) s11 ≤ 1 / Real.sqrt 2 := by
  rw [proximity_A1 (by norm_num) s11_feasible.2]
  norm_num

/-- **CENTRALPATH-1.** RTV Theorem II.25's printed count `⌈3√n log(nµ⁰/ε)⌉` is false: in the instance
`n = 1`, `µ⁰ = 11/10`, `ε = 1`, `s⁰ = 11/10`, the loop `while nµ ≥ (1 − θ)ε` runs twice. -/
theorem printed_count_false :
    ¬ ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (ε μ0 θ : ℝ) (s0 : Fin n → ℝ),
      A.rank = m → 1 ≤ n → 0 < ε → 0 < μ0 → θ = 1 / (3 * Real.sqrt n) →
      StrictDualFeasible A c s0 → proximity A b μ0 s0 ≤ 1 / Real.sqrt 2 →
      ∀ K : ℕ, (∀ k < K, (1 - θ) * ε ≤ (n : ℝ) * (dlbIter A b θ s0 μ0 k).2) →
        (n : ℝ) * (dlbIter A b θ s0 μ0 K).2 < (1 - θ) * ε →
        K ≤ ⌈3 * Real.sqrt n * Real.log (n * μ0 / ε)⌉₊ := by
  intro h
  have hK := h A1 b1 c1 1 (11 / 10) (1 / 3) s11 rank_A1 le_rfl one_pos (by norm_num) theta_1
    s11_feasible proximity_s11 2
    (fun k hk => by
      interval_cases k <;> rw [mu_iter_1] <;> norm_num)
    (by rw [mu_iter_1]; norm_num)
  have hlog : Real.log (11 / 10) ≤ 1 / 10 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
    linarith
  have hceil : ⌈3 * Real.sqrt ((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) * (11 / 10) / 1)⌉₊ ≤ 1 := by
    rw [Nat.ceil_le]
    norm_num
    linarith
  omega

/-- QDLBM24 Lemma 2.4's form `3√n log(nµ⁰/ε)` (no ceiling) fails in the same instance: `2 > 3 log 1.1`. -/
theorem printed_count_false_qdlbm : (3 : ℝ) * Real.sqrt 1 * Real.log (1 * (11 / 10) / 1) < 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
  norm_num
  linarith

/-- The corrected count is attained in this instance: the loop runs `2 = ⌊3 log 1.1⌋₊ + 2` times. -/
theorem corrected_count_attained :
    ⌊3 * Real.sqrt ((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) * (11 / 10) / 1)⌋₊ + 2 = 2 := by
  have hlog : Real.log (11 / 10) ≤ 1 / 10 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
    linarith
  have : ⌊3 * Real.sqrt ((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) * (11 / 10) / 1)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    norm_num
    linarith
  rw [this]

/-- At `nµ⁰ = ε` (here `µ⁰ = ε = 1`, `s⁰ = 1`) the printed bound is `0` and the loop runs twice:
`nµ = 1 ≥ 2/3`, `2/3 ≥ 2/3`, `4/9 < 2/3`. -/
theorem boundary_case_runs_twice :
    (∀ k < 2, (1 - 1 / 3 : ℝ) * 1 ≤ ((1 : ℕ) : ℝ) * (dlbIter A1 b1 (1 / 3) (fun _ => 1) 1 k).2) ∧
      ((1 : ℕ) : ℝ) * (dlbIter A1 b1 (1 / 3) (fun _ => 1) 1 2).2 < (1 - 1 / 3) * 1 ∧
      ⌈3 * Real.sqrt ((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) * 1 / 1)⌉₊ = 0 := by
  refine ⟨fun k hk => ?_, by rw [mu_iter_1]; norm_num, by simp⟩
  interval_cases k <;> rw [mu_iter_1] <;> norm_num

/-- The hypotheses of `FullNewtonAlgorithm` hold together (the instance above), so the theorem
applies; its count gives `K ≤ 2`. -/
example : ∃ K : ℕ, K ≤ 2 ∧
    (dlbIter A1 b1 (1 / 3) s11 (11 / 10) K).1 ⬝ᵥ
      xOf A1 b1 (dlbIter A1 b1 (1 / 3) s11 (11 / 10) K).2 (dlbIter A1 b1 (1 / 3) s11 (11 / 10) K).1
        ≤ 2 * 1 := by
  obtain ⟨K, -, -, hK, -, -, hgap⟩ := fullNewtonAlgorithm A1 b1 c1 1 (11 / 10) (1 / 3) s11
    rank_A1 le_rfl one_pos (by norm_num) theta_1 s11_feasible proximity_s11
  refine ⟨K, hK.trans (le_of_eq corrected_count_attained), hgap⟩

/-- The hypotheses of `CentralPath` and `BarrierUpdateCount` hold. -/
example : ∃ x : Fin 1 → ℝ, A1 *ᵥ x = b1 ∧ EntrywisePos x ∧
    ∀ x' : Fin 1 → ℝ, A1 *ᵥ x' = b1 → EntrywisePos x' →
      primalBarrier c1 1 x ≤ primalBarrier c1 1 x' :=
  ((centralPath A1 b1 c1 1 rank_A1 one_pos).1).1 ipc_1

example : ((1 : ℕ) : ℝ) * ((1 - 1 / 2) ^ 2 * 1) ≤ 1 :=
  barrierUpdateCount 1 (1 / 2) 1 1 (by norm_num) (by norm_num) one_pos one_pos 2
    (by rw [Nat.ceil_le]; norm_num)

end

end QCertBench.CENTRALPATH
