import QCertBench.DLBMINEXACT.Statement
import QCertBench.CENTRALPATH.Sanity

/-!
# DLBMINEXACT: sanity checks

* **`A = I`** (`m = n`): the Newton step is `Δs = s − s²b/μ`, so `s⁻¹Δs = e − sb/μ` (`newtonDs_one`).
* **DLBMINEXACT-1: the printed Lemma 3.2 is false** (`lemma32Printed_false`): `n = 37`, `A = I`, `b = e`,
  `μ = 1`, `s = (1/2, 1, …, 1)`, so `s⁻¹Δs = (1/2, 0, …, 0)` and `δ(s, μ) = 1/2`; the error
  `E^C_{Δs} = (0, 1/120, …, 1/120)`, so `‖s⁻¹E^C_{Δs}‖ = 1/20 = 0.1δ`; `θ = 1/2` (`ρ = 1`). Then
  `δ(s⁺, μ⁺)² = 37.46`, but the printed bound is `2/16 + 0.12 + 37 = 37.245`.
* **The printed count is false** (`printedCount_false`): `n = 1`, `θ = 1/(4√1) = 1/4`, `μ⁰ = 1.1`, `ε = 1`:
  the loop `nμ ≥ (1 − θ)ε` runs twice (`μ = 1.1, 0.825`), but `⌈4√n log(nμ⁰/ε)⌉ = 1`. The stopping
  index depends only on `μ`, which is `(1 − θ)^k μ⁰` for every run (`inexIter_mu`).
* **The hypotheses can hold.** The `A = I` instance satisfies `Thm31`'s hypotheses with a nonzero error
  (`‖s⁻¹E‖ = 1/20 ≤ (1/3)(1/2)²`) and `Lemma32Steps`'; for `Thm33`, item CENTRALPATH's `n = 1` instance
  at the center with zero errors satisfies all hypotheses (`thm33_hyps`).
-/

namespace QCertBench.DLBMINEXACT

open Matrix QCertBench.CENTRALPATH

noncomputable section

variable {m n : ℕ}

/-- `μ` after `k` iterations is `(1 − θ)^k μ⁰`, whatever the errors. -/
theorem inexIter_mu (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (θ : ℝ) (s0 : Fin n → ℝ)
    (μ0 : ℝ) (ey : ℕ → Fin m → ℝ) (k : ℕ) : (inexIter A b θ s0 μ0 ey k).2 = (1 - θ) ^ k * μ0 := by
  induction k with
  | zero => simp [inexIter]
  | succ k ih => simp only [inexIter]; rw [ih]; ring

/-- For `A = I`: `Δs = s − s²b/μ`. -/
theorem newtonDs_one {μ : ℝ} (hμ : 0 < μ) (b : Fin n → ℝ) {s : Fin n → ℝ} (hs : EntrywisePos s) :
    newtonDs (1 : Matrix (Fin n) (Fin n) ℝ) b μ s = fun j => s j - s j ^ 2 * b j / μ := by
  have hrank : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by simp
  have hdy : newtonDy (1 : Matrix (Fin n) (Fin n) ℝ) b μ s = fun j => s j ^ 2 * b j / μ - s j := by
    symm
    rw [← nes_iff hrank hs]
    funext j
    have hs0 : s j ≠ 0 := (hs j).ne'
    simp only [nesMatrix_mulVec, rp, Pi.smul_apply, Pi.sub_apply, one_mulVec, transpose_one,
      smul_eq_mul]
    field_simp
  funext j
  simp [newtonDs, hdy]

theorem scaledStep_one {μ : ℝ} (hμ : 0 < μ) (b : Fin n → ℝ) {s : Fin n → ℝ} (hs : EntrywisePos s)
    (j : Fin n) : scaledStep (1 : Matrix (Fin n) (Fin n) ℝ) b μ s j = 1 - s j * b j / μ := by
  rw [scaledStep, newtonDs_one hμ b hs]
  have hs0 : s j ≠ 0 := (hs j).ne'
  field_simp

/-! ## DLBMINEXACT-1: the printed Lemma 3.2 -/

/-- **Lemma 3.2 as printed**: `δ(s⁺, μ⁺)² ≤ (1 + ρ²)δ(s, μ)⁴ + 0.06(1 + ρ²) + ρ²n`, `ρ = θ/(1 − θ)`. -/
def Lemma32Printed : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ θ : ℝ)
    (s : Fin n → ℝ) (ey : Fin m → ℝ),
    A.rank = m → 0 < μ → StrictDualFeasible A c s → proximity A b μ s ≤ 1 / 2 →
    relErr A s ey ≤ 1 / 10 * proximity A b μ s → 0 ≤ θ → θ < 1 →
      proximity A b ((1 - θ) * μ) (inexStep A b μ s ey) ^ 2 ≤
        (1 + (θ / (1 - θ)) ^ 2) * proximity A b μ s ^ 4 + 6 / 100 * (1 + (θ / (1 - θ)) ^ 2) +
          (θ / (1 - θ)) ^ 2 * n

/-- `s = (1/2, 1, …, 1)`. -/
abbrev s37 : Fin 37 → ℝ := fun j => if j = 0 then 1 / 2 else 1
/-- `E^C_{Δy}`, so that `E^C_{Δs} = (0, 1/120, …, 1/120)`. -/
abbrev ey37 : Fin 37 → ℝ := fun j => if j = 0 then 0 else -(1 / 120)

lemma sum37 (a c : ℝ) : ∑ j : Fin 37, (if j = 0 then a else c) = a + 36 * c := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ite_false, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma s37_pos : EntrywisePos s37 := fun j => by
  by_cases h : j = 0 <;> simp [s37, h]

lemma scaled37 (j : Fin 37) :
    scaledStep (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) 1 s37 j =
      if j = 0 then 1 / 2 else 0 := by
  rw [scaledStep_one one_pos _ s37_pos]
  by_cases h : j = 0
  · simp [s37, h]; norm_num
  · simp [s37, h]

lemma prox37 : proximity (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) 1 s37 = 1 / 2 := by
  rw [proximity, norm2]
  simp_rw [scaled37]
  rw [show (fun j : Fin 37 => (if j = 0 then (1 : ℝ) / 2 else 0) ^ 2) =
    fun j => if j = 0 then (1 / 2) ^ 2 else 0 by funext j; split_ifs <;> norm_num, sum37]
  rw [show (1 / 2 : ℝ) ^ 2 + 36 * 0 = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]

lemma errS37 (j : Fin 37) : errS (1 : Matrix (Fin 37) (Fin 37) ℝ) ey37 j =
    if j = 0 then 0 else 1 / 120 := by
  simp only [errS, transpose_one, one_mulVec, Pi.neg_apply, ey37]
  split_ifs <;> norm_num

lemma relErr37 : relErr (1 : Matrix (Fin 37) (Fin 37) ℝ) s37 ey37 = 1 / 20 := by
  rw [relErr, norm2]
  simp_rw [errS37]
  rw [show (fun j : Fin 37 => ((if j = 0 then (0 : ℝ) else 1 / 120) / s37 j) ^ 2) =
    fun j => if j = 0 then 0 else (1 / 120) ^ 2 by
      funext j; by_cases h : j = 0 <;> simp [s37, h], sum37]
  rw [show (0 : ℝ) + 36 * (1 / 120) ^ 2 = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma step37 : inexStep (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) 1 s37 ey37 =
    fun j => if j = 0 then 3 / 4 else 121 / 120 := by
  funext j
  simp only [inexStep, Pi.add_apply, newtonDs_one one_pos _ s37_pos, errS37]
  by_cases h : j = 0 <;> simp [s37, h] <;> norm_num

lemma step37_pos : EntrywisePos (fun j : Fin 37 => if j = 0 then (3 : ℝ) / 4 else 121 / 120) :=
  fun j => by by_cases h : j = 0 <;> simp [h]

lemma proxPlus37 : proximity (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) ((1 - 1 / 2) * 1)
    (inexStep (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) 1 s37 ey37) ^ 2 = 3746 / 100 := by
  rw [step37, proximity, norm2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [scaledStep_one (by norm_num : (0 : ℝ) < (1 - 1 / 2) * 1) _ step37_pos]
  rw [show (fun j : Fin 37 => (1 - (if j = 0 then (3 : ℝ) / 4 else 121 / 120) * 1 /
      ((1 - 1 / 2) * 1)) ^ 2) = fun j => if j = 0 then (1 / 2) ^ 2 else (61 / 60) ^ 2 by
      funext j; by_cases h : j = 0 <;> simp [h] <;> norm_num, sum37]
  norm_num

lemma feasible37 : StrictDualFeasible (1 : Matrix (Fin 37) (Fin 37) ℝ) s37 s37 :=
  ⟨⟨0, by simp⟩, s37_pos⟩

/-- **DLBMINEXACT-1.** The printed Lemma 3.2 is false. -/
theorem lemma32Printed_false : ¬ Lemma32Printed := by
  intro h
  have key := h (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) s37 1 (1 / 2) s37 ey37 (by simp)
    one_pos feasible37 (by rw [prox37]) (by rw [relErr37, prox37]; norm_num) (by norm_num)
    (by norm_num)
  rw [proxPlus37, prox37] at key
  norm_num at key

/-- `Thm31`'s and `Lemma32Steps`' hypotheses hold with a nonzero error. -/
theorem thm31_hyps : (1 : Matrix (Fin 37) (Fin 37) ℝ).rank = 37 ∧
    StrictDualFeasible (1 : Matrix (Fin 37) (Fin 37) ℝ) s37 s37 ∧
    proximity (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) 1 s37 ≤ 1 / 2 ∧
    relErr (1 : Matrix (Fin 37) (Fin 37) ℝ) s37 ey37 ≠ 0 ∧
    relErr (1 : Matrix (Fin 37) (Fin 37) ℝ) s37 ey37 ≤
      1 / 3 * proximity (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) 1 s37 ^ 2 ∧
    relErr (1 : Matrix (Fin 37) (Fin 37) ℝ) s37 ey37 ≤
      1 / 10 * proximity (1 : Matrix (Fin 37) (Fin 37) ℝ) (fun _ => 1) 1 s37 := by
  refine ⟨by simp, feasible37, by rw [prox37], by rw [relErr37]; norm_num, ?_, ?_⟩ <;>
    rw [relErr37, prox37] <;> norm_num

/-! ## The printed count -/

/-- **The printed count of Theorem 3.3 is false** for its loop test: `n = 1`, `θ = 1/4`, `μ⁰ = 1.1`,
`ε = 1`; the stopping index is `2`, the printed bound `⌈4√1 log 1.1⌉ = 1`. -/
theorem printedCount_false :
    ¬ ∀ K : ℕ, (∀ k < K, (1 - 1 / (4 * Real.sqrt 1)) * 1 ≤
        (1 : ℝ) * ((1 - 1 / (4 * Real.sqrt 1)) ^ k * (11 / 10))) →
      (1 : ℝ) * ((1 - 1 / (4 * Real.sqrt 1)) ^ K * (11 / 10)) < (1 - 1 / (4 * Real.sqrt 1)) * 1 →
      K ≤ ⌈4 * Real.sqrt 1 * Real.log (1 * (11 / 10) / 1)⌉₊ := by
  intro h
  simp only [Real.sqrt_one, mul_one, one_mul, div_one] at h
  have hlog0 : 0 < Real.log (11 / 10) := Real.log_pos (by norm_num)
  have hlog1 : Real.log (11 / 10) ≤ 11 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hc : ⌈4 * Real.log (11 / 10)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor <;> norm_num <;> linarith
  have key := h 2 (fun k hk => by
    interval_cases k <;> norm_num) (by norm_num)
  rw [hc] at key
  omega

/-! ## `Thm33`'s hypotheses -/

/-- `Thm33`'s hypotheses hold: item CENTRALPATH's `n = 1` instance at the center, zero errors. -/
theorem thm33_hyps (ε : ℝ) (hε : 0 < ε) :
    A1.rank = 1 ∧ (1 : ℕ) ≤ 1 ∧ 0 < ε ∧ (0 : ℝ) < 1 ∧
      StrictDualFeasible A1 c1 (fun _ => 1) ∧ proximity A1 b1 1 (fun _ => 1) ≤ 1 / 2 ∧
      ∀ k, relErr A1 (inexIter A1 b1 (1 / (4 * Real.sqrt 1)) (fun _ => 1) 1 (fun _ => 0) k).1 0 ≤
        1 / 10 * proximity A1 b1 (inexIter A1 b1 (1 / (4 * Real.sqrt 1)) (fun _ => 1) 1
          (fun _ => 0) k).2 (inexIter A1 b1 (1 / (4 * Real.sqrt 1)) (fun _ => 1) 1
          (fun _ => 0) k).1 := by
  refine ⟨rank_A1, le_rfl, hε, one_pos, ⟨⟨fun _ => 1, by funext i; simp [A1, c1]; norm_num⟩,
    fun _ => one_pos⟩, by rw [proximity_center_1]; norm_num, fun k => ?_⟩
  have h0 : relErr A1 (inexIter A1 b1 (1 / (4 * Real.sqrt 1)) (fun _ => 1) 1 (fun _ => 0) k).1 0 = 0 := by
    simp [relErr, errS, norm2]
  rw [h0]
  exact mul_nonneg (by norm_num) (norm2_nonneg _)

end

end QCertBench.DLBMINEXACT
