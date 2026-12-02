import QCertBench.APPROXEXP.Main

/-!
# APPROXEXP: sanity checks (not part of the proof)

The hypotheses can hold at small and large `β`, at `ε = 1/2` and tiny `ε`. The `O` bound is positive on the
whole range, so it does not force degree `0`, and the error clause excludes constants, so it is not trivial.
`q` has the printed form. The part of Theorem 4.1 left out (R7) has a one-line derivation here. The main
theorem is instantiated at small and large `β`, at `ε = 1/2` and tiny `ε`, at `x = ±1`, and at explicit `t, d`.
-/

namespace QCertBench.APPROXEXP

open Polynomial QCertBench.APPROXMONO

noncomputable section

/-! ### The hypotheses can hold -/

/-- The range of Corollary 64 and Lemma 4.2 holds at small `β` and `ε = 1/2`, and at large `β` and tiny `ε`. -/
example : (0 : ℝ) < 1 / 1000 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 := by norm_num

example : (0 : ℝ) < 1000 ∧ (0 : ℝ) < 1 / 10 ^ 6 ∧ (1 / 10 ^ 6 : ℝ) ≤ 1 / 2 := by norm_num

/-- `log(1/ε) ≥ log 2 > 0` on `(0, 1/2]`, so the logarithm in the bound does not vanish at the endpoint. -/
theorem log_two_le_log {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : Real.log 2 ≤ Real.log (1 / ε) := by
  refine Real.log_le_log (by norm_num) ?_
  rw [le_div_iff₀ h0]
  linarith

/-- The `O` bound of Corollary 64 is positive on the whole range, however small `β` is. -/
theorem bound_pos {β ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    0 < Real.sqrt (max β (Real.log (1 / ε)) * Real.log (1 / ε)) := by
  have h2 : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_two_le_log h0 h1)
  exact Real.sqrt_pos.2 (mul_pos (lt_of_lt_of_le h2 (le_max_right _ _)) h2)

/-! ### The function at the endpoints, and the error clause -/

/-- The function of Corollary 64 at `x = 1` is `1`, and at `x = −1` it is `e^{−2β}`. -/
example (β : ℝ) : Real.exp (-β * (1 - 1)) = 1 := by simp

example (β : ℝ) : Real.exp (-β * (1 - (-1))) = Real.exp (-(2 * β)) := by
  congr 1
  ring

/-- The error clause is not trivial: at `β = 1`, `ε = 1/4`, no constant polynomial satisfies it, since the
function falls from `1` at `x = 1` to `e^{−2} < 1/2` at `x = −1`. -/
theorem constant_excluded (c : ℝ) :
    ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Real.exp (-(1 : ℝ) * (1 - x)) - (C c : ℝ[X]).eval x| ≤ 1 / 4 := by
  intro h
  have h1 := abs_le.1 (h 1 (by norm_num))
  have h2 := abs_le.1 (h (-1) (by norm_num))
  simp only [eval_C] at h1 h2
  have h3 : Real.exp (-(1 : ℝ) * (1 - 1)) = 1 := by simp
  have h4 : Real.exp (-(1 : ℝ) * (1 - (-1))) = (Real.exp 1)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h3] at h1
  rw [h4] at h2
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hi : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  have hi0 : 0 < (Real.exp 1)⁻¹ := inv_pos.2 (Real.exp_pos _)
  nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ### `q` has the printed form -/

/-- The value of `q` is the printed `e^{−λ} ∑_{i=0}^t ((−λ)^i / i!) p_{i,d}(x)` (`Main.eval_q`). -/
example (lam : ℝ) (t d : ℕ) (x : ℝ) :
    (q lam t d).eval x = Real.exp (-lam) *
      ∑ i ∈ Finset.range (t + 1), (-lam) ^ i / (i.factorial : ℝ) * (p i d).eval x :=
  eval_q lam t d x

/-! ### The part of Theorem 4.1 left out -/

/-- The derivation for issue APPROXEXP-1, not a claim of the target: for `δ ∈ [1/2, 1]` (and any `b`), the
constant `1/2` satisfies the error bound of Theorem 4.1 at degree `0`. The source's proof does not cover this
range (R7). -/
theorem theorem41_rest {b δ : ℝ} (h : 1 / 2 ≤ δ) :
    ∀ x ∈ Set.Icc (0 : ℝ) b, |Real.exp (-x) - (C (1 / 2) : ℝ[X]).eval x| ≤ δ := by
  intro x hx
  have h0 : 0 < Real.exp (-x) := Real.exp_pos _
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.1])
  rw [eval_C, abs_le]
  constructor <;> linarith

/-- The derivation for issue APPROXEXP-1 on the whole printed range `δ ∈ (0, 1]`, degree included, added after
Astra's note N1. Not a claim of the target: a case split on Theorem 4.1 at `δ ≤ 1/2` and `theorem41_rest`. -/
theorem theorem41_printed_range : ∃ K : ℝ, ∀ b δ : ℝ, 0 < b → 0 < δ → δ ≤ 1 →
    ∃ r : ℝ[X],
      (r.natDegree : ℝ) ≤ K * Real.sqrt (max b (Real.log (1 / δ)) * Real.log (1 / δ)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) b, |Real.exp (-x) - r.eval x| ≤ δ := by
  obtain ⟨K, hK⟩ := theorem41
  refine ⟨max K 0, fun b δ hb h0 h1 => ?_⟩
  by_cases hδ : δ ≤ 1 / 2
  · obtain ⟨r, h2, h3⟩ := hK b δ hb h0 hδ
    exact ⟨r, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)), h3⟩
  · refine ⟨C (1 / 2), ?_, theorem41_rest (not_le.1 hδ).le⟩
    rw [natDegree_C, Nat.cast_zero]
    exact mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)

/-! ### Instances of the main theorem -/

/-- Corollary 64 at small `β`, `ε = 1/2`, at `x = ±1`, and at large `β`, tiny `ε`, at `x = ±1`. One `K` serves
all of them. -/
example : ∃ K : ℝ, (∃ P : ℝ[X],
      (P.natDegree : ℝ) ≤ K * Real.sqrt (max (1 / 1000) (Real.log (1 / (1 / 2))) * Real.log (1 / (1 / 2))) ∧
      |Real.exp (-(1 / 1000) * (1 - 1)) - P.eval 1| ≤ 1 / 2 ∧
      |Real.exp (-(1 / 1000) * (1 - (-1))) - P.eval (-1)| ≤ 1 / 2) ∧
    (∃ P : ℝ[X],
      (P.natDegree : ℝ) ≤
        K * Real.sqrt (max 1000 (Real.log (1 / (1 / 10 ^ 6))) * Real.log (1 / (1 / 10 ^ 6))) ∧
      |Real.exp (-1000 * (1 - 1)) - P.eval 1| ≤ 1 / 10 ^ 6 ∧
      |Real.exp (-1000 * (1 - (-1))) - P.eval (-1)| ≤ 1 / 10 ^ 6) := by
  obtain ⟨K, hK⟩ := corollary64
  refine ⟨K, ?_, ?_⟩
  · obtain ⟨P, h1, h2⟩ := hK (1 / 1000) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨P, h1, h2 1 (by norm_num), h2 (-1) (by norm_num)⟩
  · obtain ⟨P, h1, h2⟩ := hK 1000 (1 / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨P, h1, h2 1 (by norm_num), h2 (-1) (by norm_num)⟩

/-- The constant of Corollary 64 is positive: a constant `K ≤ 0` would force degree `0` at `β = 1`, `ε = 1/4`,
which `constant_excluded` rules out. So the bound does not hold for a trivial reason. -/
theorem corollary64_constant_pos {K : ℝ} (hK : ∀ β ε : ℝ, 0 < β → 0 < ε → ε ≤ 1 / 2 →
    ∃ P : ℝ[X],
      (P.natDegree : ℝ) ≤ K * Real.sqrt (max β (Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Real.exp (-β * (1 - x)) - P.eval x| ≤ ε) : 0 < K := by
  by_contra hc
  obtain ⟨P, h1, h2⟩ := hK 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (P.natDegree : ℝ) ≤ 0 :=
    h1.trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Real.sqrt_nonneg _))
  have h4 : P.natDegree = 0 := by exact_mod_cast le_antisymm h3 (Nat.cast_nonneg _)
  rw [eq_C_of_natDegree_eq_zero h4] at h2
  exact constant_excluded _ h2

/-- Theorem 4.1 at `b = 1`, `δ = 1/2`, at the endpoints of `[0, b]`. -/
example : ∃ r : ℝ[X], |Real.exp (-0) - r.eval 0| ≤ 1 / 2 ∧ |Real.exp (-1) - r.eval 1| ≤ 1 / 2 := by
  obtain ⟨K, hK⟩ := theorem41
  obtain ⟨r, -, h⟩ := hK 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨r, h 0 (by norm_num), h 1 (by norm_num)⟩

/-- `7 < e² < 8`. -/
theorem exp_two_bounds : 7 < Real.exp 2 ∧ Real.exp 2 < 8 := by
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h4 := Real.exp_one_lt_d9
  have h5 := Real.exp_one_gt_d9
  rw [h3]
  constructor <;> nlinarith

/-- `log 8 = 3 log 2`. -/
theorem log_eight : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num

/-- The proof's choice at `λ = 1`, `δ = 1/2` is `t = 8`. -/
theorem chosenT_one_half : chosenT 1 (1 / 2) = 8 := by
  obtain ⟨h1, h2⟩ := exp_two_bounds
  have h3 : Real.log (2 / (1 / 2)) ≤ 8 := by
    have h4 : Real.log (2 / (1 / 2)) ≤ 2 / (1 / 2) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith [show (2 : ℝ) / (1 / 2) = 4 by norm_num]
  unfold chosenT
  rw [one_mul, Nat.ceil_eq_iff (by norm_num)]
  refine ⟨by norm_num; exact Or.inl h1, ?_⟩
  push_cast
  exact max_le (by linarith) (by linarith)

/-- The proof's choice at `λ = 1`, `δ = 1/2` is `d = 6`. -/
theorem chosenD_one_half : chosenD 1 (1 / 2) = 6 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h3 : (4 : ℝ) / (1 / 2) = 8 := by norm_num
  unfold chosenD
  rw [chosenT_one_half, h3, log_eight, Nat.ceil_eq_iff (by norm_num)]
  push_cast
  constructor
  · refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    nlinarith

/-- A concrete instance: `q_{1,8,6}` is within `1/2` of `e^{−1−x}` on `[−1, 1]`, with degree at most `6`. -/
example : (q 1 8 6).natDegree ≤ 6 ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Real.exp (-1 - 1 * x) - (q 1 8 6).eval x| ≤ 1 / 2 := by
  refine ⟨natDegree_q_le 1 8 6, fun x hx => ?_⟩
  have h := lemma42Choice 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) x hx
  rwa [chosenD_one_half, chosenT_one_half] at h

/-- The truncation does something: at `λ = 1000`, `δ = 1/2`, the degree bound `d` is below `t`, so the top terms
of the Taylor series have `p_{i,d} ≠ x^i` (`APPROXMONO.p_ne_of_lt`). -/
theorem chosenD_lt_chosenT : chosenD 1000 (1 / 2) < chosenT 1000 (1 / 2) := by
  have ht : (7000 : ℝ) ≤ chosenT 1000 (1 / 2) := by
    have h1 := le_chosenT_left (lam := 1000) (δ := 1 / 2)
    have h2 := exp_two_bounds.1
    linarith
  have h3 : (4 : ℝ) / (1 / 2) = 8 := by norm_num
  have h4 : Real.log 8 ≤ 3 := by
    have := Real.log_two_lt_d9
    rw [log_eight]
    linarith
  have hs : Real.sqrt (2 * (chosenT 1000 (1 / 2) : ℝ) * Real.log 8) <
      (chosenT 1000 (1 / 2) : ℝ) - 1 := by
    refine (Real.sqrt_lt' (by linarith)).2 ?_
    nlinarith
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * (chosenT 1000 (1 / 2) : ℝ) * Real.log (4 / (1 / 2))))
  rw [h3] at hc
  have : (chosenD 1000 (1 / 2) : ℝ) < chosenT 1000 (1 / 2) := by
    unfold chosenD
    rw [h3]
    linarith
  exact_mod_cast this

end

end QCertBench.APPROXEXP
