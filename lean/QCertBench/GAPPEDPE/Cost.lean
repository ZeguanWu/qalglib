import QCertBench.GAPPEDPE.Prob

/-!
# GAPPEDPE: the queries and the size of `P`

* `queries_gpeProgram`: GPE(`φ`, `ε`) calls controlled-`U` exactly `R(2^m − 1)` times (each run `2^m − 1`, the vote
  none).
* `cost_proof`: with `C = 4000`, for `ε ≤ 1/2`, at most `C (1/φ) log(1/ε)` queries and `R m ≤ C log(1/φ) log(1/ε)`
  qubits in `P` (`2^n ≤ 16π/φ`, `R ≤ 19 log(1/ε)`, `n + 2 ≤ 8 + log₂(1/φ) ≤ 5 log₂(1/φ)`).
-/

namespace QCertBench.GAPPEDPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE

noncomputable section

/-! ## The query count, from the program -/

lemma count_flatMap {G : ℕ → Type} (p : ∀ k, G k → Bool) {n : ℕ} {α : Type*} (l : List α)
    (f : α → Circuit G n) :
    Circuit.count p (l.flatMap f) = (l.map fun a => Circuit.count p (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, AA.count_append, ih, List.map_cons, List.sum_cons]

lemma queries_runs (R m q : ℕ) : (runs R m q).queries = R * (2 ^ m - 1) := by
  have h : Circuit.count (fun _ s => s.isRight) (qpeU m q) = 2 ^ m - 1 := queries_qpeU
  rw [runs, Program.queries, count_flatMap]
  simp only [count_mapWires, h, List.map_const', List.sum_replicate, List.length_finRange,
    smul_eq_mul]

/-- **The queries of GPE(`φ`, `ε`)**: `R(2^m − 1)` calls of controlled-`U`. -/
theorem queries_gpeProgram (φ ε : ℝ) (q : ℕ) :
    (gpeProgram φ ε q).queries = reps ε * (2 ^ estBits φ - 1) := by
  rw [gpeProgram, Program.queries, AA.count_append, ← Program.queries, queries_runs,
    AA.count_ofCircuit _ (fun _ _ => rfl), add_zero]

/-! ## The bounds -/

lemma estBits_eq (φ : ℝ) : estBits φ = precBits φ + 2 := by
  have h : ⌈Real.logb 2 (1 / (2 * (1 / 4 : ℝ)) + 1 / 2)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor
    · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      norm_num
    · rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
  unfold estBits
  rw [h]

lemma logb_eight_pi_lt : Real.logb 2 (8 * Real.pi) < 5 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
  have := Real.pi_lt_four
  norm_num
  linarith

lemma logb_nonneg_of {φ : ℝ} (hφ : 0 < φ) (hφ4 : φ ≤ 1 / 4) : 0 ≤ Real.logb 2 (8 * Real.pi / φ) := by
  apply Real.logb_nonneg (by norm_num)
  rw [le_div_iff₀ hφ]
  nlinarith [Real.pi_gt_three]

lemma precBits_le {φ : ℝ} (hφ : 0 < φ) (hφ4 : φ ≤ 1 / 4) :
    (precBits φ : ℝ) ≤ 6 + Real.logb 2 (1 / φ) := by
  have hpi := Real.pi_pos
  have hc : (precBits φ : ℝ) < Real.logb 2 (8 * Real.pi / φ) + 1 :=
    Nat.ceil_lt_add_one (logb_nonneg_of hφ hφ4)
  have hsplit : Real.logb 2 (8 * Real.pi / φ) = Real.logb 2 (8 * Real.pi) + Real.logb 2 (1 / φ) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    ring
  have := logb_eight_pi_lt
  linarith

lemma two_le_logb_inv {φ : ℝ} (hφ : 0 < φ) (hφ4 : φ ≤ 1 / 4) : 2 ≤ Real.logb 2 (1 / φ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), le_div_iff₀ hφ]
  norm_num
  linarith

lemma two_pow_precBits_le {φ : ℝ} (hφ : 0 < φ) (hφ4 : φ ≤ 1 / 4) :
    (2 : ℝ) ^ precBits φ ≤ 16 * Real.pi / φ := by
  have hpi := Real.pi_pos
  have hx : 0 < 8 * Real.pi / φ := by positivity
  have hc : (precBits φ : ℝ) ≤ Real.logb 2 (8 * Real.pi / φ) + 1 :=
    (Nat.ceil_lt_add_one (logb_nonneg_of hφ hφ4)).le
  calc (2 : ℝ) ^ precBits φ = (2 : ℝ) ^ (precBits φ : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (8 * Real.pi / φ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = 2 * (8 * Real.pi / φ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx, Real.rpow_one]
      ring
    _ = 16 * Real.pi / φ := by ring

lemma reps_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : (reps ε : ℝ) ≤ 19 * Real.log (1 / ε) := by
  have hL : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have h2 := Real.log_two_gt_d9
  have hL0 : 0 ≤ 16 * Real.log (1 / ε) := by linarith
  have hc : ((⌈16 * Real.log (1 / ε)⌉₊ : ℕ) : ℝ) < 16 * Real.log (1 / ε) + 1 := Nat.ceil_lt_add_one hL0
  unfold reps
  push_cast
  linarith

/-- **The costs of GPE(`φ`, `ε`)**, with `C = 4000`. -/
theorem cost_proof : Cost := by
  refine ⟨4000, fun φ ε hφ hφ4 hε hε2 q => ⟨queries_gpeProgram φ ε q, ?_, ?_⟩⟩
  · have hpi := Real.pi_pos
    have hpi2 := Real.pi_lt_d2
    have hR := reps_le hε hε2
    have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have hm : (2 : ℝ) ^ estBits φ ≤ 64 * Real.pi / φ := by
      rw [estBits_eq, pow_add]
      have := two_pow_precBits_le hφ hφ4
      calc (2 : ℝ) ^ precBits φ * 2 ^ 2 ≤ 16 * Real.pi / φ * 2 ^ 2 :=
            mul_le_mul_of_nonneg_right this (by norm_num)
        _ = 64 * Real.pi / φ := by ring
    have hq : ((reps ε * (2 ^ estBits φ - 1) : ℕ) : ℝ) ≤ (reps ε : ℝ) * (2 : ℝ) ^ estBits φ := by
      have : reps ε * (2 ^ estBits φ - 1) ≤ reps ε * 2 ^ estBits φ :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast this
    rw [queries_gpeProgram]
    calc ((reps ε * (2 ^ estBits φ - 1) : ℕ) : ℝ) ≤ (reps ε : ℝ) * (2 : ℝ) ^ estBits φ := hq
      _ ≤ (19 * Real.log (1 / ε)) * (64 * Real.pi / φ) :=
        mul_le_mul hR hm (by positivity) (by positivity)
      _ = 1216 * Real.pi * ((1 / φ) * Real.log (1 / ε)) := by ring
      _ ≤ 4000 * ((1 / φ) * Real.log (1 / ε)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ = 4000 * (1 / φ) * Real.log (1 / ε) := by ring
  · have hR := reps_le hε hε2
    have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have hB := two_le_logb_inv hφ hφ4
    have hp := precBits_le hφ hφ4
    have h2 := Real.log_two_gt_d9
    have hlog : Real.log (1 / φ) = Real.logb 2 (1 / φ) * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
    have hm : (estBits φ : ℝ) ≤ 5 * Real.logb 2 (1 / φ) := by
      rw [estBits_eq]
      push_cast
      linarith
    rw [hlog]
    calc ((reps ε * estBits φ : ℕ) : ℝ) = (reps ε : ℝ) * (estBits φ : ℝ) := by push_cast; ring
      _ ≤ (19 * Real.log (1 / ε)) * (5 * Real.logb 2 (1 / φ)) :=
        mul_le_mul hR hm (Nat.cast_nonneg _) (by positivity)
      _ = 95 * (Real.logb 2 (1 / φ) * Real.log (1 / ε)) := by ring
      _ ≤ 4000 * Real.log 2 * (Real.logb 2 (1 / φ) * Real.log (1 / ε)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ = 4000 * (Real.logb 2 (1 / φ) * Real.log 2) * Real.log (1 / ε) := by ring

end

end QCertBench.GAPPEDPE
