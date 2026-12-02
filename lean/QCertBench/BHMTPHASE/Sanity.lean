import QCertBench.BHMTPHASE.Main

/-!
# BHMTPHASE: sanity checks (not part of the proof)

AGENTS.md §3 step 2.3: the hypotheses of the statement can hold together, for every parameter
range the source covers, and the definitions are the objects the source means.
* for every `M > 0` there is a phase `0 ≤ ω < 1` with `Mω` an integer (`ω = 0`) and one with `Mω`
  no integer (`ω = 1/(2M)`), so both cases of Theorem 11 occur for every `M`; `k > 1` and `M > 2`
  are free;
* `d` is symmetric and at most `1/2`, and it is QPE's error: `circleDist φ (y/2^m)` is
  `circDist (y/2^m - φ)`;
* when `Mω` is no integer every outcome has positive probability, so the success events of
  Theorem 11 are not trivial: for `M = 4`, `ω = 1/8` the outcome `2` is farther than `1/M` from `ω`
  and has positive probability, and for `M = 8`, `ω = 1/16`, `k = 2` the outcome `4` is farther
  than `k/M`;
* issue BHMTPHASE-2: for `M = 3` and `ω = 5/6`, BHMT's `⌈Mω⌉ = 3` is no outcome, while the outcome
  `0 = ⌈Mω⌉ mod M` is within `1/M` of `ω`.
-/

namespace QCertBench.BHMTPHASE

open QCertBench.CIRCUIT QCertBench.QPE

noncomputable section

/-! ## The hypotheses can hold together -/

/-- For every `M > 0`, `ω = 0` has `Mω` an integer and `ω = 1/(2M)` has `Mω = 1/2` no integer, both
in `[0, 1)`. -/
theorem both_cases_occur (M : ℕ) (hM : 0 < M) :
    (∃ ω : ℝ, 0 ≤ ω ∧ ω < 1 ∧ ∃ n : ℤ, (M : ℝ) * ω = n) ∧
    (∃ ω : ℝ, 0 ≤ ω ∧ ω < 1 ∧ ∀ n : ℤ, (M : ℝ) * ω ≠ n) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨⟨0, le_refl 0, one_pos, 0, by simp⟩, ⟨1 / (2 * M), by positivity, ?_, fun n h => ?_⟩⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · have h' : (n : ℝ) = 1 / 2 := by
      rw [← h]
      field_simp
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega

/-! ## The distance `d` (Definition 9) -/

/-- `d` is symmetric. -/
example (ω₀ ω₁ : ℝ) : circleDist ω₀ ω₁ = circleDist ω₁ ω₀ := by
  rw [circleDist, circleDist, ← neg_sub, circDist_neg]

/-- `d ≤ 1/2`. -/
example (ω₀ ω₁ : ℝ) : circleDist ω₀ ω₁ ≤ 1 / 2 :=
  abs_sub_round _

/-- `d` is QPE's error: `circleDist φ (y/2^m) = circDist (y/2^m - φ)`. -/
example (m : ℕ) (φ : ℝ) (y : Qubits m) :
    circleDist φ (toNat y / 2 ^ m) = circDist (toNat y / 2 ^ m - φ) :=
  rfl

/-! ## The success events are not trivial -/

/-- When `Mω` is no integer, every outcome has positive probability. -/
theorem outcomeProb_pos {M : ℕ} (hM : 0 < M) {ω : ℝ} (hn : ∀ n : ℤ, (M : ℝ) * ω ≠ n)
    (x : Fin M) : 0 < outcomeProb M ω x := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set v := ω - ((x : ℕ) : ℝ) / M with hv
  have hMv : (M : ℝ) * v = M * ω - (x : ℕ) := by
    rw [hv, mul_sub]
    field_simp
  -- `sin(π v) ≠ 0` and `sin(π M v) ≠ 0`, since `Mω` is no integer
  have hs1 : Real.sin (Real.pi * (M * v)) ≠ 0 := by
    intro h
    obtain ⟨n, hn'⟩ := Real.sin_eq_zero_iff.1 h
    apply hn (n + (x : ℕ))
    have : (n : ℝ) = M * v := by
      have := Real.pi_pos
      field_simp at hn'
      linarith
    push_cast
    linarith
  have hs0 : Real.sin (Real.pi * v) ≠ 0 := by
    intro h
    apply hs1
    obtain ⟨n, hn'⟩ := Real.sin_eq_zero_iff.1 h
    rw [Real.sin_eq_zero_iff]
    refine ⟨n * M, ?_⟩
    push_cast
    rw [show Real.pi * (M * v) = M * (Real.pi * v) by ring, ← hn']
    ring
  have hex : ex v ≠ 1 := by
    rw [Ne, ex_eq_one_iff]
    rintro ⟨n, hn'⟩
    apply hs0
    rw [hn', Real.sin_eq_zero_iff]
    exact ⟨n, by ring⟩
  rw [outcomeProb_eq_geoM, ← hv, norm_geoM hex]
  have : 0 < |Real.sin (Real.pi * (M * v))| := abs_pos.2 hs1
  have : 0 < |Real.sin (Real.pi * v)| := abs_pos.2 hs0
  positivity

/-- `M = 4`, `ω = 1/8`: the outcome `2` is farther than `1/M` from `ω` and has positive
probability, so `Prob(d(X/M, ω) ≤ 1/M) < 1`. -/
example : ¬ circleDist (((2 : Fin 4) : ℕ) / (4 : ℕ)) (1 / 8) ≤ 1 / (4 : ℕ) ∧
    0 < outcomeProb 4 (1 / 8) 2 := by
  refine ⟨?_, outcomeProb_pos (by norm_num) (fun n h => ?_) 2⟩
  · have hr : round ((1 : ℝ) / 8 - 2 / 4) = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]
      constructor <;> norm_num
    simp only [circleDist, circDist, Fin.val_two, Nat.cast_ofNat]
    rw [hr]
    norm_num [abs_of_neg]
  · have h' : (n : ℝ) = 1 / 2 := by
      rw [← h]
      norm_num
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- `M = 8`, `ω = 1/16`, `k = 2`: the outcome `4` is farther than `k/M` from `ω` and has positive
probability, so `Prob(d(X/M, ω) ≤ k/M) < 1`. -/
example : ¬ circleDist (((4 : Fin 8) : ℕ) / (8 : ℕ)) (1 / 16) ≤ ((2 : ℕ) : ℝ) / (8 : ℕ) ∧
    0 < outcomeProb 8 (1 / 16) 4 := by
  refine ⟨?_, outcomeProb_pos (by norm_num) (fun n h => ?_) 4⟩
  · have hr : round ((1 : ℝ) / 16 - 4 / 8) = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]
      constructor <;> norm_num
    have h4 : ((4 : Fin 8) : ℕ) = 4 := rfl
    simp only [circleDist, circDist, h4, Nat.cast_ofNat]
    rw [hr]
    norm_num [abs_of_neg]
  · have h' : (n : ℝ) = 1 / 2 := by
      rw [← h]
      norm_num
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega

/-! ## Issue BHMTPHASE-2: `⌈Mω⌉` is read modulo `M` -/

/-- `M = 3`, `ω = 5/6`: `⌈Mω⌉ = 3` is no label of `Fin 3`, while the outcome `0 = ⌈Mω⌉ mod M` is
within `1/M` of `ω` (`d(0, 5/6) = 1/6`). -/
example : ⌈(3 : ℝ) * (5 / 6)⌉₊ = 3 ∧ ¬ (3 < 3) ∧
    circleDist (((0 : Fin 3) : ℕ) / (3 : ℕ)) (5 / 6) ≤ 1 / (3 : ℕ) := by
  refine ⟨?_, lt_irrefl 3, ?_⟩
  · rw [Nat.ceil_eq_iff (by norm_num)]
    constructor <;> norm_num
  · have hr : round ((5 : ℝ) / 6 - 0 / 3) = 1 := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> norm_num
    simp only [circleDist, circDist, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
    rw [hr]
    norm_num [abs_of_neg]

end

end QCertBench.BHMTPHASE
