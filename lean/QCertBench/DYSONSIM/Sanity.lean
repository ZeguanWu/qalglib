import QCertBench.DYSONSIM.Statement
import QCertBench.DYSONTRUNC.Sanity
import QCertBench.BLOCKENC.Basic

/-!
# DYSONSIM: sanity checks

* `hypotheses_hold`: for every `s`, `α > 0`, `t ∈ [0, 1/(2α)]` and `ε > 0`, a constant Hermitian `H ≡ α`
  with an actual `HAM-T` (`a = 0`, `O = 𝟙`) and an actual evolution satisfies all hypotheses of `Theorem3`,
  for all large `M`.
* `at_time_zero`: at `t = 0`, `M ≥ K²` is all that is left of `MBound`, for every `H`, and the sum of Lemma 5
  is `𝟙`, as the evolution is.
* `not_without_hermitian`: the Hermitian hypothesis is needed. For `H ≡ iα` the evolution at `t` has norm
  `e^{αt}`, so no block of a unitary is within `e^{αt} − 1` of it.
* `order_pos_range`: `stepError` is inside Lemma 5's range and costs no more than `ε` after Lemma 14.
-/

namespace QCertBench.DYSONSIM.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query Set
open QCertBench.DYSONTRUNC
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The step error is positive, inside Lemma 5's range, and `3δ ≤ ε`. -/
theorem order_pos_range {ε : ℝ} (hε : 0 < ε) :
    0 < stepError ε ∧ stepError ε ≤ (2 : ℝ) ^ (1 - Real.exp 1) ∧ 3 * stepError ε ≤ ε := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 - Real.exp 1) := by positivity
  refine ⟨lt_min (by positivity) h2, min_le_right _ _, ?_⟩
  have := min_le_left (ε / 3) ((2 : ℝ) ^ (1 - Real.exp 1))
  rw [stepError]
  linarith

/-- `‖α𝟙‖ = α`. -/
lemma norm_const (s : ℕ) {α : ℝ} (hα : 0 ≤ α) : ‖((α : ℂ) • (1 : Op s))‖ = α := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα, CStarRing.norm_one, mul_one]

/-- A scalar acts as a scalar. -/
lemma act_smul_one {n : ℕ} (c : ℂ) (φ : State n) : act (c • (1 : Op n)) φ = c • φ := by
  rw [act, map_smul, map_one]
  rfl

/-- `H ≡ α𝟙` has the `HAM-T` `O = 𝟙`, with no ancilla. -/
theorem isHamT_const (d s M : ℕ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    IsHamT (a := 0) (d := d) (s := s) M α t (fun _ => (α : ℂ) • (1 : Op s)) 1 := by
  refine ⟨one_mem _, fun x _ ψ => ?_⟩
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  rw [block_one, smul_smul, inv_mul_cancel₀ hα', one_smul, act_one, act_one]
  rfl

/-- The evolution of `H ≡ α𝟙` is `e^{−iαs}𝟙`. -/
theorem isEvolution_const (s : ℕ) (α t : ℝ) :
    IsEvolutionOn (fun _ => (α : ℂ) • (1 : Op s)) t
      (fun u => Complex.exp (-(Complex.I * ((α * u : ℝ) : ℂ))) • (1 : Op s)) := by
  refine ⟨by simp, fun u _ => ?_⟩
  have hc : HasDerivAt (fun u : ℝ => Complex.exp (-(Complex.I * ((α * u : ℝ) : ℂ))))
      (Complex.exp (-(Complex.I * ((α * u : ℝ) : ℂ))) * (-(Complex.I * (α : ℂ)))) u := by
    have h1 : HasDerivAt (fun u : ℝ => -(Complex.I * ((α * u : ℝ) : ℂ))) (-(Complex.I * (α : ℂ))) u := by
      have h0 : HasDerivAt (fun u : ℝ => ((α * u : ℝ) : ℂ)) (α : ℂ) u := by
        have := ((hasDerivAt_id u).const_mul α).ofReal_comp
        simpa using this
      exact (h0.const_mul Complex.I).neg
    exact h1.cexp
  have hd := (hc.smul_const (1 : Op s)).hasDerivWithinAt (s := Icc 0 t)
  convert hd using 1
  simp only [generator, add_zero, Pi.zero_apply, smul_smul, Matrix.mul_smul, Matrix.mul_one]
  congr 1
  ring

/-- **All hypotheses of `Theorem3` hold together**, on the whole range of `α, t, ε`. -/
theorem hypotheses_hold (s : ℕ) {α t ε : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (_ht2 : t ≤ 1 / (2 * α)) (_hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∃ (H : ℝ → Op s) (O : Op (0 + (Nat.clog 2 M + s))) (U : ℝ → Op s),
        (∀ x ∈ Icc 0 t, (H x).IsHermitian) ∧ Regular H t ∧ maxNorm H t ≤ α ∧
        MBound H t (stepError ε) (order ε) M ∧ IsHamT M α t H O ∧ IsEvolutionOn H t U := by
  set A : Op s := (α : ℂ) • (1 : Op s) with hA
  set b : ℝ := max (16 * t ^ 2 / stepError ε * (avgDeriv (fun _ => A) t + maxNorm (fun _ => A) t ^ 2))
    ((order ε : ℝ) ^ 2) with hb
  refine ⟨⌈b⌉₊ + 1, Nat.succ_pos _, fun _ => A, 1, _, fun _ _ => ?_, regular_const A t, ?_, ?_,
    isHamT_const _ s _ hα t, isEvolution_const s α t⟩
  · rw [hA, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
    simp
  · rw [maxNorm_const A ht, hA, norm_const s hα.le]
  · refine le_trans (Nat.le_ceil b) ?_
    push_cast
    linarith

/-- **`t = 0`.** `MBound` reduces to `M ≥ K²`, and the sum of Lemma 5 is `𝟙`. -/
theorem at_time_zero {s : ℕ} (H : ℝ → Op s) (ε : ℝ) (M K : ℕ) :
    (MBound H 0 ε K M ↔ (K : ℝ) ^ 2 ≤ M) ∧ truncatedSeries H 0 M K = 1 := by
  constructor
  · have h0 : (16 * (0 : ℝ) ^ 2 / ε * (avgDeriv H 0 + maxNorm H 0 ^ 2)) = 0 := by simp
    rw [MBound, h0]
    constructor
    · exact fun h => (le_max_right _ _).trans h
    · exact fun h => max_le (by positivity) h
  · rw [truncatedSeries, Finset.sum_range_succ']
    have h1 : discreteB H 0 M 0 = 1 := by simp [discreteB]
    simp [h1]

/-- **The Hermitian hypothesis is needed.** `H ≡ iα` has a `HAM-T` (`O = i𝟙`, no ancilla) and the evolution
`e^{αu}𝟙`, whose distance from the block of any unitary is at least `e^{αt} − 1`. -/
theorem not_without_hermitian {α t : ℝ} (hα : 0 < α) (_ht : 0 ≤ t) (s d M : ℕ) :
    IsHamT (a := 0) (d := d) (s := s) M α t (fun _ => ((α : ℂ) * Complex.I) • (1 : Op s))
        (Complex.I • (1 : Op (0 + (d + s)))) ∧
      IsEvolutionOn (fun _ => ((α : ℂ) * Complex.I) • (1 : Op s)) t
        (fun u => ((Real.exp (α * u) : ℝ) : ℂ) • (1 : Op s)) ∧
      ∀ (n : ℕ) (P : Op (n + s)), P ∈ unitaryGroup (Qubits (n + s)) ℂ →
        Real.exp (α * t) - 1 ≤ ‖block P - ((Real.exp (α * t) : ℝ) : ℂ) • (1 : Op s)‖ := by
  refine ⟨⟨?_, fun x _ ψ => ?_⟩, ⟨by simp, fun u _ => ?_⟩, fun n P hP => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
      smul_mul_smul_comm, Matrix.one_mul]
    simp
  · have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have hb : block (Complex.I • (1 : Op (0 + (d + s)))) = Complex.I • (1 : Op (d + s)) := by
      rw [block, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, zeroIn_conjTranspose_mul_self]
    rw [hb, smul_smul, inv_mul_cancel_left₀ hα', act_smul_one, act_smul_one, tensor_smul_right]
  · have hc : HasDerivAt (fun u : ℝ => ((Real.exp (α * u) : ℝ) : ℂ))
        (((Real.exp (α * u) * α : ℝ)) : ℂ) u := by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (α * u)) (Real.exp (α * u) * α) u := by
        have := ((hasDerivAt_id u).const_mul α).exp
        simpa [mul_comm] using this
      exact h1.ofReal_comp
    have hd := (hc.smul_const (1 : Op s)).hasDerivWithinAt (s := Icc 0 t)
    convert hd using 1
    simp only [generator, Matrix.smul_mul, Matrix.one_mul, add_zero, Pi.zero_apply, smul_smul]
    congr 1
    rw [Complex.ofReal_mul]
    linear_combination (-((Real.exp (α * u) : ℝ) : ℂ) * (α : ℂ)) * Complex.I_mul_I
  · have hbP := norm_block_le_one hP
    have hE : ‖((Real.exp (α * t) : ℝ) : ℂ) • (1 : Op s)‖ = Real.exp (α * t) :=
      norm_const s (Real.exp_pos _).le
    have := norm_sub_norm_le (((Real.exp (α * t) : ℝ) : ℂ) • (1 : Op s)) (block P)
    rw [hE, norm_sub_rev] at this
    linarith

end

end QCertBench.DYSONSIM.Sanity
