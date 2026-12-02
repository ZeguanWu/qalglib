import QCertBench.MEANSUBG.Statement
import QCertBench.ADAPTIVE.Law
import QCertBench.KODIST.Main

/-!
# MEANSUBG: Problem 2 (KO Lemma 4.2)

The test is item KODIST's program on the variable `(y − μ̂)/2` (KO (73)), whose mean is
`(μ − μ̂)/2` and whose second moment is at most `(s² + μ̂²)/2 ≤ 1`; item KODIST's `theorem13` with
accuracy `ε/2` gives both cases, and its `Samples` the cost `32C/ε`.
-/

namespace QCertBench.MEANSUBG

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS QCertBench.KODIST
  QCertBench.ADAPTIVE Matrix

noncomputable section

variable {a g b c : ℕ}

lemma boxes_unitary {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    ∀ i, boxes a g b c P Y i ∈ unitaryGroup (Qubits (size a g b c i)) ℂ := by
  intro i
  cases i
  · exact hP
  · exact hY

lemma mean_affine {p y : Qubits a → ℝ} (hp1 : ∑ ℓ, p ℓ = 1) (t r : ℝ) :
    mean p (fun ℓ => (y ℓ - t) / r) = (mean p y - t) / r := by
  have h : ∑ ℓ, p ℓ * ((y ℓ - t) / r) = (∑ ℓ, p ℓ * y ℓ - t * ∑ ℓ, p ℓ) / r := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  rw [mean, h, hp1, mul_one, mean]

lemma secondMoment_shift_le {p y : Qubits a → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1)
    (t : ℝ) (ht : |t| ≤ 1) (hs : secondMoment p y ≤ 1) :
    secondMoment p (fun ℓ => (y ℓ - t) / 2) ≤ 1 := by
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  calc secondMoment p (fun ℓ => (y ℓ - t) / 2)
      ≤ ∑ ℓ, p ℓ * ((y ℓ ^ 2 + t ^ 2) / 2) := by
        refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (hp ℓ)
        nlinarith [sq_nonneg (y ℓ + t)]
    _ = (secondMoment p y + t ^ 2) / 2 := by
        have e : ∑ ℓ, p ℓ * ((y ℓ ^ 2 + t ^ 2) / 2) =
            (∑ ℓ, p ℓ * y ℓ ^ 2 + t ^ 2 * ∑ ℓ, p ℓ) / 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          ring
        rw [e, hp1, mul_one, secondMoment]
    _ ≤ 1 := by linarith

open Classical in
lemma probOf_testAlg_zero (dec : Qubits b → ℝ) (μhat ε : ℝ) (P : Op (a + g))
    (Y : Op (a + (b + c))) :
    (testAlg a g b c dec μhat ε).probOf (boxes a g b c P Y) (· = 0) =
      probSmall a g b c (affineDec dec μhat 2) (1 / 16) (ε / 2) P Y := by
  rw [testAlg, Alg.probOf, probSmall, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [Alg.probOf, outcomeProb]
  by_cases h : decideLarge (1 / 16) (ε / 2) x <;> simp

open Classical in
lemma probOf_testAlg_one (dec : Qubits b → ℝ) (μhat ε : ℝ) (P : Op (a + g))
    (Y : Op (a + (b + c))) :
    (testAlg a g b c dec μhat ε).probOf (boxes a g b c P Y) (· = 1) =
      probLarge a g b c (affineDec dec μhat 2) (1 / 16) (ε / 2) P Y := by
  rw [testAlg, Alg.probOf, probLarge, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [Alg.probOf, outcomeProb]
  by_cases h : decideLarge (1 / 16) (ε / 2) x <;> simp

lemma maxQueries_testAlg (dec : Qubits b → ℝ) (μhat ε : ℝ) :
    (testAlg a g b c dec μhat ε).maxQueries =
      samples (koProgram a g b c (affineDec dec μhat 2) (1 / 16) (ε / 2)) := by
  simp [testAlg, Alg.maxQueries, samples]

/-- The test's outcomes are `0` and `1`. -/
lemma outs_testAlg (dec : Qubits b → ℝ) (μhat ε : ℝ) (x : ℝ)
    (hx : x ∈ (testAlg a g b c dec μhat ε).outs) : x = 0 ∨ x = 1 := by
  classical
  simp only [testAlg, Alg.outs, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  split_ifs at hy
  · exact Or.inr hy
  · exact Or.inl hy

/-- **KO Lemma 4.2 (Problem 2).** -/
theorem problem2 : Problem2 := by
  obtain ⟨C, hC⟩ := samplesClaim.2
  refine ⟨32 * C, fun a g b c dec ε μhat P Y p code hε hε1 hμ hP hY hs => ?_⟩
  obtain ⟨garb, hsyn⟩ := hP
  have hp0 : ∀ ℓ, 0 ≤ p ℓ := hsyn.2.1
  have hp1 : ∑ ℓ, p ℓ = 1 := hsyn.2.2.1
  have hmean : mean p (value (affineDec dec μhat 2) code) =
      (mean p (value dec code) - μhat) / 2 :=
    mean_affine hp1 μhat 2
  have hsm : secondMoment p (value (affineDec dec μhat 2) code) ≤ 1 :=
    secondMoment_shift_le hp0 hp1 μhat hμ hs
  have h13 := theorem13 a g b c (affineDec dec μhat 2) (ε / 2) P Y p code (by positivity)
    ⟨garb, hsyn⟩ hY hsm
  rw [hmean, abs_div, abs_two] at h13
  refine ⟨fun h => ?_, fun h1 h2 => ?_, ?_⟩
  · rw [probOf_testAlg_zero]
    exact h13.1 (by linarith)
  · rw [probOf_testAlg_one]
    exact h13.2 (by linarith) (by linarith)
  · rw [maxQueries_testAlg]
    have h := hC a g b c (affineDec dec μhat 2) (1 / 16) (ε / 2) (by norm_num) (by positivity)
      (by nlinarith)
    calc (samples (koProgram a g b c (affineDec dec μhat 2) (1 / 16) (ε / 2)) : ℝ)
        ≤ C / (1 / 16 * (ε / 2)) := h
      _ = 32 * C / ε := by field_simp; ring

end

end QCertBench.MEANSUBG
