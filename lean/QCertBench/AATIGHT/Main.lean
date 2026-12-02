import QCertBench.AATIGHT.Amplitude
import QCertBench.AA.Theorem2

/-!
# AATIGHT: main theorems

`statement : Statement` and `derived : Derived` prove the frozen claims (`Statement.lean`, SHA-256
in `items/AATIGHT/FROZEN.sha256`). The route is the one recorded in `items/AATIGHT/ITEM.md`:
* `Real.lean`: `RealForm`, AA03's chain and CGJ's (with `7/4` for `5/3`, AATIGHT-1);
* `Amplitude.lean`: the amplitude after `k` rounds, `sin((2k + 1) arcsin α)`, from item `ROT2`;
* here: `Lemma20` and `Corollary21` for any subspace, and `Lemma9` and `Amb12Lemma1` on item `AA`'s
  program (`run_aaProgram`, `goodProb_eq_succProb`, the call counts of `Theorem2.lean`).
-/

namespace QCertBench.AATIGHT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix

noncomputable section

/-- **CGJ Lemma 20.** -/
theorem lemma20_proof : Lemma20 := by
  intro E _ _ K _ ψ hψ α hα h0 k hk
  have h1 : α ≤ 1 := by
    rw [← hα]
    exact norm_good_le_one K hψ
  have hc := (cond_iff h0 k).1 hk
  rw [norm_good_iter K hψ hα h0 k hc]
  exact amp_bound h0 h1 (by positivity) hc

/-- **CGJ Corollary 21.** -/
theorem corollary21_proof : Corollary21 := by
  intro E _ _ K _ ψ hψ α hα h0 k hc
  have h1 : α ≤ 1 := by
    rw [← hα]
    exact norm_good_le_one K hψ
  have hN : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  rw [norm_good_iter K hψ hα h0 k hc]
  exact cor21_bound h0 h1 hN hc

/-- `2m + 1` calls of `𝒜` or `𝒜⁻¹` (item `AA`'s counts). -/
theorem calls_A (n m : ℕ) :
    (aaProgram n m).calls Box.A Call.fwd + (aaProgram n m).calls Box.A Call.inv = 2 * m + 1 := by
  rw [calls_aaProgram_A_fwd, calls_aaProgram_A_inv]
  omega

/-- The amplitude of the initial state: `‖P_K 𝒜|0⟩‖ = √(goodProb)`. -/
theorem norm_good_eq_sqrt {n : ℕ} (χ : Qubits n → Fin 2) (φ : State n) :
    ‖ROT2.good (goodSub χ) φ‖ = Real.sqrt (goodProb χ φ) := by
  rw [goodProb_eq_succProb, ROT2.succProb, Real.sqrt_sq (norm_nonneg _)]

/-- **AA03 Lemma 9.** -/
theorem lemma9_proof : Lemma9 := by
  intro n m ε hε hm
  refine ⟨calls_A n m, ?_⟩
  intro U χ hU hgood
  have hψ := norm_act_ket_zero hU
  have hα : ‖ROT2.good (goodSub χ) (act U (ket 0))‖ = Real.sqrt ε := by
    rw [norm_good_eq_sqrt, hgood]
  have h0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h1 : Real.sqrt ε ≤ 1 := by
    rw [← hα]
    exact norm_good_le_one _ hψ
  have hc := (cond_iff h0 m).1 hm
  rw [goodProb_eq_succProb, run_aaProgram hU, ROT2.succProb, norm_good_iter _ hψ hα h0 m hc]
  have hb := aa03_bound h0 h1 (by positivity) hc
  rwa [Real.sq_sqrt hε.le] at hb

/-- **Amb12 Lemma 1** (derived, not counted). -/
theorem amb12_proof : Amb12Lemma1 := by
  intro n m ε hε _ hm
  refine ⟨calls_A n m, ?_⟩
  intro U χ δ hU hgood hδ
  have hψ := norm_act_ket_zero hU
  have hα : ‖ROT2.good (goodSub χ) (act U (ket 0))‖ = Real.sqrt δ := by
    rw [norm_good_eq_sqrt, hgood]
  have hδ0 : 0 ≤ δ := by
    rw [← hgood]
    exact goodProb_nonneg χ _
  -- the condition for `ε` gives it for `δ ≤ ε`
  have hcε := (cond_iff (Real.sqrt_pos.mpr hε) m).1 hm
  have hN : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
  have hcδ : (2 * (m : ℝ) + 1) * Real.arcsin (Real.sqrt δ) ≤ Real.pi / 2 :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hδ)) hN) hcε
  rw [run_aaProgram hU]
  refine ⟨good_iter_scale _ hψ m (by rwa [hα]), ?_⟩
  rw [goodProb_eq_succProb, ROT2.succProb]
  rcases hδ0.lt_or_eq with hδ0 | hδ0
  · have h0 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    have h1 : Real.sqrt δ ≤ 1 := by
      rw [← hα]
      exact norm_good_le_one _ hψ
    rw [norm_good_iter _ hψ hα h0 m hcδ]
    have hb := aa03_bound h0 h1 hN hcδ
    rwa [Real.sq_sqrt hδ0.le] at hb
  · rw [← hδ0]
    simp only [mul_zero]
    positivity

/-- **The theorem of item `AATIGHT`.** -/
theorem statement : Statement :=
  ⟨realForm_proof, lemma9_proof, lemma20_proof, corollary21_proof⟩

/-- **Amb12 Lemma 1**, proved and not counted. -/
theorem derived : Derived :=
  amb12_proof

end

end QCertBench.AATIGHT
