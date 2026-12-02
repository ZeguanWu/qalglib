import QCertBench.HELSTROM.Main
import QCertBench.CIRCUIT.Measure
import QCertBench.TRACEDIST.Sanity

/-!
# HELSTROM: sanity checks

Not part of the proof. The hypotheses of `QCertBench.HELSTROM.Statement` can hold together, for
every finite nonempty index and every prior `λ ∈ [0, 1]`, and the definitions behave as TQI says:
* `exists_density`, `isMeasurement_const`, `hyps`: density operators and measurements exist, and
  all hypotheses hold at once for each `λ ∈ [0, 1]`;
* `successProb_const`: the measurement that always answers `0` succeeds with probability `λ`, so
  the success condition does not accept every measurement;
* `IsMeasurement.coarse`, `outcomeProb_coarse`: a measurement with any finite alphabet followed by
  a classical guess is a two-outcome measurement with the same probabilities, the concrete case of
  TQI's remark on p. 129 (issue HH-1);
* `isProjective_embed_proj`, `outcomeProb_embed_proj`: CIRCUIT's projective measurement of wires
  (`measProj`) is a projective `IsMeasurement`, with the same outcome probabilities on a pure state;
* examples from the main theorem: `value_self` (identical states: the optimum is `½`, a guess),
  `perfect_single` (orthogonal basis states: some measurement succeeds with probability `1`, which
  is strictly more than the constant measurement's `½`, so (3.11) is not trivially attained),
  `tensorPower_one_apply`, `nCopies_hyps`.
-/

namespace QCertBench.HELSTROM

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.CIRCUIT
open scoped ComplexOrder

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- On any nonempty finite index there is a density operator. -/
lemma exists_density [Nonempty ι] : ∃ ρ : Matrix ι ι ℂ, IsDensity ρ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨ketbra (EuclideanSpace.single i 1), isDensity_ketbra (by simp)⟩

/-- The measurement that always gives outcome `a₀`. -/
lemma isMeasurement_const [DecidableEq α] (a₀ : α) :
    IsMeasurement (fun a : α => if a = a₀ then (1 : Matrix ι ι ℂ) else 0) := by
  refine ⟨fun a => ?_, by simp⟩
  by_cases h : a = a₀
  · simpa [h] using PosSemidef.one
  · simpa [h] using PosSemidef.zero

/-- All hypotheses of `HolevoHelstrom` hold together, for each `λ ∈ [0, 1]`. -/
lemma hyps [Nonempty ι] (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∃ (ρ₀ ρ₁ : Matrix ι ι ℂ) (μ : Fin 2 → Matrix ι ι ℂ),
      IsDensity ρ₀ ∧ IsDensity ρ₁ ∧ 0 ≤ lam ∧ lam ≤ 1 ∧ IsMeasurement μ := by
  obtain ⟨ρ, hρ⟩ := exists_density (ι := ι)
  exact ⟨ρ, ρ, _, hρ, hρ, h0, h1, isMeasurement_const 0⟩

/-- The measurement that always answers `0` succeeds with probability `λ`. -/
lemma successProb_const (lam : ℝ) {ρ₀ ρ₁ : Matrix ι ι ℂ} (h₀ : IsDensity ρ₀) :
    successProb lam (fun a : Fin 2 => if a = 0 then (1 : Matrix ι ι ℂ) else 0) ρ₀ ρ₁ = lam := by
  simp [successProb, outcomeProb, hsInner, h₀.2]

/-- **The concrete case of TQI's remark on p. 129**: a measurement with any finite alphabet,
followed by a classical guess `g`, is a two-outcome measurement. -/
lemma IsMeasurement.coarse {μ : α → Matrix ι ι ℂ} (hμ : IsMeasurement μ) (g : α → Fin 2) :
    IsMeasurement (fun b : Fin 2 => ∑ a with g a = b, μ a) := by
  refine ⟨fun b => ?_, ?_⟩
  · exact Matrix.posSemidef_sum _ fun a _ => hμ.1 a
  · rw [← hμ.2]
    exact Finset.sum_fiberwise _ _ _

omit [DecidableEq ι] in
/-- The guess `b` has the total probability of the outcomes that lead to it. -/
lemma outcomeProb_coarse (μ : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (g : α → Fin 2) (b : Fin 2) :
    outcomeProb (fun b : Fin 2 => ∑ a with g a = b, μ a) ρ b =
      ∑ a with g a = b, outcomeProb μ ρ a := by
  simp [outcomeProb, hsInner, conjTranspose_sum, Finset.sum_mul, trace_sum]

/-- **CIRCUIT's measurement of wires** (the operators of `measProj`) is a projective
measurement in the sense of TQI. -/
lemma isProjective_embed_proj {m n : ℕ} (w : Fin m ↪ Fin n) :
    IsProjective (fun a : Qubits m => embed w (proj a)) := by
  refine ⟨⟨fun a => ?_, by rw [← embed_sum, sum_proj, embed_one]⟩, fun a => ?_⟩
  · have hH : (embed w (proj a))ᴴ = embed w (proj a) := by
      rw [← embed_conjTranspose, proj_conjTranspose]
    have h := posSemidef_conjTranspose_mul_self (embed w (proj a))
    rwa [hH, ← embed_mul, proj_mul_self] at h
  · rw [← embed_mul, proj_mul_self]

/-- **CIRCUIT's Born rule and TQI's agree on a pure state.** -/
lemma outcomeProb_embed_proj {m n : ℕ} (w : Fin m ↪ Fin n) (ψ : State n) (a : Qubits m) :
    outcomeProb (fun a : Qubits m => embed w (proj a)) (ketbra ψ) a =
      prob (measProj w) ψ a := by
  have h := (born n ψ).2 (Qubits m) (fun a => embed w (proj a)) a
    ((isStarProjection_iff _).2 ⟨by rw [IsIdempotentElem, ← embed_mul, proj_mul_self], by
      rw [IsSelfAdjoint, star_eq_conjTranspose, ← embed_conjTranspose, proj_conjTranspose]⟩)
  have hH : (embed w (proj a))ᴴ = embed w (proj a) := by
    rw [← embed_conjTranspose, proj_conjTranspose]
  have hre : outcomeProb (fun a : Qubits m => embed w (proj a)) (ketbra ψ) a =
      (trace (embed w (proj a) * ketbra ψ)).re := by
    simp only [outcomeProb, hsInner, hH]
  rw [hre, ← h, Complex.ofReal_re]
  rfl

/-- For identical states the optimum is `½`: nothing beats a guess. -/
lemma value_self (ρ : Matrix ι ι ℂ) : 1 / 2 + 1 / 4 * traceNorm (ρ - ρ) = (1 / 2 : ℝ) := by
  have h := traceNorm_real_smul 0 (0 : Matrix ι ι ℂ)
  simp only [Complex.ofReal_zero, zero_smul, abs_zero, zero_mul] at h
  rw [sub_self, h]
  ring

/-- Orthogonal basis states can be told apart with certainty, and the constant measurement, with
success probability `½`, is not optimal. -/
lemma perfect_single {κ : Type} [Fintype κ] [DecidableEq κ] {i j : κ} (hij : i ≠ j) :
    (∃ μ : Fin 2 → Matrix κ κ ℂ, IsProjective μ ∧
      successProb (1 / 2) μ (ketbra (EuclideanSpace.single i (1 : ℂ)))
        (ketbra (EuclideanSpace.single j 1)) = 1) ∧
    successProb (1 / 2) (fun a : Fin 2 => if a = 0 then (1 : Matrix κ κ ℂ) else 0)
      (ketbra (EuclideanSpace.single i (1 : ℂ))) (ketbra (EuclideanSpace.single j 1)) < 1 := by
  have hi : IsDensity (ketbra (EuclideanSpace.single i (1 : ℂ))) := isDensity_ketbra (by simp)
  have hj : IsDensity (ketbra (EuclideanSpace.single j (1 : ℂ))) := isDensity_ketbra (by simp)
  obtain ⟨μ, hμ, h⟩ := exists_projective_successProb_half_eq hi hj
  have hD := traceDist_single (ι := κ) hij
  rw [traceDist] at hD
  refine ⟨⟨μ, hμ, ?_⟩, ?_⟩
  · rw [h]
    linarith
  · rw [successProb_const _ hi]
    norm_num

omit [Fintype ι] in
/-- One copy is the state itself, up to the index `Fin 1 → ι`. -/
lemma tensorPower_one_apply (ρ : Matrix ι ι ℂ) (x y : Fin 1 → ι) :
    tensorPower ρ 1 x y = ρ (x 0) (y 0) := by
  rw [tensorPower_apply, Fin.prod_univ_one]

/-- All hypotheses of `NCopies` hold together, for every `n`, on any nonempty index. -/
lemma nCopies_hyps [Nonempty ι] (n : ℕ) :
    ∃ (ρ σ : Matrix ι ι ℂ), IsDensity ρ ∧ IsDensity σ ∧ IsDensity (tensorPower ρ n) ∧
      IsDensity (tensorPower σ n) := by
  obtain ⟨ρ, hρ⟩ := exists_density (ι := ι)
  exact ⟨ρ, ρ, hρ, hρ, isDensity_tensorPower hρ n, isDensity_tensorPower hρ n⟩

end

end QCertBench.HELSTROM
