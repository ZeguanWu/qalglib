import QCertBench.OAA.Statement
import QCertBench.OAA2D.Basic

/-!
# OAA: Lemma 3.6's hypotheses in item `OAA2D`'s form

The source's line "`θ ∈ (0, π/2)` is such that `√p = sin(θ)`" (PDF p. 11): with `p = sin²θ`, (6) is
(8), and (17) is (9). `QCertBench.OAA.Sanity` uses this for non-vacuity, and the proof uses it to
call Lemma 3.7.
-/

namespace QCertBench.OAA

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC

noncomputable section

variable {μ n : ℕ}

section Angle

variable {θ : ℝ}

lemma sin_pos_of_mem (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

lemma cos_pos_of_mem (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩

lemma sq_sin_pos (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : 0 < Real.sin θ ^ 2 :=
  pow_pos (sin_pos_of_mem h0 h1) 2

lemma sq_sin_lt_one (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : Real.sin θ ^ 2 < 1 := by
  have h := pow_pos (cos_pos_of_mem h0 h1) 2
  linarith [Real.sin_sq_add_cos_sq θ]

/-- `√p = sin θ` for `p = sin²θ`. -/
lemma sqrt_p (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : Real.sqrt (Real.sin θ ^ 2) = Real.sin θ :=
  Real.sqrt_sq (sin_pos_of_mem h0 h1).le

/-- `√(1 − p) = cos θ` for `p = sin²θ`. -/
lemma sqrt_one_sub_p (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
  rw [← Real.cos_sq', Real.sqrt_sq (cos_pos_of_mem h0 h1).le]

end Angle

/-- (6) is (8) with `p = sin²θ`. -/
lemma isSplit_iff {U : Op (μ + n)} {V : Op n} {θ : ℝ} {ψ : State n} {Φ : State (μ + n)}
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    IsSplit U V θ ψ Φ ↔ OAA2D.IsSplit U V (Real.sin θ ^ 2) ψ Φ := by
  rw [IsSplit, OAA2D.IsSplit, sqrt_p h0 h1, sqrt_one_sub_p h0 h1]

/-- Lemma 3.6's hypotheses are Lemma 3.7's with `p = sin²θ`. -/
lemma setup_iff {U : Op (μ + n)} {V : Op n} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    Setup U V θ ↔ OAA2D.Setup U V (Real.sin θ ^ 2) := by
  constructor
  · rintro ⟨hU, hV, _, _, h⟩
    exact ⟨hU, hV, sq_sin_pos h0 h1, sq_sin_lt_one h0 h1, fun ψ hψ => by
      obtain ⟨Φ, hΦ⟩ := h ψ hψ
      exact ⟨Φ, (isSplit_iff h0 h1).1 hΦ⟩⟩
  · rintro ⟨hU, hV, _, _, h⟩
    exact ⟨hU, hV, h0, h1, fun ψ hψ => by
      obtain ⟨Φ, hΦ⟩ := h ψ hψ
      exact ⟨Φ, (isSplit_iff h0 h1).2 hΦ⟩⟩

/-- (17) is (9) with `p = sin²θ`. -/
lemma isComplement_iff {U : Op (μ + n)} {V : Op n} {θ : ℝ} {ψ : State n} {Φ Ψ : State (μ + n)}
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    OAA2D.IsComplement U V (Real.sin θ ^ 2) ψ Φ Ψ ↔
      act U Ψ = ((Real.cos θ : ℝ) : ℂ) • tensor (ket 0) (act V ψ) -
        ((Real.sin θ : ℝ) : ℂ) • Φ := by
  rw [OAA2D.IsComplement, sqrt_p h0 h1, sqrt_one_sub_p h0 h1]

end

end QCertBench.OAA
