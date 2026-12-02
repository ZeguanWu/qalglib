import QCertBench.QSVTGIBBS.Core
import QCertBench.BBSTATEPREP.Distance

/-!
# QSVTGIBBS: the error budget (claim `Budget`, issue GIBBS-2)

A local derivation: `(B ⊗ I)Φ − ψ = ((B − M) ⊗ I)Φ` has norm at most `‖B − M‖`, `‖ψ‖ = √(𝒵/n)`, and
`‖x/‖x‖ − y/‖y‖‖ ≤ 2‖x − y‖/‖y‖` (item BBSTATEPREP's `norm_normalize_sub`).
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {s : ℕ}

lemma kron_sub_left (A B : Op s) : kron (A - B) (1 : Op s) = kron A 1 - kron B 1 := by
  refine op_ext_append fun x x' y y' => ?_
  rw [Matrix.sub_apply, kron_apply, kron_apply, kron_apply, Matrix.sub_apply, sub_mul]

lemma norm_ideal {H : Op s} (hH : H.IsHermitian) (β : ℝ) :
    ‖ideal H β‖ = Real.sqrt (partZ H β / 2 ^ s) := by
  rw [← (core s H hH β).1, Real.sqrt_sq (norm_nonneg _)]

/-- **The claim `Budget`.** -/
theorem budget : Budget := by
  intro s H hH β η B hB
  have hdiff : act (kron B 1) (bell s) - ideal H β = act (kron (B - gibbsMap H β) 1) (bell s) := by
    rw [ideal, kron_sub_left, act_sub']
  have h1 : ‖act (kron B 1) (bell s) - ideal H β‖ ≤ η := by
    rw [hdiff]
    exact (norm_kron_bell_le _).trans hB
  refine ⟨h1, fun hη => ?_⟩
  have hn := norm_ideal hH β
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hB
  have hlow : Real.sqrt (partZ H β / 2 ^ s) - η ≤ ‖act (kron B 1) (bell s)‖ := by
    have := norm_sub_norm_le (ideal H β) (act (kron B 1) (bell s))
    rw [norm_sub_rev] at this
    linarith
  refine ⟨hlow, ?_⟩
  have hY : ideal H β ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    linarith
  have hX : act (kron B 1) (bell s) ≠ 0 := by
    rw [← norm_ne_zero_iff]
    linarith
  calc ‖normalize (act (kron B 1) (bell s)) - normalize (ideal H β)‖
      ≤ 2 * ‖act (kron B 1) (bell s) - ideal H β‖ / ‖ideal H β‖ :=
        BBSTATEPREP.norm_normalize_sub hX hY
    _ ≤ 2 * η / Real.sqrt (partZ H β / 2 ^ s) := by
        rw [hn]
        gcongr

end

end QCertBench.QSVTGIBBS
