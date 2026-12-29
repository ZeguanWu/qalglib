import QAlgLib.GKWPACK2.Statement
import QAlgLib.GKWPACK.Exp
import QAlgLib.GKWPACK.Sanity

/-!
# GKWPACK2: sanity checks

* **The flagged result against the source.** Its radius `√d · ε` in the Frobenius norm is the radius
  `ε` in GKW24's normalized Hilbert–Schmidt norm `‖A‖_HS = √(Tr(A†A)/d)` (p. 27), the norm in which
  the proof of Fact 4.16 measures the unitaries (`frob_le_iff_hsNorm_le`).
* **Its premise can hold.** For every `d ≥ 1` the identity alone is a Frobenius `(2√d)`-net of
  `U(d)`, the case `ε = 2` (`one_is_net`). There the flagged result asks only `(c₁/2)^{d²} ≤ 1`,
  which holds for every `c₁ ≤ 2`: this case does not refute it.
* **The hypotheses of `Fact_4_16` can hold together**, for every `ε₀ > 0` and every `n`.
* **The conclusion is not trivial:** two unitaries that differ by a global phase have Choi states at
  trace distance `0` (item GKWPACK's `traceDist_choiState_phase`).
* **The new statement extends item GKWPACK's:** `Fact_4_16` implies
  `QAlgLib.GKWPACK.Fact_4_16_restricted`, with the same constants.

Not shown here: the flagged result itself (that is the flag).
-/

namespace QAlgLib.GKWPACK2

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open scoped Matrix.Norms.Frobenius

noncomputable section

/-! ## The flagged result against the source -/

/-- The Frobenius radius `√d · ε` is the normalized Hilbert–Schmidt radius `ε`:
`‖A‖_F ≤ √d · ε ↔ ‖A‖_HS ≤ ε`, with `d` the number of basis labels. -/
theorem frob_le_iff_hsNorm_le {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) (ε : ℝ) :
    ‖A‖ ≤ √(Fintype.card ι : ℝ) * ε ↔ GKWPACK.hsNorm A ≤ ε := by
  have hd : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  rw [GKWPACK.hsNorm_eq_frob, div_le_iff₀ hd, mul_comm]

/-- A `d × d` unitary has Frobenius norm `√d`. -/
theorem frob_of_mem_unitaryGroup {d : ℕ} (hd : 1 ≤ d) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) : ‖U‖ = √(d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := GKWPACK.hsNorm_of_mem_unitaryGroup hU
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  rw [GKWPACK.hsNorm_eq_frob, Fintype.card_fin, div_eq_one_iff_eq hs.ne'] at h1
  exact h1

/-- The premise of the flagged result can hold: for every `d ≥ 1`, the identity alone is a
Frobenius `(√d · 2)`-net of `U(d)` (the case `ε = 2`). -/
theorem one_is_net (d : ℕ) (hd : 1 ≤ d) :
    (∀ V ∈ ({1} : Finset (Matrix (Fin d) (Fin d) ℂ)), V ∈ unitaryGroup (Fin d) ℂ) ∧
      ∀ U ∈ unitaryGroup (Fin d) ℂ, ∃ V ∈ ({1} : Finset (Matrix (Fin d) (Fin d) ℂ)),
        ‖U - V‖ ≤ √(d : ℝ) * 2 := by
  refine ⟨fun V hV => ?_, fun U hU => ⟨1, Finset.mem_singleton_self _, ?_⟩⟩
  · rw [Finset.mem_singleton.1 hV]
    exact one_mem _
  · calc ‖U - 1‖ ≤ ‖U‖ + ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ := norm_sub_le _ _
      _ = √(d : ℝ) * 2 := by
        rw [frob_of_mem_unitaryGroup hd hU, frob_of_mem_unitaryGroup hd (one_mem _)]
        ring

/-! ## The hypotheses of `Fact_4_16` can hold together -/

/-- For every `ε₀ > 0` the range of `ε` is not empty. -/
theorem hyps_fact_4_16 (ε₀ : ℝ) (h₀ : 0 < ε₀) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ :=
  ⟨ε₀, h₀, le_rfl⟩

/-- Unitaries exist for every `n`. -/
theorem hyps_unitary (n : ℕ) : (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ :=
  one_mem _

/-! ## The conclusion of `Fact_4_16` is not trivial -/

/-- Unitaries that differ by a global phase have Choi states at trace distance `0`. -/
theorem traceDist_choiState_phase {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    traceDist (ketbra (choiState U)) (ketbra (choiState (c • U))) = 0 :=
  GKWPACK.traceDist_choiState_phase hU hc

/-! ## The new statement extends item GKWPACK's -/

/-- `Fact_4_16` gives item GKWPACK's `Fact_4_16_restricted`, with the same constants. -/
theorem restricted_of_fact_4_16 (h : Fact_4_16) : GKWPACK.Fact_4_16_restricted := by
  obtain ⟨c₁, c₂, ε₀, h₁, h₂, h₀, h⟩ := h
  exact ⟨c₁, c₂, ε₀, h₁, h₂, h₀, fun n hn ε hε hε₀ _ => h n hn ε hε hε₀⟩

end

end QAlgLib.GKWPACK2
