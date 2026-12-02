import QCertBench.CLUSTERLAYOUT.Statement

/-!
# CLUSTERLAYOUT: sanity checks

Not part of the proof. They check the definitions and show that the hypotheses can hold:

* **The hypotheses hold**: `N = 1` with the empty circuit, and the identity is unitary for every `n`.
* **The rectangle**: `rect 1 0` is the single site `(0, 0)`; the inputs `(0, 2i)` and the outputs
  `(8L, 2i)` of `LayoutSpec` lie in `rect N L` for every wire `i < N`.
* **`Earlier`**: in the order `[a, b]`, `a` is measured before `b`, and nothing is measured before
  `a`.
-/

namespace QCertBench.CLUSTERLAYOUT

open QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.EXACTUNIV

/-- **The hypotheses of `Simulation` hold**: one wire and the empty circuit. -/
theorem simulation_hypotheses : 1 ≤ 1 ∧ ([] : Circuit UnivGate 1).length = 0 :=
  ⟨le_rfl, rfl⟩

/-- **The hypotheses of `Universality` hold** for every `n` (the identity is unitary). -/
theorem universality_hypotheses (n : ℕ) : (1 : Op n) ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
  one_mem _

/-- `rect 1 0` is the single site `(0, 0)`. -/
theorem rect_one_zero : rect 1 0 = {pos 0 0} := by
  decide

/-- The inputs and outputs of `LayoutSpec` lie in the rectangle. -/
theorem ends_mem_rect (N L : ℕ) (i : Fin N) :
    pos 0 (2 * ((i : ℕ) : ℤ)) ∈ rect N L ∧ pos (8 * (L : ℤ)) (2 * ((i : ℕ) : ℤ)) ∈ rect N L := by
  have hi := i.2
  constructor <;>
  · simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨(_, _), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> omega

/-- **`Earlier`** in the order `[a, b]` of two distinct elements. -/
theorem earlier_pair {α : Type*} [DecidableEq α] (a b : α) (h : a ≠ b) :
    Earlier [a, b] a b ∧ ¬ Earlier [a, b] b a := by
  simp [Earlier, List.idxOf, List.findIdx_cons, h]

end QCertBench.CLUSTERLAYOUT
