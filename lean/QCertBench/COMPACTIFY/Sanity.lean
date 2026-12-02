import QCertBench.COMPACTIFY.Statement
import QCertBench.COMPACTIFY.Figure

/-!
# COMPACTIFY: sanity checks

The claims of `QCertBench.COMPACTIFY.Statement` have no hypotheses (every outcome string, angle and
input), so there is nothing to satisfy jointly. This file checks that the definitions say what
`ITEM.md` says they do:

* the compactified cluster: its five sites lie in Fig. S1(a), its four edges, its gate cluster sits
  on the inputs and outputs of item ZZPATTERN's `g₂`, its centre is `center₂`, its body is the
  centre;
* the procedure: the special neighbours are the printed ones and every step is the drawn panel of
  Fig. S2 (`Figure.lean`), so `G₁`, …, `G₇` are (1d), (2d), (3), (4), (5d), (6d), (7d);
* the effective outcomes: `eff₃ = −m₁m₃` and `eff₄ = −m₂m₄` as signs (MBS-12), and the local unitary
  of the all-`+` branch is `√(iY)` on `(2,2), (5,1), (5,3)` and `1` on the inputs;
* the 5-qubit pattern reads the outcomes of the same qubits as the 12-qubit pattern, and its angle
  `angle₂` and local unitary read only first-round bits (the outcomes of the compactification).
-/

namespace QCertBench.COMPACTIFY

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.GADGETTHM

set_option maxRecDepth 100000

/-! ## The compactified cluster -/

example : ccs₂ ⊆ sites₂ := ccs₂_subset

/-- The four edges of Fig. S2 (7d), and no more. -/
example : ccsGraph₂.edgeFinset.card = 4 := by decide +kernel

/-- The centre is adjacent exactly to the two inputs; each output exactly to the other row's input. -/
example : ∀ v : ccs₂, (ccsGraph₂.Adj centerC v ↔ v = qc 1 1 ∨ v = qc 1 3) ∧
    (ccsGraph₂.Adj (qc 5 1) v ↔ v = qc 1 3) ∧ (ccsGraph₂.Adj (qc 5 3) v ↔ v = qc 1 1) := by
  decide +kernel

/-- The gate cluster sits on the inputs and outputs of `g₂`; the centre is `center₂`. -/
example : (∀ i, toSLCS (gc₂.inp i) = g₂.inp i) ∧ (∀ i, toSLCS (gc₂.out i) = g₂.out i) ∧
    toSLCS centerC = center₂ := by
  decide +kernel

/-- `G_CCS` on the 12 sites restricts to `ccsGraph₂`, and the measured sites are isolated there. -/
example : (∀ u v : ccs₂, ccsGraph₂.Adj u v ↔ ccsLift.Adj (toSLCS u) (toSLCS v)) ∧
    ∀ j ∈ round1₂, ∀ v, ¬ ccsLift.Adj j v := by
  decide +kernel

/-! ## The procedure (Fig. S2) -/

/-- Every step is the drawn panel of Fig. S2. -/
example : clusterGraph sites₂ = fig0 ∧ G₁ = fig1 ∧ G₂ = fig2 ∧ G₃ = fig3 ∧ G₄ = fig4 ∧
    G₅ = fig5 ∧ G₆ = fig6 ∧ G₇ = ccsLift :=
  ⟨G₀_eq, G₁_eq, G₂_eq, G₃_eq, G₄_eq, G₅_eq, G₆_eq, G₇_eq⟩

/-- The measured sites `j₁, …, j₇` of SM p. 5 are the first round of item ZZPATTERN. -/
example : round1₂ = {q2 2 1, q2 2 3, q2 3 1, q2 3 3, q2 4 1, q2 4 3, q2 3 2} := by
  decide +kernel

/-! ## Effective outcomes and the local unitary -/

/-- `eff₃`, `eff₄` are `−m₁m₃`, `−m₂m₄` as signs: `(−1)^{eff} = −(−1)^{m}(−1)^{m'}`. -/
example : ∀ a b : Fin 2, ((-1 : ℤ) ^ ((1 + a + b : Fin 2) : ℕ) = -((-1) ^ (a : ℕ) * (-1) ^ (b : ℕ))) := by
  decide

/-- `eff₅`, `eff₆` are `m₁m₅`, `m₂m₆` and `eff₇` is `m₁m₂m₇` as signs. -/
example : ∀ a b c : Fin 2, ((-1 : ℤ) ^ ((a + b : Fin 2) : ℕ) = (-1) ^ (a : ℕ) * (-1) ^ (b : ℕ)) ∧
    ((-1 : ℤ) ^ ((a + b + c : Fin 2) : ℕ) = (-1) ^ (a : ℕ) * (-1) ^ (b : ℕ) * (-1) ^ (c : ℕ)) := by
  decide

lemma zPow_zero : zPow 0 = 1 := by
  simp [zPow]

/-- On the all-`+` branch the local unitary is `1` on the inputs and `√(iY)` on `(2,2), (5,1), (5,3)`. -/
example : ccsFactor (fun _ => 0) (qc 1 1) = 1 ∧ ccsFactor (fun _ => 0) (qc 1 3) = 1 ∧
    ccsFactor (fun _ => 0) (qc 2 2) = qY 0 ∧ ccsFactor (fun _ => 0) (qc 5 1) = qY 0 ∧
    ccsFactor (fun _ => 0) (qc 5 3) = qY 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ccsFactor, ite_eq_left rfl, show (1 + (0 : Fin 2)) + eff₃ (fun _ => 0) +
      (1 + eff₅ (fun _ => 0)) + (1 + eff₇ (fun _ => 0)) = 0 by decide, zPow_zero]
  · rw [ccsFactor, ite_eq_right (by decide), ite_eq_left rfl, show (1 + (0 : Fin 2)) +
      eff₄ (fun _ => 0) + (1 + eff₆ (fun _ => 0)) + (1 + eff₇ (fun _ => 0)) = 0 by decide, zPow_zero]
  · rw [ccsFactor, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
      show (1 + (0 : Fin 2)) + (1 + 0) + eff₃ (fun _ => 0) + eff₄ (fun _ => 0) +
        (1 + eff₅ (fun _ => 0)) + (1 + eff₆ (fun _ => 0)) = 0 by decide, zPow_zero, Matrix.one_mul,
      show eff₇ (fun _ => 0) = 0 by decide]
  · rw [ccsFactor, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl, show eff₇ (fun _ => 0) = 0 by decide, zPow_zero, Matrix.mul_one,
      show eff₅ (fun _ => 0) = 0 by decide]
  · rw [ccsFactor, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), show eff₇ (fun _ => 0) = 0 by decide, zPow_zero, Matrix.mul_one,
      show eff₆ (fun _ => 0) = 0 by decide]

/-! ## The pattern -/

/-- The 5-qubit pattern measures the centre in `𝓑(φ̄)` and reads the outcomes of the same qubits. -/
example (φ : ℝ) (s : sites₂ → Fin 2) : dirC φ centerC = QCertBench.CLUSTERGATES.xyDir φ ∧
    restrictC s centerC = s center₂ ∧ restrictC s (qc 1 1) = s (q2 1 1) :=
  ⟨ite_eq_left rfl, rfl, rfl⟩

/-- The adaptive angle reads only first-round bits: changing the bits of the inputs, the centre and the
outputs does not change it. -/
example (θ : ℝ) (s t : sites₂ → Fin 2) (h : ∀ j ∈ round1₂, s j = t j) : angle₂ θ s = angle₂ θ t := by
  have h1 : s (q2 2 1) = t (q2 2 1) := h _ (by decide)
  have h2 : s (q2 2 3) = t (q2 2 3) := h _ (by decide)
  have h3 : s (q2 3 2) = t (q2 3 2) := h _ (by decide)
  simp only [angle₂, h1, h2, h3]

/-- So does the local unitary. -/
example (s t : sites₂ → Fin 2) (h : ∀ j ∈ round1₂, s j = t j) : ccsLU s = ccsLU t := by
  have h1 : s (q2 2 1) = t (q2 2 1) := h _ (by decide)
  have h2 : s (q2 2 3) = t (q2 2 3) := h _ (by decide)
  have h3 : s (q2 3 1) = t (q2 3 1) := h _ (by decide)
  have h4 : s (q2 3 3) = t (q2 3 3) := h _ (by decide)
  have h5 : s (q2 4 1) = t (q2 4 1) := h _ (by decide)
  have h6 : s (q2 4 3) = t (q2 4 3) := h _ (by decide)
  have h7 : s (q2 3 2) = t (q2 3 2) := h _ (by decide)
  unfold ccsLU
  congr 1
  funext v
  simp only [ccsFactor, eff₃, eff₄, eff₅, eff₆, eff₇, h1, h2, h3, h4, h5, h6, h7]

end QCertBench.COMPACTIFY
