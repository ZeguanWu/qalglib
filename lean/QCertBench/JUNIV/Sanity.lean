import QCertBench.JUNIV.Statement
import QCertBench.JGADGET.Main
import QCertBench.EXACTUNIV.Fib
import QCertBench.CZCNOTPAT.Model

/-!
# JUNIV: sanity checks

Not part of the proof. They check the definitions against the source and show that the hypotheses
can hold:

* **`∧Z` is DKP05's `diag(1, 1, 1, −1)`** (`czOp_eq_diagonal`), and it is the matrix of item
  CZCNOTPAT's `czMat` (the gate its pattern `∧𝒵` realizes) when qubit `1` is wire `0` and qubit `2`
  is wire `1` (`czMat_eq_czOp`).
* **The symbols mean their matrices**: `jgMat` sends `J(α)` to item JGADGET's `jMat α` and `∧Z` to
  `czOp`.
* **Lemma 2's hypotheses hold together**: `U = J(0)J(β)J(γ)J(δ)` is a unitary with the
  `J`-decomposition `α = 0`, for all angles. Theorem 1's hold for every `n` (`U = 1`).
* **The generator `J(α)` is realized by the pattern `𝔍(α)`**: item JGADGET's `jRealizes`, reused by
  name. (Item CZCNOTPAT's `CZ` is reused by name too; it is not proved in this branch.)
-/

namespace QCertBench.JUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.JGADGET

noncomputable section

/-- **`∧Z = diag(1, 1, 1, −1)`** (DKP05 p. 3). -/
theorem czOp_eq_diagonal :
    czOp = diagonal fun x : Qubits 2 => if x 0 = 1 ∧ x 1 = 1 then -1 else 1 := by
  ext x y
  rw [show czOp = controlled (op1 pauliZMat) from rfl, QCertBench.EXACTUNIV.controlled_op1_apply,
    diagonal_apply]
  have hxy : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      exacts [h0, h1]
  simp only [hxy]
  rcases QCertBench.EXACTUNIV.fin2_cases (x 0) with h0 | h0 <;>
    rcases QCertBench.EXACTUNIV.fin2_cases (y 0) with h0' | h0' <;>
    rcases QCertBench.EXACTUNIV.fin2_cases (x 1) with h1 | h1 <;>
    rcases QCertBench.EXACTUNIV.fin2_cases (y 1) with h1' | h1' <;>
    simp [h0, h0', h1, h1', pauliZMat]

/-- **The generator pattern's gate is `czOp`**: item CZCNOTPAT's `czMat` on the register `{1, 2}` is
`czOp` with qubit `1` on wire `0` and qubit `2` on wire `1`. -/
theorem czMat_eq_czOp
    (x y : QCertBench.VREG.VQubits {a // a ∈ ({1, 2} : Finset ℕ)}) :
    QCertBench.CZCNOTPAT.czMat x y =
      czOp ![x ⟨1, by decide⟩, x ⟨2, by decide⟩] ![y ⟨1, by decide⟩, y ⟨2, by decide⟩] := by
  have hxy : x = y ↔ (![x ⟨1, by decide⟩, x ⟨2, by decide⟩] : Qubits 2) =
      ![y ⟨1, by decide⟩, y ⟨2, by decide⟩] := by
    constructor
    · rintro rfl
      rfl
    · intro h
      funext a
      obtain ⟨a, ha⟩ := a
      have h1 := congrFun h 0
      have h2 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h1
      · obtain rfl := Finset.mem_singleton.1 ha
        exact h2
  rw [czOp_eq_diagonal, diagonal_apply, QCertBench.CZCNOTPAT.czMat, diagonal_apply]
  by_cases h : x = y
  · subst h
    simp
  · have h' := mt hxy.2 h
    simp only [h, h', ↓reduceIte]

theorem jgMat_J (α : ℝ) : jgMat 1 (.J α) = op1 (jMat α) :=
  rfl

theorem jgMat_CZ : jgMat 2 .CZ = czOp :=
  rfl

/-- **Lemma 2's hypotheses hold together** for all angles `β, γ, δ` (with `α = 0`). -/
theorem lemma2_hypotheses (β γ δ : ℝ) :
    jMat 0 * jMat β * jMat γ * jMat δ ∈ unitaryGroup (Fin 2) ℂ ∧
      jMat 0 * jMat β * jMat γ * jMat δ =
        Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • (jMat 0 * jMat β * jMat γ * jMat δ) := by
  refine ⟨?_, by simp⟩
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (jMat_mem_unitaryGroup 0)
    (jMat_mem_unitaryGroup β)) (jMat_mem_unitaryGroup γ)) (jMat_mem_unitaryGroup δ)

/-- **Theorem 1's hypotheses hold** for every `n ≥ 1` (the identity is unitary). -/
theorem theorem1_hypotheses (n : ℕ) : (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ :=
  one_mem _

/-- **The generator `J(α)` is realized by the pattern `𝔍(α)`**: item JGADGET's claim, reused by
name (R9). -/
theorem generator_J : QCertBench.JGADGET.JRealizes.{0} :=
  QCertBench.JGADGET.jRealizes

end

end QCertBench.JUNIV
