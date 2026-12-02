import QCertBench.JUNIV.Calc
import QCertBench.EXACTUNIV.Fib

/-!
# JUNIV: Lemmas 1 and 2

* `lemma1` (DKP05 Lemma 1): item EXACTUNIV's Z–X–Z decomposition with Eqs. (5) and (3), as the
  source's proof.
* `exists_jword`: every one-qubit unitary is exactly a product of `J`'s (Lemma 1 and
  `phase_scalar`; reading choice R7).
* `lemma2` (DKP05 Lemma 2): both sides are written in item EXACTUNIV's `fib` form on wire `1`
  (qubit 2), with `J_1^0 J_1^{α'} = P_1(α')` a diagonal on wire `0`. For the control in `|0⟩` the
  product is `chain_zero` (`ABC = I`); in `|1⟩` it is `e^{iα'}` times `chain_one` (`AXBXC`), which is
  `U`.
-/

namespace QCertBench.JUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.JGADGET
open QCertBench.EXACTUNIV (ph ph_add ph_congr otherAxes fib fib_mul fib_congr embed_w1
  embed_w1_phase w1 w2 embed_w2_controlled diagonal_mul_fib)

noncomputable section

/-! ## Lemma 1 -/

/-- **DKP05 Lemma 1.** -/
theorem lemma1 : Lemma1 := by
  intro U hU
  obtain ⟨⟨α, β, γ, δ, h⟩, -⟩ := otherAxes U hU
  refine ⟨α - (β + γ + δ) / 2, β, γ, δ, ?_⟩
  rw [h, rzMat_eq_jMat, rxMat_eq_jMat, rzMat_eq_jMat]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
  rw [j00_ctx]
  congr 1
  simp only [ph, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every one-qubit unitary is a product of eight `J`'s: `e^{iα} = (J(π)J(α))²` absorbs Lemma 1's
phase. -/
theorem exists_jword {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ L : List ℝ, U = (L.map jMat).prod := by
  obtain ⟨α, β, γ, δ, h⟩ := lemma1 U hU
  refine ⟨[Real.pi, α, Real.pi, α, 0, β, γ, δ], ?_⟩
  rw [h, show Complex.exp ((α : ℂ) * Complex.I) = ph α from rfl,
    ← Matrix.one_mul (jMat 0 * jMat β * jMat γ * jMat δ), ← Matrix.smul_mul, ← phase_scalar]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    Matrix.mul_assoc]

/-! ## Lemma 2 -/

theorem onWire2_eq (t : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onWire2 t A = fib t (fun _ => A) :=
  embed_w1 t A

theorem w2_zero_one : w2 (0 : Fin 2) 1 (by decide) = Function.Embedding.refl (Fin 2) := by
  ext i
  fin_cases i <;> rfl

/-- `∧A_12` in `fib` form: `A` on qubit 2 when qubit 1 is `|1⟩`. -/
theorem controlled_eq_fib (A : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled (op1 A) = fib (1 : Fin 2) (fun y => if y 0 = 1 then A else 1) := by
  rw [← embed_w2_controlled (show (0 : Fin 2) ≠ 1 by decide), w2_zero_one, embed_refl]

theorem czOp_eq_fib : czOp = fib (1 : Fin 2) (fun y => if y 0 = 1 then pauliZMat else 1) :=
  controlled_eq_fib _

/-- `J_1^0 J_1^a = P_1(a)`, the diagonal `e^{ia}` on `y_1 = 1`. -/
theorem J1_mul_J1 (a : ℝ) :
    J1 0 * J1 a = diagonal fun y : Qubits 2 => if y 0 = 1 then ph a else 1 := by
  rw [show J1 0 * J1 a = embed (w1 (0 : Fin 2)) (op1 (jMat 0 * jMat a)) by
      rw [op1_mul, embed_mul]; rfl,
    ← phaseMat_eq_jMat_zero_mul, embed_w1_phase]

/-- **DKP05 Lemma 2.** -/
theorem lemma2 : Lemma2 := by
  intro U α β γ δ _ hU
  have hd : ∀ (y : Qubits 2) (b : Fin 2),
      (fun y : Qubits 2 => if y 0 = 1 then ph (α + (β + γ + δ) / 2) else 1)
          (Function.update y 1 b) =
        (fun y : Qubits 2 => if y 0 = 1 then ph (α + (β + γ + δ) / 2) else 1) y := by
    intro y b
    simp only [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  rw [J1_mul_J1]
  simp only [J2, onWire2_eq, czOp_eq_fib]
  rw [diagonal_mul_fib 1 _ hd]
  simp only [fib_mul]
  rw [controlled_eq_fib]
  apply fib_congr
  intro y _
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  rcases QCertBench.EXACTUNIV.fin2_cases (y 0) with h0 | h0
  · simp only [h0, h01, ↓reduceIte, one_smul, Matrix.mul_one]
    exact (chain_zero β γ δ).symm
  · simp only [h0, ↓reduceIte, Matrix.smul_mul]
    rw [chain_one, smul_smul, hU]
    congr 1
    rw [← ph_add]
    exact ph_congr (by ring)

end

end QCertBench.JUNIV
