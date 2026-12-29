import QAlgLib.GKWCOUNT.Statement
import QAlgLib.PAULI.Theorem1

/-!
# GKWCOUNT, part 1: sanity checks of the statement

* `factA6_hyps`: for every `k`, the hypotheses of `FactA6` hold together (the identity).
* `blockLast_zero`, `blockLast_one`: `blockLast C₀ C₁` acts as `C₀` when the last qubit is `|0⟩`
  and as `C₁` when it is `|1⟩`, so it is the printed `C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|`.
* `zLast_tensor`: `zLast k` is `I` on the first `k` wires and `Z` on the last one.
* `lemmaA5_hyps`: for every `n` and `m` and a non-empty index set, the hypotheses of `LemmaA5`
  hold together.
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open scoped Kronecker

noncomputable section

/-- The hypotheses of `FactA6` hold together for every `k`: the identity is Clifford and commutes
with `Z` on the last qubit. -/
theorem factA6_hyps (k : ℕ) : (1 : UOp (k + 1)) ∈ cliffordGroup (k + 1) ∧
    ((1 : UOp (k + 1)) : Op (k + 1)) * zLast k = zLast k * ((1 : UOp (k + 1)) : Op (k + 1)) :=
  ⟨one_mem _, by rw [coe_uOne, Matrix.one_mul, Matrix.mul_one]⟩

lemma tensor_zero_right {k l : ℕ} (u : State k) : tensor u (0 : State l) = 0 := by
  ext z
  rw [tensor_apply]
  simp

lemma blockLast_act {k : ℕ} (C₀ C₁ : Op k) (u : State k) (b : Fin 2) :
    act (blockLast C₀ C₁) (tensor u (ket ![b])) =
      tensor (act C₀ u) (act (proj ![0]) (ket ![b])) +
        tensor (act C₁ u) (act (proj ![1]) (ket ![b])) := by
  have h : blockLast C₀ C₁ = reindex (Fin.appendEquiv k 1) (Fin.appendEquiv k 1) (C₀ ⊗ₖ proj ![0]) +
      reindex (Fin.appendEquiv k 1) (Fin.appendEquiv k 1) (C₁ ⊗ₖ proj ![1]) := by
    ext x y
    rfl
  rw [h, act_add, _root_.add_apply, act_reindex_kronecker, act_reindex_kronecker]

/-- `blockLast C₀ C₁` acts as `C₀` on states whose last qubit is `|0⟩`. -/
theorem blockLast_zero {k : ℕ} (C₀ C₁ : Op k) (u : State k) :
    act (blockLast C₀ C₁) (tensor u (ket ![0])) = tensor (act C₀ u) (ket ![0]) := by
  rw [blockLast_act, act_proj_ket, act_proj_ket, ite_eq_left rfl, ite_eq_right vec1_zero_ne_one,
    tensor_zero_right, add_zero]

/-- `blockLast C₀ C₁` acts as `C₁` on states whose last qubit is `|1⟩`. -/
theorem blockLast_one {k : ℕ} (C₀ C₁ : Op k) (u : State k) :
    act (blockLast C₀ C₁) (tensor u (ket ![1])) = tensor (act C₁ u) (ket ![1]) := by
  rw [blockLast_act, act_proj_ket, act_proj_ket, ite_eq_right vec1_zero_ne_one.symm, ite_eq_left rfl,
    tensor_zero_right, zero_add]

/-- `zLast k` is the string `I^{⊗k} ⊗ Z`. -/
theorem zLast_tensor (k : ℕ) :
    zLast k = pauliString (Fin.append (fun _ : Fin k => (0 : Fin 4)) ![3]) := by
  rw [zLast]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Function.update_self, show Fin.last k = Fin.natAdd k (0 : Fin 1) from rfl,
      Fin.append_right]
    rfl
  · rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne,
      show Fin.castSucc i = Fin.castAdd 1 i from rfl, Fin.append_left]

/-- The hypotheses of `LemmaA5` hold together for every `n` and `m`, with a non-empty index set:
`φ = ψ = |0ⁿ⟩` and `C' = I`. -/
theorem lemmaA5_hyps (n m : ℕ) :
    ∃ (φ ψ : Unit → State n) (C' : UOp (n + m)), C' ∈ cliffordGroup (n + m) ∧
      (∀ i, ‖φ i‖ = 1) ∧ (∀ i, ‖ψ i‖ = 1) ∧
      ∀ i, tensor (ψ i) (ketZero m) = act (C' : Op (n + m)) (tensor (φ i) (ketZero m)) :=
  ⟨fun _ => ketZero n, fun _ => ketZero n, 1, one_mem _, fun _ => ketZero_norm n,
    fun _ => ketZero_norm n, fun _ => by rw [coe_uOne, act_one_apply]⟩

end

end QAlgLib.GKWCOUNT
