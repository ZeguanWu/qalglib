import QCertBench.INTPICSIM.Statement
import QCertBench.DYSONSIM.Sanity
import QCertBench.CIRCUIT.Gates

/-!
# INTPICSIM: sanity checks

These are not part of the proof.

* `hypotheses_hold`: for all `a, s, M, L`, `α_A ≥ 0`, `α_B > 0`, `t` and `ε`, with `M` above `mLower`,
  the pair `A = 0`, `B = α_B𝟙` with the oracles `HAM-T = 𝟙` and `e^{−iAτ} = 𝟙` satisfies every
  hypothesis of `Lemma6` on `A`, `B` and the oracles; and such an `M > 0` exists (`exists_M`).
* `zero_A`: **`A = 0` is item DYSONSIM's setting.** `H_I ≡ B`, the box `e^{−iAτ}` is `𝟙`, the target is
  `e^{−iBt}`, and a `HAM-T` for `H_I` on `[0, τ]` is a DYSONSIM `HAM-T` for the constant `B`.
* `zero_B`: **`B = 0`.** `H_I ≡ 0`, the target is `e^{−iAt}`, and `X` on the first ancilla is a `HAM-T`
  (its block is `0`), so the hypotheses hold with a nontrivial oracle.
-/

namespace QCertBench.INTPICSIM.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.INTPIC (interactionH schr)
open QCertBench.DYSONSIM (IsHamT)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {s : ℕ}

/-- `H_I = B` when `A = 0`. -/
lemma interactionH_zero_left (B : Op s) : interactionH (0 : Op s) B = fun _ => B := by
  funext u
  simp [interactionH, schr]

/-- `e^{−i·0·τ} = 𝟙`. -/
lemma schr_zero (τ : ℝ) : schr (0 : Op s) τ = 1 := by
  simp [schr]

/-- `H_I = 0` when `B = 0`. -/
lemma interactionH_zero_right (A : Op s) : interactionH A (0 : Op s) = fun _ => 0 := by
  funext u
  simp [interactionH]

/-- `H ≡ α𝟙` has the `HAM-T` `O = 𝟙`, with any number of ancillas. -/
lemma isHamT_one (a d M : ℕ) {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    IsHamT (a := a) (d := d) (s := s) M α τ (fun _ => (α : ℂ) • (1 : Op s)) 1 := by
  refine ⟨one_mem _, fun x _ ψ => ?_⟩
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  rw [block_one, smul_smul, inv_mul_cancel₀ hα', one_smul, act_one, act_one]
  rfl

/-- **All hypotheses of `Lemma6` on `A`, `B` and the oracles hold together**: `A = 0`, `B = α_B𝟙`,
`HAM-T = 𝟙` and `e^{−iAτ} = 𝟙`, for every `a, s, M, L, α_A ≥ 0, α_B > 0, t, ε` with `M` above `mLower`. -/
theorem hypotheses_hold (a M L : ℕ) {αA αB t ε : ℝ} (hαA : 0 ≤ αA) (hαB : 0 < αB)
    (hM : mLower αA αB (t / L) ε L ≤ M) :
    (0 : Op s).IsHermitian ∧ ((αB : ℂ) • (1 : Op s)).IsHermitian ∧ ‖(0 : Op s)‖ ≤ αA ∧
      ‖(αB : ℂ) • (1 : Op s)‖ ≤ αB ∧ mLower αA αB (t / L) ε L ≤ M ∧
      IsHamT (a := a) (d := Nat.clog 2 M) M αB (t / L) (interactionH (0 : Op s) ((αB : ℂ) • 1)) 1 ∧
      (1 : Op s) = schr (0 : Op s) (t / L) := by
  refine ⟨isHermitian_zero, ?_, by simpa using hαA, (DYSONSIM.Sanity.norm_const s hαB.le).le, hM, ?_,
    (schr_zero _).symm⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
    simp
  · rw [interactionH_zero_left]
    exact isHamT_one a _ M hαB _

/-- An admissible `M > 0` exists for all parameters. -/
theorem exists_M (αA αB τ ε : ℝ) (L : ℕ) : ∃ M : ℕ, 0 < M ∧ mLower αA αB τ ε L ≤ M :=
  ⟨⌈mLower αA αB τ ε L⌉₊ + 1, Nat.succ_pos _, by
    refine (Nat.le_ceil _).trans ?_
    push_cast
    linarith⟩

/-- **`A = 0` reduces to item DYSONSIM's setting**: `H_I` is the constant `B`, the box `e^{−iAτ}` is `𝟙`,
the target is `e^{−iBt}`, and Lemma 6's `HAM-T` hypothesis is DYSONSIM's for the constant `B`. -/
theorem zero_A (a d M : ℕ) (B : Op s) (αB τ t : ℝ) (O : Op (a + (d + s))) :
    interactionH (0 : Op s) B = (fun _ => B) ∧ schr (0 : Op s) τ = 1 ∧ schr (0 + B) t = schr B t ∧
      (IsHamT M αB τ (interactionH (0 : Op s) B) O ↔ IsHamT M αB τ (fun _ => B) O) := by
  refine ⟨interactionH_zero_left B, schr_zero τ, by rw [zero_add], ?_⟩
  rw [interactionH_zero_left]

/-- The first wire of an `(a + 1) + m`-qubit register. -/
def firstWire (a m : ℕ) : Fin 1 ↪ Fin (a + 1 + m) :=
  ⟨fun _ => ⟨0, by omega⟩, fun x y _ => Subsingleton.elim x y⟩

/-- `X` on the first ancilla has the zero block. -/
lemma block_X_first (a m : ℕ) : block (embed (firstWire a m) (Gate.X.mat)) = 0 := by
  ext x y
  rw [block_apply, embed_apply]
  split_ifs
  · have hx : (Fin.append (0 : Qubits (a + 1)) x ∘ firstWire a m) = fun _ => 0 := by
      funext j
      simp [firstWire, Fin.append, Fin.addCases]
    have hy : (Fin.append (0 : Qubits (a + 1)) y ∘ firstWire a m) = fun _ => 0 := by
      funext j
      simp [firstWire, Fin.append, Fin.addCases]
    rw [hx, hy]
    simp [Gate.mat, op1, pauliXMat]
  · rfl

/-- **`B = 0`**: `H_I ≡ 0`, the target is `e^{−iAt}`, and `X` on the first ancilla is a `HAM-T` for
`H_I ≡ 0`. -/
theorem zero_B (a d M : ℕ) (A : Op s) (αB τ t : ℝ) :
    interactionH A (0 : Op s) = (fun _ => 0) ∧ schr (A + 0) t = schr A t ∧
      IsHamT (a := a + 1) (d := d) (s := s) M αB τ (interactionH A 0)
        (embed (firstWire a (d + s)) Gate.X.mat) := by
  refine ⟨interactionH_zero_right A, by rw [add_zero], ?_, fun x _ ψ => ?_⟩
  · exact embed_mem_unitaryGroup _ (gate_mat_mem_unitaryGroup_and_adjoint Gate.X).1
  · rw [block_X_first, interactionH_zero_right, smul_zero, act_zero, act_zero]
    ext z
    simp [tensor_apply]

end

end QCertBench.INTPICSIM.Sanity
