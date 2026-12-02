import QCertBench.PATCOMPOSE.Statement
import QCertBench.PATTERNSEM.Steps
import QCertBench.PATTERNSEM.Valid

/-!
# PATCOMPOSE: sanity checks (not part of the proof)

* The hypotheses of the claims hold together, on DKP07's pattern `𝓗` (§3.3, pp. 11–12:
  `X_2^{s_1} M_1^0 E_12` on `V = {1, 2}`, `I = {1}`, `O = {2}`, qubit `2` prepared at the start)
  and its copy renamed along `n ↦ n + 1` (DKP07 p. 8: "by renaming the pattern qubits, one can
  always make them composable"). The second pattern prepares its qubit `3` at the start, so the
  composite exercises the preparations that the proof commutes past `𝒫₁` (DKP07 p. 12, step 1)).
* The composite of the example is itself valid (the preservation of definiteness is not claimed in
  general, MC-3).
* `compose` concatenates in DKP07's printed order: the printed sequence of `𝒫₂𝒫₁` is that of `𝒫₂`
  followed by that of `𝒫₁` (block `pattern`'s `ofPrinted`).
* The tensor product of `𝓗` with a disjoint copy, and `castOp` on a set and itself is the identity.
-/

namespace QCertBench.PATCOMPOSE.Sanity

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.PATCOMPOSE
open Cmd Signal

noncomputable section

lemma one_ne_two : (1 : ℕ) ≠ 2 := by decide

/-- **DKP07's pattern `𝓗`** (§3.3, pp. 11–12: `X_2^{s_1} M_1^0 E_12`, which realizes the Hadamard
operator), on `V = {1, 2}`, `I = {1}`, `O = {2}`, with qubit `2` prepared at the start (no `N`
command, as DKP07 prints it); the commands in run order. -/
abbrev hPat : Pattern ℕ :=
  ⟨{1, 2}, {1}, {2}, [E 1 2 one_ne_two, M 1 .XY 0 zero zero, X 2 (out 1)]⟩

/-- `n ↦ n + 1`. -/
def succEmb : ℕ ↪ ℕ :=
  ⟨Nat.succ, Nat.succ_injective⟩

lemma one_ne_two' : (2 : ℕ) ≠ 3 := by decide

/-- The renamed copy of `𝓗` on `V = {2, 3}`, `I = {2}`, `O = {3}`. -/
lemma rename_hPat :
    rename succEmb hPat =
      ⟨{2, 3}, {2}, {3}, [E 2 3 one_ne_two', M 2 .XY 0 ⟨0, ∅⟩ ⟨0, ∅⟩, X 3 ⟨0, {2}⟩]⟩ := by
  simp [rename, renameCmd, renameSignal, succEmb, Signal.zero, Signal.out]

/-- **The hypotheses hold together**: `𝓗` and its renamed copy are valid and composable
(`{1, 2} ∩ {2, 3} = {2} = O₁ = I₂`), and the second one prepares its qubit `3` at the start. -/
theorem hypotheses_hold :
    hPat.Valid ∧ (rename succEmb hPat).Valid ∧ Composable hPat (rename succEmb hPat) ∧
      (rename succEmb hPat).implicitPrep = {3} := by
  rw [rename_hPat]
  decide

/-- The composite `𝓗'𝓗` (on `V = {1, 2, 3}`, `I = {1}`, `O = {3}`) is itself valid; it prepares
qubits `2` and `3` at the start. -/
theorem composite_valid :
    (compose (rename succEmb hPat) hPat).Valid ∧
      (compose (rename succEmb hPat) hPat).implicitPrep = {2, 3} := by
  rw [rename_hPat]
  decide

/-- **The concatenation order** (DKP07 Definition 2 and §2.2's printed order `A_n ⋯ A_1`): the
composite of patterns given by their printed sequences is given by the printed sequence of `𝒫₂`
followed by that of `𝒫₁`. -/
theorem compose_ofPrinted {Q : Type*} [DecidableEq Q] (V₁ I₁ O₁ V₂ I₂ O₂ : Finset Q)
    (l₁ l₂ : List (Cmd Q)) :
    compose (Pattern.ofPrinted V₂ I₂ O₂ l₂) (Pattern.ofPrinted V₁ I₁ O₁ l₁) =
      Pattern.ofPrinted (V₁ ∪ V₂) I₁ O₂ (l₂ ++ l₁) := by
  simp [compose, Pattern.ofPrinted, List.reverse_append]

/-- `n ↦ n + 10`. -/
def addTen : ℕ ↪ ℕ :=
  ⟨(· + 10), add_left_injective 10⟩

/-- **The tensor product** of `𝓗` with a copy on `{11, 12}`: the spaces are disjoint, and the
inputs, outputs and spaces are the unions. -/
theorem tensor_example :
    Tensorable hPat (rename addTen hPat) ∧
      (tensor hPat (rename addTen hPat)).V = {1, 2, 11, 12} ∧
      (tensor hPat (rename addTen hPat)).I = {1, 11} ∧
      (tensor hPat (rename addTen hPat)).O = {2, 12} := by
  simp only [Tensorable, tensor, rename, addTen]
  decide

/-- **`castOp` on a set and itself is the identity** (`castReg S S` is the identity, item
`PATTERNSEM`). -/
theorem castOp_self {Q : Type*} [DecidableEq Q] (S : Finset Q)
    (ρ : Matrix (VQubits {a // a ∈ S}) (VQubits {a // a ∈ S}) ℂ) : castOp S S ρ = ρ := by
  have h : linMat (castReg S S) = 1 := by
    ext y x
    rw [linMat, of_apply, castReg_self, vket_apply, one_apply]
  rw [castOp, h, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

end

end QCertBench.PATCOMPOSE.Sanity
