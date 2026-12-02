import QCertBench.PATTERN.Statement

/-!
# PATTERN: sanity checks

Direct computations, not part of the proof. They show that the definitions accept the source's
patterns, reject a pattern that breaks (D1), and that the run of a pattern can be written on block
`vreg`'s registers of the live sets (the form block `patternsem` will use).

* The printed patterns of DKP07 on the qubits `{1, 2} ⊆ ℕ`: `𝓗 = X_2^{s_1} M_1^0 E_12 N_2` (p. 7),
  the J(α) gadget `X_2^{s_1} M_1^{-α} E_12` as printed in Eq. (7) (qubit 2 prepared at the start)
  and with its preparation `N_2` written, `∧𝓩 = E_12` with `I = O = {1, 2}` (Eq. (8)), and DK06's
  `X_1^{s_2} M_2^0 E_12 N_2^0` with `I = O = {1}` (p. 2). All are valid; those that write every
  preparation are runnable; Eq. (7) as printed is not runnable (its preparation is not written).
* The live sets of the J(α) gadget: `{1}`, `{1, 2}`, `{1, 2}`, `{2}`, `{2}`.
* The empty pattern on any `V = I = O` is valid and runnable.
* A pattern that corrects a measured qubit breaks (D1); one that measures an input twice breaks
  (D1) too.
* Issue PATTERN-1: `N_2 N_2` with `V = O = {2}` satisfies (D0)–(D3) and (R0)–(R2) but not `PrepFresh`.
* The forms of `patternsem`: one step of a run from the register of the live set `S` to that of
  `S'` for each command, through `addQubitEquiv`, `braR`, `place` and `onSite`.
-/

namespace QCertBench.PATTERN

open QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG

universe u

noncomputable section

open Cmd Signal

/-! ## The printed patterns of DKP07 and DK06 -/

/-- DKP07 p. 7: `𝓗 := ({1, 2}, {1}, {2}, X_2^{s_1} M_1^0 E_12 N_2)`, which realizes `H`. -/
def hPat : Pattern ℕ :=
  Pattern.ofPrinted {1, 2} {1} {2} [X 2 (out 1), M 1 .XY 0 zero zero, E 1 2 (by decide), N 2]

/-- DKP07 Eq. (7), as printed: `𝔍(α) := X_2^{s_1} M_1^{-α} E_12` on `V = {1, 2}`, `I = {1}`,
`O = {2}`, with qubit 2 prepared at the start. -/
def jPrinted (α : ℝ) : Pattern ℕ :=
  Pattern.ofPrinted {1, 2} {1} {2} [X 2 (out 1), M 1 .XY (-α) zero zero, E 1 2 (by decide)]

/-- The J(α) gadget with its preparation written: `X_2^{s_1} M_1^{-α} E_12 N_2`. -/
def jPat (α : ℝ) : Pattern ℕ :=
  Pattern.ofPrinted {1, 2} {1} {2} [X 2 (out 1), M 1 .XY (-α) zero zero, E 1 2 (by decide), N 2]

/-- DKP07 Eq. (8): `∧𝓩 := E_12` with `I = O = {1, 2}`. -/
def czPat : Pattern ℕ :=
  Pattern.ofPrinted {1, 2} {1, 2} {1, 2} [E 1 2 (by decide)]

/-- DK06 p. 2: `X_1^{s_2} M_2^0 E_12 N_2^0` with `V = {1, 2}`, `I = O = {1}`. -/
def dkPat : Pattern ℕ :=
  Pattern.ofPrinted {1, 2} {1} {1} [X 1 (out 2), M 2 .XY 0 zero zero, E 1 2 (by decide), N 2]

example : hPat.Valid ∧ hPat.Runnable := by decide

example : czPat.Valid ∧ czPat.Runnable := by decide

example : dkPat.Valid ∧ dkPat.Runnable := by decide

/-- The J(α) gadget with `N_2` written is valid and runnable, for every angle (the angle does not
enter definiteness). -/
lemma jPat_valid (α : ℝ) : (jPat α).Valid ∧ (jPat α).Runnable :=
  of_decide_eq_true (by rfl)

/-- Eq. (7) as printed is valid, with qubit 2 prepared at the start, and not runnable. -/
lemma jPrinted_valid (α : ℝ) :
    (jPrinted α).Valid ∧ (jPrinted α).implicitPrep = {2} ∧ ¬ (jPrinted α).Runnable :=
  of_decide_eq_true (by rfl)

/-- The live sets of the J(α) gadget `[N_2, E_12, M_1^{-α}, X_2^{s_1}]`: `{1}`, `{1, 2}`, `{1, 2}`,
`{2}`, `{2}`. -/
lemma jPat_live (α : ℝ) :
    (jPat α).live 0 = {1} ∧ (jPat α).live 1 = {1, 2} ∧ (jPat α).live 2 = {1, 2} ∧
      (jPat α).live 3 = {2} ∧ (jPat α).live 4 = {2} :=
  of_decide_eq_true (by rfl)

/-- The printed Eq. (7) starts with qubit 2 already there: live sets `{1, 2}`, `{1, 2}`, `{2}`,
`{2}`. -/
lemma jPrinted_live (α : ℝ) :
    (jPrinted α).live 0 = {1, 2} ∧ (jPrinted α).live 1 = {1, 2} ∧ (jPrinted α).live 2 = {2} ∧
      (jPrinted α).live 3 = {2} :=
  of_decide_eq_true (by rfl)

/-! ## The empty pattern -/

/-- The empty pattern on `V = I = O = S` is valid and runnable. -/
lemma empty_valid {Q : Type*} [DecidableEq Q] (S : Finset Q) :
    (⟨S, S, S, []⟩ : Pattern Q).Valid ∧ (⟨S, S, S, []⟩ : Pattern Q).Runnable := by
  refine ⟨⟨⟨subset_rfl, subset_rfl, by simp⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [Pattern.D0, Pattern.D1, Pattern.D2, Pattern.D3, Pattern.PrepFresh, Pattern.R0,
      Pattern.R1, Pattern.R2, measuredIn, preparedIn]

example : (⟨∅, ∅, ∅, []⟩ : Pattern ℕ).Valid := by decide

/-! ## Patterns that are not definite -/

/-- `X_1^0 M_1^0 E_12 N_2` (`V = {1, 2}`, `I = {1}`, `O = {2}`): the correction acts on qubit 1
after it is measured, so (D1) fails, and the pattern is neither definite nor runnable. -/
def badPat : Pattern ℕ :=
  Pattern.ofPrinted {1, 2} {1} {2} [X 1 zero, M 1 .XY 0 zero zero, E 1 2 (by decide), N 2]

example : ¬ badPat.D1 ∧ ¬ badPat.Definite ∧ ¬ badPat.Runnable ∧ badPat.D0 ∧ badPat.D2 ∧ badPat.D3 :=
  by decide

/-- `M_1^0 M_1^0` with `V = I = {1}`, `O = ∅`: the second measurement acts on a measured qubit. -/
example :
    ¬ (Pattern.ofPrinted {1} {1} ∅ [M 1 .XY 0 zero zero, M 1 .XY 0 zero zero] : Pattern ℕ).D1 := by
  decide

/-- A correction that depends on an outcome not yet measured breaks (D0):
`M_1^0 X_2^{s_1} E_12 N_2`. -/
example :
    ¬ (Pattern.ofPrinted {1, 2} {1} {2}
      [M 1 .XY 0 zero zero, X 2 (out 1), E 1 2 (by decide), N 2] : Pattern ℕ).D0 := by
  decide

/-- An entanglement before the preparation breaks (D2): `N_2 E_12` (`E_12` first), `I = {1}`. -/
example : ¬ (Pattern.ofPrinted {1, 2} {1} {1, 2} [N 2, E 1 2 (by decide)] : Pattern ℕ).D2 := by
  decide

/-- Issue PATTERN-1: `N_2 N_2` with `V = O = {2}`, `I = ∅` satisfies (D0)–(D3) and DK06's
(R0)–(R2) as printed, but prepares qubit 2 twice. -/
example :
    (Pattern.ofPrinted {2} ∅ {2} [N 2, N 2] : Pattern ℕ).Definite ∧
      (Pattern.ofPrinted {2} ∅ {2} [N 2, N 2] : Pattern ℕ).Runnable ∧
      ¬ (Pattern.ofPrinted {2} ∅ {2} [N 2, N 2] : Pattern ℕ).PrepFresh := by
  decide

/-! ## The forms of block `patternsem`: one step of a run on the live registers -/

section Forms

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **One step of a run** (DKP07 §3.1) from the register of the live set `S` to that of `S'`, for a
command with `LiveStep c S S'` and the outcomes `σ`: `N_i` tensors in `|+⟩ = |+_0⟩` through
`addQubitEquiv` (`i ∉ S`, `S' = insert i S`); a measurement applies the bra `⟨σ_i|` of the basis
at the dependent angle (`(X, Y)` plane; the other planes' bases are block `opengraph`'s) and
removes its qubit through `addQubitEquiv` read backwards (`S' = S.erase i`); `E_ij` applies
CIRCUIT's `CZ` (`ctrl (phase π)`) on the live qubits `i, j` with `sitePair`; `X_i^s`, `Z_i^s`
apply `X^{s_σ}`, `Z^{s_σ}` with `onSite`. Only the types matter here: block `patternsem` defines the
run. -/
def stepForm (σ : Q → Fin 2) :
    (c : Cmd Q) → (S S' : Finset Q) → c.LiveStep S S' → VState {a // a ∈ S} → VState {a // a ∈ S'}
  | .N _, _, _, h, q => relabel (addQubitEquiv h.1 h.2) (vtensor q (ketPM 0 0))
  | .M i _ α s t, S, S', h, q =>
      braR (ketPM (depAngle α (s.eval σ) (t.eval σ)) (σ i))
        (relabel (addQubitEquiv (S := S') (T := S) (i := i)
          (by rw [h.2]; exact Finset.notMem_erase i S)
          (by rw [h.2]; exact (Finset.insert_erase h.1).symm)).symm q)
  | .E i j hij, S, S', h, q => by
      rw [h.2.2]
      exact vact (place (sitePair ⟨i, h.1⟩ ⟨j, h.2.1⟩ fun e => hij (congrArg Subtype.val e))
        (Gate.ctrl (Gate.phase Real.pi)).mat) q
  | .X i s, S, S', h, q => by
      rw [h.2]
      exact vact (onSite ⟨i, h.1⟩ (pauliXMat ^ (s.eval σ : ℕ))) q
  | .Z i s, S, S', h, q => by
      rw [h.2]
      exact vact (onSite ⟨i, h.1⟩ (pauliZMat ^ (s.eval σ : ℕ))) q

end Forms

/-- Along a valid pattern on a finite type of qubit names, the command at each position has the
step form between the live sets before and after it (given the claim `LiveSets`, which step 3
proves). -/
def runStep {Q : Type u} [Fintype Q] [DecidableEq Q] (hL : LiveSets.{u}) (P : Pattern Q)
    (hP : P.Valid) (σ : Q → Fin 2) (k : ℕ) (hk : k < P.cmds.length) :
    VState {a // a ∈ P.live k} → VState {a // a ∈ P.live (k + 1)} :=
  stepForm σ P.cmds[k] _ _ (((hL Q P).2.2 hP).2.2 k hk)

/-- The J(α) gadget on the qubit names `Fin 3` (qubits `1, 2`), where block `vreg`'s registers
exist: valid, with the live sets `{1}`, `{1, 2}`, `{1, 2}`, `{2}`, `{2}`. -/
def jPatFin (α : ℝ) : Pattern (Fin 3) :=
  Pattern.ofPrinted {1, 2} {1} {2} [X 2 (out 1), M 1 .XY (-α) zero zero, E 1 2 (by decide), N 2]

lemma jPatFin_valid (α : ℝ) :
    (jPatFin α).Valid ∧ (jPatFin α).live 0 = {1} ∧ (jPatFin α).live 2 = {1, 2} ∧
      (jPatFin α).live 4 = {2} :=
  of_decide_eq_true (by rfl)

/-- The measurement step of the J(α) gadget, from the register of `{1, 2}` to that of `{2}`. -/
example (hL : LiveSets.{0}) (α : ℝ) (σ : Fin 3 → Fin 2) :
    VState {a // a ∈ (jPatFin α).live 2} → VState {a // a ∈ (jPatFin α).live 3} :=
  runStep hL (jPatFin α) (jPatFin_valid α).1 σ 2 (by simp [jPatFin, Pattern.ofPrinted])

end

end QCertBench.PATTERN
