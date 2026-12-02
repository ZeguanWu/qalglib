import QCertBench.ENTWIDTH.Defs

/-!
# ENTWIDTH: the statement (VDMB07 Eq. (15), Theorem 3 with its proof's steps)

Item `ENTWIDTH` (`items/ENTWIDTH/ITEM.md`), library block `entwidth`. The definitions are in
`QCertBench.ENTWIDTH.Defs`; the LOCC model, `≥_LOCC` and type II monotones are item UNIVRESOURCE's.

* `Eq15` (VDMB07 Eq. (15), p. 23): `χ_wd(|ψ⟩) ≥ E_wd(|ψ⟩)` for every state, from Eq. (14).
* `Step19` (the step (19) of Theorem 3's proof, used there without statement; issue MBR-2): the entropy across any cut
  does not increase under deterministic LOCC among single-qubit parties.
* `SameSize` (Eqs. (16)–(21)): if `|φ⟩` can be converted into `|φ′⟩` by deterministic LOCC (same qubits), then
  `E_wd(|φ⟩) ≥ E_wd(|φ′⟩)`.
* `PadZero` (pp. 23–24): `E_wd(|ψ⟩|0⟩) = E_wd(|ψ⟩)`.
* `Theorem3` (VDMB07 Theorem 3, p. 23): `E_wd` is a type II monotone (item UNIVRESOURCE's (P1)).

Not claimed (`ITEM.md`): that `χ_wd` is a type II monotone ("an argument similar to the proof of theorem 3 can be
used", p. 24; rule 5); Theorem 4 (SLOCC monotonicity of `χ_wd`, without proof); that `E_wd` is not a type I monotone
(the W-state remark, p. 24); Theorem 5 and `E*_wd = χ*_wd = ∞` (item EWUNBOUNDED); that the Schmidt rank does
not increase under LOCC (no written proof here uses it).
-/

namespace QCertBench.ENTWIDTH

open QCertBench.CIRCUIT QCertBench.VREG

/-- **VDMB07 Eq. (15)** (p. 23), from Eq. (14) `log₂ χ_{A,B}(|ψ⟩) ≥ E_{A,B}(|ψ⟩)`: `χ_wd(|ψ⟩) ≥ E_wd(|ψ⟩)` for every
state `|ψ⟩` on any finite set of qubits. -/
def Eq15 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ψ : VState V), ‖ψ‖ = 1 → entWidth ψ ≤ chiWidth ψ

/-- **The step (19)** of VDMB07 Theorem 3's proof (used there without statement): if the state `|φ⟩` can be converted
into the state `|φ′⟩` by deterministic LOCC (item UNIVRESOURCE's model, every qubit a party), then
`E_{A,B}(|φ⟩) ≥ E_{A,B}(|φ′⟩)` for every bipartition `(A, B)` of the qubits. -/
def Step19 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Finset V) (φ φ' : VState V), ‖φ‖ = 1 → ‖φ'‖ = 1 →
    UNIVRESOURCE.LOCCTransforms φ φ' → cutEntropy A φ' ≤ cutEntropy A φ

/-- **VDMB07 Eqs. (16)–(21)** (p. 23): if the state `|φ⟩` is (deterministically) convertible by LOCC into the state
`|φ′⟩` on the same qubits, then `E_wd(|φ⟩) ≥ E_wd(|φ′⟩)`. -/
def SameSize : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (φ φ' : VState V), ‖φ‖ = 1 → ‖φ'‖ = 1 →
    UNIVRESOURCE.LOCCTransforms φ φ' → entWidth φ' ≤ entWidth φ

/-- **VDMB07 pp. 23–24**: appending a qubit in `|0⟩` does not change the entropic entanglement width,
`E_wd(|ψ⟩|0⟩) = E_wd(|ψ⟩)`, for every `N`-qubit state `|ψ⟩` (the new qubit is qubit `N + 1`, item UNIVRESOURCE's
`pad` along `Fin.castSuccEmb`). -/
def PadZero : Prop :=
  ∀ (N : ℕ) (ψ : State N), 1 ≤ N → ‖ψ‖ = 1 →
    ewd (N + 1) (UNIVRESOURCE.pad Fin.castSuccEmb ψ) = ewd N ψ

/-- **VDMB07 Theorem 3** (p. 23): the entropic entanglement width is a type II monotone: `E_wd(|ψ⟩) ≥ E_wd(|ψ′⟩)`
whenever `|ψ⟩ ≥_LOCC |ψ′⟩` (item UNIVRESOURCE's (P1), for every `N`-qubit `|ψ⟩` and `n`-qubit `|ψ′⟩`). -/
def Theorem3 : Prop :=
  UNIVRESOURCE.IsTypeII ewd

/-- **The statement of item `ENTWIDTH`.** -/
def Statement : Prop :=
  Eq15 ∧ Step19 ∧ SameSize ∧ PadZero ∧ Theorem3

end QCertBench.ENTWIDTH
