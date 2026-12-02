import QCertBench.JGADGET.Model

/-!
# JGADGET: the `J(α)` gadget (statement)

Item `JGADGET` (`items/JGADGET/ITEM.md`), library block `jgadget`. The definitions are in
`QCertBench.JGADGET.Model`, whose header quotes the sources and lists the model. This file states;
it proves nothing. `QCertBench.JGADGET.Main` proves `statement : Statement`.

## What is claimed (reading choice R1)

* `JValid`: `𝔍(α)` (Eq. (7) as printed) and `𝓗` (p. 7) are patterns whose run is defined (item
  `PATTERN`'s `Valid`), for every angle and every two distinct qubits.
* `JBranchMaps` (DKP07 Proposition 8's proof, "we claim `𝔍(α)` … realize[s] `J(α)`", with footnote 4;
  block `jgadget`'s (T)): both branch maps of `𝔍(α)` are exactly `(1/√2) J(α)`, with no phase.
* `JRealizes`: `J(α)` is unitary, and `𝔍(α)` is strongly deterministic (exactly, DKP07
  Definition 6), deterministic, and realizes `ρ ↦ J(α) ρ J(α)†` (item `PATTERNSEM`'s `realize`).
* `HExample` (DKP07 §3.3, p. 12, "we have just proved `H = U_𝓗`"; p. 13, "`𝔍(0) = 𝓗`"): `𝔍(0)` and
  `𝓗` have the same run, both branch maps of `𝓗` are `(1/√2) H`, and `𝓗` is strongly deterministic
  and realizes `ρ ↦ HρH†`.
* `Footnote4` (DKP07 footnote 4, p. 13): `J(α) = H P(α)`; the measurement `M^{-α}` is `M^0` after
  `P(α)` (`⟨b_{-α}| = ⟨b_0| P(α)`); and `X_j^{s_i} M_i^{-α} E_ij = 𝓗 P(α)_i`, read on branch maps:
  each branch map of `𝔍(α)` is that of `𝓗` after `P(α)` on the input.

The general `α` is read as proved (R8, owner look): DKP07 computes `α = 0` (p. 12) and writes out in
footnote 4 the chain that reduces the general case to it. The other reading, "the general case
follows by the same kind of computation" as a claim without proof (rule 5), is recorded.

**Not claimed** (R11): DKP05 §2.1's identities for `J` (`H = J(0)`, `P(α) = J(0)J(α)`,
`X = J(π)J(0)`, `Z = J(0)J(π)`, `J(α)J(0)J(β) = J(α + β)`), which DKP05 asserts without proof (rule 5,
issue JGADGET-1; proved as helper lemmas outside this statement for item JUNIV); Proposition 8's
universality (cited to DKP05, block `juniv`); the pattern `∧𝒵` of Eq. (8) (not in the block; the
source's reason is "obvious"); BK09's surrounding text (cited).
-/

namespace QCertBench.JGADGET

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM

/-- **The patterns are valid**: `𝔍(α)` (Eq. (7) as printed) and `𝓗` (p. 7) are item `PATTERN`'s
`Valid` patterns (commands on `V`, definite, every preparation fresh), for all distinct qubits and
every angle. -/
def JValid.{u} : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (i j : Q) (h : i ≠ j) (α : ℝ),
    (jPattern i j h α).Valid ∧ (hPattern i j h).Valid

/-- **The branch maps of `𝔍(α)`** (DKP07 Proposition 8's proof and footnote 4; block `jgadget`):
both are exactly `(1/√2) J(α)`. -/
def JBranchMaps.{u} : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (i j : Q) (h : i ≠ j) (α : ℝ) (s : Outcomes (jPattern i j h α)),
    branchMat (jPattern i j h α) s = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • liftMat i j (jMat α)

/-- **`𝔍(α)` realizes the unitary `J(α)`** (DKP07 Proposition 8's proof; Definition 6): `J(α)` is
unitary, and `𝔍(α)` is strongly deterministic (exactly), deterministic, and realizes
`ρ ↦ J(α) ρ J(α)†`. -/
def JRealizes.{u} : Prop :=
  (∀ α : ℝ, jMat α ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    ∀ (Q : Type u) [DecidableEq Q] (i j : Q) (h : i ≠ j) (α : ℝ),
      StronglyDeterministic (jPattern i j h α) ∧ Deterministic (jPattern i j h α) ∧
        ∀ ρ : Matrix (VQubits {a // a ∈ ({i} : Finset Q)}) (VQubits {a // a ∈ ({i} : Finset Q)}) ℂ,
          realize (jPattern i j h α) ρ = liftMat i j (jMat α) * ρ * (liftMat i j (jMat α))ᴴ

/-- **`𝓗` realizes `H`** (DKP07 §3.3, p. 12; p. 13: "`𝔍(0) = 𝓗`"): `𝔍(0)` and `𝓗` have the same
run; both branch maps of `𝓗` are `(1/√2) H`; `𝓗` is strongly deterministic and realizes
`ρ ↦ HρH†`. -/
def HExample.{u} : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (i j : Q) (h : i ≠ j),
    runCmds (jPattern i j h 0) = runCmds (hPattern i j h) ∧
      (∀ s : Outcomes (hPattern i j h),
        branchMat (hPattern i j h) s = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • liftMat i j hadamardMat) ∧
      StronglyDeterministic (hPattern i j h) ∧
      ∀ ρ : Matrix (VQubits {a // a ∈ ({i} : Finset Q)}) (VQubits {a // a ∈ ({i} : Finset Q)}) ℂ,
        realize (hPattern i j h) ρ = liftMat i j hadamardMat * ρ * (liftMat i j hadamardMat)ᴴ

/-- **DKP07 footnote 4** (p. 13): `J(α) = H P(α)`; `M^{-α} = M^0 P(α)`, as the bras
`⟨b_{-α}|c⟩ = ⟨b_0|c⟩ P(α)_{cc}` of the two outcomes `b`; and `X_j^{s_i} M_i^{-α} E_ij = 𝓗 P(α)_i`
on branch maps: each branch map of `𝔍(α)` is that of `𝓗` after `P(α)` on the input. -/
def Footnote4.{u} : Prop :=
  (∀ α : ℝ, jMat α = hadamardMat * phaseMat α) ∧
    (∀ (α : ℝ) (b c : Fin 2),
      starRingEnd ℂ (ketPM (-α) b ![c]) = starRingEnd ℂ (ketPM 0 b ![c]) * phaseMat α c c) ∧
    ∀ (Q : Type u) [DecidableEq Q] (i j : Q) (h : i ≠ j) (α : ℝ) (s : Outcomes (jPattern i j h α)),
      branchMat (jPattern i j h α) s = branchMat (hPattern i j h) s * liftMat i i (phaseMat α)

/-- The item's statement. -/
def Statement.{u} : Prop :=
  JValid.{u} ∧ JBranchMaps.{u} ∧ JRealizes.{u} ∧ HExample.{u} ∧ Footnote4.{u}

end QCertBench.JGADGET
