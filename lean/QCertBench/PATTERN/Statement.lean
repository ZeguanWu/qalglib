import QCertBench.PATTERN.Model

/-!
# PATTERN: measurement patterns — commands, signals and definiteness (statement)

Item `PATTERN` (`items/PATTERN/ITEM.md`), library block `pattern`. The definitions are in
`QCertBench.PATTERN.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.PATTERN.Main` states `statement : Statement`, which step 3 proves.

## What is stated

The block is a definition (D): the syntax of the measurement calculus. DKP07 §2.1–2.2 proves no
theorem about it. It describes its definitions by properties that follow from them in one step,
and the claims below are these properties, each with its locator (rule 5 does not exclude them:
they are local derivations from the definitions, see `ITEM.md`, R13 and PATTERN-2).

* `Signals` (DKP07 §2.1, Figure 1, §3.1): the normal form has the grammar `0, 1, s_i, S + S` with
  sums in `ℤ₂`; the domain is exactly the set of qubits the value depends on; a normal form is
  determined by its values.
* `Definiteness` (DKP07 Definition 1; DK06 §II): a runnable pattern (DK06, BKMP07) is definite, and
  the runnable patterns with fresh preparations are exactly the valid patterns with no preparation
  at the start.
* `LiveSets` (DKP07 p. 7 and §3.1, p. 9: "for the above relations to be defined, one needs the
  indices `i, j` on which the various command apply to be in `V` … This will always be the case
  during the run of a pattern because of condition (D)"; "Condition (D3) is there to make sure that
  the final state belongs to the output space"): along a valid pattern every command is defined on
  the current live set, and the run ends on the outputs.
* `Counts` (DKP07 §3.2: "`m` is the number of measurements, which is also the number of non
  outputs"; "as many `|+⟩`s as there are non-inputs in `V` (the `N` commands)"; DK06 p. 2): each
  measured qubit is measured once, `m = |V ∖ O|`, and each non-input is prepared once.
* `MeasBasis`, `PauliMeasurements` (DKP07 §2.1, pp. 5–6): `|±_α⟩` is an orthonormal basis, `M^α` a
  projective measurement; `α = 0` and `α = π/2` give the `X` and `Y` measurements; `N_i`
  prepares `|+⟩ = |+_0⟩`.
* `AnglesMod2Pi` (DKP07 p. 5: "Expressions involving angles are always evaluated modulo `2π`").
* `Actions` (DKP07 Eqs. (2)–(5) and the remark after (3)): the X-action `α ↦ -α` and the Z-action
  `α ↦ α + π` on the projections; on the destructive measurement, the Z-action exactly and the
  X-action up to the phase `±e^{-iα}` (issue MC-1).
* `DependentMeasurement` (DKP07 Eq. (1) with (2)–(5)): `ᵗ[M^α]ˢ` is `M^α` after `X^s Z^t`.
-/

namespace QCertBench.PATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY
open scoped InnerProductSpace

universe u

/-- **Signals** (DKP07 §2.1 and Figure 1: `S := 0, 1, s_i, S + S`, "the summation is understood as
being done in `ℤ₂`"; "We define the domain of a signal as the set of qubits on which it depends";
§3.1: `s_Γ` is defined when "the domain of `s` is included in `W`"). The values of `0`, `1`, `s_i`
and `S + T`; the value depends only on the outcomes of the domain; the domain is exactly the set of
qubits whose outcome changes the value; and two normal forms with the same values are equal, so
the normal form loses nothing. -/
def Signals : Prop :=
  ∀ (Q : Type u) [DecidableEq Q],
    (∀ σ : Q → Fin 2, (Signal.zero : Signal Q).eval σ = 0 ∧ (Signal.one : Signal Q).eval σ = 1 ∧
      ∀ i : Q, (Signal.out i).eval σ = σ i) ∧
    (∀ (S T : Signal Q) (σ : Q → Fin 2), (S + T).eval σ = S.eval σ + T.eval σ) ∧
    (∀ (S : Signal Q) (σ σ' : Q → Fin 2), (∀ i ∈ S.dom, σ i = σ' i) → S.eval σ = S.eval σ') ∧
    (∀ (S : Signal Q) (i : Q),
      i ∈ S.dom ↔ ∃ σ : Q → Fin 2, S.eval (Function.update σ i (σ i + 1)) ≠ S.eval σ) ∧
    ∀ S T : Signal Q, S.eval = T.eval → S = T

/-- **Definiteness and runnability** (DKP07 Definition 1; DK06 §II and BKMP07 §2). A runnable
pattern (every preparation written, (R0)–(R2)) is definite ((D0)–(D3)). The valid patterns that
prepare nothing at the start are exactly the runnable patterns on `V` with fresh preparations. -/
def Definiteness : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q),
    (P.Runnable → P.Definite) ∧
    (P.Valid ∧ P.implicitPrep = ∅ ↔ P.OnSpace ∧ P.Runnable ∧ P.PrepFresh)

/-- **The live sets of a run** (DKP07 §3.1, p. 9: "for the above relations to be defined, one needs
the indices `i, j` on which the various command apply to be in `V`. One also needs `Γ` to contain
the domains of `s` and `t` … This will always be the case during the run of a pattern because of
condition (D)"; p. 7: "Condition (D3) is there to make sure that the final state belongs to the
output space `𝔥_O`, i.e., that all non-output qubits, and only non-output qubits, will have been
consumed by a measurement when the computation ends").
* Under (D), every command other than a preparation acts on live qubits, and its signals depend
  only on measured qubits.
* Under (D) on `V`, the run ends on the outputs: `live n = O`.
* For a valid pattern, the run starts on the inputs and the qubits prepared at the start, stays in
  `V`, and each command takes the live set before it to the live set after it (`LiveStep`): `N_i`
  adds `i`, which is not there yet; a measurement removes its qubit; `E`, `X`, `Z` act on live
  qubits in place. -/
def LiveSets : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q),
    (P.Definite → ∀ k (hk : k < P.cmds.length), P.cmds[k].prepOf = none →
      P.cmds[k].qubits ⊆ P.live k ∧ P.cmds[k].dom ⊆ P.measuredBefore k) ∧
    (P.OnSpace → P.Definite → P.live P.cmds.length = P.O) ∧
    (P.Valid →
      P.live 0 = P.I ∪ P.implicitPrep ∧
      (∀ k, P.live k ⊆ P.V) ∧
      ∀ k (hk : k < P.cmds.length), P.cmds[k].LiveStep (P.live k) (P.live (k + 1)))

/-- **Counting measurements and preparations** (DKP07 §3.2, p. 10: "If `m` is the number of
measurements, which is also the number of non outputs"; "The input state `q` is then tensored with
as many `|+⟩`s as there are non-inputs in `V` (the `N` commands)"; DK06 p. 2 and BKMP07 p. 4:
"which by (R2) is also the number of non outputs"). Under (D) on `V`, no qubit is measured twice,
the measured qubits are `V ∖ O`, and there are `|V ∖ O|` measurements. For a valid pattern no qubit
is prepared twice, the prepared qubits (by `N` commands or at the start) are `V ∖ I`, and there are
`|V ∖ I|` preparations. -/
def Counts : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q),
    (P.OnSpace → P.Definite →
      (P.cmds.filterMap Cmd.measOf).Nodup ∧ measuredIn P.cmds = P.V \ P.O ∧
      (P.cmds.filterMap Cmd.measOf).length = (P.V \ P.O).card) ∧
    (P.Valid →
      (P.cmds.filterMap Cmd.prepOf).Nodup ∧ preparedIn P.cmds ∪ P.implicitPrep = P.V \ P.I ∧
      (P.cmds.filterMap Cmd.prepOf).length + P.implicitPrep.card = (P.V \ P.I).card)

/-- **The measurement `M^α`** (DKP07 §2.1, p. 5: "Measurement `M_i^α` is defined by orthogonal
projections on `|+_α⟩ := (|0⟩ + e^{iα}|1⟩)/√2`, `|−_α⟩ := (|0⟩ − e^{iα}|1⟩)/√2`"; block edge
`pattern → measure`). For every angle, `|+_α⟩`, `|−_α⟩` is an orthonormal basis, `M^α` is a
projective measurement in CIRCUIT's sense, and outcome `b` projects onto `|b_α⟩`. -/
def MeasBasis : Prop :=
  ∀ α : ℝ,
    Orthonormal ℂ (ketPM α) ∧
    (∀ ψ : State 1, ψ = ∑ b : Fin 2, ⟪ketPM α b, ψ⟫_ℂ • ketPM α b) ∧
    IsProjMeas (measPM α) ∧
    ∀ (b : Fin 2) (ψ : State 1), measPM α b ψ = ⟪ketPM α b, ψ⟫_ℂ • ketPM α b

/-- **The Pauli measurements and `|+⟩`** (DKP07 p. 6: "For `α = 0`, `α = π/2`, one obtains the `X` and
`Y` Pauli measurements"; p. 5: `N_i` "prepares qubit `i` in state `|+⟩`"). `|±_0⟩` are the
eigenvectors of `X` and `|±_{π/2}⟩` those of `Y`, with eigenvalue `+1` for the outcome `0`; and
`|+_0⟩ = (|0⟩ + |1⟩)/√2`. -/
def PauliMeasurements : Prop :=
  (∀ b : Fin 2, act (op1 pauliXMat) (ketPM 0 b) = ((-1 : ℂ) ^ (b : ℕ)) • ketPM 0 b) ∧
  (∀ b : Fin 2,
    act (op1 pauliYMat) (ketPM (Real.pi / 2) b) = ((-1 : ℂ) ^ (b : ℕ)) • ketPM (Real.pi / 2) b) ∧
  ketPM 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1])

/-- **Angles modulo `2π`** (DKP07 p. 5: "Expressions involving angles are always evaluated modulo
`2π`"). The basis, the measurement and the dependent angle depend on the angle only modulo `2π`. -/
def AnglesMod2Pi : Prop :=
  ∀ α β : ℝ, (α : Real.Angle) = β →
    ketPM α = ketPM β ∧ measPM α = measPM β ∧
    ∀ s t : Fin 2, (depAngle α s t : Real.Angle) = depAngle β s t

/-- **The X- and Z-actions** (DKP07 Eqs. (2)–(5), p. 6). On the projections of `M^α`, exactly:
(2) `X_i M_i^α X_i = M_i^{-α}` and (3) `Z_i M_i^α Z_i = M_i^{α+π}`, outcome by outcome. On the
destructive measurement, read as the bra `⟨b_α|` applied to the measured qubit: (5)
`M_i^α Z_i = M_i^{α-π}` exactly, and (4) `M_i^α X_i = M_i^{-α}` up to the phase `(-1)^b e^{-iα}`
of outcome `b` (so as measurements, not as bras; issue MC-1). The two actions commute: "`-α + π =
-α - π` up to `2π`". -/
def Actions : Prop :=
  ∀ (α : ℝ) (b : Fin 2),
    op1 pauliXMat * ketbra (ketPM α b) * op1 pauliXMat = ketbra (ketPM (-α) b) ∧
    op1 pauliZMat * ketbra (ketPM α b) * op1 pauliZMat = ketbra (ketPM (α + Real.pi) b) ∧
    (∀ ψ : State 1, ⟪ketPM α b, act (op1 pauliXMat) ψ⟫_ℂ =
      ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (-(α : ℂ) * Complex.I)) * ⟪ketPM (-α) b, ψ⟫_ℂ) ∧
    (∀ ψ : State 1, ⟪ketPM α b, act (op1 pauliZMat) ψ⟫_ℂ = ⟪ketPM (α - Real.pi) b, ψ⟫_ℂ) ∧
    ketPM (-(α + Real.pi)) b = ketPM (-α + Real.pi) b

/-- **Dependent measurements** (DKP07 Eq. (1), `ᵗ[M_i^α]ˢ := M_i^{(-1)^s α + tπ}`, with (2)–(5):
"These modifications correspond to conjugations of measurements under `X` and `Z`"). With
`C = X^s Z^t` (`Z^t` first): `C† |b_α⟩⟨b_α| C` is the projection of outcome `b` of the measurement
at the dependent angle, and `⟨b_α| C = c ⟨b_{α'}|` with the phase `c = ((-1)^b e^{-iα})^s`
(`|c| = 1`; `c = 1` when `s = 0`). -/
def DependentMeasurement : Prop :=
  ∀ (α : ℝ) (s t b : Fin 2),
    (op1 (pauliXMat ^ (s : ℕ) * pauliZMat ^ (t : ℕ)))ᴴ * ketbra (ketPM α b) *
        op1 (pauliXMat ^ (s : ℕ) * pauliZMat ^ (t : ℕ)) =
      ketbra (ketPM (depAngle α s t) b) ∧
    ∀ ψ : State 1,
      ⟪ketPM α b, act (op1 (pauliXMat ^ (s : ℕ) * pauliZMat ^ (t : ℕ))) ψ⟫_ℂ =
        ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (-(α : ℂ) * Complex.I)) ^ (s : ℕ) *
          ⟪ketPM (depAngle α s t) b, ψ⟫_ℂ

/-- The statement of item `PATTERN`. -/
def Statement : Prop :=
  Signals.{u} ∧ Definiteness.{u} ∧ LiveSets.{u} ∧ Counts.{u} ∧
  MeasBasis ∧ PauliMeasurements ∧ AnglesMod2Pi ∧ Actions ∧ DependentMeasurement

end QCertBench.PATTERN
