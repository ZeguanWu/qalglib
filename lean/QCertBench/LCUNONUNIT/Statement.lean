import QCertBench.LCUNONUNIT.Model

/-!
# LCUNONUNIT: the non-unitary LCU lemma with amplification (statement)

Item `LCUNONUNIT` (`items/LCUNONUNIT/ITEM.md`), library block `lcunonunit`. This file states; it
proves nothing. `QCertBench.LCUNONUNIT.Main` states `statement : Statement`.

## Source

CKS, arXiv:1511.02306v2, §2.1, pp. 6–8 (rendered pages checked on 2026-11-14), in our words:

* **Lemma 6** (p. 6–7, no proof in CKS: they cite Kothari's thesis, Lemma 2.1). For
  `M = ∑_i α_i U_i` with unitaries `U_i` and `α_i > 0`, `α = ∑_i α_i`, and any operator `V` with
  `V|0^m⟩ = α^{-1/2} ∑_i √α_i |i⟩`, the operator `W = V†UV` with `U = ∑_i |i⟩⟨i| ⊗ U_i` satisfies
  Eq. (4): `W|0^m⟩|ψ⟩ = α⁻¹|0^m⟩M|ψ⟩ + |Ψ^⊥⟩` with `(|0^m⟩⟨0^m| ⊗ 1)|Ψ^⊥⟩ = 0`, for all `|ψ⟩`.
* **Lemma 7** (p. 7, "Non-Unitary LCU Lemma"). For `M = ∑_i α_i T_i` with `α_i > 0`, unitaries
  `U_i` with Eq. (5), `U_i|0^t⟩|φ⟩ = |0^t⟩T_i|φ⟩ + |Φ_i^⊥⟩` and `(|0^t⟩⟨0^t| ⊗ 1)|Φ_i^⊥⟩ = 0` for
  all `|φ⟩`, and an algorithm `P_B` that creates `|b⟩`: some quantum algorithm prepares
  `M|b⟩/‖M|b⟩‖` exactly, with constant success probability, using `O(α/‖M|b⟩‖)` uses of `P_B`, `U`
  and `V` in expectation, with `U`, `V`, `α` as in Eq. (6), and it outputs a bit that says whether
  it succeeded.
* **The proof** (pp. 7–8): Lemma 6 for `M' = ∑_i α_i U_i`, then Eqs. (8)–(10):
  `W|0^{m+t}⟩|φ⟩ = α⁻¹|0^{m+t}⟩M|φ⟩ + |Ξ^⊥⟩` with `(|0^{m+t}⟩⟨0^{m+t}| ⊗ 1)|Ξ^⊥⟩ = 0`; Eq. (11)
  with `|φ⟩ = |b⟩`: measuring the first `r = m + t` qubits of `W|0^r⟩|b⟩` gives `M|b⟩/‖M|b⟩‖` with
  probability `(‖M|b⟩‖/α)²`; `P_B(1 − 2|0^{r+s}⟩⟨0^{r+s}|)P_B†` reflects about `|0^r⟩|b⟩`; and
  amplitude amplification, BHMT Theorem 3, which works with the probability unknown, makes
  `O(α/‖M|b⟩‖)` uses of `W` and `P_B` in expectation.

## The claims (reading choices in `ITEM.md`)

* `Lemma6`: Eq. (4), for any operator `V` and any `U` that acts as `∑_i |i⟩⟨i| ⊗ U_i` on the used
  labels.
* `Eq10`: Eqs. (8)–(10), with the projection on all `m + t` flag wires.
* `FlagLaw`: the flag part of a measurement of all wires has the law of measuring the flag wires
  alone, so item `AAUNK`'s runs (which carry labels of all wires) describe a QSearch that measures
  only the flags.
* `Lemma7`: for every `1 < c < 2` (QSearch's constant, fixed before everything), every input and
  every run of QSearch with `𝒜 = W(I ⊗ P_B)` and the flags as the good part:
  - the programs QSearch runs are `attemptProg`, call by call;
  - Eq. (11): the initial success probability is `(‖M|b⟩‖/α)²`;
  - every attempt that can give flag outcome `0` leaves exactly `±|0^{m+t}⟩ ⊗ M|b⟩/‖M|b⟩‖`;
  - almost surely the run stops and leaves that state ("constant success probability" read as
    probability `1`, which BHMT Theorem 3 gives; the output bit is the flag outcome);
  - the expected calls of `P_B` and of `U` are at most `qsearchConst c · α/‖M|b⟩‖`, those of `V`
    at most twice that, inverses included (item `AAUNK`'s constant, a function of `c` only).
-/

namespace QCertBench.LCUNONUNIT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.LCUEXACT Matrix MeasureTheory
open scoped ENNReal

universe u

noncomputable section

/-- **CKS Lemma 6**, Eq. (4): `W = V†UV` satisfies `W|0^m⟩|ψ⟩ = α⁻¹|0^m⟩M|ψ⟩ + |Ψ^⊥⟩` with
`(|0^m⟩⟨0^m| ⊗ 1)|Ψ^⊥⟩ = 0`, for `M = ∑_i α_i U_i`, `α_i > 0`, any operator `V` with
`V|0^m⟩ = prepState m α` and any `U` that acts as `∑_i |i⟩⟨i| ⊗ U_i` on the used labels. -/
def Lemma6 : Prop :=
  ∀ (K m s : ℕ) (α : Fin K → ℝ) (Us : Fin K → Op s) (V : Op m) (U : Op (m + s)),
    K ≤ 2 ^ m → (∀ i, 0 < α i) → (∀ i, Us i ∈ unitaryGroup (Qubits s) ℂ) →
    act V (ket 0) = prepState m α → IsSelectOn U Us →
    ∀ ψ : State s, ∃ Ψ : State (m + s),
      act (lcuOp V U) (tensor (ket 0) ψ) =
          tensor (ket 0) (((normOne α : ℂ))⁻¹ • act (lcu α Us) ψ) + Ψ ∧
        measProj (Fin.castAddEmb s) (0 : Qubits m) Ψ = 0

/-- **CKS Lemma 7's Eqs. (8)–(10)**: with each `T_i` a block of `U_i` (Eq. (5)),
`W|0^{m+t}⟩|φ⟩ = α⁻¹|0^{m+t}⟩M|φ⟩ + |Ξ^⊥⟩` with `(|0^{m+t}⟩⟨0^{m+t}| ⊗ 1)|Ξ^⊥⟩ = 0`, for
`M = ∑_i α_i T_i`. -/
def Eq10 : Prop :=
  ∀ (K m t s : ℕ) (α : Fin K → ℝ) (T : Fin K → Op s) (Us : Fin K → Op (t + s)) (V : Op m)
    (U : Op (m + (t + s))),
    K ≤ 2 ^ m → (∀ i, 0 < α i) → (∀ i, Us i ∈ unitaryGroup (Qubits (t + s)) ℂ) →
    (∀ i, IsBlockOf (Us i) (T i)) → act V (ket 0) = prepState m α → IsSelectOn U Us →
    ∀ φ : State s, ∃ Ξ : State (m + (t + s)),
      act (lcuOp V U) (tensor (ket 0) (tensor (ket 0) φ)) =
          tensor (ket 0) (tensor (ket 0) (((normOne α : ℂ))⁻¹ • act (lcu α T) φ)) + Ξ ∧
        measProj (flagWires m t s) (0 : Qubits (m + t)) Ξ = 0

/-- **The flag part of a measurement of all wires** has the law of measuring the flag wires
alone (item `CIRCUIT`'s Born rule). -/
def FlagLaw : Prop :=
  ∀ (m t s : ℕ) (φ : State (m + (t + s))) (f : Qubits (m + t)),
    prob (measProj (flagWires m t s)) φ f =
      ∑ z ∈ Finset.univ.filter (fun z : Qubits (m + (t + s)) => z ∘ flagWires m t s = f),
        prob (measProj (Function.Embedding.refl (Fin (m + (t + s))))) φ z

/-- **CKS Lemma 7** with BHMT's QSearch (item `AAUNK`). Fix `1 < c < 2`, which fixes QSearch and
the constant. For all sizes, coefficients `α_i > 0`, blocks `T_i` of unitaries `U_i` (Eq. (5)),
unitary boxes `P_B`, `U`, `V` with `P_B|0⟩ = |b⟩`, `V|0⟩ = prepState m α` and `U` acting as
`∑_i |i⟩⟨i| ⊗ U_i` on the used labels, and `M|b⟩ ≠ 0` for `M = ∑_i α_i T_i`:
* QSearch's programs for `𝒜 = W(I ⊗ P_B)` are `attemptProg`;
* `𝒜|0⟩` has initial success probability `(‖M|b⟩‖/α)²` (Eq. (11));
* every attempt whose flag outcome `0` has positive probability leaves `±|0^{m+t}⟩ ⊗ M|b⟩/‖M|b⟩‖`;
* for every run: almost surely it stops and leaves that state, and the expected calls of `P_B`,
  `U` and `V` (inverses included) are at most `qsearchConst c · α/‖M|b⟩‖`, the same, and twice
  that. -/
def Lemma7.{v} : Prop :=
  ∀ c : ℝ, 1 < c → c < 2 →
  ∀ (K m t s : ℕ) (α : Fin K → ℝ) (T : Fin K → Op s) (Us : Fin K → Op (t + s)),
    0 < m + (t + s) → K ≤ 2 ^ m → (∀ i, 0 < α i) →
    (∀ i, Us i ∈ unitaryGroup (Qubits (t + s)) ℂ) → (∀ i, IsBlockOf (Us i) (T i)) →
  ∀ (PB : Op s) (U : Op (m + (t + s))) (V : Op m) (b : State s),
    PB ∈ unitaryGroup (Qubits s) ℂ → U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ →
    V ∈ unitaryGroup (Qubits m) ℂ → act V (ket 0) = prepState m α → IsSelectOn U Us →
    act PB (ket 0) = b → act (lcu α T) b ≠ 0 →
    let A := (progA m t s).eval (oracles PB U V)
    let χ := flagsZero m t s
    let target : State (m + (t + s)) := tensor (ket 0) (tensor (ket 0)
      (((‖act (lcu α T) b‖ : ℂ))⁻¹ • act (lcu α T) b))
    (∀ j, (attemptProg m t s j).run (oracles PB U V) (ket 0) = AAUNK.attemptState A χ j) ∧
    AA.goodProb χ (act A (ket 0)) = (‖act (lcu α T) b‖ / normOne α) ^ 2 ∧
    (∀ j, 0 < AA.goodProb χ (AAUNK.attemptState A χ j) →
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        post (measProj (flagWires m t s)) ((attemptProg m t s j).run (oracles PB U V) (ket 0))
          (0 : Qubits (m + t)) = σ • target) ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (rounds : ℕ → Ω → AAUNK.Round (m + (t + s))), AAUNK.IsRun c A χ P rounds →
      (∀ᵐ ω ∂P, ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ outputState rounds PB U V ω = some (σ • target)) ∧
      ∫⁻ ω, totalUses rounds Box.PB ω ∂P ≤
        ENNReal.ofReal (AAUNK.qsearchConst c * (normOne α / ‖act (lcu α T) b‖)) ∧
      ∫⁻ ω, totalUses rounds Box.U ω ∂P ≤
        ENNReal.ofReal (AAUNK.qsearchConst c * (normOne α / ‖act (lcu α T) b‖)) ∧
      ∫⁻ ω, totalUses rounds Box.V ω ∂P ≤
        ENNReal.ofReal (2 * AAUNK.qsearchConst c * (normOne α / ‖act (lcu α T) b‖))

/-- The statement of item `LCUNONUNIT`: CKS Lemma 6, Lemma 7's Eqs. (8)–(10), the flag law, and
Lemma 7 with QSearch. -/
def Statement.{v} : Prop :=
  Lemma6 ∧ Eq10 ∧ FlagLaw ∧ Lemma7.{v}

end

end QCertBench.LCUNONUNIT
