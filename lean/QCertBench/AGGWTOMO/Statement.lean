import QCertBench.AGGWTOMO.Model

/-!
# AGGWTOMO: pure-state tomography with state-preparation unitaries (statement)

Item `AGGWTOMO` (`items/AGGWTOMO/ITEM.md`), library block `aggwtomo`. The definitions are in
`QCertBench.AGGWTOMO.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.AGGWTOMO.Main` proves `statement : Statement`.

## What is stated (AGGW22 = arXiv:2207.08800v1, checked on renders of the printed pages)

* `Lemma6`, **Lemma 6** (p. 8): `(I_1 ⊗ V†)(SWAP ⊗ I)(I_1 ⊗ U)` is an `(a + 2)`-block-encoding of
  `diag({⟨φ_x, ψ_x⟩})`, for unitary `U_x`, `V_x`.
* `Lemma3`, **Lemma 3** (p. 7, cited to GSLW19 and vAG19) in the only form the proof uses:
  `y = (1/2, 1/2)`, `E_0 = A`, `E_1 = A†`, with a phase `ζ`, through item `BELINCOMB` (GSLW
  Lemma 52, accepted). The printed general form is not stated (issue AGGWTOMO-3).
* `PhaseRemark`, §5.2's remark that the imaginary part comes from "applying the algorithm to the
  quantum state `i|ψ⟩`": Lemma 6's operator for `ζU` is `ζ` times the one for `U`, and the
  combination of `ζW` with `ζ = 1` is that of `W` with the phase `ζ`.
* `Lemma5`, **Lemma 5** (p. 7, cited to LC19 and GSLW18 Cor. 63) in the form item `QUBSIM`
  proves (LC16 = LC19, Theorem 1): `A` Hermitian, controlled calls, `0 < ε < 1`, explicit constant
  with an additive `1`.
* `Footnote3`, **footnote 3** (p. 10), in the form the proof of Corollary 9 uses: on the inputs
  `|0⟩|ψ⟩`, an `ε`-precise block-encoding of a unitary `E` is within `√(2ε)` of `|0⟩E|ψ⟩`.
* `Cor9GradBound`, `Cor9Closeness`: two steps of the proof of **Corollary 9** (pp. 9–10),
  `‖g‖_∞ ≤ 8/3` and `‖|ψ'⟩ − |φ⟩‖² ≤ 8β²`. The printed set `S` uses `εβ/(4π)`; the display holds
  for the statement's `εβ/(6π)` (issue AGGWTOMO-4).
* `Corollary9`, **Corollary 9** (p. 9), query statement: `W` a box with controlled and inverse
  calls, `O((1/ε) log(d/δ))` controlled calls, an output `k ∈ [−4, 4]^d` with
  `Pr[‖k − g‖_∞ > ε] ≤ δ`. The gate count and depth are not stated (issue AGGWTOMO-1).
* `Proposition22`, **Proposition 22**, first part (pp. 22–23): `O((√d/ε) log(d/δ))` controlled
  calls of `U` and `U†` give an `ε`-`ℓ_∞` estimate of `ℜ(α)` with probability at least `1 − δ`.
  The second part (`ε ≥ 1/√d`) and the gate counts are not stated (issue AGGWTOMO-2).
* `Theorem23`, **Theorem 23** (p. 23), its first term only: `O((d^{1/2 + 1/q}/ε) log(d/δ))`
  conditional calls of `U` and its inverse give an `ε`-`ℓ_q` estimate of `α ∈ ℂ^d` for every real
  `q ≥ 2`, and `O((√d/ε) log(d/δ))` calls an `ε`-`ℓ_∞` estimate (the source's `1/∞ = 0`, footnote
  1). The second term `(3/ε)^{1/(1/2 − 1/q)}`, which the proof takes from Theorem 18 (the
  conditional-sample model, §4.2), is not stated (issue AGGWTOMO-1): Theorem 23 is not complete.

## Reading choices common to the cost bounds (see `ITEM.md`)

Big-O is an explicit constant `C`, chosen first. `log` is the natural logarithm. The printed
`log(d/δ)` cannot bound a positive count as `d/δ ↓ 1`, so the general bound uses `log(2d/δ)` and the
printed form is stated for `d/δ ≥ 2` (as item `JORDANGRAD`, issue JG-5). `0 < δ < 1`; every
`ε > 0`. All calls are controlled (`calls .fwd = calls .inv = 0`). Corollary 9 keeps its printed
range `ε, δ ∈ (0, 1/6]`, where `log(d/δ) ≥ log 6`.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **AGGW22 Lemma 6.** For `(a + 1)`-qubit unitaries `U_x = FU x` and `V_x = FV x` with
`U_x|0⟩ = |0⟩|ψ_x⟩ + |1⟩|ψ̃_x⟩` and `V_x|0⟩ = |0⟩|φ_x⟩ + |1⟩|φ̃_x⟩`,
`(I_1 ⊗ V†)(SWAP ⊗ I)(I_1 ⊗ U)` is an `(a + 2)`-block-encoding of `diag({⟨φ_x, ψ_x⟩})`. -/
def Lemma6 : Prop :=
  ∀ (a s : ℕ) (FU FV : Qubits s → Op (1 + a)),
    (∀ x, FU x ∈ unitaryGroup (Qubits (1 + a)) ℂ) →
    (∀ x, FV x ∈ unitaryGroup (Qubits (1 + a)) ℂ) →
    IsBlockEncoding 1 (1 + (1 + a)) 0
      (Matrix.diagonal fun x =>
        inner ℂ (branch0 (act (FV x) (ket 0))) (branch0 (act (FU x) (ket 0))))
      (lemma6Op FU FV)

/-- **AGGW22 Lemma 3, as the proof of Proposition 22 uses it** (`y = (1/2, 1/2)`, `β = 1`,
`E_0 = A`, `E_1 = A†`, with a phase `ζ`, `|ζ| = 1`): if `W` is an `a`-block-encoding of `A`, then
`reOp ζ W` is an `(a + 1)`-block-encoding of `(ζA + ζ̄A†)/2`. -/
def Lemma3 : Prop :=
  ∀ (a s : ℕ) (ζ : ℂ) (A : Op s) (W : Op (a + s)), ‖ζ‖ = 1 →
    IsBlockEncoding 1 a 0 A W →
    IsBlockEncoding 1 (1 + a) 0 ((ζ / 2) • A + (star ζ / 2) • Aᴴ) (reOp ζ W)

/-- **§5.2, "applying the algorithm to the quantum state `i|ψ⟩`"**: Lemma 6's operator is linear in
`U`, so the operator for `ζU` is `ζ` times the one for `U`; and the combination of `ζW` (with the
phase `1`) is the combination of `W` with the phase `ζ`. -/
def PhaseRemark : Prop :=
  (∀ (a s : ℕ) (ζ : ℂ) (FU FV : Qubits s → Op (1 + a)),
    lemma6Op (fun x => ζ • FU x) FV = ζ • lemma6Op FU FV) ∧
  ∀ (a s : ℕ) (ζ : ℂ) (W : Op (a + s)), reOp 1 (ζ • W) = reOp ζ W

/-- **AGGW22 Lemma 5, in item `QUBSIM`'s form.** A constant `C` is chosen first. For all `a, s`,
every time `t` and every `0 < ε < 1` there is a program on `(a + 2) + s` qubits, fixed before the
box, with at most `C(|t| + log(1/ε) + 1)` calls, all controlled, such that for every
`a`-block-encoding `W` of a Hermitian `A` the program is an `(a + 2)`-block-encoding of `e^{itA}`
with error `ε` in operator norm. -/
def Lemma5 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (t ε : ℝ), 0 < ε → ε < 1 →
    ∃ P : Prog (a + s) ((1 + (1 + a)) + s),
      (QAlg.queries P : ℝ) ≤ C * (|t| + Real.log (1 / ε) + 1) ∧
      Prog.calls .fwd P = 0 ∧ Prog.calls .inv P = 0 ∧
      ∀ (A : Op s) (W : Op (a + s)), IsBlockEncoding 1 a 0 A W → A.IsHermitian →
        IsBlockEncoding 1 (1 + (1 + a)) ε (NormedSpace.exp ((Complex.I * (t : ℂ)) • A))
          (QAlg.eval (fun _ => W) P)

/-- **AGGW22 footnote 3, on the inputs the proof uses**: if `M` is unitary and its top-left block
is within `ε ≤ 1` of a unitary `E` in operator norm, then for every unit `ψ`,
`‖M|0⟩|ψ⟩ − |0⟩E|ψ⟩‖ ≤ √(2ε)`. -/
def Footnote3 : Prop :=
  ∀ (n s : ℕ) (M : Op (n + s)) (E : Op s) (ε : ℝ) (ψ : State s),
    M ∈ unitaryGroup (Qubits (n + s)) ℂ → E ∈ unitaryGroup (Qubits s) ℂ →
    ‖block M - E‖ ≤ ε → ε ≤ 1 → ‖ψ‖ = 1 →
    ‖act M (tensor (ket 0) ψ) - tensor (ket 0) (act E ψ)‖ ≤ Real.sqrt (2 * ε)

/-- **The proof of Corollary 9, first step**: for `0 < ε ≤ 1/6`, if `W` is an `a`-block-encoding of
`diag(f)` and `f` is near-linear with gradient `g`, then `‖g‖_∞ ≤ 8/3`. -/
def Cor9GradBound : Prop :=
  ∀ (d a : ℕ) (ε : ℝ) (W : Op (a + d * gradBits ε)) (f : Qubits (d * gradBits ε) → ℝ)
    (g : Fin d → ℝ),
    0 < ε → ε ≤ 1 / 6 →
    IsBlockEncoding 1 a 0 (Matrix.diagonal fun x => (f x : ℂ)) W → NearLinear ε f g →
    ‖g‖ ≤ 8 / 3

/-- **The proof of Corollary 9, the display on p. 10**: with `B = 2^b`, the state
`|ψ'⟩ = B^{-d/2} ∑_x e^{2πi (B/8) f(x)}|x⟩` and the ideal `|φ⟩ = B^{-d/2} ∑_x e^{2πi B⟨x, g/8⟩}|x⟩`
have `‖|ψ'⟩ − |φ⟩‖² ≤ 8β²`, for `0 < ε ≤ 1/6` and every near-linear `f` (the points of `S`
being those where `|f(x) − ⟨x, g⟩| ≤ εβ/(6π)`, issue AGGWTOMO-4). -/
def Cor9Closeness : Prop :=
  ∀ (d : ℕ) (ε : ℝ) (f : Qubits (d * gradBits ε) → ℝ) (g : Fin d → ℝ),
    0 < ε → ε ≤ 1 / 6 → NearLinear ε f g →
    ‖JORDANGRAD.uniformPhase (fun x : Qubits (d * gradBits ε) => (2 : ℝ) ^ gradBits ε / 8 * f x) -
        JORDANGRAD.uniformPhase (fun x : Qubits (d * gradBits ε) =>
          (2 : ℝ) ^ gradBits ε * ((8 : ℝ)⁻¹ • g) ⬝ᵥ JORDANGRAD.gridVec x)‖ ^ 2 ≤
      8 * cor9Beta ^ 2

/-- **AGGW22 Corollary 9, query statement.** A constant `C` is chosen first. For all `d ≥ 1`, `a`,
and `ε, δ ∈ (0, 1/6]`, with `b = ⌈log₂(24/ε)⌉`, there is an algorithm, fixed before the box, whose
runs make at most `C (1/ε) log(d/δ)` calls of the box in all, each controlled (of `W` or `W†`), and
whose output lies in `[−4, 4]^d`, such that for every `a`-block-encoding `W` of a diagonal matrix
with real entries `f(x)`, `x ∈ G_b^d`, with `|f(x) − ⟨x, g⟩| ≤ εβ/(6π)` for at least a `(1 − β²)`
fraction of the points, the output `k` has `Pr[‖k − g‖_∞ > ε] ≤ δ`. -/
def Corollary9 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d a : ℕ) (ε δ : ℝ), 1 ≤ d → 0 < ε → ε ≤ 1 / 6 → 0 < δ → δ ≤ 1 / 6 →
    ∃ (A : RunAlg (a + d * gradBits ε)) (est : (Fin A.t → Qubits A.N) → Fin d → ℝ),
      (A.queries : ℝ) ≤ C * (1 / ε) * Real.log (d / δ) ∧
      A.calls .fwd = 0 ∧ A.calls .inv = 0 ∧
      (∀ ω i, |est ω i| ≤ 4) ∧
      ∀ (W : Op (a + d * gradBits ε)) (f : Qubits (d * gradBits ε) → ℝ) (g : Fin d → ℝ),
        IsBlockEncoding 1 a 0 (Matrix.diagonal fun x => (f x : ℂ)) W → NearLinear ε f g →
        A.outProb W {ω | ε < ‖est ω - g‖} ≤ δ

/-- **AGGW22 Proposition 22, first part, query statement.** A constant `C` is chosen first. For all
`m`, `1 ≤ d ≤ 2^m`, `ε > 0` and `0 < δ < 1` there is an algorithm, fixed before `U`, whose runs
make at most `C (√d/ε) log(2d/δ)` calls of `U` in all (at most `C (√d/ε) log(d/δ)` when
`d/δ ≥ 2`), each a controlled call of `U` or `U†`, and whose output is a real vector on `[d]`,
such that for every unitary `U` with `U|0⟩ = |ψ⟩ = ∑_{j∈[d]} α_j|j⟩`, with probability at least
`1 − δ` the output `α̃` has `‖ℜ(α) − α̃‖_∞ ≤ ε`. -/
def Proposition22 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m d : ℕ) (ε δ : ℝ), 1 ≤ d → d ≤ 2 ^ m → 0 < ε → 0 < δ → δ < 1 →
    ∃ (A : RunAlg m) (est : (Fin A.t → Qubits A.N) → Qubits m → ℝ),
      (A.queries : ℝ) ≤ C * (Real.sqrt d / ε) * Real.log (2 * d / δ) ∧
      (2 ≤ d / δ → (A.queries : ℝ) ≤ C * (Real.sqrt d / ε) * Real.log (d / δ)) ∧
      A.calls .fwd = 0 ∧ A.calls .inv = 0 ∧
      (∀ ω i, d ≤ toNat i → est ω i = 0) ∧
      ∀ U : Op m, U ∈ unitaryGroup (Qubits m) ℂ → InDim d U →
        A.outProb U {ω | ∃ i, ε < |est ω i - (amp U i).re|} ≤ δ

/-- **AGGW22 Theorem 23, its first term.** A constant `C` is chosen first. For all `m`,
`1 ≤ d ≤ 2^m`, `ε > 0` and `0 < δ < 1`:
* (`ℓ_∞`) there is an algorithm, fixed before `U`, with at most `C (√d/ε) log(2d/δ)` calls of `U`
  in all (at most `C (√d/ε) log(d/δ)` when `d/δ ≥ 2`), each a controlled call of `U` or `U†`, whose
  output `α̃` is a complex vector on `[d]` with `‖α − α̃‖_∞ ≤ ε` with probability at least `1 − δ`,
  for every unitary `U` with `U|0⟩ = ∑_{j∈[d]} α_j|j⟩`;
* (`ℓ_q`) for every real `q ≥ 2` the same with `d^{1/2 + 1/q}/ε` for `√d/ε` and `‖α − α̃‖_q ≤ ε`. -/
def Theorem23 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m d : ℕ) (ε δ : ℝ), 1 ≤ d → d ≤ 2 ^ m → 0 < ε → 0 < δ → δ < 1 →
    (∃ (A : RunAlg m) (est : (Fin A.t → Qubits A.N) → Qubits m → ℂ),
      (A.queries : ℝ) ≤ C * (Real.sqrt d / ε) * Real.log (2 * d / δ) ∧
      (2 ≤ d / δ → (A.queries : ℝ) ≤ C * (Real.sqrt d / ε) * Real.log (d / δ)) ∧
      A.calls .fwd = 0 ∧ A.calls .inv = 0 ∧
      (∀ ω i, d ≤ toNat i → est ω i = 0) ∧
      ∀ U : Op m, U ∈ unitaryGroup (Qubits m) ℂ → InDim d U →
        A.outProb U {ω | ∃ i, ε < ‖est ω i - amp U i‖} ≤ δ) ∧
    ∀ q : ℝ, 2 ≤ q →
      ∃ (A : RunAlg m) (est : (Fin A.t → Qubits A.N) → Qubits m → ℂ),
        (A.queries : ℝ) ≤ C * ((d : ℝ) ^ (1 / 2 + 1 / q) / ε) * Real.log (2 * d / δ) ∧
        (2 ≤ d / δ →
          (A.queries : ℝ) ≤ C * ((d : ℝ) ^ (1 / 2 + 1 / q) / ε) * Real.log (d / δ)) ∧
        A.calls .fwd = 0 ∧ A.calls .inv = 0 ∧
        (∀ ω i, d ≤ toNat i → est ω i = 0) ∧
        ∀ U : Op m, U ∈ unitaryGroup (Qubits m) ℂ → InDim d U →
          A.outProb U {ω | ε < lqNorm q (fun i => est ω i - amp U i)} ≤ δ

/-- The statement of item `AGGWTOMO`. -/
def Statement : Prop :=
  Lemma6 ∧ Lemma3 ∧ PhaseRemark ∧ Lemma5 ∧ Footnote3 ∧ Cor9GradBound ∧ Cor9Closeness ∧
    Corollary9 ∧ Proposition22 ∧ Theorem23

end

end QCertBench.AGGWTOMO
