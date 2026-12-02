import QCertBench.KPTOMO.Model

/-!
# KPTOMO: vector-state tomography (statement)

Item `KPTOMO` (`items/KPTOMO/ITEM.md`), library block `kptomo`, the first target of family `TOMO`:
Kerenidis–Prakash, arXiv:1808.09266v1 (`KP18`), §4, Theorem 4.3 with Lemma 4.2 and Fact 4.1. The
definitions are in `QCertBench.KPTOMO.Model`, whose header records the model. This file states; it
proves nothing. `QCertBench.KPTOMO.Main` proves `statement : Statement`.

## What is stated, and how it differs from the print (checked on renders of pp. 10–12)

* `Fact41`, **Fact 4.1** (cited to Angluin–Valiant 1977, proved here because the proof uses it,
  AGENTS.md rule 4), for what the proof applies it to: `X` the number of `N` independent samples
  of a distribution `q` that lie in a set `T` (a sum of independent indicators), with
  `E[X] = N q(T)`. Parts 1 and 2 as printed, with the events closed (`X ≤ (1-β)E[X]`,
  `X ≥ (1+β)E[X]`), which is stronger than the printed strict events. **The printed combined bound
  `Pr[|X − E[X]| ≥ βE[X]] ≤ e^{−β²E[X]/3}` is false** (one sample of a fair coin, `β = 1/2`: the
  left side is `1`); stated here with the factor `2` that the two parts give (issue KPTOMO-1,
  refuted in `Sanity.lean`).
* `Runs`: the programs give the printed states of steps 1(a) and 2(b) and their Born
  probabilities, `x_i²` and `(x_i ± √p_i)²/4`.
* `Lemma42`, **Lemma 4.2**, `S = {i | x_i² ≥ δ²/d}`: `σ_i = sgn(x_i)` for all `i ∈ S` with
  probability at least `(1 − 1/d^{0.83})(1 − 2/d²)`. The printed `1 − 1/d^{0.83}` drops the event
  `A₁` that the proof conditions on (probability `≥ 1 − 1/d²` in the print, `1 − 2/d²` with the
  corrected combined bound); the product is what the proof gives (KPTOMO-2). The negative case,
  "similar with `E[n(0, i)]` replaced by `E[n(1, i)]`", is not similar for the printed rule, which
  reads only `n(0, i)`; it is proved here by an upper-tail bound of Fact 4.1 (KPTOMO-3).
* `Theorem43`, **Theorem 4.3**: every output is a unit vector, and with probability at
  least `(1 − 1/d^{0.83})(1 − 2/d² − 2/d^{11} − 1/d^{12d})` it is a vector of `ℝ^d` with
  `‖x̃ − x‖₂ ≤ √7 δ`. The print says `1 − 1/d^{0.83}` "(ignoring lower order terms)"; the second
  factor is those terms, from the proof's events `A₁` (`2/d²`), `A₂` (`2/d^{11}`) and the bound on
  `∑_{i∉S} p_i` (`1/d^{12d}`), with the combined Chernoff bound corrected (KPTOMO-2). The bound is
  about `0.22` for `d = 2` (printed: `0.44`) and `0` for `d = 1` (printed: `0` too).
* `Cost`: for `d ≥ 2` each stage has `N = ⌈36 d ln d / δ²⌉` runs; over all runs `U` is called
  `N` times forward and `N` times controlled, never inverted, and the QRAM box `N` times
  controlled, read from the programs. The source's running time `O(T_U N)` (p. 10, before the
  algorithm) is not stated: it rests on the QRAM's efficiency (§3, cited) and classical time, which
  the model does not count.
-/

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix

noncomputable section

/-- `1/d^{0.83}`: the failure bound of the sign stage (Lemma 4.2; Theorem 4.3 as printed). -/
def signFail (d : ℕ) : ℝ :=
  1 / (d : ℝ) ^ (0.83 : ℝ)

/-- The failure bound of stage 1 in the proof of Theorem 4.3, which the print calls "lower order
terms": event `A₁` (`2/d²`), event `A₂` (`2/d^{11}`) and `∑_{i∉S} p_i ≥ ∑_{i∉S} x_i² + δ²`
(`1/d^{12d}`). -/
def stage1Fail (d : ℕ) : ℝ :=
  2 / (d : ℝ) ^ 2 + 2 / (d : ℝ) ^ 11 + 1 / (d : ℝ) ^ (12 * d)

/-- **KP18 Fact 4.1** for sums of independent indicators: `X` is the number of `N` independent
samples of the distribution `q` that lie in `T`. Its mean is `N q(T)`; for `0 < β < 1`,
`Pr[X ≤ (1-β)E[X]] ≤ e^{−β²E[X]/2}` (part 1); for `β > 0`, `Pr[X ≥ (1+β)E[X]] ≤ e^{−β²E[X]/(2+β)}`
(part 2); and for `0 < β < 1`, `Pr[|X − E[X]| ≥ βE[X]] ≤ 2e^{−β²E[X]/3}` (the combined bound, with
the factor `2` the print omits). -/
def Fact41 : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (q : A → ℝ), (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
  ∀ (N : ℕ) (T : Finset A),
    ∑ ω : Fin N → A, (∏ j, q (ω j)) * (countIn T ω : ℝ) = N * ∑ a ∈ T, q a ∧
    (∀ β : ℝ, 0 < β → β < 1 →
      sampleProb q N {ω | (countIn T ω : ℝ) ≤ (1 - β) * (N * ∑ a ∈ T, q a)} ≤
        Real.exp (-(β ^ 2 * (N * ∑ a ∈ T, q a) / 2))) ∧
    (∀ β : ℝ, 0 < β →
      sampleProb q N {ω | (1 + β) * (N * ∑ a ∈ T, q a) ≤ (countIn T ω : ℝ)} ≤
        Real.exp (-(β ^ 2 * (N * ∑ a ∈ T, q a) / (2 + β)))) ∧
    (∀ β : ℝ, 0 < β → β < 1 →
      sampleProb q N
          {ω | β * (N * ∑ a ∈ T, q a) ≤ |(countIn T ω : ℝ) - N * ∑ a ∈ T, q a|} ≤
        2 * Real.exp (-(β ^ 2 * (N * ∑ a ∈ T, q a) / 3)))

/-- **The runs of Algorithm 4.1** (steps 1(a), 2(a)–(b)). A run of stage 1 leaves `|x⟩`, so outcome
`i` has probability `x_i²`. If the QRAM box prepares `|p⟩ = ∑_i √p_i |i⟩`, a run of stage 2 leaves
`(1/2)∑_i [(x_i + √p_i)|0, i⟩ + (x_i − √p_i)|1, i⟩]` (step 2(b), as printed), so outcome `|0, i⟩` has
probability `(x_i + √p_i)²/4` and outcome `|1, i⟩` has `(x_i − √p_i)²/4`. -/
def Runs : Prop :=
  ∀ (n d : ℕ) (δ : ℝ) (U Q : Op n) (x p : Qubits n → ℝ),
    act U (ket 0) = realState x → act Q (ket 0) = GR.grState p →
    Program.run (fun _ => U) (kpAlg n d δ).prog₁ (ket 0) = realState x ∧
    (∀ i, dist₁ (kpAlg n d δ) U i = x i ^ 2) ∧
    Program.run (boxes U Q) (kpAlg n d δ).prog₂ (ket 0) =
      ∑ i, ((((x i + Real.sqrt (p i)) / 2 : ℝ) : ℂ) • ket (Fin.append ![0] i) +
        (((x i - Real.sqrt (p i)) / 2 : ℝ) : ℂ) • ket (Fin.append ![1] i)) ∧
    (∀ i, dist₂ (kpAlg n d δ) U Q (Fin.append ![0] i) = (x i + Real.sqrt (p i)) ^ 2 / 4) ∧
    (∀ i, dist₂ (kpAlg n d δ) U Q (Fin.append ![1] i) = (x i - Real.sqrt (p i)) ^ 2 / 4)

/-- **KP18 Lemma 4.2**, as its proof supports it. For every `U` with `U|0⟩ = |x⟩`, `x ∈ ℝ^d` real,
and every QRAM: with probability at least `(1 − 1/d^{0.83})(1 − 2/d²)`, Algorithm 4.1 gives
`σ_i = sgn(x_i)` for every `i ∈ S = {i | x_i² ≥ δ²/d}`. -/
def Lemma42 : Prop :=
  ∀ (n d : ℕ) (δ : ℝ), 1 ≤ d → 0 < δ →
  ∀ (U : Op n) (Q : (Qubits n → ℝ) → Op n) (x : Qubits n → ℝ),
    U ∈ unitaryGroup (Qubits n) ℂ → act U (ket 0) = realState x →
    (∀ i, d ≤ toNat i → x i = 0) → IsQRAM Q →
    (1 - signFail d) * (1 - 2 / (d : ℝ) ^ 2) ≤
      jointProb (kpAlg n d δ) U Q
        {ω | ∀ i, δ ^ 2 / d ≤ x i ^ 2 → kpSign ω.1 ω.2 i = Real.sign (x i)}

/-- **KP18 Theorem 4.3**, as its proof supports it. Algorithm 4.1 is chosen from `n`, `d`, `δ`
alone. For every `U` with `U|0⟩ = |x⟩`, `x ∈ ℝ^d` real, and every QRAM: every output `x̃` has
`‖x̃‖₂ = 1`, and with probability at least `(1 − 1/d^{0.83})(1 − 2/d² − 2/d^{11} − 1/d^{12d})` the
output lies in `ℝ^d` and `‖x̃ − x‖₂ ≤ √7 δ`. -/
def Theorem43 : Prop :=
  ∀ (n d : ℕ) (δ : ℝ), 1 ≤ d → 0 < δ →
  ∀ (U : Op n) (Q : (Qubits n → ℝ) → Op n) (x : Qubits n → ℝ),
    U ∈ unitaryGroup (Qubits n) ℂ → act U (ket 0) = realState x →
    (∀ i, d ≤ toNat i → x i = 0) → IsQRAM Q →
    (∀ ω₁ ω₂, ∑ i, (kpAlg n d δ).output ω₁ ω₂ i ^ 2 = 1) ∧
    (1 - signFail d) * (1 - stage1Fail d) ≤
      outProb (kpAlg n d δ) U Q
        {y | (∀ i, d ≤ toNat i → y i = 0) ∧
          Real.sqrt (∑ i, (y i - x i) ^ 2) ≤ Real.sqrt 7 * δ}

/-- **The cost of Algorithm 4.1, from its programs.** For `d ≥ 2` and `δ > 0` each stage has
`N = ⌈36 d ln d / δ²⌉` runs. Over all runs, `U` is called `N` times forward (stage 1) and `N` times
controlled (stage 2), never inverted; the QRAM box is called `N` times controlled and in no other
way. -/
def Cost : Prop :=
  ∀ (n d : ℕ) (δ : ℝ),
    (2 ≤ d → 0 < δ → (kpAlg n d δ).N = ⌈36 * (d : ℝ) * Real.log d / δ ^ 2⌉₊) ∧
    uCalls (kpAlg n d δ) .fwd = (kpAlg n d δ).N ∧
    uCalls (kpAlg n d δ) .ctrl = (kpAlg n d δ).N ∧
    uCalls (kpAlg n d δ) .inv = 0 ∧
    uCalls (kpAlg n d δ) .ctrlInv = 0 ∧
    qramCalls (kpAlg n d δ) .ctrl = (kpAlg n d δ).N ∧
    qramCalls (kpAlg n d δ) .fwd = 0 ∧
    qramCalls (kpAlg n d δ) .inv = 0 ∧
    qramCalls (kpAlg n d δ) .ctrlInv = 0

/-- The statement of item `KPTOMO`. -/
def Statement : Prop :=
  Fact41 ∧ Runs ∧ Lemma42 ∧ Theorem43 ∧ Cost

end

end QCertBench.KPTOMO
