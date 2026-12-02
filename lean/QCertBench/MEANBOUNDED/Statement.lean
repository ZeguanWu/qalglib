import QCertBench.MEANBOUNDED.Defs

/-!
# MEANBOUNDED (with MEANL2, MEANVAR): Montanaro's Theorem 3, Lemma 4 and Theorem 5 (statement)

Combined item `MEANBOUNDED` (`items/MEANBOUNDED/ITEM.md`, trial of `cost/COMBINED_ITEMS_2026-11-11.md`),
with one named claim per library block: `MeanBounded` (block `meanbounded`, item 136), `MeanL2`
(block `meanl2`, item 138) and `MeanVar` (block `meanvar`, item 139). The programs and outputs are
in `QCertBench.MEANBOUNDED.Defs`, whose header records the model. This file states; it proves
nothing. `QCertBench.MEANBOUNDED.Main` states `statement : Statement`.

## Target

A. Montanaro, *Quantum speedup of Monte Carlo methods*, arXiv:1504.06987**v3** (library `Mont`):

* **Theorem 3** (p. 8–9): "Let `|ψ⟩` be defined as in Algorithm 1 and set `U = 2|ψ⟩⟨ψ| − I`.
  Algorithm 1 uses `O(log 1/δ)` copies of the state `𝒜|0ⁿ⟩`, uses `U` `O(t log 1/δ)` times, and
  outputs an estimate `μ̃` such that `|μ̃ − 𝔼[v(𝒜)]| ≤ C(√𝔼[v(𝒜)]/t + 1/t²)` with probability at least
  `1 − δ`, where `C` is a universal constant." With the proof's display of `|ψ⟩` and
  `⟨ψ|P|ψ⟩ = ∑_x |α_x|²φ(x) = 𝔼[v(𝒜)]`, and the remark "`U = 2|ψ⟩⟨ψ| − I` can be implemented with
  one use each of `𝒜` and `𝒜⁻¹`".
* **Lemma 4** (p. 10): "Let `|ψ⟩ = 𝒜|0ⁿ⟩`, `U = 2|ψ⟩⟨ψ| − I`. Algorithm 2 uses
  `O(log(1/ε) log log(1/ε))` copies of `|ψ⟩`, uses `U` `O((1/ε) log^{3/2}(1/ε) log log(1/ε))` times,
  and estimates `𝔼[v(𝒜)]` up to additive error `ε(‖v(𝒜)‖₂ + 1)²` with probability at least `4/5`."
* **Theorem 5** (p. 12): "Let `|ψ⟩ = 𝒜|0ⁿ⟩`, `U = 2|ψ⟩⟨ψ| − I`. Algorithm 3 uses
  `O(log(σ/ε) log log(σ/ε))` copies of `|ψ⟩`, uses `U` `O((σ/ε) log^{3/2}(σ/ε) log log(σ/ε))` times,
  and estimates `𝔼[v(𝒜)]` up to additive error `ε` with success probability at least `2/3`."

## Readings (all in `ITEM.md`)

* **Big-O** as constants chosen first (`∃ C K C₀ …`), including Montanaro's universal constant `D`
  of Algorithm 2 and the number `R′` of repetitions of Algorithm 2 in Algorithm 3. The algorithms
  are definitions of `Defs` that take these constants, so each program is fixed before the code.
* **Ranges.** Correctness on the source's ranges: every `t ≥ 1` and `δ > 0` (Theorem 3), every
  `0 < ε < 1/2` (Lemma 4), every `σ > 0` and `0 < ε < 4σ` (Theorem 5). The cost bounds as
  `δ, ε/σ → 0`: for `δ ≤ 1/2` (at least one run is needed, while `log(1/δ) → 0` as `δ → 1`), and for
  `ε ≤ ε₀`, resp. `ε ≤ ε₀σ`, with `ε₀ > 0` chosen with the constants (`log log(1/ε) ≤ 0` for
  `ε ≥ 1/e`, so the printed bounds cannot hold near `ε = 1/2`; issue MEANBOUNDED-2).
* **Success** as the failure probability: at most `δ`, `1/5`, `1/3`. Errors are non-strict (`≤`).
* **Probability model**, as in items AE and MEDIAN: any probability space carrying the outcomes of
  the runs with the programs' outcome laws (`runProb`, `sampleProb`). Independence where the
  algorithms make it and the proofs use it: the runs of each call of Algorithm 1; the executions of
  Algorithm 2 in Algorithm 3, as vectors of outcomes; the sample of Algorithm 3 against all runs.
  Algorithm 3's runs are given for every possible sample `y₀` (each run's law depends on `m̃`), and
  the output uses those of the actual sample.
* **Values.** `0 ≤ v ≤ 1` and `v ≥ 0` hold at every outcome `ℓ`; the variance is `var`.

## Not stated (see `ITEM.md`)

* Theorem 3's two "in particular" sentences (relative error with `t = O(1/(ε√𝔼[v(𝒜)]))`, additive
  error with `t = O(1/ε)`): asserted without a written proof (rule 5, issue MEANBOUNDED-1).
* The efficiency of `W` ("can be implemented efficiently … [59]") and any gate count.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix MeasureTheory ProbabilityTheory

noncomputable section

/-- The phase of `z`: `z/|z|`, and `1` for `z = 0`. -/
def phaseOf (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-! ## `meanbounded`: Theorem 3 -/

/-- **Montanaro's `𝒜|0ⁿ⟩` is a synthesizer** (proof of Theorem 3: `𝒜|0ⁿ⟩ = ∑_x α_x|ψ_x⟩|x⟩` for some
normalised `|ψ_x⟩`; KODIST's R3). With the outcome register first: if `P` is unitary and
`P|0⟩ = ∑_ℓ α_ℓ |ℓ⟩|ψ_ℓ⟩` with unit vectors `ψ_ℓ`, then `P` is a synthesizer for `p(ℓ) = |α_ℓ|²` with
the garbage `(α_ℓ/|α_ℓ|) ψ_ℓ`. -/
def Correspondence : Prop :=
  ∀ (a g : ℕ) (P : Op (a + g)) (α : Qubits a → ℂ) (ψ : Qubits a → State g),
    P ∈ unitaryGroup (Qubits (a + g)) ℂ → (∀ ℓ, ‖ψ ℓ‖ = 1) →
    act P (ket 0) = ∑ ℓ, α ℓ • tensor (ket ℓ) (ψ ℓ) →
    SynthWith a g P (fun ℓ => ‖α ℓ‖ ^ 2) (fun ℓ => phaseOf (α ℓ) • ψ ℓ)

/-- **Montanaro's `|ψ⟩` and its good probability** (proof of Theorem 3). For a synthesizer with
garbage `garb` and a value oracle, and values `f (code ℓ) ∈ [0, 1]`, `prepProg` maps `|0⟩` to
`|ψ⟩ = ∑_ℓ √p(ℓ) |ℓ⟩|garb_ℓ⟩ |0⟩ (√(1 − φ_ℓ)|0⟩ + √φ_ℓ|1⟩)` with `φ_ℓ = f (code ℓ)` (value bits and
ancillas back in `|0⟩`); the probability that the rotation qubit is `1` is `⟨ψ|P|ψ⟩ = ∑_ℓ p(ℓ)φ_ℓ`;
and `unprepProg` is the inverse of `prepProg`. -/
def PsiState : Prop :=
  ∀ (a g b c : ℕ) (f : Qubits b → ℝ) (P : Op (a + g)) (p : Qubits a → ℝ)
    (garb : Qubits a → State g) (Y : Op (a + (b + c))) (code : Qubits a → Qubits b),
    SynthWith a g P p garb → IsValueOracle a b c Y code →
    (∀ ℓ, 0 ≤ f (code ℓ) ∧ f (code ℓ) ≤ 1) →
    (prepProg a g b c f).run (boxes a g b c P Y) (ket 0) =
        ∑ ℓ, ((Real.sqrt (p ℓ) : ℝ) : ℂ) •
          tensor (tensor (ket ℓ) (garb ℓ)) (tensor (ket 0) (wState (f (code ℓ)))) ∧
      AA.goodProb (rotBit a g b c) ((prepProg a g b c f).run (boxes a g b c P Y) (ket 0)) =
        mean p (value f code) ∧
      (unprepProg a g b c f).eval (boxes a g b c P Y) =
        ((prepProg a g b c f).eval (boxes a g b c P Y))ᴴ

/-- **What one run calls** (the remark after Theorem 3, in code calls). A run with `M = 2^m` calls
`P` `M` times, `P†` `M − 1` times (the uses of `U`), `Y` and `Y†` `2M − 1` times each, no controlled
form of either box, and the code `6M − 3` times in all. -/
def RunCounts : Prop :=
  ∀ (a g b c : ℕ) (f : Qubits b → ℝ) (m : ℕ),
    (runProg a g b c f m).calls Box.P Call.fwd = 2 ^ m ∧
    (runProg a g b c f m).calls Box.P Call.inv = 2 ^ m - 1 ∧
    (runProg a g b c f m).calls Box.Y Call.fwd = 2 ^ (m + 1) - 1 ∧
    (runProg a g b c f m).calls Box.Y Call.inv = 2 ^ (m + 1) - 1 ∧
    (∀ i : Box, (runProg a g b c f m).calls i Call.ctrl = 0 ∧
      (runProg a g b c f m).calls i Call.ctrlInv = 0) ∧
    samples (runProg a g b c f m) = 6 * 2 ^ m - 3

/-- **Montanaro Theorem 3.** There are constants `C`, `K` and `C₀ > 0`, chosen first, such that for
every register size, every decoding `dec`, every `t ≥ 1` and every `δ > 0`, Algorithm 1 (`runs C₀ δ`
runs of `runProg … dec (aeBits t)`, `t ≤ 2^{aeBits t} < 2t`, and a median of their outputs) has the
following properties for every synthesizer `P` for `p` and every value oracle `Y` with values in
`[0, 1]`:
* if the runs' outcomes `X i` are independent with the law `runProb`, then some median of the
  outputs misses `μ = 𝔼[v]` by more than `C(√μ/t + 1/t²)` with probability at most `δ`;
* for `δ ≤ 1/2`: at most `K log(1/δ)` copies of `𝒜|0ⁿ⟩` (one per run), at most `K t log(1/δ)` uses
  of `U`, and at most `K t log(1/δ)` calls of the code in all. -/
def Theorem3 : Prop :=
  ∃ C K C₀ : ℝ, 0 < C₀ ∧
    ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (t : ℕ) (δ : ℝ), 1 ≤ t → 0 < δ →
      t ≤ 2 ^ aeBits t ∧ 2 ^ aeBits t < 2 * t ∧
      (∀ (P : Op (a + g)) (p : Qubits a → ℝ) (Y : Op (a + (b + c))) (code : Qubits a → Qubits b),
        IsSynthesizer a g P p → IsValueOracle a b c Y code →
        (∀ ℓ, 0 ≤ value dec code ℓ ∧ value dec code ℓ ≤ 1) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
          (X : Fin (runs C₀ δ) → Ω → Qubits (aeBits t)),
          (∀ i, Measurable (X i)) → iIndepFun X Pr →
          (∀ i y, Pr.real {ω | X i ω = y} = runProb a g b c dec (aeBits t) P Y y) →
          Pr.real {ω | ∃ med, MEDIAN.IsMedian (fun i => runEst (aeBits t) (X i ω)) med ∧
            C * (Real.sqrt (mean p (value dec code)) / t + 1 / (t : ℝ) ^ 2) <
              |med - mean p (value dec code)|} ≤ δ) ∧
      (δ ≤ 1 / 2 →
        ((runs C₀ δ * copiesOf (runProg a g b c dec (aeBits t)) : ℕ) : ℝ) ≤
            K * Real.log (1 / δ) ∧
          ((runs C₀ δ * usesOf (runProg a g b c dec (aeBits t)) : ℕ) : ℝ) ≤
            K * t * Real.log (1 / δ) ∧
          ((runs C₀ δ * samples (runProg a g b c dec (aeBits t)) : ℕ) : ℝ) ≤
            K * t * Real.log (1 / δ))

/-- The claim of block `meanbounded`. -/
def MeanBounded : Prop :=
  Correspondence ∧ PsiState ∧ RunCounts ∧ Theorem3

/-! ## `meanl2`: Lemma 4 -/

/-- **Montanaro Lemma 4.** There are constants `C₀ > 0`, `D` (Montanaro's universal constant of
Algorithm 2), `K` and `ε₀ > 0`, chosen first, such that for every register size, every decoding
`dec` and every `0 < ε < 1/2`, Algorithm 2 (pieces `j = 0, …, k`, `k = l2k ε`, each with `l2Runs C₀ ε j`
runs of `runProg … (l2Dec dec j) (aeBits (l2t D ε))`) has the following properties for every
synthesizer `P` for `p` and every value oracle `Y` with values `≥ 0`:
* if the outcomes `X j i` of the runs of each piece are independent with the law `runProb`, then
  for some medians `μ̃_j` of the pieces' outputs, `|∑_j 2^j μ̃_j − 𝔼[v]| > ε(‖v‖₂ + 1)²`, with
  `‖v‖₂ = √𝔼[v²]`, with probability at most `1/5`;
* for `ε ≤ ε₀`: at most `K log(1/ε) log log(1/ε)` copies of `𝒜|0ⁿ⟩`, and at most
  `K (1/ε) log^{3/2}(1/ε) log log(1/ε)` uses of `U` and calls of the code. -/
def MeanL2 : Prop :=
  ∃ C₀ D K ε₀ : ℝ, 0 < C₀ ∧ 0 < ε₀ ∧
    ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∀ (P : Op (a + g)) (p : Qubits a → ℝ) (Y : Op (a + (b + c))) (code : Qubits a → Qubits b),
        IsSynthesizer a g P p → IsValueOracle a b c Y code → (∀ ℓ, 0 ≤ value dec code ℓ) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
          (X : (j : Fin (l2k ε + 1)) → Fin (l2Runs C₀ ε j) → Ω → Qubits (aeBits (l2t D ε))),
          (∀ j i, Measurable (X j i)) → (∀ j, iIndepFun (X j) Pr) →
          (∀ j i y, Pr.real {ω | X j i ω = y} =
            runProb a g b c (l2Dec dec j) (aeBits (l2t D ε)) P Y y) →
          Pr.real {ω | ∃ μ : Fin (l2k ε + 1) → ℝ,
            (∀ j, MEDIAN.IsMedian (fun i => runEst (aeBits (l2t D ε)) (X j i ω)) (μ j)) ∧
            ε * (Real.sqrt (secondMoment p (value dec code)) + 1) ^ 2 <
              |l2Out μ - mean p (value dec code)|} ≤ 1 / 5) ∧
      (ε ≤ ε₀ →
        ((∑ j : Fin (l2k ε + 1), l2Runs C₀ ε j *
            copiesOf (runProg a g b c (l2Dec dec j) (aeBits (l2t D ε))) : ℕ) : ℝ) ≤
            K * Real.log (1 / ε) * Real.log (Real.log (1 / ε)) ∧
          ((∑ j : Fin (l2k ε + 1), l2Runs C₀ ε j *
            usesOf (runProg a g b c (l2Dec dec j) (aeBits (l2t D ε))) : ℕ) : ℝ) ≤
            K * (1 / ε) * Real.log (1 / ε) ^ ((3 : ℝ) / 2) * Real.log (Real.log (1 / ε)) ∧
          ((∑ j : Fin (l2k ε + 1), l2Runs C₀ ε j *
            samples (runProg a g b c (l2Dec dec j) (aeBits (l2t D ε))) : ℕ) : ℝ) ≤
            K * (1 / ε) * Real.log (1 / ε) ^ ((3 : ℝ) / 2) * Real.log (Real.log (1 / ε)))

/-! ## `meanvar`: Theorem 5 -/

/-- **Montanaro Theorem 5.** There are constants `C₀ > 0`, `D`, `K`, `ε₀ > 0` and a number `R′` of
repetitions, chosen first, such that for every register size, every decoding `dec`, every `σ > 0` and
every `0 < ε < 4σ`, Algorithm 3 has the following properties for every synthesizer `P` for `p` and
every value oracle `Y` with `Var(v) ≤ σ²`. Write `ε′ = ε/(32σ)` (step 4's accuracy) and `k`, `t₀`,
`R_j` for Algorithm 2's at `ε′`.
* Let the sample `V` have the law `sampleProb`, and for every possible sample `y₀`, part `s` and
  execution `r < R′` let `E (y₀, s, r)` hold the outcomes of Algorithm 2's runs on part `s`
  (`runProb` with `l2Dec (varDec dec σ y₀ s) j`). If `V` is independent of all of them, the
  executions are independent, and the runs of each piece of an execution are independent, then the
  output `varEst` (with the runs of the actual sample) misses `𝔼[v]` by more than `ε` with
  probability at most `1/3`.
* For `ε ≤ ε₀σ` and every sample `y₀`: at most `K log(σ/ε) log log(σ/ε)` copies of `𝒜|0ⁿ⟩` (the
  sample's and the runs'), and at most `K (σ/ε) log^{3/2}(σ/ε) log log(σ/ε)` uses of `U` and calls of
  the code (the sample's two included). -/
def MeanVar : Prop :=
  ∃ (C₀ D K ε₀ : ℝ) (R' : ℕ), 0 < C₀ ∧ 0 < ε₀ ∧
    ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (σ ε : ℝ), 0 < σ → 0 < ε → ε < 4 * σ →
      (∀ (P : Op (a + g)) (p : Qubits a → ℝ) (Y : Op (a + (b + c))) (code : Qubits a → Qubits b),
        IsSynthesizer a g P p → IsValueOracle a b c Y code → var p (value dec code) ≤ σ ^ 2 →
        ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
          (V : Ω → Qubits b)
          (E : Qubits b × Bool × Fin R' → Ω → (j : Fin (l2k (ε / (32 * σ)) + 1)) →
            Fin (l2Runs C₀ (ε / (32 * σ)) j) → Qubits (aeBits (l2t D (ε / (32 * σ))))),
          Measurable V → (∀ e, Measurable (E e)) →
          IndepFun V (fun ω e => E e ω) Pr → iIndepFun E Pr →
          (∀ e j, iIndepFun (fun i ω => E e ω j i) Pr) →
          (∀ v, Pr.real {ω | V ω = v} = sampleProb a g b c P Y v) →
          (∀ y₀ s r j i y, Pr.real {ω | E (y₀, s, r) ω j i = y} =
            runProb a g b c (l2Dec (varDec dec σ y₀ s) j) (aeBits (l2t D (ε / (32 * σ)))) P Y y) →
          Pr.real {ω | ε < |varEst dec σ (V ω) (fun sr => E (V ω, sr) ω) -
            mean p (value dec code)|} ≤ 1 / 3) ∧
      (ε ≤ ε₀ * σ → ∀ y₀ : Qubits b,
        ((copiesOf (sampleProg a g b c) + ∑ s : Bool, R' * ∑ j : Fin (l2k (ε / (32 * σ)) + 1),
            l2Runs C₀ (ε / (32 * σ)) j * copiesOf (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
              (aeBits (l2t D (ε / (32 * σ))))) : ℕ) : ℝ) ≤
            K * Real.log (σ / ε) * Real.log (Real.log (σ / ε)) ∧
          ((usesOf (sampleProg a g b c) + ∑ s : Bool, R' * ∑ j : Fin (l2k (ε / (32 * σ)) + 1),
            l2Runs C₀ (ε / (32 * σ)) j * usesOf (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
              (aeBits (l2t D (ε / (32 * σ))))) : ℕ) : ℝ) ≤
            K * (σ / ε) * Real.log (σ / ε) ^ ((3 : ℝ) / 2) * Real.log (Real.log (σ / ε)) ∧
          ((samples (sampleProg a g b c) + ∑ s : Bool, R' * ∑ j : Fin (l2k (ε / (32 * σ)) + 1),
            l2Runs C₀ (ε / (32 * σ)) j * samples (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
              (aeBits (l2t D (ε / (32 * σ))))) : ℕ) : ℝ) ≤
            K * (σ / ε) * Real.log (σ / ε) ^ ((3 : ℝ) / 2) * Real.log (Real.log (σ / ε)))

/-- The statement of the combined item: one claim per block. -/
def Statement : Prop :=
  MeanBounded ∧ MeanL2 ∧ MeanVar

end

end QCertBench.MEANBOUNDED
