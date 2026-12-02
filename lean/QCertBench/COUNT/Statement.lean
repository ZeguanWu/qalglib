import QCertBench.COUNT.Defs
import QCertBench.MEDIAN.Statement

/-!
# COUNT: quantum counting (statement)

Item `COUNT` (`items/COUNT/ITEM.md`), library block `count`, the target of family CNT. The
definitions are in `QCertBench.COUNT.Defs`, whose header records the model. `Est_Amp`, `Λ_M`, `Q`,
`estimate` and `mirror` are AE's (accepted 2026-10-31), the boxes and `goodProb` AA's, `F_P` DFT's,
the QFT circuit QFT's, the measurement CIRCUIT's, `condOp` KICKBACK's and `IsMedian` MEDIAN's. This
file states; it proves nothing. `QCertBench.COUNT.Main` states `statement : Statement`, which step 3
proves.

## Target

G. Brassard, P. Høyer, A. Tapp, *Quantum counting*, arXiv:quant-ph/9805082v1 (library source
`BHT`), §4 (pp. 7–10): algorithm `Count(F, P)`, **Theorem 5**, **Corollary 2**, and the sentence
after it on `Maj(k, Count)`. BHT's proof of Theorem 5 is incomplete: it bounds `⟨R|R⟩ < 2/5` by
"extensive algebraic manipulation" and defers the `8/π²` bound to "the final version of this paper"
(library issue CNT-1). The final version is G. Brassard, P. Høyer, M. Mosca, A. Tapp,
arXiv:quant-ph/0005055v1 (library source `BHMT`), whose `Count(f, M)` and **Theorem 13** (pp. 20–21)
complete it through Theorem 12 (item AE). Every formula was checked against rendered pages of the
PDFs on 2026-11-09.

* `Reduction`: `W` is unitary and `W|0⟩` is the uniform superposition; `a = t/N` (BHMT p. 20);
  BHT's `Count(F, P)` (with `F_P` in step 4) has the outcome law of BHMT's `Count(f, P)` (with
  `F_P⁻¹`) under the relabeling `y ↦ P − y` (read modulo `P`), which leaves the output unchanged.
  The last fact also covers step 4's optional replacement `f̃ ← P − f̃`.
* `Theorem13`: BHMT Theorem 13 for every `M > 0` and every `k`, with `𝒜 = W`.
* `Theorem5`: BHT Theorem 5 for every `P ≥ 4`.
* `Corollary2`: BHT Corollary 2, for every `c` such that `c√N` is a positive integer, without its
  count sentence.
* `RegisterProgram`: for `P = 2^p`, the program `countProgram p n`. It covers: controlled `G_F`;
  `C_F = Λ_{2^p}(G_F)`; outcome probabilities equal to those of `Count(F, 2^p)`; the evaluations of
  `F` it makes, which replace the printed "`P`" and "exactly `c√N`" (issue CNT-4); and Theorem 5
  and Corollary 2 for its outcomes.
* `MedianBoost`: `Maj(k, Count)` with the median in place of the majority (library issue CNT-2).
  `k ≥ C log(1/δ)` independent runs and a median are within BHMT's `k = 1` bound, which is at most
  BHT's, except with probability `δ`. The constant `C` is chosen first, and the cost of the `k` runs
  is stated.

## Not stated (see `ITEM.md`)

* BHT Corollary 3 (`CountRel`) and Corollary 4 (exact counting), under rule 5. Their proofs are
  sketches, and neither BHT nor BHMT proves the printed claims (issues CNT-2, CNT-5, CNT-6).
* "`P` evaluations of `F`" and "exactly `c√N` evaluations of `F`" as printed (issue CNT-4).
* The steps of BHT's own proof of Theorem 5 that BHMT's route replaces: Eq. (9), the cases for `f`,
  and `⟨R|R⟩ < 2/5` (CNT-1). Also step 3, the optional measurement of the second register.
* `N` not a power of 2 (library issue CNT-3; BHMT's `𝒜 = F_N`), and BHT's optimality remark, which
  rests on Beals et al.
-/

namespace QCertBench.COUNT

open QCertBench.CIRCUIT QCertBench.Query Matrix
open MeasureTheory

noncomputable section

/-- **The reduction to amplitude estimation.** For every `n` and every `F`:
* `W` is unitary, and `W|0⟩ = 2^{−n/2} ∑_x |x⟩` (BHT p. 8);
* `a = t/N` for `𝒜 = W` and `χ = F` (BHMT p. 20: "we then have `a = ⟨Ψ₁|Ψ₁⟩ = t/N`");
* for every `P > 0`, BHT's `Count(F, P)` measures `y` with the probability that BHMT's
  `Est_Amp(W, F, P)` measures `P − y` (read modulo `P`, AE's `mirror`); the two outputs agree, so
  step 4's replacement `f̃ ← P − f̃` does not change the output. -/
def Reduction : Prop :=
  ∀ (n : ℕ) (F : Qubits n → Fin 2),
    walsh n ∈ unitaryGroup (Qubits n) ℂ ∧
    act (walsh n) (ket 0) = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ • ∑ x : Qubits n, ket x ∧
    AA.goodProb F (act (walsh n) (ket 0)) = (solutions F : ℝ) / 2 ^ n ∧
    ∀ (P : ℕ) [NeZero P] (y : Fin P),
      countProb P F y = AE.estAmpProb P (walsh n) F (AE.mirror y) ∧
      output (2 ^ n) P (AE.mirror y : Fin P) = output (2 ^ n) P y

/-- The conclusion of BHMT Theorem 13, for a distribution `Pr` on the outcomes `y` of a register
with the integer labels `lab y`, the output being `t′ = N sin²(π lab(y)/M)`. It says that `Pr` is a
distribution, and:
* `|t′ − t| ≤ 2π√(t(N−t))/M + π²N/M²` with probability at least `8/π²` (`k = 1`);
* `|t′ − t| ≤ 2πk√(t(N−t))/M + π²k²N/M²` with probability greater than `1 − 1/(2(k − 1))`, for
  every integer `k ≥ 2`;
* if `t = 0`, then `t′ = 0` with certainty;
* if `t = N` and `M` is even, then `t′ = N` with certainty. -/
def Theorem13Conclusion {Y : Type} [Fintype Y] (N M t : ℕ) (lab : Y → ℕ) (Pr : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ Pr y) ∧ ∑ y, Pr y = 1 ∧
  8 / Real.pi ^ 2 ≤
    ∑ y ∈ Finset.univ.filter (fun y => |output N M (lab y) - t| ≤ bhmtBound N M 1 t), Pr y ∧
  (∀ k : ℕ, 2 ≤ k →
    1 - 1 / (2 * ((k : ℝ) - 1)) <
      ∑ y ∈ Finset.univ.filter (fun y => |output N M (lab y) - t| ≤ bhmtBound N M k t), Pr y) ∧
  (t = 0 → ∑ y ∈ Finset.univ.filter (fun y => output N M (lab y) = 0), Pr y = 1) ∧
  (t = N → Even M → ∑ y ∈ Finset.univ.filter (fun y => output N M (lab y) = N), Pr y = 1)

/-- **BHMT Theorem 13** (Counting), for every `M > 0` and every `F` on `N = 2^n` labels:
`Count(f, M)` outputs `t′ = N × Est_Amp(W, F, M)`, with BHMT's `𝒜 = W` for `N` a power of 2. -/
def Theorem13 : Prop :=
  ∀ (n : ℕ) (F : Qubits n → Fin 2) (M : ℕ) [NeZero M],
    Theorem13Conclusion (2 ^ n) M (solutions F) (fun y : Fin M => (y : ℕ))
      (AE.estAmpProb M (walsh n) F)

/-- The conclusion of BHT Theorem 5, for a distribution `Pr` on the outcomes `y` of a register with
the integer labels `lab y`, the output being `t̃ = N sin²(π lab(y)/P)`: `Pr` is a distribution, and
`|t − t̃| < (2π/P)√(tN) + (π²/P²)N` with probability at least `8/π²`. -/
def Theorem5Conclusion {Y : Type} [Fintype Y] (N P t : ℕ) (lab : Y → ℕ) (Pr : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ Pr y) ∧ ∑ y, Pr y = 1 ∧
  8 / Real.pi ^ 2 ≤
    ∑ y ∈ Finset.univ.filter (fun y => |(t : ℝ) - output N P (lab y)| < bhtBound N P t), Pr y

/-- **BHT Theorem 5.** For every `F : {0, …, N − 1} → {0, 1}` with `N = 2^n` and
`t = |F⁻¹(1)| ≤ N/2`, and every `P ≥ 4`, the output `t̃` of `Count(F, P)` satisfies
`|t − t̃| < (2π/P)√(tN) + (π²/P²)N` with probability at least `8/π²`. -/
def Theorem5 : Prop :=
  ∀ (n : ℕ) (F : Qubits n → Fin 2), (solutions F : ℝ) ≤ 2 ^ n / 2 →
    ∀ (P : ℕ) [NeZero P], 4 ≤ P →
      Theorem5Conclusion (2 ^ n) P (solutions F) (fun y : Fin P => (y : ℕ)) (countProb P F)

/-- **BHT Corollary 2**, without its count sentence (issue CNT-4; see `RegisterProgram`). For every
`F` as in Theorem 5 and every real `c` such that `P = c√N` is a positive integer, the output `t̃` of
`Count(F, c√N)` satisfies `|t − t̃| < (2π/c)√t + π²/c²` with probability at least `8/π²`. -/
def Corollary2 : Prop :=
  ∀ (n : ℕ) (F : Qubits n → Fin 2), (solutions F : ℝ) ≤ 2 ^ n / 2 →
    ∀ (P : ℕ) [NeZero P] (c : ℝ), (P : ℝ) = c * Real.sqrt (2 ^ n) →
      8 / Real.pi ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin P =>
            |(solutions F : ℝ) - output (2 ^ n) P y| <
              2 * Real.pi / c * Real.sqrt (solutions F) + Real.pi ^ 2 / c ^ 2),
          countProb P F y

/-- **`Count(F, 2^p)` as a program.** The program is fixed by `p` and `n` before `F`.
* **What it calls** (issue CNT-4, with `P = 2^p`): controlled `S_F` `P − 1` times, and no other
  call of `F`. These are the `P − 1` Grover iterations of `C_F`, one evaluation of `F` each.

For every `F`:
* a round `ctrlGrover` performs controlled `G_F`;
* `cf` performs `C_F = Λ_{2^p}(G_F)`, as KICKBACK's `∑_x |x⟩⟨x| ⊗ G_F^x`;
* its outcome `y` has the probability of the outcome `toNat y` of `Count(F, 2^p)`;
* BHT Theorem 5 holds for its outcomes when `t ≤ N/2` and `2^p ≥ 4`;
* BHT Corollary 2 holds for its outcomes when `t ≤ N/2` and `2^p = c√N`. -/
def RegisterProgram : Prop :=
  (∀ p n : ℕ,
    (countProgram p n).calls CBox.F Call.ctrl = 2 ^ p - 1 ∧
    (countProgram p n).queries = 2 ^ p - 1) ∧
  ∀ (p n : ℕ) (F : Qubits n → Fin 2),
    (ctrlGrover n).eval (cBoxes F) = controlled (grover F) ∧
    (cf p n).eval (cBoxes F) = KICKBACK.condOp (fun x : Qubits p => grover F ^ toNat x) ∧
    (∀ y : Qubits p, programProb p F y = countProb (2 ^ p) F (QFT.labelEquiv p y)) ∧
    ((solutions F : ℝ) ≤ 2 ^ n / 2 → 4 ≤ 2 ^ p →
      Theorem5Conclusion (2 ^ n) (2 ^ p) (solutions F) (toNat (n := p)) (programProb p F)) ∧
    ((solutions F : ℝ) ≤ 2 ^ n / 2 → ∀ c : ℝ, ((2 ^ p : ℕ) : ℝ) = c * Real.sqrt (2 ^ n) →
      8 / Real.pi ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : Qubits p =>
            |(solutions F : ℝ) - output (2 ^ n) (2 ^ p) (toNat y)| <
              2 * Real.pi / c * Real.sqrt (solutions F) + Real.pi ^ 2 / c ^ 2),
          programProb p F y)

/-- **`Maj(k, Count)` with the median** (BHT p. 10, the sentence after Corollary 2, repaired as in
library issue CNT-2; Montanaro's Lemma 1, item MEDIAN). There is a constant `C`, chosen first, with
the following property. Take any `δ > 0` and any number of runs `k ≥ C log(1/δ)`, any `F` as in
Theorem 5, and any `P > 0`. Let `Y i` be `k` independent outcomes of `Count(F, P)`. Then some median
of the outputs `N sin²(π Y_i/P)` misses `t` by more than `2π√(t(N−t))/P + π²N/P²` with probability
at most `δ`. That bound is BHMT's, and it is at most BHT's `(2π/P)√(tN) + (π²/P²)N`. For `P = 2^p`
the `k` runs together call controlled `S_F` `k(P − 1)` times. -/
def MedianBoost : Prop :=
  ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, C * Real.log (1 / δ) ≤ k →
    (∀ (n : ℕ) (F : Qubits n → Fin 2), (solutions F : ℝ) ≤ 2 ^ n / 2 →
      ∀ (P : ℕ) [NeZero P] (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (Y : Fin k → Ω → Fin P),
        (∀ i, Measurable (Y i)) → ProbabilityTheory.iIndepFun Y μ →
        (∀ (i : Fin k) (y : Fin P), μ.real {ω | Y i ω = y} = countProb P F y) →
        μ.real {ω | ∃ med, MEDIAN.IsMedian (fun i => output (2 ^ n) P (Y i ω)) med ∧
          bhmtBound (2 ^ n) P 1 (solutions F) < |med - solutions F|} ≤ δ) ∧
    (∀ p n : ℕ,
      ((List.replicate k (countProgram p n)).map (Program.calls CBox.F Call.ctrl)).sum =
        k * (2 ^ p - 1))

/-- The statement of item `COUNT`. -/
def Statement : Prop :=
  Reduction ∧ Theorem13 ∧ Theorem5 ∧ Corollary2 ∧ RegisterProgram ∧ MedianBoost

end

end QCertBench.COUNT
