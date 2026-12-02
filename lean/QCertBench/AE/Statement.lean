import QCertBench.AE.Defs
import QCertBench.MEDIAN.Statement

/-!
# AE: amplitude estimation (statement)

Item `AE` (`items/AE/ITEM.md`), library block `ae`, the target of family AE. The definitions are in
`QCertBench.AE.Defs`, whose header records the model. `S_M(ω)`, `d` and `Prob(X = x)` are
BHMTPHASE's (accepted 2026-10-31), `Q`, the boxes and `goodProb` AA's (accepted 2026-10-28), the
measurement CIRCUIT's, phase estimation QPE's, and `IsMedian` MEDIAN's. This file states; it proves
nothing. `QCertBench.AE.Main` states `statement : Statement`, which step 3 proves.

## Target

G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
arXiv:quant-ph/0005055v1 (library source `BHMT`), §2 Eqs. (3)–(6) (p. 6) and §4 (pp. 15–20): Lemma 7,
Eq. (14) with the sentence after it, Algorithm `Est_Amp`, and **Theorem 12** with the displays of its
proof. The median sentence of the library block is A. Montanaro, arXiv:1504.06987v3, the sentence
after Theorem 2 and the proof of Theorem 3, applied to Theorem 12 with MEDIAN's Lemma 1. Every
formula was checked against rendered pages of the PDFs on 2026-10-31.

* `Lemma7`: BHMT Lemma 7.
* `Eigenphases`: BHMT Eqs. (3)–(6) for `Q`, for `0 < a < 1`.
* `Lambda14`: BHMT Eq. (14) and the sentence after it.
* `FirstMeasurement`: the measurement of the first register, in CIRCUIT's model.
* `ProofDisplays`: the displays of the proof of Theorem 12, for `0 < a < 1`: the state after step 3
  and after step 4, with the sign kept, and "an equally weighted mixture" as the outcome
  probabilities.
* `Mirror`: "the probability of measuring `|y⟩` given the state `F_M⁻¹|S_M(1 − θ_a/π)⟩` is equal to
  the probability of measuring `|M − y⟩` given the state `F_M⁻¹|S_M(θ_a/π)⟩`", with `M − y` read
  modulo `M` (issue AE-5), and `sin²(π(M − y)/M) = sin²(πy/M)`.
* `Degenerate`: the cases `a = 0` and `a = 1`, which the theorem covers and Eqs. (3)–(6) do not
  (issue AE-4): `Q` acts on `𝒜|0⟩` as `1` and as `−1`, so `Est_Amp` is phase estimation of the
  phases `0` and `1/2`.
* `Theorem12`: BHMT Theorem 12 for every `M > 0` (issue AE-2), without its count sentence (issue
  AE-1): the output and its range; the error bound with probability at least `8/π²` for `k = 1`, also
  for `M ≤ 2` (issue AE-3), and greater than `1 − 1/(2(k − 1))` for `k ≥ 2`; `a = 0` and `a = 1` with
  `M` even.
* `RegisterProgram`: for `M = 2^m`, the program `estAmpProgram m n`: controlled-`Q`; `Λ_{2^m}(Q)`; the
  program is QPE's on `𝒜|0⟩` with the devices controlled-`Q^{2^j}`; its outcome probabilities are
  those of `Est_Amp`; the counts of what it actually calls (issue AE-1); and Theorem 12 for it.
* `MedianBoost`: `t ≥ C log(1/δ)` independent runs and a median, within the `k = 1` error of `a` except
  with probability `δ`, with the constant `C` chosen first, and the cost of the `t` runs.

## Not stated (see `ITEM.md`)

* "It uses exactly `M` evaluations of `f`" as printed (issue AE-1, reading R4).
* Relative-error variants: Ambainis arXiv:1010.4458v2 Theorem 4 is cited without proof, and the proof
  in Ambainis arXiv:quant-ph/0609168v1 Theorem 2 does not give its printed claims (issue AE-6).
* Theorems 13 and 15 and Corollary 14 of BHMT (counting): block `count`.
* A circuit for `F_M` with `M` not a power of two (library issue AE-2), and any gate count (BHMT
  counts evaluations only).
-/

namespace QCertBench.AE

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace Kronecker
open MeasureTheory

noncomputable section

/-- **BHMT Lemma 7.** If `a = sin²θ_a` and `ã = sin²θ̃_a` with `0 ≤ θ_a, θ̃_a ≤ 2π`, then
`|θ̃_a − θ_a| ≤ ε` implies `|ã − a| ≤ 2ε√(a(1−a)) + ε²`. -/
def Lemma7 : Prop :=
  ∀ a a' θ θ' ε : ℝ, a = Real.sin θ ^ 2 → a' = Real.sin θ' ^ 2 →
    0 ≤ θ → θ ≤ 2 * Real.pi → 0 ≤ θ' → θ' ≤ 2 * Real.pi →
    |θ' - θ| ≤ ε → |a' - a| ≤ 2 * ε * Real.sqrt (a * (1 - a)) + ε ^ 2

/-- **BHMT Eqs. (3)–(6).** For a unitary `𝒜` with `0 < a < 1` and `θ_a` as in Eq. (5): `|Ψ_±⟩` are
orthonormal (Eq. (3)), they are eigenvectors of `Q` with the eigenvalues `e^{±ı2θ_a}` (Eq. (4)), and
`𝒜|0⟩ = (−ı/√2)(e^{ıθ_a}|Ψ₊⟩ − e^{−ıθ_a}|Ψ₋⟩)` (Eq. (6)). -/
def Eigenphases : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    0 < AA.goodProb χ (act U (ket 0)) → AA.goodProb χ (act U (ket 0)) < 1 →
    ∀ θ : ℝ, Real.sin θ ^ 2 = AA.goodProb χ (act U (ket 0)) → 0 ≤ θ → θ ≤ Real.pi / 2 →
      ‖eigenPlus χ (act U (ket 0))‖ = 1 ∧ ‖eigenMinus χ (act U (ket 0))‖ = 1 ∧
      ⟪eigenPlus χ (act U (ket 0)), eigenMinus χ (act U (ket 0))⟫_ℂ = 0 ∧
      act (iterOp U χ) (eigenPlus χ (act U (ket 0))) =
        Complex.exp (Complex.I * (2 * θ : ℝ)) • eigenPlus χ (act U (ket 0)) ∧
      act (iterOp U χ) (eigenMinus χ (act U (ket 0))) =
        Complex.exp (-Complex.I * (2 * θ : ℝ)) • eigenMinus χ (act U (ket 0)) ∧
      act U (ket 0) = (-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) •
        (Complex.exp (Complex.I * (θ : ℝ)) • eigenPlus χ (act U (ket 0)) -
          Complex.exp (-Complex.I * (θ : ℝ)) • eigenMinus χ (act U (ket 0)))

/-- **BHMT Eq. (14)** and the sentence after it. For any `M` and any unitary `V`:
`Λ_M(V)|j⟩|u⟩ = |j⟩(V^j|u⟩)`; and if `|u⟩` is an eigenvector of `V` with eigenvalue `e^{2πıω}`, then
`Λ_M(V)` maps `|j⟩|u⟩` to `e^{2πıωj}|j⟩|u⟩`. -/
def Lambda14 : Prop :=
  ∀ (M n : ℕ) (V : Op n), V ∈ unitaryGroup (Qubits n) ℂ →
    (∀ (j : Fin M) (u : State n),
      jointAct (lambdaOp M V) (pair (EuclideanSpace.single j 1) u) =
        pair (EuclideanSpace.single j 1) (act (V ^ (j : ℕ)) u)) ∧
    (∀ (u : State n) (ω : ℝ), act V u = Complex.exp (2 * Real.pi * Complex.I * ω) • u →
      ∀ j : Fin M,
        jointAct (lambdaOp M V) (pair (EuclideanSpace.single j 1) u) =
          Complex.exp (2 * Real.pi * Complex.I * ((ω * (j : ℕ) : ℝ) : ℂ)) •
            pair (EuclideanSpace.single j 1) u)

/-- **The measurement of the first register** (BHMT step 5): the projections `|y⟩⟨y| ⊗ I` form a
projective measurement, and outcome `y` has the probability `∑_z |φ_{(y, z)}|²`. -/
def FirstMeasurement : Prop :=
  ∀ M n : ℕ, IsProjMeas (firstMeas M n) ∧
    ∀ (φ : JointState M n) (y : Fin M), prob (firstMeas M n) φ y = ∑ z : Qubits n, ‖φ (y, z)‖ ^ 2

/-- **The displays of the proof of BHMT Theorem 12.** For `0 < a < 1`, `θ_a` as in Eq. (5) and every
`M > 0`, with `−ı/√2` kept where BHMT write "ignoring global phase":
* after step 3, `(−ı/√2)(e^{ıθ_a}|S_M(θ_a/π)⟩|Ψ₊⟩ − e^{−ıθ_a}|S_M(1 − θ_a/π)⟩|Ψ₋⟩)`;
* after step 4, the same with `F_M⁻¹` on the first register;
* "an equally weighted mixture": `Prob(y) = ½ Prob(X = y | θ_a/π) + ½ Prob(X = y | 1 − θ_a/π)`, in
  terms of BHMTPHASE's `Prob(X = x)` (its Theorem 11). -/
def ProofDisplays : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    0 < AA.goodProb χ (act U (ket 0)) → AA.goodProb χ (act U (ket 0)) < 1 →
    ∀ θ : ℝ, Real.sin θ ^ 2 = AA.goodProb χ (act U (ket 0)) → 0 ≤ θ → θ ≤ Real.pi / 2 →
    ∀ (M : ℕ) [NeZero M],
      jointAct (lambdaOp M (iterOp U χ)) (jointAct (DFT.dft M ⊗ₖ (1 : Op n))
          (pair (EuclideanSpace.single 0 1) (act U (ket 0)))) =
        (-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) •
          (Complex.exp (Complex.I * (θ : ℝ)) •
              pair (BHMTPHASE.fourierState M (θ / Real.pi)) (eigenPlus χ (act U (ket 0))) -
            Complex.exp (-Complex.I * (θ : ℝ)) •
              pair (BHMTPHASE.fourierState M (1 - θ / Real.pi)) (eigenMinus χ (act U (ket 0)))) ∧
      estAmpState M U χ =
        (-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) •
          (Complex.exp (Complex.I * (θ : ℝ)) •
              pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹
                (BHMTPHASE.fourierState M (θ / Real.pi))) (eigenPlus χ (act U (ket 0))) -
            Complex.exp (-Complex.I * (θ : ℝ)) •
              pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹
                (BHMTPHASE.fourierState M (1 - θ / Real.pi))) (eigenMinus χ (act U (ket 0)))) ∧
      ∀ y : Fin M,
        estAmpProb M U χ y =
          1 / 2 * BHMTPHASE.outcomeProb M (θ / Real.pi) y +
            1 / 2 * BHMTPHASE.outcomeProb M (1 - θ / Real.pi) y

/-- **BHMT, proof of Theorem 12: the symmetry step.** For `0 < ω < 1` (BHMT's `ω = θ_a/π`), measuring
`F_M⁻¹|S_M(1 − ω)⟩` gives `y` with the probability that measuring `F_M⁻¹|S_M(ω)⟩` gives `M − y`, read
modulo `M`, and
`sin²(π(M − y)/M) = sin²(πy/M)`. -/
def Mirror : Prop :=
  ∀ (M : ℕ) [NeZero M] (ω : ℝ), 0 < ω → ω < 1 → ∀ y : Fin M,
    BHMTPHASE.outcomeProb M (1 - ω) y = BHMTPHASE.outcomeProb M ω (mirror y) ∧
    estimate M (mirror y : Fin M) = estimate M y

/-- **The cases `a = 0` and `a = 1`.** For a unitary `𝒜` and every `M > 0`: if `a = 0`, then
`Q𝒜|0⟩ = 𝒜|0⟩` and the first register is `F_M⁻¹|S_M(0)⟩`; if `a = 1`, then `Q𝒜|0⟩ = −𝒜|0⟩` and the
first register is `F_M⁻¹|S_M(1/2)⟩`. In both cases the second register stays in `𝒜|0⟩`. -/
def Degenerate : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    (AA.goodProb χ (act U (ket 0)) = 0 →
      act (iterOp U χ) (act U (ket 0)) = act U (ket 0) ∧
      ∀ (M : ℕ) [NeZero M],
        estAmpState M U χ =
          pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (BHMTPHASE.fourierState M 0))
            (act U (ket 0)) ∧
        ∀ y : Fin M, estAmpProb M U χ y = BHMTPHASE.outcomeProb M 0 y) ∧
    (AA.goodProb χ (act U (ket 0)) = 1 →
      act (iterOp U χ) (act U (ket 0)) = -act U (ket 0) ∧
      ∀ (M : ℕ) [NeZero M],
        estAmpState M U χ =
          pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (BHMTPHASE.fourierState M (1 / 2)))
            (act U (ket 0)) ∧
        ∀ y : Fin M, estAmpProb M U χ y = BHMTPHASE.outcomeProb M (1 / 2) y)

/-- The conclusion of BHMT Theorem 12 for a distribution `P` on the outcomes `y` of a register with
the integer labels `lab y`, the output being `estimate M (lab y)` and `a` the initial success
probability. It says that `P` is a distribution, that the outcome is in `[0, 1]`, and:
* `|ã − a| ≤ 2π√(a(1−a))/M + π²/M²` with probability at least `8/π²` (`k = 1`);
* `|ã − a| ≤ 2πk√(a(1−a))/M + k²π²/M²` with probability greater than `1 − 1/(2(k − 1))`, for every
  integer `k ≥ 2`;
* if `a = 0`, then `ã = 0` with certainty;
* if `a = 1` and `M` is even, then `ã = 1` with certainty. -/
def Theorem12Conclusion {Y : Type} [Fintype Y] (M : ℕ) (lab : Y → ℕ) (a : ℝ) (P : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ P y) ∧ ∑ y, P y = 1 ∧
  (∀ y, 0 ≤ estimate M (lab y) ∧ estimate M (lab y) ≤ 1) ∧
  8 / Real.pi ^ 2 ≤ ∑ y ∈ Finset.univ.filter (fun y => |estimate M (lab y) - a| ≤ errorBound M 1 a),
    P y ∧
  (∀ k : ℕ, 2 ≤ k →
    1 - 1 / (2 * ((k : ℝ) - 1)) <
      ∑ y ∈ Finset.univ.filter (fun y => |estimate M (lab y) - a| ≤ errorBound M k a), P y) ∧
  (a = 0 → ∑ y ∈ Finset.univ.filter (fun y => estimate M (lab y) = 0), P y = 1) ∧
  (a = 1 → Even M → ∑ y ∈ Finset.univ.filter (fun y => estimate M (lab y) = 1), P y = 1)

/-- **BHMT Theorem 12**, for every `M > 0`, every unitary `𝒜` and every `χ`, with `a` the initial
success probability of `𝒜`. BHMT's count sentence is `RegisterProgram`'s (issue AE-1). -/
def Theorem12 : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    ∀ (M : ℕ) [NeZero M],
      Theorem12Conclusion M (fun y : Fin M => (y : ℕ)) (AA.goodProb χ (act U (ket 0)))
        (estAmpProb M U χ)

/-- **`Est_Amp(𝒜, χ, 2^m)` as a program.** The program is fixed by `m` and `n` before the boxes. For
every unitary `𝒜` and every `χ`:
* a round `ctrlIter` performs controlled-`Q`;
* `powersQ` performs `Λ_{2^m}(Q)`, as KICKBACK's `∑_x |x⟩⟨x| ⊗ Q^x`;
* the program on `|0⟩` leaves the state of QPE's program on `|0⟩𝒜|0⟩` with the devices
  controlled-`Q^{2^j}`;
* its outcome `y` has the probability of the outcome `toNat y` of `Est_Amp(𝒜, χ, 2^m)`;
* **what it calls** (issue AE-1, with `M = 2^m`): `𝒜` `M` times, `𝒜⁻¹` `M − 1` times, controlled-`S_χ`
  `M − 1` times, and no other box or way; these are the `M − 1` applications of `Q` and one `𝒜`;
* BHMT Theorem 12 holds for its outcomes. -/
def RegisterProgram : Prop :=
  (∀ m n : ℕ,
    (estAmpProgram m n).calls AA.Box.A Call.fwd = 2 ^ m ∧
    (estAmpProgram m n).calls AA.Box.A Call.inv = 2 ^ m - 1 ∧
    (estAmpProgram m n).calls AA.Box.chi Call.ctrl = 2 ^ m - 1 ∧
    (estAmpProgram m n).queries = 2 ^ m + (2 ^ m - 1) + (2 ^ m - 1)) ∧
  ∀ (m n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    (ctrlIter n).eval (AA.boxes U χ) = controlled (iterOp U χ) ∧
    (powersQ m n).eval (AA.boxes U χ) =
      KICKBACK.condOp (fun x : Qubits m => iterOp U χ ^ toNat x) ∧
    (estAmpProgram m n).run (AA.boxes U χ) (ket 0) =
      (QPE.qpeProgram m n).run (fun j : Fin m => controlled (iterOp U χ ^ 2 ^ (j : ℕ)))
        (tensor (ket 0) (act U (ket 0))) ∧
    (∀ y : Qubits m, programProb m U χ y = estAmpProb (2 ^ m) U χ (QFT.labelEquiv m y)) ∧
    Theorem12Conclusion (2 ^ m) (toNat (n := m)) (AA.goodProb χ (act U (ket 0))) (programProb m U χ)

/-- **The median of repeated runs** (library block `ae`; Montanaro arXiv:1504.06987v3, the sentence
after Theorem 2 and the proof of Theorem 3; MEDIAN's Lemma 1). There is a constant `C`, chosen first,
such that for every `δ > 0` and every number of runs `t ≥ C log(1/δ)`, every unitary `𝒜`, every `χ`
and every `M > 0`: if `Y i` are `t` independent outcomes of `Est_Amp(𝒜, χ, M)`, then some median of
the outputs `sin²(π Y_i/M)` misses `a` by more than `2π√(a(1−a))/M + π²/M²` with probability at most
`δ`. For `M = 2^m` the `t` runs together call each box `t` times what one run calls. -/
def MedianBoost : Prop :=
  ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ t : ℕ, C * Real.log (1 / δ) ≤ t →
    (∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
      ∀ (M : ℕ) [NeZero M] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Fin t → Ω → Fin M),
        (∀ i, Measurable (Y i)) → ProbabilityTheory.iIndepFun Y P →
        (∀ (i : Fin t) (y : Fin M), P.real {ω | Y i ω = y} = estAmpProb M U χ y) →
        P.real {ω | ∃ med, MEDIAN.IsMedian (fun i => estimate M (Y i ω)) med ∧
          errorBound M 1 (AA.goodProb χ (act U (ket 0))) <
            |med - AA.goodProb χ (act U (ket 0))|} ≤ δ) ∧
    (∀ m n : ℕ,
      ((List.replicate t (estAmpProgram m n)).map (Program.calls AA.Box.A Call.fwd)).sum =
        t * 2 ^ m ∧
      ((List.replicate t (estAmpProgram m n)).map (Program.calls AA.Box.A Call.inv)).sum =
        t * (2 ^ m - 1) ∧
      ((List.replicate t (estAmpProgram m n)).map (Program.calls AA.Box.chi Call.ctrl)).sum =
        t * (2 ^ m - 1))

/-- The statement of item `AE`. -/
def Statement : Prop :=
  Lemma7 ∧ Eigenphases ∧ Lambda14 ∧ FirstMeasurement ∧ ProofDisplays ∧ Mirror ∧ Degenerate ∧
    Theorem12 ∧ RegisterProgram ∧ MedianBoost

end

end QCertBench.AE
