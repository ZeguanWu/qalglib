import QCertBench.ADAPTIVE.Model
import QCertBench.KODIST.Model
import QCertBench.MEDIAN.Statement

/-!
# MEANSUBG: the algorithms of Kothari–O'Donnell §4.1, Problems 2, 3 and 6 (definitions)

Item `MEANSUBG` (`items/MEANSUBG/ITEM.md`), library block `meansubg` (family MEAN). Source:
R. Kothari, R. O'Donnell, *Mean estimation when you have the source code; or, quantum Monte Carlo
methods*, arXiv:2208.07544v1 (library source `KO`), §4, pp. 25–32: the "log log trick" (pp. 25–26,
(70)–(72)), Problems 1–3 and 6 with Lemmas 4.2, 4.3 and 4.6 and their proofs (pp. 26–30), and the
parenthetical of Theorem 1.1 (p. 2) on the median of repeated runs. Formulas checked on rendered
pages 2, 5 and 25–32 on 2026-11-11.

## Model (each point is a reading choice listed in `ITEM.md`)

* The code is item KODIST's shared model `codeaccess`: the boxes `P`, `Y`, a decoding `dec` of the
  `b` value bits known to the algorithm, `y = dec ∘ code`, `μ = mean`, `s² = secondMoment`, and
  `σ² = variance`, KO (69).
* Algorithms are item `ADAPTIVE`'s trees over these boxes (`CodeAlg`); their law is `probOf` and
  their cost on every run is `maxQueries`, in calls of the code.
* KO forms "the code for" a new variable `y' = (y − t)/r` (Lemma 4.2, (73); Lemma 4.6, (79);
  footnote 13). With a known decoding this is the decoding `affineDec dec t r`: the boxes are
  unchanged, and only the classical phase routine of KODIST's program changes.
* Problem 2's test (`testAlg`) is item KODIST's program with `κ = 1/16` (Theorem 1.3 by
  Remark 3.20) on `(y − μ̂)/2` with accuracy `ε/2`, so `c = 1/2` in KO's Problem 1; its result is
  `1` for "far" (case (ii)) and `0` for "near" (case (i)).
* Problem 3's algorithm (`est3`) is the binary search of Lemma 4.3 with `c = 1/2`: on the interval
  `[lo, hi]` of length `L`, the test runs with `ε_j = L/2` and `μ̂ = lo + c ε_j` (KO (76)),
  `⌈18 D √(L/ε)⌉` times (KO (74) with the log log trick's `δ_j = exp(−D √(η_j/η*))`, (70)), and
  the majority vote keeps `[lo + L/2, hi]` (KO (77)) or `[lo, lo + 3L/4]` (KO (78)). It stops when
  `L ≤ ε` and returns the midpoint; `⌈log_{4/3}(2/ε)⌉` stages always suffice, which bounds the
  recursion.
* Problem 6's algorithm (`est6`) is Lemma 4.6: one draw `m` of `y` (`drawAlg`: `P`, then `Y`, then
  measure the value bits); if `σ_bound = 0`, return `m`; otherwise run Problem 3's algorithm on
  `(y − m)/(4σ_bound)` with `ε = 1/(4n)` 54 times ("repeating our algorithm for Problem 3 a few
  times to get failure probability at most 1/12") and return `m + 4σ_bound` times their median.
* The median of repeated runs (Theorem 1.1's parenthetical, through item MEDIAN) is `medianAlg`;
  `medianOf` is a median in MEDIAN's sense (`IsMedian`), chosen by choice.
-/

namespace QCertBench.MEANSUBG

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS QCertBench.KODIST
  QCertBench.ADAPTIVE

noncomputable section

/-- Adaptive algorithms over the code (item KODIST's boxes `P` and `Y`). -/
abbrev CodeAlg (a g b c : ℕ) (α : Type) : Type :=
  Alg Box (size a g b c) access α

/-- **The variance** `σ² = Var_p[y] = 𝐄_p[(y − μ)²]` (KO (69)). -/
def variance {a : ℕ} (p y : Qubits a → ℝ) : ℝ :=
  ∑ ℓ, p ℓ * (y ℓ - mean p y) ^ 2

/-- The decoding of the variable `(y − t)/r` (KO (73), (79)): a new known decoding. -/
def affineDec {b : ℕ} (dec : Qubits b → ℝ) (t r : ℝ) : Qubits b → ℝ :=
  fun v => (dec v - t) / r

variable (a g b c : ℕ)

/-- **Problem 2's test** (KO Lemma 4.2): item KODIST's program with `κ = 1/16` and accuracy
`ε/2` on `(y − μ̂)/2`, the estimate register measured; `1` for "far" (case (ii), the program's
"large"), `0` for "near" (case (i)). -/
def testAlg (dec : Qubits b → ℝ) (μhat ε : ℝ) : CodeAlg a g b c ℝ :=
  .run _ _ (koProgram a g b c (affineDec dec μhat 2) (1 / 16) (ε / 2))
    (Fin.castAddEmb ((a + g) + (b + c))) fun x =>
      .ret (open Classical in if decideLarge (1 / 16) (ε / 2) x then 1 else 0)

/-- The majority vote of `t` test results: "far" when more than half of them are `1`. -/
def farVote {t : ℕ} (xs : Fin t → ℝ) : Prop :=
  t < 2 * (Finset.univ.filter fun i => 1 / 2 < xs i).card

/-- The number of repetitions of a stage with interval length `L`: `⌈18 D √(L/ε)⌉` (KO (74) and
(70) with `η_j = L/2`, `η* = ε/2`). -/
def stageReps (D ε L : ℝ) : ℕ :=
  ⌈18 * D * Real.sqrt (L / ε)⌉₊

/-- **The binary search of KO Lemma 4.3** on `[lo, hi]`, with at most `f` more stages. -/
def searchAlg (dec : Qubits b → ℝ) (D ε : ℝ) : ℕ → ℝ → ℝ → CodeAlg a g b c ℝ
  | 0, lo, hi => .ret ((lo + hi) / 2)
  | f + 1, lo, hi =>
    open Classical in
    if hi - lo ≤ ε then .ret ((lo + hi) / 2) else
      Alg.repeat (testAlg a g b c dec (lo + (hi - lo) / 4) ((hi - lo) / 2))
        (stageReps D ε (hi - lo)) fun xs =>
          if farVote xs then searchAlg dec D ε f (lo + (hi - lo) / 2) hi
          else searchAlg dec D ε f lo (lo + 3 * (hi - lo) / 4)

/-- The number of stages, `⌈log_{4/3}(2/ε)⌉`: every stage shrinks the interval by a factor of at
most `3/4`. -/
def searchStages (ε : ℝ) : ℕ :=
  ⌈Real.logb (4 / 3) (2 / ε)⌉₊

/-- **Problem 3's algorithm** (KO Lemma 4.3), with the log log constant `D`: the search on
`[−1, 1]`. -/
def est3 (dec : Qubits b → ℝ) (D ε : ℝ) : CodeAlg a g b c ℝ :=
  searchAlg a g b c dec D ε (searchStages ε) (-1) 1

/-- One draw of `y`: `P` on the code register, then `Y` (on the wires of item KODIST's round, whose
control wire stays `|0⟩`). -/
def drawProgram : CodeProgram a g b c (1 + ((a + g) + (b + c))) :=
  [callOn (a := a) (g := g) (b := b) (c := c) Box.P BoxSym.fwd (codeW a g b c),
    callOn (a := a) (g := g) (b := b) (c := c) Box.Y BoxSym.fwd (yW a g b c)]

/-- **One draw** of `y` (KO Lemma 4.6): run `drawProgram`, measure the value bits `v`, return
`dec v`. -/
def drawAlg (dec : Qubits b → ℝ) : CodeAlg a g b c ℝ :=
  .run _ _ (drawProgram a g b c) (valW a g b c) fun v => .ret (dec v)

open Classical in
/-- A median of the values in item MEDIAN's sense, chosen by choice (`0` if there is none). -/
def medianOf {t : ℕ} (xs : Fin t → ℝ) : ℝ :=
  if h : ∃ m, MEDIAN.IsMedian xs m then Classical.choose h else 0

/-- **Problem 6's algorithm** (KO Lemma 4.6): one draw `m`; if `σ_bound = 0`, return `m`;
otherwise the median `μ̃''` of 54 runs of Problem 3's algorithm (`D = 24`) on
`y'' = (y − m)/(4σ_bound)` with `ε = 1/(4n)`, and return `m + 4σ_bound μ̃''`. -/
def est6 (dec : Qubits b → ℝ) (σb : ℝ) (n : ℕ) : CodeAlg a g b c ℝ :=
  Alg.bind (drawAlg a g b c dec) fun m =>
    open Classical in
    if σb = 0 then .ret m else
      Alg.repeat (est3 a g b c (affineDec dec m (4 * σb)) 24 (1 / (4 * n))) 54 fun xs =>
        .ret (m + 4 * σb * medianOf xs)

/-- **The median of `t` runs** of Problem 6's algorithm (Theorem 1.1's parenthetical). -/
def medianAlg (dec : Qubits b → ℝ) (σb : ℝ) (n t : ℕ) : CodeAlg a g b c ℝ :=
  Alg.repeat (est6 a g b c dec σb n) t fun xs => .ret (medianOf xs)

end

end QCertBench.MEANSUBG
