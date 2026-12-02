import QCertBench.AA.Statement

/-!
# AATIGHT: the tight amplification-gain bound (statement)

Item `AATIGHT` (`items/AATIGHT/ITEM.md`), library block `aatight`, which uses block `aa` (item
`AA`, accepted) and, through it, block `rot2` (item `ROT2`, accepted). This file states; it proves
nothing. `QCertBench.AATIGHT.Main` states `statement : Statement` and `derived : Derived`, which
step 3 proves.

## Sources (formulas checked against rendered PDF pages on 2026-11-06)

* **AA03**: S. Aaronson, A. Ambainis, *Quantum search of spatial regions*, Theory of Computing 1
  (2005), arXiv:quant-ph/0303041v3 (registry key `arxiv:quant-ph/0303041`), §5.1, pp. 10–11,
  **Lemma 9**: "Suppose a quantum algorithm `𝒰` outputs a correct answer and witness with
  probability exactly `ε`. Then by using `2m + 1` calls to `𝒰` or `𝒰⁻¹`, where
  `m ≤ π/(4 arcsin √ε) − 1/2`, we can output a correct answer and witness with probability at least
  `(1 − (2m + 1)²ε/3)(2m + 1)²ε`." Its proof runs `m` steps of amplitude amplification, takes the
  final state `sin((2m + 1)α)|Ψ_succ⟩ + cos((2m + 1)α)|Ψ_fail⟩`, `α = arcsin √ε`, from Lemma 8
  (quoted from BHMT), and bounds `sin²((2m + 1)α) ≥ sin²((2m + 1)√ε)
  ≥ ((2m + 1)√ε − (2m + 1)³ε^{3/2}/6)² ≥ (2m + 1)²ε − (2m + 1)⁴ε²/3`.
* **CGJ**: S. Chakraborty, A. Gilyén, S. Jeffery, arXiv:1804.01973v2 (registry key
  `arxiv:1804.01973`), §3.2, pp. 21–22.
  - **Lemma 20** restates AA03 Lemma 9 "in a slightly reformulated way", with no proof of its own:
    `𝒜` a quantum algorithm, `Π` an orthogonal projector, `α = ‖Π𝒜|0⟩‖`, `𝒜^{(k)}` the algorithm
    that applies `k` amplitude amplification steps on the outcome of `𝒜`; if
    `k ≤ π/(4 arcsin(α)) − 1/2`, then `‖Π𝒜^{(k)}|0⟩‖ ≥ √(1 − (2k + 1)²α²/3) (2k + 1)α`.
  - **Corollary 21**, with a proof: under the same setting, "if we do not overamplify, i.e.,
    `(2k + 1) arcsin(α) ≤ π/2`", then `(2k + 1)/(‖Π𝒜^{(k)}|0⟩‖/α) ≤ 1 + (3/2)‖Π𝒜^{(k)}|0⟩‖²`.
* **Amb12**: A. Ambainis, arXiv:1010.4458v2 (registry key `arxiv:1010.4458`), §3.2, p. 5,
  **Lemma 1**, cited to AA03: `𝒜` outputs a state `|ψ⟩` with probability `δ ≤ ε`, `ε` known, and
  `m ≤ π/(4 arcsin √ε) − 1/2`; then an algorithm `𝒜′` with `2m + 1` calls to `𝒜` and `𝒜⁻¹`
  outputs `|ψ⟩` with probability `δ_new ≥ (1 − (2m + 1)²δ/3)(2m + 1)²δ`. Footnote 2: "[1] requires
  the probability to be exactly `ε` but the proof works without changes if the probability is less
  than the given `ε`." It is `Derived`, not counted (`ITEM.md`, R6).

The library block `aatight` states CGJ's Lemma 20 and Corollary 21 in words.

## Model (each point is a reading choice in `items/AATIGHT/ITEM.md`)

* `RealForm` is the inequality the proofs reduce to, with the amplitude after `k` rounds written
  as `sin((2k + 1) arcsin α)` (R2).
* AA03's and Amb12's algorithm is item `AA`'s `aaProgram n m`: `𝒜` on `n` qubits, then `m` rounds
  of `Q = −𝒜 S₀ 𝒜⁻¹ S_χ`. "Correct answer and witness" is a good outcome of item `AA`'s
  measurement (`goodProb`), and "calls to `𝒰` or `𝒰⁻¹`" are the program's calls of box `𝒜`, forward
  and inverse (R3). AA03's step `𝒰 S 𝒰⁻¹ W` has no minus sign: it is `−Q`, which changes the state
  by `(−1)^m` and no probability (AATIGHT-3).
* CGJ's `Π` is any orthogonal projector: the projection onto a subspace `K` (with an orthogonal
  projection) of any complex inner product space `E`, as in item `ROT2`. `𝒜|0⟩` is a unit vector
  `ψ`, `α = ‖P_K ψ‖` (`ROT2.good`), and `𝒜^{(k)}|0⟩ = (−R_ψ R_K)^k ψ` with item `ROT2`'s `iter`. For
  `K` the good subspace of a Boolean `χ` on `n` qubits this is the state of `aaProgram n k` (item
  `AA`'s `Iterate`) (R4).
* `0 < α` (`0 < ε`) is explicit: the printed conditions divide by `arcsin α` (R5).
-/

namespace QCertBench.AATIGHT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix

noncomputable section

/-! ## The real inequality -/

/-- **The inequality behind the block** (AA03 Lemma 9's proof; CGJ Lemma 20 and Corollary 21 with
the amplitude after `k` rounds equal to `sin((2k + 1) arcsin α)`). For `0 < α ≤ 1` and every `k`:
the printed condition `k ≤ π/(4 arcsin α) − 1/2` is CGJ's `(2k + 1) arcsin α ≤ π/2`; and under it,
AA03's probability bound, CGJ Lemma 20's amplitude bound and CGJ Corollary 21's ratio bound hold. -/
def RealForm : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k : ℕ,
    ((k : ℝ) ≤ Real.pi / (4 * Real.arcsin α) - 1 / 2 ↔
        (2 * (k : ℝ) + 1) * Real.arcsin α ≤ Real.pi / 2) ∧
      ((2 * (k : ℝ) + 1) * Real.arcsin α ≤ Real.pi / 2 →
        (1 - (2 * (k : ℝ) + 1) ^ 2 / 3 * α ^ 2) * (2 * (k : ℝ) + 1) ^ 2 * α ^ 2 ≤
            Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin α) ^ 2 ∧
          Real.sqrt (1 - (2 * (k : ℝ) + 1) ^ 2 * α ^ 2 / 3) * (2 * (k : ℝ) + 1) * α ≤
            Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin α) ∧
          (2 * (k : ℝ) + 1) / (Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin α) / α) ≤
            1 + 3 / 2 * Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin α) ^ 2)

/-! ## AA03 Lemma 9 -/

/-- **AA03 Lemma 9**, on item `AA`'s program. The data `n`, `m` and `ε` come first, with
`0 < ε` and `m ≤ π/(4 arcsin √ε) − 1/2`; the program `aaProgram n m` is fixed from `n` and `m`; it
calls `𝒜` or `𝒜⁻¹` `2m + 1` times; and for every unitary `𝒜` and every `χ` whose initial success
probability is exactly `ε`, measuring its final state gives a good outcome with probability at
least `(1 − (2m + 1)²ε/3)(2m + 1)²ε`. -/
def Lemma9 : Prop :=
  ∀ (n m : ℕ) (ε : ℝ), 0 < ε →
    (m : ℝ) ≤ Real.pi / (4 * Real.arcsin (Real.sqrt ε)) - 1 / 2 →
    (aaProgram n m).calls Box.A Call.fwd + (aaProgram n m).calls Box.A Call.inv = 2 * m + 1 ∧
      ∀ (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
        goodProb χ (act U (ket 0)) = ε →
        (1 - (2 * (m : ℝ) + 1) ^ 2 / 3 * ε) * (2 * (m : ℝ) + 1) ^ 2 * ε ≤
          goodProb χ ((aaProgram n m).run (boxes U χ) (ket 0))

/-! ## CGJ Lemma 20 and Corollary 21 -/

/-- **CGJ Lemma 20** (AA03 Lemma 9 for amplitudes): for any subspace `K` of a complex inner
product space (CGJ's `Π` is the projection onto it), any unit vector `ψ` (`𝒜|0⟩`) with
`α = ‖P_K ψ‖ > 0`, and every `k ≤ π/(4 arcsin α) − 1/2`, the vector after `k` rounds,
`(−R_ψ R_K)^k ψ`, has `‖P_K (−R_ψ R_K)^k ψ‖ ≥ √(1 − (2k + 1)²α²/3) (2k + 1)α`. -/
def Lemma20 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Submodule ℂ E)
    [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    ∀ α : ℝ, ‖ROT2.good K ψ‖ = α → 0 < α →
    ∀ k : ℕ, (k : ℝ) ≤ Real.pi / (4 * Real.arcsin α) - 1 / 2 →
      Real.sqrt (1 - (2 * (k : ℝ) + 1) ^ 2 * α ^ 2 / 3) * (2 * (k : ℝ) + 1) * α ≤
        ‖ROT2.good K ((ROT2.iter K ψ ^ k) ψ)‖

/-- **CGJ Corollary 21**: in the setting of `Lemma20`, if `(2k + 1) arcsin α ≤ π/2`, then
`(2k + 1)/(‖P_K (−R_ψ R_K)^k ψ‖/α) ≤ 1 + (3/2)‖P_K (−R_ψ R_K)^k ψ‖²`. -/
def Corollary21 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Submodule ℂ E)
    [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    ∀ α : ℝ, ‖ROT2.good K ψ‖ = α → 0 < α →
    ∀ k : ℕ, (2 * (k : ℝ) + 1) * Real.arcsin α ≤ Real.pi / 2 →
      (2 * (k : ℝ) + 1) / (‖ROT2.good K ((ROT2.iter K ψ ^ k) ψ)‖ / α) ≤
        1 + 3 / 2 * ‖ROT2.good K ((ROT2.iter K ψ ^ k) ψ)‖ ^ 2

/-- The statement of item `AATIGHT`: the real inequality, AA03 Lemma 9, CGJ Lemma 20 and CGJ
Corollary 21. -/
def Statement : Prop :=
  RealForm ∧ Lemma9 ∧ Lemma20 ∧ Corollary21

/-! ## Amb12 Lemma 1 (derived, not counted) -/

/-- **Amb12 Lemma 1**, on item `AA`'s program: with a known `ε ∈ (0, 1]` and
`m ≤ π/(4 arcsin √ε) − 1/2`, the program `aaProgram n m` calls `𝒜` or `𝒜⁻¹` `2m + 1` times; and for
every unitary `𝒜` and `χ` whose success probability `δ` is at most `ε`, the good part of its final
state is a nonnegative multiple of the good part of `𝒜|0⟩` (the same output state `|ψ⟩`), and the
probability of a good outcome is at least `(1 − (2m + 1)²δ/3)(2m + 1)²δ`. Footnote 2's extension
from `δ = ε` to `δ ≤ ε` is the agent's derivation, so this is not a counted source theorem
(`ITEM.md`, R6). -/
def Amb12Lemma1 : Prop :=
  ∀ (n m : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    (m : ℝ) ≤ Real.pi / (4 * Real.arcsin (Real.sqrt ε)) - 1 / 2 →
    (aaProgram n m).calls Box.A Call.fwd + (aaProgram n m).calls Box.A Call.inv = 2 * m + 1 ∧
      ∀ (U : Op n) (χ : Qubits n → Fin 2) (δ : ℝ), U ∈ unitaryGroup (Qubits n) ℂ →
        goodProb χ (act U (ket 0)) = δ → δ ≤ ε →
        (∃ c : ℝ, 0 ≤ c ∧
            ROT2.good (goodSub χ) ((aaProgram n m).run (boxes U χ) (ket 0)) =
              (c : ℂ) • ROT2.good (goodSub χ) (act U (ket 0))) ∧
          (1 - (2 * (m : ℝ) + 1) ^ 2 / 3 * δ) * (2 * (m : ℝ) + 1) ^ 2 * δ ≤
            goodProb χ ((aaProgram n m).run (boxes U χ) (ket 0))

/-- What item `AATIGHT` proves beyond its counted target: Amb12 Lemma 1. -/
def Derived : Prop :=
  Amb12Lemma1

end

end QCertBench.AATIGHT
