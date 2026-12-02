import QCertBench.CKSCHEB.Defs
import QCertBench.APPROXINV.Statement
import QCertBench.QLSP.Model

/-!
# CKSCHEB: the Chebyshev approach to the QLSP (statement)

Item `CKSCHEB` (`items/CKSCHEB/ITEM.md`), library block `ckscheb` (family CKS target). This file states; it proves
nothing. `QCertBench.CKSCHEB.Main` states `statement : Statement`.

## Source

CKS, arXiv:1511.02306v2 (rendered pages checked on 2026-11-14), in our words:

* **Theorem 4** (p. 4). The QLSP can be solved using `O(dκ² log²(dκ/ε))` queries to `𝒫_A` and `O(κ log(dκ/ε))`
  uses of `𝒫_B`, with gate complexity `O(dκ² log²(dκ/ε)(log N + log^{2.5}(dκ/ε)))`.
* **Lemma 14** (p. 16, no separate proof; it is Lemmas 17 and 19). With `b = κ² log(κ/ε)` and
  `j₀ = √(b log(4b/ε))`, `g(x) = 4 Σ_{j=0}^{j₀} (−1)^j [Σ_{i=j+1}^{b} binom(2b, b+i)/2^{2b}] 𝒯_{2j+1}(x)` is
  `2ε`-close to `1/x` on `D_κ`.
* **(73)** (p. 18). A unitary implementation of the isometry `T` (`|0^m⟩|ψ⟩ ↦ T|ψ⟩`), then `Wⁿ`, then its inverse,
  implements `|0^m⟩|ψ⟩ ↦ |0^m⟩𝒯_n(H)|ψ⟩ + |Φ^⊥⟩` with `Π|Φ^⊥⟩ = 0`, `H = A/d`.
* **Theorem 4's proof, query part** (p. 21). The eigenvalues of `H` lie in `D_{κd}` (p. 18); implement `A⁻¹` by
  Corollary 10 with `(1/d) g(H)`; "Corollary 10 makes `O(α)` uses of `U`, `V`, and `𝒫_B`"; (92)
  `α = (4/d) Σ_{j=0}^{j₀} [⋯] ≤ 4j₀/d`; "The highest order of a Chebyshev polynomial used in (88) is
  `O(j₀) = O(dκ log(dκ/ε))`"; the cost of `U` is `O(j₀)` (from (73) costing `O(n)` queries, §4.1, cited to BC12,
  BCK15); so `O(αj₀) = O(dκ² log²(dκ/ε))` queries and `O(α) = O(κ log(κd/ε))` uses of `𝒫_B`.

## The claims (reading choices in `ITEM.md`)

* `Lemma14`: for `κ, ε > 0`, `b = ⌈κ² log(κ/ε)⌉` and the terms `j ≤ ⌊j₀⌋` (item APPROXINV's readings), `2ε`-close
  on `D_κ`.
* `Eq73`: for item WALKCHEB's walk input on `s` qubits, every bijection `e` of the walk space's labels with a
  `(t + s)`-qubit register and every unitary `U_T` implementing `T`, `U_T† Wⁿ U_T` (`n ≥ 1`) is unitary and has
  `𝒯_n(H)` as its block (item LCUNONUNIT's `IsBlockOf`).
* `Theorem4`: Theorem 4's query part in the boxes the proof counts, `𝒫_B`, `U` and `V` (R1, owner look): one constant
  `C` first; for every `1 < c < 2` (QSearch), every QLSP instance (item QLSP's promise) with a walk input
  (WALKCHEB's `IsInput`, which forces a nonnegative diagonal, R3), `ε ∈ (0, 1/2)`, every `e`, `U_T`, and Lemma 7's
  boxes with SELECT over `(−1)^j U_T† W^{2j+1} U_T`:
  - each `(−1)^j U_T† W^{2j+1} U_T` has the block `T_j(A) = (−1)^j 𝒯_{2j+1}(A/d)`; the combination `Σ_j α_jT_j` is
    `ε/4`-close to `1/x` on `D_κ`;
  - (92) with its `⌊j₀⌋ + 1` terms, `α ≤ C κ log(dκ/ε)`, the highest order `2⌊j₀⌋ + 1 ≤ C dκ log(dκ/ε)`, and the
    product `α(2⌊j₀⌋ + 1) ≤ C dκ² log²(dκ/ε)` (arithmetic only, not a query count, R2);
  - `M|b⟩ ≠ 0` and `‖|x̃⟩ − |x⟩‖ ≤ ε` for `|x̃⟩ = M|b⟩/‖M|b⟩‖`, `M = Σ_j α_jT_j(A)`, `|x⟩` item QLSP's
    `solState A b`; QSearch's programs are `attemptProg`;
  - for every run: almost surely it stops and leaves `±|0^m⟩|0^t⟩|x̃⟩`; the expected calls of `𝒫_B` and of `U` are
    at most `C qsearchConst c · κ log(dκ/ε)`, those of `V` twice that; and with probability at least `9/10` each box
    has at most `C qsearchConst c · κ log(dκ/ε)` calls and the output is good (Corollary 10's worst case).
* Not claimed (R2): the `𝒫_A` query count (cited implementation of `W` and `T`, BC12, BCK15 Lemma 10, issue
  WALKCHEB-2; and "the cost of implementing `U` is `O(j₀)`", with no construction in the source, rule 5), the gate
  complexity (cited: BCK15 Lemma 10, Lemma 8, SBM06), and matrices with a negative diagonal entry (no valid proof in
  the source, WALKCHEB-1; rule 5).
-/

namespace QCertBench.CKSCHEB

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT QCertBench.QLSFROMAPPROX Matrix MeasureTheory
open scoped ENNReal

noncomputable section

/-- **CKS Lemma 14**: for `κ, ε > 0`, with `b = ⌈κ² log(κ/ε)⌉` and the terms `j ≤ ⌊j₀⌋`,
`j₀ = √(b log(4b/ε))`, the truncated series `g` (55) is `2ε`-close to `1/x` on `D_κ`. -/
def Lemma14 : Prop :=
  ∀ κ ε : ℝ, 0 < κ → 0 < ε → ∀ x ∈ APPROXINV.domainD κ,
    |(APPROXINV.chebSum (APPROXINV.bOf κ ε) (⌊APPROXINV.j0 (APPROXINV.bOf κ ε) ε⌋₊ + 1)).eval x - 1 / x| ≤
      2 * ε

/-- **CKS (73)**: for item WALKCHEB's walk input, any bijection `e` of labels and any unitary `U_T` implementing
`T`, the map `U_T† Wⁿ U_T` (`n ≥ 1`) is unitary and has the block `𝒯_n(H)`, `H = A/d`:
`U_T† Wⁿ U_T |0^t⟩|ψ⟩ = |0^t⟩𝒯_n(H)|ψ⟩ + |Φ^⊥⟩` with `(|0^t⟩⟨0^t| ⊗ 𝟙)|Φ^⊥⟩ = 0`. -/
def Eq73 : Prop :=
  ∀ (s t : ℕ) (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (d : ℕ) (A : Op s)
    (ν : Qubits s → Fin d → Qubits s) (r : Qubits s → Qubits s → ℂ), WALKCHEB.IsInput d A ν r →
  ∀ UT : Op (t + s), UT ∈ unitaryGroup (Qubits (t + s)) ℂ → IsTImpl e (WALKCHEB.isoT d A ν r) UT →
  ∀ n : ℕ, 0 < n →
    walkBlock e UT d A ν r n ∈ unitaryGroup (Qubits (t + s)) ℂ ∧
      IsBlockOf (walkBlock e UT d A ν r n)
        (Polynomial.aeval (WALKCHEB.hamH d A) (Polynomial.Chebyshev.T ℂ (n : ℤ)))

/-- **CKS Theorem 4, query part, in the boxes the proof counts** (`𝒫_B`, `U`, `V`): Corollary 10 (item
QLSFROMAPPROX) with Lemma 7's algorithm (item LCUNONUNIT), `f = 1/x` on `D_κ`, the coefficients `α_j` and functions
`T_j(x) = (−1)^j 𝒯_{2j+1}(x/d)`, and SELECT over the walk powers `(−1)^j U_T† W^{2j+1} U_T`. One constant `C` is
chosen first; `L = log(dκ/ε)`. -/
def Theorem4.{v} : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ c : ℝ, 1 < c → c < 2 →
  ∀ (s : ℕ) (κ ε : ℝ) (A : Op s) (hA : A.IsHermitian) (d : ℕ) (ν : Qubits s → Fin d → Qubits s)
    (r : Qubits s → Qubits s → ℂ),
    QLSP.IsQLSPMatrix κ A → WALKCHEB.IsInput d A ν r → 0 < ε → ε < 1 / 2 →
  ∀ (m t : ℕ) (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (UT : Op (t + s)),
    UT ∈ unitaryGroup (Qubits (t + s)) ℂ → IsTImpl e (WALKCHEB.isoT d A ν r) UT →
    numTerms κ d ε ≤ 2 ^ m →
  ∀ (PB : Op s) (U : Op (m + (t + s))) (V : Op m) (b : State s),
    PB ∈ unitaryGroup (Qubits s) ℂ → U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ →
    V ∈ unitaryGroup (Qubits m) ℂ → act V (ket 0) = prepState m (coeffs κ d ε) →
    IsSelectOn U (walkBlocks e UT d A ν r κ ε) → act PB (ket 0) = b →
    let L : ℝ := Real.log (d * κ / ε)
    let α : ℝ := normOne (coeffs κ d ε)
    let M : Op s := lcu (coeffs κ d ε) fun j => funOf hA (chebTerm d j)
    let Aq := (progA m t s).eval (oracles PB U V)
    let χ := flagsZero m t s
    let xt : State s := unitOf (act M b)
    let target : State (m + (t + s)) := tensor (ket 0) (tensor (ket 0) xt)
    let Bud : ℝ := C * AAUNK.qsearchConst c * (κ * L)
    (∀ j, IsBlockOf (walkBlocks e UT d A ν r κ ε j) (funOf hA (chebTerm d j))) ∧
    (∀ x ∈ APPROXINV.domainD κ, ‖((1 / x : ℝ) : ℂ) - ∑ j, (coeffs κ d ε j : ℂ) * chebTerm d j x‖ ≤ ε / 4) ∧
    α ≤ 4 * ((jPar κ d ε : ℝ) + 1) / d ∧ α ≤ C * (κ * L) ∧
    2 * (jPar κ d ε : ℝ) + 1 ≤ C * (d * κ * L) ∧
    α * (2 * (jPar κ d ε : ℝ) + 1) ≤ C * (d * κ ^ 2 * L ^ 2) ∧
    act M b ≠ 0 ∧ ‖xt - QLSP.solState A b‖ ≤ ε ∧
    (∀ j, (attemptProg m t s j).run (oracles PB U V) (ket 0) = AAUNK.attemptState Aq χ j) ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (rounds : ℕ → Ω → AAUNK.Round (m + (t + s))), AAUNK.IsRun c Aq χ P rounds →
      (∀ᵐ ω ∂P, ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ outputState rounds PB U V ω = some (σ • target)) ∧
      ∫⁻ ω, totalUses rounds Box.PB ω ∂P ≤ ENNReal.ofReal Bud ∧
      ∫⁻ ω, totalUses rounds Box.U ω ∂P ≤ ENNReal.ofReal Bud ∧
      ∫⁻ ω, totalUses rounds Box.V ω ∂P ≤ ENNReal.ofReal (2 * Bud) ∧
      ENNReal.ofReal (9 / 10) ≤
        P {ω | totalUses rounds Box.PB ω ≤ ENNReal.ofReal Bud ∧ totalUses rounds Box.U ω ≤ ENNReal.ofReal Bud ∧
          totalUses rounds Box.V ω ≤ ENNReal.ofReal Bud ∧
          ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ outputState rounds PB U V ω = some (σ • target)}

/-- **The item's claims**: Lemma 14, (73) and Theorem 4's query part in uses of `𝒫_B`, `U`, `V`. -/
def Statement.{v} : Prop :=
  Lemma14 ∧ Eq73 ∧ Theorem4.{v}

end

end QCertBench.CKSCHEB
