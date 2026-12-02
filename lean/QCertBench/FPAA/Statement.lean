import QCertBench.PHASEREFL.Statement
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# FPAA: fixed-point amplitude amplification (statement)

Item `FPAA` (`items/FPAA/ITEM.md`), library block `fpaa`, the target of the FPAA family. It uses
the blocks `phaserefl` (item `PHASEREFL`: YLC's `S_s(α)`, `S_t(β)`, `G(α, β)` and BHMT's
`Q(𝒜, χ, ϕ, φ)`), `cheb` (Mathlib's Chebyshev polynomials) and `query` (item `AA`'s query model).
This file defines and states; it proves nothing except the arity of one gate (`mcPhase_arity`),
which a definition needs. `QCertBench.FPAA.Main` states `statement : Statement E`.

## Source

T. J. Yoder, G. H. Low, I. L. Chuang, *Fixed-point quantum search with an optimal number of
queries*, Phys. Rev. Lett. 113, 210501 (2014), arXiv:1409.3305v2 (library source `YLC`,
registry key `arxiv:1409.3305`), pp. 1–3:
* p. 1: "We are given a unitary operator `A` that prepares the initial state `|s⟩ = A|0⟩^{⊗n}`";
  the target state `|T⟩` with "the overlap `⟨T|s⟩ = √λ e^{iξ}` is not zero and `δ ∈ [0, 1]`";
  "the oracle `U` which flips an ancilla qubit when fed the target state. That is,
  `U|T⟩|b⟩ = |T⟩|b ⊕ 1⟩` and `U|T̄⟩|b⟩ = |T̄⟩|b⟩` for `⟨T̄|T⟩ = 0`"; a circuit `S_L` "consisting of
  `A`, `A†`, `U`, and efficiently implementable `n`-qubit gates, such that
  **(1)** `P_L = |⟨T|S_L|s⟩|² = 1 − δ² T_L(T_{1/L}(1/δ)√(1 − λ))²`";
* p. 2: "`T_L(x) = cos(L cos⁻¹(x))` is the `L`th Chebyshev polynomial of the first kind and
  `L − 1` is the query complexity: the number of times `U` is applied in the circuit `S_L`";
  "we will construct `S_L` for any odd integer `L ≥ 1` and any `δ`"; "as long as
  `|T_{1/L}(1/δ)|√(1 − λ) ≤ 1`, the fact that `|T_L(x)| ≤ 1` for `|x| ≤ 1` implies
  `P_L ≥ 1 − δ²`. Therefore, for all `λ ≥ w = 1 − T_{1/L}(1/δ)^{−2}`, the probability `P_L` meets
  our error tolerance"; **(2)** "For large `L` and small `δ`, … `w ≈ (log(2/δ)/L)²`"; "we cannot
  overcook the state, because if a sequence `S_L` achieves bounded error at `λ`, then so does
  `S_{L'}` for any `L' > L`"; **(3)** "to ensure the probability is bounded we must choose `L` such
  that `w ≤ λ`. That is, for `δ > 0`, `L ≥ log(2/δ)/√λ`. Thus, query complexity goes as
  `L = O(log(2/δ) 1/√λ)`";
* pp. 2–3: **(10)** `S_L = G(α_l, β_l) ⋯ G(α_1, β_1)` with `L − 1 = 2l`, "each generalized Grover
  iterate contains two queries to `U`"; **(11)** "For all `j = 1, 2, …, l`,
  `α_j = −β_{l−j+1} = 2 cot⁻¹(tan(2πj/L)√(1 − γ²))`, where `L = 2l + 1` as before and
  `γ^{−1} = T_{1/L}(1/δ)`"; "if `δ = 1`, then `α_j = ±π` and `β_j = ±π` for all `j`, values that we
  saw above give Grover's original non-fixed-point algorithm";
* p. 3, Eqs. (12)–(15): the proof sketch; the closing identity `a_L^{(γ)}(x) = T_L(x/γ)/T_L(1/γ)`
  is asserted ("it can be shown using combinatorial arguments analogous to those in [19]"), with
  "Since `T_L(1/γ) = 1/δ` and `P_L = 1 − |a_L^{(γ)}(x)|²`, this completes the proof of Eq. (1)".

The library block `fpaa` states Eq. (1) with the phases of Eq. (11), the fixed-point property and
`L = O(log(2/δ)/√w)` queries (Eq. (3)). Formulas were checked against rendered PDF pages on
2026-11-06.

## Model (each point is a reading choice in `items/FPAA/ITEM.md`)

* **Operators.** YLC's `S_s(α)`, `S_t(β)`, `G(α, β) = −S_s(α)S_t(β)` and BHMT's
  `Q(𝒜, χ, ϕ, φ)` are item `PHASEREFL`'s `ylcSs`, `ylcSt`, `ylcG` and `phaseIter`, on any complex
  inner product space `E`. The target is a subspace `K` (YLC's `span{|T⟩}`; any good subspace in
  amplitude amplification, YLC's "more generally"), `ψ` the unit state `|s⟩`, and
  `λ = ‖P_K ψ‖²` (item `ROT2`'s `succProb`). `|t⟩` is `PHASEREFL`'s `tVec K ψ`, the normalized
  good part (YLC's `|t⟩ = e^{iξ}|T⟩`, issue PHASEREFL-1); `|⟨T|·⟩| = |⟨t|·⟩|`.
* **`S_L`** (Eq. (10)) is `seqS`: `G(α_j, β_j)` with `j = 1` acting first. `seqQ` is the same
  product of BHMT's `Q(𝒜, χ, −α_j, β_j)`, which acts as `G(α_j, β_j)` on the plane of `|s⟩` and
  `|t⟩` (`PHASEREFL.Plane`); it is what the program computes.
* **Chebyshev.** `T_L` is Mathlib's `Polynomial.Chebyshev.T` (indexed by `ℤ`), equal to
  `cos(L cos⁻¹ x)` on `[−1, 1]`. `T_{1/L}(y) = cos((1/L)cos⁻¹ y)` is read for `y = 1/δ ≥ 1` with
  the principal `cos⁻¹ y = i·arcosh y`, so `T_{1/L}(y) = cosh(arcosh(y)/L)` (`chebTInv`); `Gamma`
  shows it is the solution `≥ 1` of `T_L(y') = y`. `cot⁻¹` takes values in `(0, π)`
  (`arccot`); only `e^{iα_j}` enters, which any branch gives alike.
* **Ranges.** `L = 2l + 1` for every `l ≥ 0` (`L = 1` is the empty product); `0 < δ ≤ 1`
  (`δ = 0` leaves `1/δ` undefined); `0 < λ` (the overlap "is not zero"), `λ ≤ 1` automatically.
* **Programs** (block `query`, item `AA`'s model). `n` system qubits and one ancilla, the last
  wire. Box `A` (on the system wires, with inverse access, as YLC's `A, A†`) and box `U` (YLC's
  oracle on all `n + 1` wires, forward only). A theorem holds for every unitary `A` and every
  `U` with YLC's printed action for the target subspace `K` (`IsOracle`). One iterate is
  `U`, `R_β` on the ancilla, `U` (YLC Fig. 2's first part, with `R_β = diag(1, e^{iβ})` for
  `Z_β`), then `A†`, `S₀(−α)` from elementary gates (on all `n + 1` wires, the ancilla being
  `|0⟩` there), `A`, and `−I`. The query count is computed from the program; gate counts are not
  claimed.
* **"`L = O(·)`"** is `∃ C` chosen first; then the public data `n`, the lower bound `w` on `λ`
  and `δ`; then the program; then `A`, `U`, `K`.
-/

namespace QCertBench.FPAA

open QCertBench.CIRCUIT QCertBench.Query QCertBench.PHASEREFL Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## Chebyshev polynomials and the phases of Eq. (11) -/

/-- `T_n(y)`: Mathlib's Chebyshev polynomial of the first kind, evaluated at `y`
(`T_n(cos θ) = cos(nθ)`). -/
def chebT (n : ℕ) (y : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval y

/-- YLC's `T_{1/L}(y) = cos((1/L) cos⁻¹ y)` for `y ≥ 1`, where `cos⁻¹ y = i·arcosh y`:
`cosh(arcosh(y)/L)`. -/
def chebTInv (L : ℕ) (y : ℝ) : ℝ :=
  Real.cosh (Real.arcosh y / L)

/-- `γ` of **YLC Eq. (11)**: `γ⁻¹ = T_{1/L}(1/δ)`. -/
def gam (L : ℕ) (δ : ℝ) : ℝ :=
  (chebTInv L δ⁻¹)⁻¹

/-- `cot⁻¹ y`: the angle in `(0, π)` whose cotangent is `y`. -/
def arccot (y : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan y

/-- **YLC Eq. (11)** for `L = 2l + 1`: `α_j = 2 cot⁻¹(tan(2πj/L) √(1 − γ²))`. -/
def alpha (l : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  2 * arccot (Real.tan (2 * Real.pi * j / ((2 * l + 1 : ℕ) : ℝ)) *
    Real.sqrt (1 - gam (2 * l + 1) δ ^ 2))

/-- **YLC Eq. (11)**: `β_j = −α_{l−j+1}`. -/
def beta (l : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  -alpha l δ (l - j + 1)

/-- `f n * ⋯ * f 2 * f 1`: the factor `f 1` acts first. -/
def descProd {M : Type*} [Monoid M] (f : ℕ → M) : ℕ → M
  | 0 => 1
  | n + 1 => f (n + 1) * descProd f n

/-! ## The sequence `S_L` -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **YLC Eq. (10)** with the phases of Eq. (11): `S_L = G(α_l, β_l) ⋯ G(α_1, β_1)` for
`L = 2l + 1`, with YLC's `G(α, β) = −S_s(α) S_t(β)` for `|s⟩ = ψ` and `|t⟩ = tVec K ψ`. -/
def seqS (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) (l : ℕ) (δ : ℝ) :
    E →L[ℂ] E :=
  descProd (fun j => ylcG ψ (tVec K ψ) (alpha l δ j) (beta l δ j)) l

/-- The same sequence of BHMT's iterates `Q(𝒜, χ, −α_j, β_j) = −(𝒜 S₀(−α_j) 𝒜⁻¹) S_χ(β_j)`, which
act as YLC's `G(α_j, β_j)` on the plane of `|s⟩` and `|t⟩`. -/
def seqQ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) (l : ℕ) (δ : ℝ) :
    E →L[ℂ] E :=
  descProd (fun j => phaseIter K ψ (-alpha l δ j) (beta l δ j)) l

end Abstract

/-- The right side of **YLC Eq. (1)**: `1 − δ² T_L(T_{1/L}(1/δ) √(1 − λ))²`. -/
def succFormula (L : ℕ) (δ lam : ℝ) : ℝ :=
  1 - δ ^ 2 * chebT L (chebTInv L δ⁻¹ * Real.sqrt (1 - lam)) ^ 2

/-- YLC's width `w = 1 − T_{1/L}(1/δ)^{−2}`. -/
def width (L : ℕ) (δ : ℝ) : ℝ :=
  1 - (chebTInv L δ⁻¹ ^ 2)⁻¹

/-! ## Programs in the query model -/

/-- The black boxes: YLC's state preparation `A` and oracle `U`. -/
inductive Box
  /-- The state preparation `A`, on the `n` system qubits. -/
  | A
  /-- The oracle `U`, on the system and the ancilla. -/
  | U
  deriving DecidableEq

/-- `A` acts on the `n` system qubits, `U` on those and the ancilla. -/
def size (n : ℕ) : Box → ℕ
  | .A => n
  | .U => n + 1

/-- The access YLC's circuit uses: `A` and `A†`, and `U` alone. No controlled access. -/
def access : Box → Access
  | .A => ⟨true, false⟩
  | .U => ⟨false, false⟩

/-- The boxes' unitaries. -/
def boxes {n : ℕ} (A : Op n) (O : Op (n + 1)) : ∀ i, Op (size n i)
  | .A => A
  | .U => O

/-- Programs on the `n` system qubits (wires `0, …, n − 1`) and the ancilla (wire `n`). -/
abbrev FPProgram (n : ℕ) : Type :=
  Program Box (size n) access (n + 1)

/-- Call `A` on the system wires. -/
def callA (n : ℕ) : Instr (QSym Box (size n) access) (n + 1) :=
  ⟨Sum.inr ⟨.A, .fwd⟩, Fin.castAddEmb 1⟩

/-- Call `A†` on the system wires. -/
def callAinv (n : ℕ) : Instr (QSym Box (size n) access) (n + 1) :=
  ⟨Sum.inr ⟨.A, .inv rfl⟩, Fin.castAddEmb 1⟩

/-- Call `U` on all wires. -/
def callU (n : ℕ) : Instr (QSym Box (size n) access) (n + 1) :=
  ⟨Sum.inr ⟨.U, .fwd⟩, Function.Embedding.refl _⟩

/-- The phase gate `R_β = diag(1, e^{iβ})` on the ancilla. -/
def ancPhase (n : ℕ) (β : ℝ) : Instr (QSym Box (size n) access) (n + 1) :=
  ⟨Sum.inl (Gate.phase β), Fin.natAddEmb n⟩

/-- `R_ϕ = diag(1, e^{iϕ})` with `k` controls, as a gate symbol of arity `k + 1`
(`mcPhase_arity`). -/
def mcPhase (ϕ : ℝ) : ℕ → Σ a, Gate a
  | 0 => ⟨1, Gate.phase ϕ⟩
  | k + 1 => ⟨1 + (mcPhase ϕ k).1, Gate.ctrl (mcPhase ϕ k).2⟩

theorem mcPhase_arity (ϕ : ℝ) : ∀ k : ℕ, (mcPhase ϕ k).1 = k + 1
  | 0 => rfl
  | k + 1 => by
    show 1 + (mcPhase ϕ k).1 = k + 1 + 1
    rw [mcPhase_arity ϕ k, Nat.add_comm]

/-- BHMT's `S₀(ϕ)` (multiply `|0⋯0⟩` by `e^{iϕ}`) on `m + 1` qubits from elementary gates: an `X`
on every wire, `R_ϕ` with `m` controls on all wires, an `X` on every wire. -/
def zeroPhase (m : ℕ) (ϕ : ℝ) : Circuit Gate (m + 1) :=
  AA.xLayer (m + 1) ++ [⟨(mcPhase ϕ m).2, (finCongr (mcPhase_arity ϕ m)).toEmbedding⟩] ++
    AA.xLayer (m + 1)

/-- One generalized Grover iterate, in time order: `U`, `R_β` on the ancilla, `U` (with the
ancilla in `|0⟩`, the phase `e^{iβ}` on the target: `S_t(β)`); then `A†`, `S₀(−α)` on all wires
(the ancilla is `|0⟩` there), `A` (together `S_s(α) = A S₀(−α) A†`); then `−I` (item `AA`'s
`negOne` on wire `0`). -/
def iterate (n : ℕ) (α β : ℝ) : FPProgram n :=
  [callU n, ancPhase n β, callU n, callAinv n] ++ Program.ofCircuit (zeroPhase n (-α)) ++
    [callA n] ++ Program.ofCircuit (AA.negOne n)

/-- The algorithm for `L = 2l + 1`: `A` prepares `|s⟩ = A|0⟩`, then `S_L`, the iterates for
`j = 1, …, l` in this order. It depends on `n`, `l` and `δ` only. -/
def fpaaProgram (n l : ℕ) (δ : ℝ) : FPProgram n :=
  callA n :: ((List.range l).map fun i => iterate n (alpha l δ (i + 1)) (beta l δ (i + 1))).flatten

/-- **YLC's oracle** for the target subspace `K` of the system: `U|T⟩|b⟩ = |T⟩|b ⊕ 1⟩` for `T ∈ K`
and `U|T̄⟩|b⟩ = |T̄⟩|b⟩` for `T̄ ⊥ K` (YLC p. 1, with `K = span{|T⟩}`). -/
def IsOracle {n : ℕ} (K : Submodule ℂ (State n)) (O : Op (n + 1)) : Prop :=
  (∀ v ∈ K, ∀ b : Fin 2,
    act O (tensor v (ket (![b] : Qubits 1))) = tensor v (ket (![b + 1] : Qubits 1))) ∧
  ∀ v ∈ Kᗮ, ∀ b : Fin 2,
    act O (tensor v (ket (![b] : Qubits 1))) = tensor v (ket (![b] : Qubits 1))

/-! ## The claims -/

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **`γ` and `T_{1/L}`** (YLC: "Since `T_L(1/γ) = 1/δ`"): for `L ≥ 1` and `0 < δ ≤ 1`,
`T_{1/L}(1/δ)` is the unique `y ≥ 1` with `T_L(y) = 1/δ`, and `0 < γ ≤ 1`. -/
def Gamma : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    1 ≤ chebTInv L δ⁻¹ ∧ chebT L (chebTInv L δ⁻¹) = δ⁻¹ ∧
      (∀ y : ℝ, 1 ≤ y → chebT L y = δ⁻¹ → y = chebTInv L δ⁻¹) ∧
      0 < gam L δ ∧ gam L δ ≤ 1

/-- **YLC Eq. (1)** with the phases of Eq. (11): for a unit `|s⟩ = ψ` with
`0 < λ = ‖P_K ψ‖²`, every `l` (`L = 2l + 1`) and `0 < δ ≤ 1`,
`|⟨t|S_L|s⟩|² = 1 − δ² T_L(T_{1/L}(1/δ)√(1 − λ))²`; this is also the probability `‖P_K S_L ψ‖²`
of the target subspace, and the same holds for BHMT's iterates `seqQ`. -/
def Eq1 : Prop :=
  ∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    0 < ROT2.succProb K ψ → ∀ (l : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ‖⟪tVec K ψ, seqS K ψ l δ ψ⟫_ℂ‖ ^ 2 = succFormula (2 * l + 1) δ (ROT2.succProb K ψ) ∧
        ROT2.succProb K (seqS K ψ l δ ψ) = succFormula (2 * l + 1) δ (ROT2.succProb K ψ) ∧
        ROT2.succProb K (seqQ K ψ l δ ψ) = succFormula (2 * l + 1) δ (ROT2.succProb K ψ)

/-- **The fixed-point property** (YLC p. 2): for every `λ ≥ w = 1 − T_{1/L}(1/δ)^{−2}`,
`P_L ≥ 1 − δ²`. -/
def FixedPoint : Prop :=
  ∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    0 < ROT2.succProb K ψ → ∀ (l : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      width (2 * l + 1) δ ≤ ROT2.succProb K ψ →
      1 - δ ^ 2 ≤ ROT2.succProb K (seqS K ψ l δ ψ)

/-- **"We cannot overcook the state"** (YLC p. 2): if `S_L` achieves `P_L ≥ 1 − δ²` at `λ`, then so
does `S_{L'}` for every odd `L' ≥ L`. -/
def NoOvercook : Prop :=
  ∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    0 < ROT2.succProb K ψ → ∀ (l l' : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 → l ≤ l' →
      1 - δ ^ 2 ≤ ROT2.succProb K (seqS K ψ l δ ψ) →
      1 - δ ^ 2 ≤ ROT2.succProb K (seqS K ψ l' δ ψ)

/-- **The width bound behind Eq. (3)**: `w ≤ (log(2/δ)/L)²` for every `L ≥ 1` and `0 < δ ≤ 1`,
the inequality form of YLC's approximation (2) (a local derivation; `log` is natural). -/
def WidthBound : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → width L δ ≤ (Real.log (2 / δ) / L) ^ 2

/-- **YLC Eq. (3)**: for `δ > 0`, `L ≥ log(2/δ)/√λ` ensures `P_L ≥ 1 − δ²`. -/
def Eq3 : Prop :=
  ∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    0 < ROT2.succProb K ψ → ∀ (l : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      Real.log (2 / δ) / Real.sqrt (ROT2.succProb K ψ) ≤ ((2 * l + 1 : ℕ) : ℝ) →
      1 - δ ^ 2 ≤ ROT2.succProb K (seqS K ψ l δ ψ)

/-- **`δ = 1` is Grover's search** (YLC p. 3): `α_j = π` and `β_j = −π` for every `j`, and then
`G(α_j, β_j) = −R_s R_t` with `R_x = I − 2|x⟩⟨x|`. -/
def Grover : Prop :=
  ∀ l j : ℕ, 1 ≤ j → j ≤ l →
    alpha l 1 j = Real.pi ∧ beta l 1 j = -Real.pi ∧
      ∀ s t : E, ylcG s t (alpha l 1 j) (beta l 1 j) = -(ROT2.reflState s * ROT2.reflState t)

/-- **The program and its queries** (YLC p. 2: "`L − 1` is the query complexity: the number of
times `U` is applied in the circuit `S_L`"): `fpaaProgram n l δ` calls `U` `2l = L − 1` times, `A`
`l + 1` times and `A†` `l` times, and nothing else; for every unitary `A` and every oracle `U` for
a target subspace `K`, it leaves `(S_L|s⟩) ⊗ |0⟩` with `|s⟩ = A|0⟩` (the ancilla returned to
`|0⟩`), whose target probability is Eq. (1)'s when `0 < λ`. -/
def ProgramClaim : Prop :=
  ∀ (n l : ℕ) (δ : ℝ),
    (fpaaProgram n l δ).calls Box.U Call.fwd = 2 * l ∧
      (fpaaProgram n l δ).calls Box.A Call.fwd = l + 1 ∧
      (fpaaProgram n l δ).calls Box.A Call.inv = l ∧
      (fpaaProgram n l δ).queries = 4 * l + 1 ∧
      ∀ (A : Op n) (O : Op (n + 1)) (K : Submodule ℂ (State n)),
        A ∈ unitaryGroup (Qubits n) ℂ → IsOracle K O →
        (fpaaProgram n l δ).run (boxes A O) (ket 0) =
            tensor (seqQ K (act A (ket 0)) l δ (act A (ket 0))) (ket (0 : Qubits 1)) ∧
          (0 < δ → δ ≤ 1 → 0 < ROT2.succProb K (act A (ket 0)) →
            ROT2.succProb K (seqQ K (act A (ket 0)) l δ (act A (ket 0))) =
              succFormula (2 * l + 1) δ (ROT2.succProb K (act A (ket 0))))

/-- **"`L = O(log(2/δ)/√w)` queries suffice"** (YLC Eq. (3) and the sentence after it, with the
block's lower bound `w` on `λ`): there is a constant `C` such that for all `n`, `0 < w ≤ 1` and
`0 < δ ≤ 1` there is an `l` with `L = 2l + 1 ≤ C log(2/δ)/√w` for which the program calls `U`
`L − 1` times and, for every unitary `A` and oracle `U` for `K` with `λ ≥ w`, leaves `φ ⊗ |0⟩` with
`‖P_K φ‖² ≥ 1 − δ²`. -/
def QueryBound : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (w δ : ℝ), 0 < w → w ≤ 1 → 0 < δ → δ ≤ 1 →
    ∃ l : ℕ, ((2 * l + 1 : ℕ) : ℝ) ≤ C * (Real.log (2 / δ) / Real.sqrt w) ∧
      (fpaaProgram n l δ).calls Box.U Call.fwd = 2 * l ∧
      ∀ (A : Op n) (O : Op (n + 1)) (K : Submodule ℂ (State n)),
        A ∈ unitaryGroup (Qubits n) ℂ → IsOracle K O →
        w ≤ ROT2.succProb K (act A (ket 0)) →
        ∃ φ : State n, (fpaaProgram n l δ).run (boxes A O) (ket 0) =
            tensor φ (ket (0 : Qubits 1)) ∧ 1 - δ ^ 2 ≤ ROT2.succProb K φ

/-- The statement of item `FPAA`: `γ` and `T_{1/L}`; YLC Eq. (1) with the phases of Eq. (11); the
fixed-point property; no overcooking; the width bound and Eq. (3); `δ = 1` is Grover's search; the
program with its query counts; and `L = O(log(2/δ)/√w)` queries. -/
def Statement : Prop :=
  Gamma ∧ Eq1 E ∧ FixedPoint E ∧ NoOvercook E ∧ WidthBound ∧ Eq3 E ∧ Grover E ∧ ProgramClaim ∧
    QueryBound

end

end QCertBench.FPAA
