import QCertBench.DENSITY.Model

/-!
# MMW: semidefinite programs, oracles, width and the matrix multiplicative weights iterates

Item `MMW` (`items/MMW/ITEM.md`), library block `mmw` (family SDP). This file only defines; it is
frozen, and items AGGWSDP and BSSDP reuse it. `QCertBench.MMW.Statement` states this item's claims.

## Sources

* S. Kale, *Efficient Algorithms Using The Multiplicative Weights Update Method*, PhD thesis,
  Princeton University, TR-804-07 (2007) (library source of the Arora–Kale proofs; `Kale07`):
  §3.2, Figure 3.1 (p. 24, the Matrix Multiplicative Weights algorithm); §4.4 (pp. 36–37: the SDP
  and its dual, the polytope `D = {y : y ≥ 0, b · y ≤ α}`, condition (4.1), Lemma 3,
  Definition 2 (an `(ℓ, ρ)`-bounded Oracle)); §4.4.2 (p. 42: a `δα/3`-approximate Oracle).
* F. G. S. L. Brandão, K. M. Svore, *Quantum speed-ups for solving semidefinite programs*,
  arXiv:1609.05537v5 (`BS16`): Eqs. (1)–(3) (pp. 2–3), (8) (p. 6), (17)–(19) (p. 10), Algorithm 6
  and Lemma 7 (p. 11).
* J. van Apeldoorn, A. Gilyén, S. Gribling, R. de Wolf, *Quantum SDP-solvers: better upper and
  lower bounds*, arXiv:1705.01843v4 (`AGGW17`): Eqs. (1)–(2) (pp. 4–5), Algorithm 1 (p. 12), the
  polytope `P_ε(X)` (p. 13), Algorithm 2 (an `ε`-approximate Oracle) and Definition 4 (the width of
  an Oracle) (p. 13).

Formulas checked against rendered PDF pages on 2026-11-12 (Kale07 printed pp. 22, 37; BS16
pp. 10–12).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Matrices** are complex `ι × ι` matrices over a finite index type (`n = |ι|`); the sources'
  symmetric (Kale07) and Hermitian (BS16, AGGW17) matrices are `IsHermitian` ones. The trace inner
  product `A • X = Tr(AX)` is the real part of the trace (`ip`; real for Hermitian `A` and `X`).
* **An SDP** (`SDP`) is the data `C, A_j, b_j` of `max Tr(CX)` subject to `Tr(A_j X) ≤ b_j`,
  `X ⪰ 0`, with constraints indexed by a type `κ`; its dual is `min b · y` subject to
  `Σ_j y_j A_j ⪰ C`, `y ≥ 0`.
* **The polytope** `D_α = {y ≥ 0, b · y ≤ α}` (`dualBox`; Kale07's `D`, BS16's `𝒟_α`) and
  `P_ε(X) = {y ∈ D_α : Σ_j y_j Tr(A_j X) − Tr(CX) ≥ −ε}` (`polytope`; AGGW17's `P_ε(X)`; Kale07's
  condition (4.1) and BS16's (18) are `ε = 0`).
* **An Oracle** (`IsOracle`; AGGW17's Algorithm 2, Kale07's and BS16's ORACLE) answers each
  candidate `X` with a vector of `P_ε(X)` or with "fail", and may fail only if `P_0(X)` is empty.
* **Operator-norm bounds** of a Hermitian matrix are written as Loewner bounds:
  `‖H‖ ≤ w` as `−wI ⪯ H ⪯ wI` (`NormLE`), equal for Hermitian `H`. The width of an Oracle
  (`HasWidth`, AGGW17 Definition 4) bounds `‖Σ_j y_j A_j − C‖` for every answer `y`; Kale07's
  `(ℓ, ρ)`-bounded Oracle (`IsBoundedOracle`, Definition 2) has every answer with
  `Σ_j A_j y_j − C` in `[−ℓ, ρ]` or in `[−ρ, ℓ]`.
* **The Matrix Multiplicative Weights iterates** (`mmwWeight`, `mmwIterate`; Kale07 Figure 3.1,
  BS16 Lemma 7, AGGW17 Algorithm 1): rounds are counted from `0`, so round `t + 1` of the sources
  is index `t` here; `W_t = exp(−η Σ_{τ<t} M_τ)` (so `W_0 = I`) and `ρ_t = W_t / Tr W_t`.
-/

namespace QCertBench.MMW

open Matrix
open scoped ComplexOrder

noncomputable section

/-! ## Matrices -/

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The trace inner product** `A • X = Tr(AX)` (Kale07 p. 21), as a real number (the real part of
the trace; for Hermitian `A` and `X` the trace is real). -/
def ip (A X : Matrix ι ι ℂ) : ℝ :=
  (A * X).trace.re

/-- **`−wI ⪯ H ⪯ wI`**: the Loewner form of the operator-norm bound `‖H‖ ≤ w` of a Hermitian
matrix (BS16 Eq. (19), AGGW17 Definition 4). -/
def NormLE (H : Matrix ι ι ℂ) (w : ℝ) : Prop :=
  (((w : ℂ) • (1 : Matrix ι ι ℂ)) - H).PosSemidef ∧ (H + (w : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef

/-- **`lo · I ⪯ H ⪯ hi · I`**: `H` lies in the Loewner interval `[lo, hi]` (Kale07 Definition 2:
"`Σ_j A_j y_j − C ∈ [−ℓ, ρ]`"). -/
def InInterval (H : Matrix ι ι ℂ) (lo hi : ℝ) : Prop :=
  (H - (lo : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef ∧ (((hi : ℂ) • (1 : Matrix ι ι ℂ)) - H).PosSemidef

end Matrices

/-! ## Semidefinite programs (Kale07 §4.4; BS16 Eqs. (1)–(2); AGGW17 Eqs. (1)–(2)) -/

/-- **An SDP** `max Tr(CX)` subject to `Tr(A_j X) ≤ b_j` for `j ∈ κ` and `X ⪰ 0` (Kale07 p. 36;
BS16 Eq. (1); AGGW17 Eq. (1)): the data `C`, `A_j`, `b_j`. -/
structure SDP (ι κ : Type*) where
  /-- The objective matrix `C`. -/
  C : Matrix ι ι ℂ
  /-- The constraint matrices `A_j`. -/
  A : κ → Matrix ι ι ℂ
  /-- The constraint bounds `b_j`. -/
  b : κ → ℝ

namespace SDP

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (P : SDP ι κ)

/-- The data are Hermitian ("the `n × n` Hermitian matrices `(C, A_1, …, A_m)`", BS16 p. 2;
AGGW17 p. 4; symmetric in Kale07). -/
def IsHermitianData : Prop :=
  P.C.IsHermitian ∧ ∀ j, (P.A j).IsHermitian

/-- **A primal feasible solution**: `X ⪰ 0` and `Tr(A_j X) ≤ b_j` for every `j`. -/
def PrimalFeasible (X : Matrix ι ι ℂ) : Prop :=
  X.PosSemidef ∧ ∀ j, ip (P.A j) X ≤ P.b j

/-- The primal objective `Tr(CX)`. -/
def primalValue (X : Matrix ι ι ℂ) : ℝ :=
  ip P.C X

/-- `Σ_j y_j A_j − C`. -/
def slack (y : κ → ℝ) : Matrix ι ι ℂ :=
  (∑ j, ((y j : ℝ) : ℂ) • P.A j) - P.C

/-- **A dual feasible solution** (Kale07 p. 36; BS16 Eq. (2); AGGW17 Eq. (2)): `y ≥ 0` and
`Σ_j y_j A_j ⪰ C`. -/
def DualFeasible (y : κ → ℝ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ (P.slack y).PosSemidef

/-- The dual objective `b · y`. -/
def dualValue (y : κ → ℝ) : ℝ :=
  ∑ j, P.b j * y j

/-- **The polytope `D_α = {y : y ≥ 0, b · y ≤ α}`** (Kale07 p. 36; BS16 Eq. (17)). -/
def dualBox (α : ℝ) : Set (κ → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ P.dualValue y ≤ α}

/-- `Σ_j y_j Tr(A_j X) − Tr(CX)`, the left side of Kale07 (4.1). -/
def gap (y : κ → ℝ) (X : Matrix ι ι ℂ) : ℝ :=
  (∑ j, y j * ip (P.A j) X) - ip P.C X

/-- **The polytope `P_ε(X)`** (AGGW17 p. 13): `y ∈ D_α` with
`Σ_j y_j Tr(A_j X) − Tr(CX) ≥ −ε`; for `ε = 0` it is the set of vectors of `D_α` satisfying
Kale07 (4.1) (BS16 (18) with `X = Rρ`). -/
def polytope (α ε : ℝ) (X : Matrix ι ι ℂ) : Set (κ → ℝ) :=
  {y | y ∈ P.dualBox α ∧ -ε ≤ P.gap y X}

/-- **An `ε`-approximate Oracle** for the guess `α` (AGGW17 Algorithm 2; Kale07 p. 36 and §4.4.2;
BS16 p. 10): for every candidate `X` it returns a vector of `P_ε(X)` or "fail" (`none`), and it may
fail only if `P_0(X)` is empty. -/
def IsOracle (α ε : ℝ) (O : Matrix ι ι ℂ → Option (κ → ℝ)) : Prop :=
  ∀ X, (∀ y, O X = some y → y ∈ P.polytope α ε X) ∧ (O X = none → P.polytope α 0 X = ∅)

/-- **The width of an Oracle is at most `w`** (AGGW17 Definition 4, for every `X ⪰ 0`; BS16
Eq. (19) bounds every `y ∈ D_α`): every answer `y` has `‖Σ_j y_j A_j − C‖ ≤ w`. -/
def HasWidth (O : Matrix ι ι ℂ → Option (κ → ℝ)) (w : ℝ) : Prop :=
  ∀ X, X.PosSemidef → ∀ y, O X = some y → NormLE (P.slack y) w

/-- **An `(ℓ, ρ)`-bounded Oracle** (Kale07 Definition 2): every answer `y` has
`Σ_j A_j y_j − C` in `[−ℓ, ρ]` or in `[−ρ, ℓ]`. -/
def IsBoundedOracle (O : Matrix ι ι ℂ → Option (κ → ℝ)) (ℓ ρ : ℝ) : Prop :=
  ∀ X y, O X = some y → InInterval (P.slack y) (-ℓ) ρ ∨ InInterval (P.slack y) (-ρ) ℓ

end SDP

/-! ## The Matrix Multiplicative Weights iterates (Kale07 Figure 3.1; BS16 Lemma 7; AGGW17
Algorithm 1) -/

section Iterates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The accumulated loss before round `t`: `Σ_{τ<t} M_τ`. -/
def accLoss (M : ℕ → Matrix ι ι ℂ) (t : ℕ) : Matrix ι ι ℂ :=
  ∑ τ ∈ Finset.range t, M τ

/-- **The weight matrix** `W_t = exp(−η Σ_{τ<t} M_τ)` (Kale07 Figure 3.1, step 3; BS16 Lemma 7;
AGGW17 Algorithm 1, step 3). -/
def mmwWeight (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (t : ℕ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-(η : ℂ)) • accLoss M t)

/-- **The density matrix** `ρ_t = W_t / Tr W_t` (Kale07 Figure 3.1, step 1; BS16 Lemma 7). -/
def mmwIterate (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (t : ℕ) : Matrix ι ι ℂ :=
  ((mmwWeight η M t).trace)⁻¹ • mmwWeight η M t

end Iterates

end

end QCertBench.MMW
