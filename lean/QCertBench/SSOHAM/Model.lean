import QCertBench.LTQLSP.Statement
import QCertBench.ONEBITTELE.Model

/-!
# SSOHAM: the Hamiltonian families and the schedule of Subaşı–Somma–Orsucci (shared definitions)

Item `SSOHAM` (`items/SSOHAM/ITEM.md`), library block `ssoham` (library version 2026-11-22, wave 10), family
`SSOQLSP`. This file only defines; `QCertBench.SSOHAM.Statement` states the item's claims about these
definitions. Items `SSOPATH`, `SSOTIME` and `SSOQLSP` build on this file, so every definition below is part of the
frozen statement.

## Source

Y. Subaşı, R. D. Somma, D. Orsucci, *Quantum algorithms for systems of linear equations inspired by adiabatic
quantum computing*, Phys. Rev. Lett. 122, 060504 (2019), arXiv:1805.10549**v2** (library source `SSO19`). Formulas
checked on 2026-11-22 against the arXiv TeX source of v2 and the layout text of its PDF (pp. 2–3, 6–8); the
equation numbers are the PDF's.

* **(1)** (p. 2): "`|x⟩ := ∑ x_j|j⟩/√(∑|x_j|²) = (1/A)|b⟩/‖(1/A)|b⟩‖`"; "`0 < ε < 1` is a precision parameter. We
  assume that `A` is invertible, having condition number `κ < ∞`, and `‖A‖ ≤ 1`."
* **(3)–(4)** (p. 2): "`H(s) := A(s)P^⊥_{b̄}A(s)`. Here, `A(s) := (1 − s)Z ⊗ 1 + sX ⊗ A`, `|b̄⟩ := |+, b⟩`,
  `P^⊥_{b̄} := 1 − |b̄⟩⟨b̄|`, and `s ∈ [0, 1]`"; "`|x(s)⟩ := (1/A(s))|b̄⟩/‖(1/A(s))|b̄⟩‖`, which satisfy
  `H(s)|x(s)⟩ = 0`"; "the energy gap satisfies `Δ(s) ≥ Δ*(s) := (1 − s)² + (s/κ)²`"; "`|x(0)⟩ = |−, b⟩` to
  `|x(1)⟩ = |+, x⟩`". "In the case `A > 0`, we can opt for the simpler choice `A(s) := (1 − s)1 + sA`".
* **(5)–(7)** (p. 2): "`s(v) := (e^{v√(1+κ²)/(√2κ)} + 2κ² − κ²e^{−v√(1+κ²)/(√2κ)})/(2(1 + κ²))`",
  "`v_a := (√2κ/√(1+κ²)) log(κ√(1+κ²) − κ²)`", "`v_b := (√2κ/√(1+κ²)) log(√(1+κ²) + 1)`".
* p. 3: "`v_a < v¹ < v² < … < v^q = v_b`. Here, `v^j = v_a + jδ` (`j = 1, …, q`) and `s⁰ = s(v_a) = 0`,
  `s^q = s(v_b) = 1`. The number of steps of the RM is `q = Θ(log²(κ)/ε)`, and `δ = (v_b − v_a)/q`."
* **(10)** (p. 3): "`H′(s) := σ⁺ ⊗ A(s)P^⊥_{b̄} + σ⁻ ⊗ P^⊥_{b̄}A(s)`, where `σ^± = (X ± iY)/2`".
* Supp. **(14)**, **(18)–(22)**, **(25)** (p. 6): "`Δ(s) ≥ Δ*(s) := (1 − s)² + (s/κ)²`"; "`∂_v s =
  √(((1 − s)² + (s/κ)²)/2)`"; the solution (19) = (5); (20)–(21) = (6)–(7); "`s(v_a) = 0, s(v_b) = 1`";
  "`v_b − v_a ≤ … ≤ √2 log(12κ) = L*`".
* Supp. p. 7: "we can choose the number of steps `q` to be `Θ((L*)²/ε)`"; "multiply and divide Eq. (26) by
  `δ := L*/q`"; "the function `1/Δ*(v)` reaches its maximum value of `κ² + 1` at `v = v_M`".
* Supp. **(36)** (p. 8): "`A(s) := (1 − s)1 + sA`"; "The Hamiltonians for our two algorithms can be modified by
  simply replacing `A(s)` in Eqs. (3) and (10) by the one in Eq. (36)."

## Model (each point is a reading choice in `ITEM.md`)

* **Registers.** `CIRCUIT`'s, ancilla qubits first, as SSO19 writes `Z ⊗ 1` and `σ^± ⊗ ·`: `A(s)`, `H(s)`,
  `|b̄⟩`, `|x(s)⟩` live on `1 + n` qubits, `H′(s)` on `1 + (1 + n)`. `kron` is item `DENSITY`'s; `X` is CIRCUIT's
  `pauliXMat`, `Y` and `Z` are item `PAULI`'s, `|±⟩` item `ONEBITTELE`'s `plus` and `minus`.
* **The promise** (issue SSO-11). `A` satisfies item `QLSP`'s `IsQLSPMatrix κ A` (`κ ≥ 1`, `A` Hermitian, every
  eigenvalue in `[−1, −1/κ] ∪ [1/κ, 1]`) instead of SSO19's printed "condition number `κ`, `‖A‖ ≤ 1`", under
  which (14) is false (`A = 1/2`, `κ = 1`). `|b⟩` is a unit vector. The `A > 0` variant takes item `LTQLSP`'s
  `IsPDQLSPMatrix κ A` (eigenvalues in `[1/κ, 1]`). `|x⟩` is item `QLSP`'s `solState A b`.
* **The two families for any matrix.** `Ham M c = M P^⊥_c M` (Eq. (3)) and `Ham' M c = σ⁺ ⊗ MP^⊥_c + σ⁻ ⊗ P^⊥_c M`
  (Eq. (10)) for a matrix `M` and a vector `c`; `P^⊥_c` is item `LTQLSP`'s `Qb c = 1 − |c⟩⟨c|`. The general
  family is `M = A(s)`, `c = |b̄⟩`; the `A > 0` family (Eq. (36)) is `M = LTQLSP.Af A s = (1 − s)1 + sA`, `c = |b⟩`
  on `n` qubits ("replacing `A(s)`"; the replacement of `|b̄⟩` by `|b⟩` is p. 2's `|x(s)⟩ ∝ A(s)⁻¹|b⟩`).
* **The eigenpath** `|x(s)⟩ = A(s)⁻¹|b̄⟩/‖A(s)⁻¹|b̄⟩‖` is item `QLSP`'s `solState (A(s)) |b̄⟩`: the same formula as
  (1), with Mathlib's matrix inverse.
* **The subspace** `V = {|1⟩|b̄⟩}^⊥` (issue SSO-3; a local derivation, not printed by SSO19), for any `c`:
  `Vsub c = (span{|1⟩|c⟩})^⊥`.
* **The schedule** as printed: `s(v)`, `v_a`, `v_b`, `L* = √2 log(12κ)` (Eqs. (5)–(7), (25)). `v_M` is SSO19's
  unnamed maximizer, defined here by its closed form `v_M = (√2κ/√(1+κ²)) log κ` (so `s(v_M) = κ²/(1+κ²)`).
  `q = ⌈4(L*)²/ε⌉`: SSO19 gives only `q = Θ(log²κ/ε)`, the constant is ours (issue SSO-4). `δ = (v_b − v_a)/q`, the
  main text's grid spacing, not the Supplement's `δ := L*/q` (issue SSO-9). `v^j = v_a + jδ` and `s^j = s(v^j)` are
  defined for every natural `j`; the algorithm uses `j = 0, …, q`.
* **Norms** are the `L2` operator norm on matrices (`Matrix.Norms.L2Operator`) and the Euclidean norm on states.
-/

namespace QCertBench.SSOHAM

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron ketbra)
open QCertBench.LTQLSP (Qb)

noncomputable section

variable {n N : ℕ}

/-! ## The one-qubit operators -/

/-- `σ⁺ = (X + iY)/2` (p. 3). -/
def sigmaP : Op 1 :=
  op1 ((1 / 2 : ℂ) • (pauliXMat + Complex.I • PAULI.pauliYMat))

/-- `σ⁻ = (X − iY)/2` (p. 3). -/
def sigmaM : Op 1 :=
  op1 ((1 / 2 : ℂ) • (pauliXMat - Complex.I • PAULI.pauliYMat))

/-! ## The two families of Hamiltonians, for any matrix `M` and vector `c` -/

/-- **Eq. (3)** with `M` for `A(s)` and `c` for `|b̄⟩`: `M P^⊥_c M`, with `P^⊥_c = 1 − |c⟩⟨c|` (`LTQLSP.Qb`). -/
def Ham (M : Op N) (c : State N) : Op N :=
  M * Qb c * M

/-- **Eq. (10)** with `M` for `A(s)` and `c` for `|b̄⟩`: `σ⁺ ⊗ M P^⊥_c + σ⁻ ⊗ P^⊥_c M`, the qubit of `σ^±` first. -/
def Ham' (M : Op N) (c : State N) : Op (1 + N) :=
  kron sigmaP (M * Qb c) + kron sigmaM (Qb c * M)

/-- **The subspace** `V = {|1⟩|c⟩}^⊥` of the register of `Ham' M c` (issue SSO-3). -/
def Vsub (c : State N) : Submodule ℂ (State (1 + N)) :=
  (Submodule.span ℂ {tensor (ket 1) c})ᗮ

/-! ## The general family (Eqs. (3), (4), (10)) -/

/-- **`A(s) = (1 − s)Z ⊗ 1 + sX ⊗ A`** (p. 2), on `1 + n` qubits, the ancilla first. -/
def Amat (A : Op n) (s : ℝ) : Op (1 + n) :=
  ((1 - s : ℝ) : ℂ) • kron (op1 PAULI.pauliZMat) (1 : Op n) + (s : ℂ) • kron (op1 pauliXMat) A

/-- **`|b̄⟩ = |+, b⟩`** (p. 2). -/
def bbar (b : State n) : State (1 + n) :=
  tensor ONEBITTELE.plus b

/-- **Eq. (3)**: `H(s) = A(s) P^⊥_{b̄} A(s)`. -/
def H (A : Op n) (b : State n) (s : ℝ) : Op (1 + n) :=
  Ham (Amat A s) (bbar b)

/-- **Eq. (4)**: `|x(s)⟩ = A(s)⁻¹|b̄⟩/‖A(s)⁻¹|b̄⟩‖`. -/
def xs (A : Op n) (b : State n) (s : ℝ) : State (1 + n) :=
  QLSP.solState (Amat A s) (bbar b)

/-- **Eq. (10)**: `H′(s) = σ⁺ ⊗ A(s)P^⊥_{b̄} + σ⁻ ⊗ P^⊥_{b̄}A(s)`, on `1 + (1 + n)` qubits. -/
def H' (A : Op n) (b : State n) (s : ℝ) : Op (1 + (1 + n)) :=
  Ham' (Amat A s) (bbar b)

/-! ## The `A > 0` family (Eq. (36), p. 2 and Supp. p. 8) -/

/-- **Eqs. (3), (36)**: `H(s) = A(s)P^⊥_b A(s)` with `A(s) = (1 − s)1 + sA` (`LTQLSP.Af`), on `n` qubits. -/
def Hpos (A : Op n) (b : State n) (s : ℝ) : Op n :=
  Ham (LTQLSP.Af A s) b

/-- **p. 2, Eq. (36)**: `|x(s)⟩ = A(s)⁻¹|b⟩/‖A(s)⁻¹|b⟩‖` with `A(s) = (1 − s)1 + sA`. -/
def xpos (A : Op n) (b : State n) (s : ℝ) : State n :=
  QLSP.solState (LTQLSP.Af A s) b

/-- **Eqs. (10), (36)**: `H′(s) = σ⁺ ⊗ A(s)P^⊥_b + σ⁻ ⊗ P^⊥_b A(s)` with `A(s) = (1 − s)1 + sA`, on `1 + n`
qubits. -/
def Hpos' (A : Op n) (b : State n) (s : ℝ) : Op (1 + n) :=
  Ham' (LTQLSP.Af A s) b

/-! ## The gap bound -/

/-- **Eq. (14)**: `Δ*(s) = (1 − s)² + (s/κ)²`. -/
def gapStar (κ s : ℝ) : ℝ :=
  (1 - s) ^ 2 + (s / κ) ^ 2

/-! ## The schedule (Eqs. (5)–(7), (19)–(21), (25); p. 3) -/

/-- The rate `√(1 + κ²)/(√2κ)` in the exponents of Eq. (5). -/
def rate (κ : ℝ) : ℝ :=
  Real.sqrt (1 + κ ^ 2) / (Real.sqrt 2 * κ)

/-- **Eqs. (5), (19)**: `s(v) = (e^{v√(1+κ²)/(√2κ)} + 2κ² − κ²e^{−v√(1+κ²)/(√2κ)})/(2(1 + κ²))`. -/
def sNat (κ v : ℝ) : ℝ :=
  (Real.exp (v * rate κ) + 2 * κ ^ 2 - κ ^ 2 * Real.exp (-(v * rate κ))) / (2 * (1 + κ ^ 2))

/-- **Eqs. (6), (20)**: `v_a = (√2κ/√(1+κ²)) log(κ√(1+κ²) − κ²)`. -/
def va (κ : ℝ) : ℝ :=
  Real.sqrt 2 * κ / Real.sqrt (1 + κ ^ 2) * Real.log (κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2)

/-- **Eqs. (7), (21)**: `v_b = (√2κ/√(1+κ²)) log(√(1+κ²) + 1)`. -/
def vb (κ : ℝ) : ℝ :=
  Real.sqrt 2 * κ / Real.sqrt (1 + κ ^ 2) * Real.log (Real.sqrt (1 + κ ^ 2) + 1)

/-- SSO19's `v_M` (Supp. p. 7), where `1/Δ*(s(v))` is largest, in closed form: `(√2κ/√(1+κ²)) log κ`. -/
def vM (κ : ℝ) : ℝ :=
  Real.sqrt 2 * κ / Real.sqrt (1 + κ ^ 2) * Real.log κ

/-- **Eq. (25)**: `L* = √2 log(12κ)`. -/
def Lstar (κ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.log (12 * κ)

/-- The number of steps `q = ⌈4(L*)²/ε⌉` (SSO19: `q = Θ(log²κ/ε)`; the constant is ours, issue SSO-4). -/
def qSteps (κ ε : ℝ) : ℕ :=
  ⌈4 * Lstar κ ^ 2 / ε⌉₊

/-- The grid spacing `δ = (v_b − v_a)/q` (p. 3; issue SSO-9). -/
def delta (κ ε : ℝ) : ℝ :=
  (vb κ - va κ) / (qSteps κ ε : ℝ)

/-- The grid `v^j = v_a + jδ` (p. 3). -/
def vGrid (κ ε : ℝ) (j : ℕ) : ℝ :=
  va κ + (j : ℝ) * delta κ ε

/-- The discrete parameters `s^j = s(v^j)` (p. 3). -/
def sGrid (κ ε : ℝ) (j : ℕ) : ℝ :=
  sNat κ (vGrid κ ε j)

end

end QCertBench.SSOHAM
