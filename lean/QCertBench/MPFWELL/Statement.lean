import QCertBench.TROTTER.Statement

/-!
# MPFWELL: well-conditioned multiproduct formulas (Low–Kliuchnikov–Wiebe Theorem 1)

Item `MPFWELL` (`items/MPFWELL/ITEM.md`), library block `mpfwell`, a target of family MPF.
Source: G. H. Low, V. Kliuchnikov, N. Wiebe, *Well-conditioned multiproduct Hamiltonian
simulation*, arXiv:1907.11679v2 (`LKW19`), checked against rendered pages on 2026-11-10:

* p. 2: the symmetric second-order formula (1), the multiproduct formula (3), the order conditions
  (4) (a Vandermonde system in `k_j^{−2}`) and their square solution (5);
* p. 3: Theorem 1 and its proof, (6)–(11): Chebyshev interpolation points (8), the closed-form
  coefficients (9), the half-node solution, the rounded exponents (10) and the rounding estimate
  (11); p. 4: the end of the proof.

## What is stated (reading choices R1–R4 in `ITEM.md`)

* **"Order `2m`"** is the order conditions (4): `∑_j a_j k_j^{−2l} = δ_{l0}` for `l < m`. That they
  make `U_k(Δ) = e^{−iHΔ} + O(Δ^{2m+1})` rests on the odd-power BCH expansion of a symmetric
  formula, which LKW19 cites ([23]; library issue MPF-2): a scope exclusion with a cited dependency.
* **Proved by LKW19, and stated here:** the square solution (5) and its uniqueness (`Eq5`); the
  Chebyshev solution (6)–(9) (`Eq9`) with `‖a″‖₁ = O(log m)`, `‖k″‖₁ = O(m log m)` (`Eq9Bounds`); the
  half-node solution, `|a′_j| ≤ |a″_j^{(2m)}|`, its bounds and its exponent gaps (`HalfNode`); the
  rounded exponents (10), distinct integers with `‖k‖₁ = O(m² log m)` (`Eq10`); and Theorem 1 for real
  exponents (`Theorem1Real`).
* **Not claimed:** Theorem 1 as printed, with integer exponents *and* `‖a‖₁ = O(log m)`
  (`Theorem1Printed`, recorded only). Its proof bounds the change of `‖a‖₁` under rounding only to
  leading order with `Θ(·)` estimates, (11) (library issue MPF-1; rule 5).
* `O(·)` is `∃ C`, chosen before `m`, for `m ≥ 2` (at `m = 1`, `log m = 0`).
* Indices: LKW19's `j ∈ [m] = {1, …, m}` is `j : Fin m` (`0`-based), so LKW19's `j` is `j + 1` here.

The operator definitions `symmetricU2` ((1), through item TROTTER's `productFormula`) and
`multiproduct` ((3)) are exported for item MPFSIM; no claim here uses them.

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.MPFWELL

open Real Finset

noncomputable section

/-! ## The formulas (1), (3) -/

/-- **LKW19 (1)**: the symmetric second-order formula `U₂(Δ) = U⃗₁(Δ/2)·U⃖₁(Δ/2)` for
`H = ∑_γ h_γ`, as item TROTTER's product formula (15) with two stages, all coefficients `1/2`,
`π₁ = id`, `π₂` the reversal, and generators `−ih_γ`:
`e^{−ih₀Δ/2} ⋯ e^{−ih_{Γ−1}Δ/2} e^{−ih_{Γ−1}Δ/2} ⋯ e^{−ih₀Δ/2}`. -/
def symmetricU2 {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : ℕ} (h : Fin Γ → Matrix ι ι ℂ)
    (Δ : ℝ) : Matrix ι ι ℂ :=
  TROTTER.productFormula (fun (_ : Fin 2) (_ : Fin Γ) => (1 / 2 : ℝ)) ![1, Fin.revPerm]
    (fun γ => -(Complex.I • h γ)) Δ

/-- **LKW19 (3)**, left-hand side: the multiproduct formula `U_k(Δ) = ∑_j a_j U^{k_j}(Δ/k_j)` on a
base sequence `U` (for example `symmetricU2 h`). -/
def multiproduct {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (U : ℝ → Matrix ι ι ℂ)
    (a : Fin M → ℝ) (k : Fin M → ℕ) (Δ : ℝ) : Matrix ι ι ℂ :=
  ∑ j, (a j : ℂ) • U (Δ / k j) ^ k j

/-! ## The order conditions (4) and their square solution (5) -/

/-- **LKW19 (4)**: the order-`2m` conditions `∑_j a_j k_j^{−2l} = δ_{l0}` for `l = 0, …, m − 1`. -/
def OrderConditions (m : ℕ) {M : ℕ} (k a : Fin M → ℝ) : Prop :=
  ∀ l < m, ∑ j, a j * (k j)⁻¹ ^ (2 * l) = if l = 0 then 1 else 0

/-- **LKW19 (5)**: `a_j = ∏_{q ≠ j} 1/(1 − (k_q/k_j)²)`. -/
def lagrangeCoeff {M : ℕ} (k : Fin M → ℝ) (j : Fin M) : ℝ :=
  ∏ q ∈ univ.erase j, 1 / (1 - (k q / k j) ^ 2)

/-! ## The Chebyshev solution (8)–(9), the half-node solution and the rounding (10) -/

/-- The angle `π(2j − 1)/(4m)` of (8)–(9), for LKW19's `j` = `j + 1`. -/
def chebAngle (m : ℕ) (j : ℕ) : ℝ := π * (2 * j + 1) / (4 * m)

/-- **LKW19 (8)**: the Chebyshev interpolation points `x_j^{(m)} = sin²(π(2j − 1)/(4m))`. -/
def chebNode (m : ℕ) (j : Fin m) : ℝ := sin (chebAngle m j) ^ 2

/-- The real exponents `k″_j = 1/√(x_j^{(m)}) = 1/sin(π(2j − 1)/(4m))` of (8). -/
def chebExp (m : ℕ) (j : Fin m) : ℝ := 1 / sin (chebAngle m j)

/-- **LKW19 (9)**: `a″_j^{(m)} = (−1)^{j+1}/m · cot(π(2j − 1)/(4m))`. -/
def chebCoeff (m : ℕ) (j : Fin m) : ℝ := (-1) ^ (j : ℕ) / m * cot (chebAngle m j)

/-- The half-node exponents `k′_j = 1/√(x_j^{(2m)})`, `j ∈ [m]`: the first `m` of the `2m` points. -/
def halfExp (m : ℕ) (j : Fin m) : ℝ := 1 / sin (chebAngle (2 * m) j)

/-- The half-node coefficients `a′`, from (5). -/
def halfCoeff (m : ℕ) : Fin m → ℝ := lagrangeCoeff (halfExp m)

/-- **LKW19 (10)**: the rounded exponents `k_j = ⌈K k′_j⌉`. -/
def roundExp (K : ℝ) (m : ℕ) (j : Fin m) : ℕ := ⌈K * halfExp m j⌉₊

/-- The coefficients of the rounded exponents, from (5). -/
def roundCoeff (K : ℝ) (m : ℕ) : Fin m → ℝ := lagrangeCoeff fun j => (roundExp K m j : ℝ)

end

/-! ## The claims -/

/-- **LKW19 (5)**: for `m` distinct positive exponents, the coefficients (5) solve the order
conditions (4), and they are the only solution. -/
def Eq5 : Prop :=
  ∀ (m : ℕ) (k : Fin m → ℝ), (∀ j, 0 < k j) → Function.Injective k →
    OrderConditions m k (lagrangeCoeff k) ∧ ∀ a, OrderConditions m k a → a = lagrangeCoeff k

/-- **LKW19 (6)–(9)**: the Chebyshev exponents `k″^{(m)}` with the coefficients (9) solve the order
conditions (4), for every `m ≥ 1`. -/
def Eq9 : Prop :=
  ∀ m : ℕ, 0 < m → OrderConditions m (chebExp m) (chebCoeff m)

/-- **LKW19 p. 3**, "`‖k″‖₁ ∈ Θ(m log m)` and `‖a″‖₁ ∈ Θ(log m)`", as upper bounds (R3). -/
def Eq9Bounds : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, 2 ≤ m →
    ∑ j, |chebCoeff m j| ≤ C * log m ∧ ∑ j, chebExp m j ≤ C * m * log m

/-- **LKW19 p. 3, the half-node solution**: the exponents `k′` solve (4) with (5); for `j ∈ [m]`,
`|a′_j^{(m)}| ≤ |a″_j^{(2m)}|`; consecutive exponents differ by at least `π/(√8 m)` (the "gap
`Ω(1/m)`"); and `‖a′‖₁ = O(log m)`, `‖k′‖₁ = O(m log m)`. -/
def HalfNode : Prop :=
  (∀ m : ℕ, 0 < m →
    OrderConditions m (halfExp m) (halfCoeff m) ∧
    (∀ j : Fin m, |halfCoeff m j| ≤ |chebCoeff (2 * m) ⟨j, by omega⟩|) ∧
    ∀ j : ℕ, (hj : j + 1 < m) →
      π / (√8 * m) ≤ halfExp m ⟨j, by omega⟩ - halfExp m ⟨j + 1, hj⟩) ∧
  ∃ C : ℝ, ∀ m : ℕ, 2 ≤ m →
    ∑ j, |halfCoeff m j| ≤ C * log m ∧ ∑ j, halfExp m j ≤ C * m * log m

/-- **LKW19 (10)**, with the scale condition read as `K ≥ √8m/π` (issue MPFWELL-1): the rounded
exponents `⌈K k′_j⌉` are distinct positive integers, they solve (4) with (5), and
`‖k‖₁ ≤ K‖k′‖₁ + m`; with `K = √8m/π`, `‖k‖₁ = O(m² log m)`. -/
def Eq10 : Prop :=
  (∀ m : ℕ, 0 < m → ∀ K : ℝ, √8 * m / π ≤ K →
    Function.Injective (roundExp K m) ∧ (∀ j, 0 < roundExp K m j) ∧
    OrderConditions m (fun j => (roundExp K m j : ℝ)) (roundCoeff K m) ∧
    ∑ j, (roundExp K m j : ℝ) ≤ K * ∑ j, halfExp m j + m) ∧
  ∃ C : ℝ, ∀ m : ℕ, 2 ≤ m → ∑ j, (roundExp (√8 * m / π) m j : ℝ) ≤ C * m ^ 2 * log m

/-- **LKW19 Theorem 1 with real exponents** (what its proof establishes before rounding): there are
order-`2m` formulas with distinct positive real exponents, `‖k‖₁ = O(m log m)` and
`‖a‖₁ = O(log m)`. -/
def Theorem1Real : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, 2 ≤ m → ∃ k a : Fin m → ℝ,
    (∀ j, 0 < k j) ∧ Function.Injective k ∧ OrderConditions m k a ∧
    ∑ j, k j ≤ C * m * log m ∧ ∑ j, |a j| ≤ C * log m

/-- **LKW19 Theorem 1 as printed — not claimed** (issue MPF-1, rule 5): order-`2m` formulas with
distinct positive integer exponents, `‖k‖₁ = O(m² log m)` and `‖a‖₁ = O(log m)`. Its proof bounds
the change of `‖a‖₁` under rounding only to leading order, (11). Recorded for item MPFSIM and the
owner; no theorem of this item proves it. -/
def Theorem1Printed : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, 2 ≤ m → ∃ (k : Fin m → ℕ) (a : Fin m → ℝ),
    (∀ j, 0 < k j) ∧ Function.Injective k ∧ OrderConditions m (fun j => (k j : ℝ)) a ∧
    ∑ j, (k j : ℝ) ≤ C * m ^ 2 * log m ∧ ∑ j, |a j| ≤ C * log m

/-- The statement of item `MPFWELL`. -/
def Statement : Prop :=
  Eq5 ∧ Eq9 ∧ Eq9Bounds ∧ HalfNode ∧ Eq10 ∧ Theorem1Real

end QCertBench.MPFWELL
