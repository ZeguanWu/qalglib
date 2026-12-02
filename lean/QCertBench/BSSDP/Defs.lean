import QCertBench.MMW.Statement2
import QCertBench.TRACEDIST.Model

/-!
# BSSDP: Brandão–Svore's quantum SDP solver (definitions)

Item `BSSDP` (`items/BSSDP/ITEM.md`), library block `bssdp` (family SDP). This file only defines;
`QCertBench.BSSDP.Statement` states the item's claims. Every definition below is part of the frozen
statement. It builds on item MMW's frozen definitions (`SDP`, `NormLE`, `ip`, `mmwIterate`, `avgDual`), item
DENSITY's `IsDensity` and item TRACEDIST's `traceNorm`.

## Source

F. G. S. L. Brandão, K. M. Svore, *Quantum speed-ups for solving semidefinite programs*,
arXiv:1609.05537v5 (`BS16`): Definition 1 (p. 4), Eqs. (5)–(14) (pp. 4–7), Algorithm 3 (p. 7), Theorem 4
(p. 8) and its proof (Theorem 14, pp. 16–19), with Lemma 7 (p. 11) and Lemma 11 (p. 14). Formulas checked
against rendered pages on 2026-11-13.

## Model (each point is a reading choice listed in `ITEM.md`)

* **The SDP** is item MMW's `SDP` with BS16's normalization (§2.2, p. 5): Hermitian data, `‖A_j‖ ≤ 1`,
  `‖C‖ ≤ 1` (as Loewner bounds, MMW's `NormLE`), `b_j ≥ 1`, `A_{j₀} = I` and `b_{j₀} = R = max_j b_j`; `j₀` is
  the source's index `1`. `n` is the number of rows, `m` the number of constraints.
* **The parameters of Algorithm 3** (p. 7): `ε = δ/(28R²)`, `ε′ = −ln(1 − ε)`, the rounds
  `T = 500R³ ln(n)/δ²`, `γ = ⌈8 log(m)R²/ε²⌉` (Eq. (10)), `N ≤ ⌈α/ε⌉`, and the sample and copy counts `M`,
  `L`, `Q`, each rounded up to a natural number; `log` is the natural logarithm.
* **A run in the branch where step 2 never fails** (`Run`): for each round `t < T` (the source's round
  `t + 1`), the state `ρ^{(t)}`, the `N_t` and the distribution `q^{(t)}` that step 2 selects, step 2's samples
  `i_1, …, i_M` with the estimates `e_{i_j}` and `f`, and step 5's samples `i'_1, …, i'_Q`. From them,
  `y^{(t)} = εN_t q^{(t)}` (step 2), the losses `M^{(t)}` actually used (step 6) and their means `M̂^{(t)}`
  (Eq. (58)).
* **"Assuming it does not fail"** (`Run.Succeeds`): the events on which the proof of Theorem 4 works. The
  start `ρ^{(1)} = I/n`, the Gibbs sampler's guarantee for every later state (Definition 1 with error `ε/4`,
  step 7), step 2's two tests for the selected `(k_t, N_t)`, the accuracy `ε/2` of the estimate `f`, the
  Chernoff events (42)–(43) of Lemma 11 with `κ = ν = ε/2`, and the matrix Hoeffding event (60).
* **The output** (step "Output", Eq. (55)): `ȳ = (δα/2R)e_{j₀} + (1/T) Σ_t y^{(t)}` (MMW's `avgDual`), given as
  `L = ‖ȳ‖₁` and the distribution `p = ȳ/‖ȳ‖₁`.
* **The cost** (`runCost`, pp. 18–19) is counted in the source's units: `G_h̄` oracle calls for each Gibbs
  sampling of `h̄`, `G_M` for each copy of the next state, `T_Meas` for each estimate, and one unit for each
  sample, over every round and every pass of step 2's double loop.
-/

namespace QCertBench.BSSDP

open Matrix QCertBench.MMW QCertBench.DENSITY QCertBench.TRACEDIST
open scoped ComplexOrder

noncomputable section

/-! ## The parameters of Algorithm 3 (BS16 p. 7) -/

/-- `ε = δ/(28R²)`. -/
def eps (R δ : ℝ) : ℝ :=
  δ / (28 * R ^ 2)

/-- `ε′ = −ln(1 − ε)`. -/
def epsP (R δ : ℝ) : ℝ :=
  -Real.log (1 - eps R δ)

/-- The number of rounds `T = 500R³ ln(n)/δ²`, rounded up. -/
def rounds (n : ℕ) (R δ : ℝ) : ℕ :=
  ⌈500 * R ^ 3 * Real.log n / δ ^ 2⌉₊

/-- `γ = ⌈8 log(m) R²/ε²⌉` (Eq. (10)). -/
def gam (m : ℕ) (R δ : ℝ) : ℕ :=
  ⌈8 * Real.log m * R ^ 2 / eps R δ ^ 2⌉₊

/-- The range `N = 1, …, ⌈α/ε⌉` of step 2. -/
def nMax (R α δ : ℝ) : ℕ :=
  ⌈α / eps R δ⌉₊

/-- `M = 80 log^{1+ξ}(8R²nm/ε)/ε²`, the copies of `q` in step 2, rounded up. -/
def mSamp (n m : ℕ) (R δ ξ : ℝ) : ℕ :=
  ⌈80 * Real.log (8 * R ^ 2 * n * m / eps R δ) ^ (1 + ξ) / eps R δ ^ 2⌉₊

/-- `L = 80 log^{1+ξ}(nm)/ε²`, the copies of `ρ^{(t)}` per estimate, rounded up. -/
def lCopies (n m : ℕ) (R δ ξ : ℝ) : ℕ :=
  ⌈80 * Real.log (n * m) ^ (1 + ξ) / eps R δ ^ 2⌉₊

/-- `Q = 10⁶R⁶ ln^{2+ξ}(nm)/δ⁴`, the copies of `q^{(t)}` in step 4, rounded up. -/
def qSamp (n m : ℕ) (R δ ξ : ℝ) : ℕ :=
  ⌈10 ^ 6 * R ^ 6 * Real.log (n * m) ^ (2 + ξ) / δ ^ 4⌉₊

/-! ## A run of Algorithm 3 in the branch where step 2 never fails -/

/-- **The data of a run** of Algorithm 3 in which step 2 selects `(k_t, N_t)` in every round (BS16 p. 7):
for each round `t` (the source's round `t + 1`), the state `ρ^{(t)}`, the selected `N_t`, the distribution
`q^{(t)}` on `[m]` sampled in step 2, step 2's samples `i_1, …, i_M` with the estimates `e_{i_j}` of
`tr(A_{i_j}ρ^{(t)})` and `f` of `tr(Cρ^{(t)})`, and step 5's samples `i'_1, …, i'_Q`. -/
structure Run (ι κ : Type*) (M Q : ℕ) where
  /-- The state `ρ^{(t)}`. -/
  ρ : ℕ → Matrix ι ι ℂ
  /-- The selected `N_t`. -/
  N : ℕ → ℕ
  /-- The distribution `q^{(t)}` of step 2. -/
  q : ℕ → κ → ℝ
  /-- Step 2's samples `i_1, …, i_M`. -/
  smp : ℕ → Fin M → κ
  /-- The estimates `e_{i_j}`. -/
  est : ℕ → Fin M → ℝ
  /-- The estimate `f` of `tr(Cρ^{(t)})`. -/
  f : ℕ → ℝ
  /-- Step 5's samples `i'_1, …, i'_Q`. -/
  smp' : ℕ → Fin Q → κ

namespace Run

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {M Q : ℕ} (r : Run ι κ M Q)

/-- `y^{(t)} = εN_t q^{(t)}` (step 2). -/
def y (ε : ℝ) (t : ℕ) : κ → ℝ :=
  (ε * r.N t) • r.q t

/-- **The loss actually used**, `M^{(t)} = (εN_t Q⁻¹ Σ_{j≤Q} A_{i'_j} − C + 2αI)/4α` (step 6). -/
def loss (P : SDP ι κ) (ε α : ℝ) (t : ℕ) : Matrix ι ι ℂ :=
  ((1 / (4 * α) : ℝ) : ℂ) •
    ((((ε * r.N t / Q : ℝ)) : ℂ) • ∑ j, P.A (r.smp' t j) - P.C + ((2 * α : ℝ) : ℂ) • 1)

/-- **Its mean**, `M̂^{(t)} = (Σ_i y^{(t)}_i A_i − C + 2αI)/4α` (Eq. (58)). -/
def lossHat (P : SDP ι κ) (ε α : ℝ) (t : ℕ) : Matrix ι ι ℂ :=
  ((1 / (4 * α) : ℝ) : ℂ) • (P.slack (r.y ε t) + ((2 * α : ℝ) : ℂ) • 1)

/-- **The output vector** `ȳ = (δα/2R)e_{j₀} + (1/T) Σ_{t<T} y^{(t)}` (Algorithm 3, "Output"; Eq. (55)). -/
def ybar [DecidableEq κ] (j₀ : κ) (R α δ : ℝ) (T : ℕ) : κ → ℝ :=
  avgDual j₀ (δ * α / (2 * R)) (r.y (eps R δ)) T

/-- **The run does not fail** (BS16 pp. 14–17), for the SDP `P` and the guess `α`, over `T` rounds:
* `ρ^{(1)} = I/n`, and every later state is the output of step 7's Gibbs sampler: a density matrix within
  `ε/4` in trace norm of `exp(−ε′ Σ_{τ<t} M^{(τ)})/tr(·)` (Definition 1);
* step 2 selected `N_t` with `1 ≤ N_t ≤ ⌈α/ε⌉`, its `q^{(t)}` is a probability distribution, and both tests of
  step 2 pass: `(1/M) Σ_j e_{i_j} ≥ f/(εN_t) − ε` and `(1/M) Σ_j b_{i_j} ≤ α/(εN_t) + Rε`;
* the estimate `f` of `tr(Cρ^{(t)})` has accuracy `ε/2` (step 2);
* Lemma 11's Chernoff events (42)–(43) with `κ = ν = ε/2`:
  `|Σ_i q^{(t)}_i tr(A_iρ^{(t)}) − (1/M) Σ_j e_{i_j}| ≤ ε` and `|Σ_i q^{(t)}_i b_i − (1/M) Σ_j b_{i_j}| ≤ ε`;
* the matrix Hoeffding event (60): `‖M̂^{(t)} − M^{(t)}‖ ≤ 1/(4T)`. -/
def Succeeds (P : SDP ι κ) (R α δ : ℝ) (T : ℕ) : Prop :=
  r.ρ 0 = ((1 / Fintype.card ι : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ∧
  ∀ t < T,
    IsDensity (r.ρ t) ∧
    (0 < t → traceNorm (r.ρ t - mmwIterate (epsP R δ) (r.loss P (eps R δ) α) t) ≤ eps R δ / 4) ∧
    1 ≤ r.N t ∧ r.N t ≤ nMax R α δ ∧
    (∀ j, 0 ≤ r.q t j) ∧ ∑ j, r.q t j = 1 ∧
    r.f t / (eps R δ * r.N t) - eps R δ ≤ (1 / M : ℝ) * ∑ j, r.est t j ∧
    (1 / M : ℝ) * ∑ j, P.b (r.smp t j) ≤ α / (eps R δ * r.N t) + R * eps R δ ∧
    |r.f t - ip P.C (r.ρ t)| ≤ eps R δ / 2 ∧
    |(∑ i, r.q t i * ip (P.A i) (r.ρ t)) - (1 / M : ℝ) * ∑ j, r.est t j| ≤ eps R δ ∧
    |(∑ i, r.q t i * P.b i) - (1 / M : ℝ) * ∑ j, P.b (r.smp t j)| ≤ eps R δ ∧
    NormLE (r.lossHat P (eps R δ) α t - r.loss P (eps R δ) α t) (1 / (4 * T))

end Run

/-! ## The cost of Algorithm 3 (BS16 pp. 18–19) -/

/-- **The copies `C_t` of the next state** (step 7):
`C_t = (10 log(m)/ε²)(γα/ε · M + Q) G_h̄ + (2γα/ε) M L`. -/
def copies (n m : ℕ) (R α δ ξ Gh : ℝ) : ℝ :=
  10 * Real.log m / eps R δ ^ 2 *
      (gam m R δ * α / eps R δ * mSamp n m R δ ξ + qSamp n m R δ ξ) * Gh +
    2 * gam m R δ * α / eps R δ * mSamp n m R δ ξ * lCopies n m R δ ξ

/-- **The cost of Algorithm 3** in the source's units, every round and every pass of step 2's double loop
(the run-time analysis, pp. 18–19): in each of the `T` rounds, step 2's `γ⌈α/ε⌉` passes each make `M` Gibbs
samplings of `h̄` (`G_h̄` each), take `M` samples, and compute `M + 1` estimates (`T_Meas` each); step 4 makes
`Q + 1` Gibbs samplings of `h̄`; step 5 takes `Q` samples; step 7 makes `C_t` copies of the next state
(`G_M` each). -/
def runCost (n m : ℕ) (R α δ ξ Gh GM TMeas : ℝ) : ℝ :=
  rounds n R δ *
    (gam m R δ * nMax R α δ *
        (mSamp n m R δ ξ * Gh + mSamp n m R δ ξ + (mSamp n m R δ ξ + 1) * TMeas) +
      (qSamp n m R δ ξ + 1) * Gh + qSamp n m R δ ξ + copies n m R α δ ξ Gh * GM)

end

end QCertBench.BSSDP
