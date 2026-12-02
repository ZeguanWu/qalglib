import QCertBench.SSOHAM.Model

/-!
# SSOTIME: the evolution times of the two algorithms of Subaşı–Somma–Orsucci (definitions)

Item `SSOTIME` (`items/SSOTIME/ITEM.md`), library block `ssotime` (library version 2026-11-22, wave 10), family
`SSOQLSP`. This file only defines; `QCertBench.SSOTIME.Statement` states the item's claims. It builds on the frozen
shared definitions of item `SSOHAM` (`QCertBench.SSOHAM.Model`: `gapStar`, `sNat`, `va`, `vb`, `vM`, `Lstar`,
`qSteps`, `delta`, `sGrid`), which it does not change.

## Source

Y. Subaşı, R. D. Somma, D. Orsucci, arXiv:1805.10549**v2** (library source `SSO19`). Checked on 2026-11-22 against the
TeX source of v2 and a 200-dpi render of PDF pp. 3 and 7; the equation numbers are the PDF's.
* p. 3: "At each step `j = 1, …, q`, we evolve with the Hamiltonian `H(s^j)` for a random time `t^j`. The evolution
  time can be sampled from the uniform distribution `t^j ∈ [0, 2π/Δ*(s^j)]` [BKS09, CXS14] and satisfies
  `⟨t^j⟩ = π/(Δ*(s^j))`. The time complexity of this algorithm is `T := ∑_{j=1}^q ⟨t^j⟩` and in Supp. Mat. we show
  `T = O(κ² log(κ)/ε)`. (9) Note that, in each run, the overall evolution time is always bounded by `2T`."
* p. 3, second algorithm: "This time can be sampled from the uniform distribution `t^j ∈ [0, 2π/√Δ*(s^j)]`. The
  time complexity of this algorithm is `T := ∑_{j=1}^q ⟨t^j⟩` and, in Supp. Mat., we show `T = O(κ log(κ)/ε)`.
  (12)"
* Supp. p. 7, Eqs. (26)–(35): `T = π ∑_{j=1}^q 1/Δ*(v^j)` (26), the Riemann-sum steps (27)–(29), the integral (30),
  `T ≤ π[√2κ(1 + κ)/δ + 2(κ² + 1)]` (31); `T = π ∑_{j=1}^q 1/√Δ*(v^j)` (32), (33), the integral (34),
  `T ≤ π[πκ/(√2δ) + 2√(κ² + 1)]` (35). There `Δ*(v)` stands for `Δ*(s(v))`.

## Model (each point is a reading choice in `ITEM.md`)

* **The uniform time.** `uniformTime τ = τ⁻¹ · Lebesgue measure on [0, τ]` (for `τ > 0` a probability measure);
  `meanTime τ = ∫ t d(uniformTime τ)`, SSO19's `⟨t⟩`. Its averages are item `RANDDEPHASE`'s `τ⁻¹ ∫₀^τ` (a claim of
  the statement), so the same distribution enters the dephasing maps and the cost.
* **The grid for any `q`.** SSO19's Supplement bounds (26)–(35) hold for every number of steps `q ≥ 1`; item `SSOHAM`'s
  `sGrid κ ε` fixes `q = qSteps κ ε`. Here `deltaq κ q = (v_b − v_a)/q` and `sGridq κ q j = s(v_a + jδ)` for any `q`,
  so that `sGridq κ (qSteps κ ε) = sGrid κ ε` and `deltaq κ (qSteps κ ε) = delta κ ε` (by definition; a claim of the
  statement). `δ` is the grid spacing (main text p. 3), not the Supplement's `δ := L*/q` (issue SSO-9).
* **The times.** `t^j` is drawn from `uniformTime (τ_j)` with `τ_j = 2π/Δ*(s^j)` (first algorithm, `tau1`) or
  `τ_j = 2π/√Δ*(s^j)` (second algorithm, `tau2`), independently for `j = 1, …, q` (`timesLaw`, the product
  measure on `{1, …, q} → ℝ`). `T1 κ q = ∑_{j=1}^q ⟨t^j⟩` and `T2 κ q` likewise: SSO19's definition of `T`. The cost of
  a run is its total evolution time `∑_j t^j` (BKS09 §II B's Hamiltonian-evolution model, family `SSOQLSP`'s design
  note); `T` is its expectation.
-/

namespace QCertBench.SSOTIME

open MeasureTheory Set
open QCertBench.SSOHAM (gapStar sNat va vb)

noncomputable section

/-! ## The uniform evolution time (p. 3) -/

/-- **p. 3**: the uniform distribution of an evolution time on `[0, τ]`, `τ⁻¹ · Lebesgue` restricted to `[0, τ]`. -/
def uniformTime (τ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal τ)⁻¹ • volume.restrict (Icc 0 τ)

/-- **p. 3**: the mean `⟨t⟩` of a time drawn from `uniformTime τ`. -/
def meanTime (τ : ℝ) : ℝ :=
  ∫ t, t ∂(uniformTime τ)

/-- **p. 3**: the law of the `q` evolution times `(t^1, …, t^q)`, drawn independently, `t^j` from
`uniformTime (τ j)`; a run is a point of `{1, …, q} → ℝ`. -/
def timesLaw (τ : ℕ → ℝ) (q : ℕ) : Measure (Finset.Icc 1 q → ℝ) :=
  Measure.pi fun j => uniformTime (τ j)

/-! ## The grid for any number of steps `q` (p. 3; issue SSO-9) -/

/-- The grid spacing `δ = (v_b − v_a)/q` (p. 3). -/
def deltaq (κ : ℝ) (q : ℕ) : ℝ :=
  (vb κ - va κ) / (q : ℝ)

/-- The discrete parameters `s^j = s(v_a + jδ)` (p. 3), for `q` steps. -/
def sGridq (κ : ℝ) (q j : ℕ) : ℝ :=
  sNat κ (va κ + (j : ℝ) * deltaq κ q)

/-! ## The evolution times and the expected total times -/

/-- **p. 3, first algorithm**: `t^j` is uniform on `[0, τ_j]` with `τ_j = 2π/Δ*(s^j)`. -/
def tau1 (κ : ℝ) (q j : ℕ) : ℝ :=
  2 * Real.pi / gapStar κ (sGridq κ q j)

/-- **p. 3, second algorithm**: `t^j` is uniform on `[0, τ_j]` with `τ_j = 2π/√Δ*(s^j)`. -/
def tau2 (κ : ℝ) (q j : ℕ) : ℝ :=
  2 * Real.pi / Real.sqrt (gapStar κ (sGridq κ q j))

/-- **p. 3**: the time complexity of the first algorithm, `T := ∑_{j=1}^q ⟨t^j⟩`. -/
def T1 (κ : ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 q, meanTime (tau1 κ q j)

/-- **p. 3**: the time complexity of the second algorithm, `T := ∑_{j=1}^q ⟨t^j⟩`. -/
def T2 (κ : ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 q, meanTime (tau2 κ q j)

end

end QCertBench.SSOTIME
