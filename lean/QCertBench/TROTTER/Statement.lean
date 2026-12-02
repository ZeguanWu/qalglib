import Mathlib

/-!
# TROTTER: Lie–Trotter–Suzuki product formulas (statement)

Item `TROTTER` (`items/TROTTER/ITEM.md`), library block `trotter`, which uses blocks `matexp`
(Mathlib's exponential), `opnorm` (Mathlib's matrix L2 operator norm), `duhamel` (item `DUHAMEL`)
and `hybrid` (item `HYBRID`). This file states; it proves nothing. `QCertBench.TROTTER.Main`
proves `statement : Statement`.

## Sources

A. M. Childs, Y. Su, M. C. Tran, N. Wiebe, S. Zhu, *A theory of Trotter error*,
arXiv:1912.08854v3 (library source `CSTWZ19`, registry key `arxiv:1912.08854`), §2.3,
pp. 12–14:
* (13) `𝒮₁(t) := e^{tH_Γ} ⋯ e^{tH₁}`, "the first-order Lie–Trotter formula";
* (15) `𝒮(t) := ∏_{υ=1}^{Υ} ∏_{γ=1}^{Γ} e^{t a_{(υ,γ)} H_{π_υ(γ)}}`, with real coefficients
  `a_{(υ,γ)}`, `Υ` stages and permutations `π_υ`; "we fix `Υ`, `π_υ` and assume that the
  coefficients `a_{(υ,γ)}` are uniformly bounded by 1 in absolute value";
* (16) "a `p`th-order formula `𝒮(t)` satisfies `𝒮(t) = e^{tH} + O(t^{p+1})`";
* **Lemma 6** (Trotter error with 1-norm scaling). `H = ∑_{γ=1}^{Γ} H_γ`, `t ≥ 0`, `𝒮` a
  `p`th-order product formula. Then (17) `‖𝒮(t) − e^{tH}‖ =
  O((∑_γ ‖H_γ‖ t)^{p+1} e^{tΥ ∑_γ ‖H_γ‖})`, and if the `H_γ` are anti-Hermitian,
  (18) `‖𝒮(t) − e^{tH}‖ = O((∑_γ ‖H_γ‖ t)^{p+1})`. Proof: Taylor's theorem (19) with the
  derivative bounds (21)–(22).
* (23) `‖𝒮^r(t/r) − e^{tH}‖ ≤ r ‖𝒮(t/r) − e^{(t/r)H}‖ = O((∑_γ ‖H_γ‖ t)^{p+1} / r^p)`, and
  **Corollary 7**: for anti-Hermitian `H_γ` and `t ≥ 0`, `‖𝒮^r(t/r) − e^{tH}‖ = O(ε)` provided
  (25) `r = O((∑_γ ‖H_γ‖ t)^{1+1/p} / ε^{1/p})`.

L. Lin, *Lecture notes on quantum algorithms for scientific computation*, arXiv:2201.08309v1
(library source `LL`, registry key `arxiv:2201.08309`), §5.1–5.2, pp. 75–77:
* (5.4) `‖e^{−itH} − (e^{−i(t/L)H₁} e^{−i(t/L)H₂})^L‖ = O(Δt² L) = O(t²/L)` and (5.5)
  `L = O(t² ε⁻¹)`, for `H = H₁ + H₂`;
* (5.17) `‖e^{−iΔtH} − e^{−iΔtH₁} e^{−iΔtH₂}‖ ≤ (Δt²/2) ‖[H₁, H₂]‖ ≤ (Δt)² ν²`, with
  `ν = max{‖H₁‖, ‖H₂‖}`, proved by Duhamel's principle (5.11)–(5.16).

M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
Edition (library source `NC`, registry key `book:nielsen-chuang-qcqi-10th`), §4.7.2, p. 207:
* **Theorem 4.3** (Trotter formula). Let `A` and `B` be Hermitian operators. Then for any real
  `t`, (4.98) `lim_{n→∞} (e^{iAt/n} e^{iBt/n})^n = e^{i(A+B)t}`.

The block `trotter`: for `H = ∑_{j=1}^m H_j`, `(∏_j e^{iH_j t/r})^r → e^{iHt}` as `r → ∞`; with
`Λ = max_j ‖H_j‖` the first-order error is `O((mΛt)²/r)`.

Formulas checked against rendered PDF pages on 2026-10-28 (CSTWZ pp. 12–14; LL pp. 75–77;
NC pp. 207–208).

## Model (each point is a reading choice listed in `ITEM.md`)

* Matrices over `ℂ` indexed by a finite type `ι` (the sources' operators), with Mathlib's L2
  operator norm (`open scoped Matrix.Norms.L2Operator`), the spectral norm of all three sources.
  `e^X` is `NormedSpace.exp X`.
* Each claim quantifies over the index type inside its constants, so no constant depends on the
  dimension. `ι : Type` (universe 0) covers every `Fin N`.
* CSTWZ's products: indices increase from right to left, as in (13) and CSTWZ's convention (6).
  `CSTWZ.productFormula a π H t` is (15); its factor `(υ, γ) = (1, 1)` acts first (rightmost).
* "`p`th order" (16) is the asymptotic condition at `t → 0` (two-sided) for the given summands.
* Big-O is written with explicit constants `∃ C`, chosen after `p` and `Υ` and before everything
  else.
-/

namespace QCertBench.TROTTER

open Matrix Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator

/-- CSTWZ Eq. (15): `𝒮(t) = ∏_{υ=1}^{Υ} ∏_{γ=1}^{Γ} e^{t a_{(υ,γ)} H_{π_υ(γ)}}`, indices
increasing from right to left. Stage `υ` is `e^{t a_{(υ,Γ)} H_{π_υ(Γ)}} ⋯ e^{t a_{(υ,1)} H_{π_υ(1)}}`,
and the stages multiply as `(stage Υ) ⋯ (stage 1)`. Indices run over `Fin Υ` and `Fin Γ`
(`0`-based). -/
noncomputable def productFormula {ι : Type*} [Fintype ι] [DecidableEq ι] {Υ Γ : ℕ}
    (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ)
    (t : ℝ) : Matrix ι ι ℂ :=
  (List.ofFn fun υ : Fin Υ =>
    (List.ofFn fun γ : Fin Γ => NormedSpace.exp ((t * a υ γ) • H (π υ γ))).reverse.prod).reverse.prod

/-- CSTWZ Eq. (16): `S` is a `p`th-order formula for `H`: `S(t) = e^{tH} + O(t^{p+1})` as
`t → 0`. -/
def IsOrder {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) (S : ℝ → Matrix ι ι ℂ)
    (H : Matrix ι ι ℂ) : Prop :=
  (fun t : ℝ => S t - NormedSpace.exp (t • H)) =O[𝓝 0] fun t : ℝ => t ^ (p + 1)

/-- **CSTWZ Lemma 6**, Eqs. (17) and (18), with explicit constants. For `p` and `Υ` there is `C`
such that for every product formula (15) with `|a_{(υ,γ)}| ≤ 1` that is of order `p` for
`H = ∑_γ H_γ`, and every `t ≥ 0`:
(17) `‖𝒮(t) − e^{tH}‖ ≤ C (∑_γ ‖H_γ‖ t)^{p+1} e^{tΥ ∑_γ ‖H_γ‖}` if `Υ ≥ 1`, and
(18) `‖𝒮(t) − e^{tH}‖ ≤ C (∑_γ ‖H_γ‖ t)^{p+1}` if every `H_γ` is anti-Hermitian. -/
def Lemma6 : Prop :=
  ∀ p Υ : ℕ, ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ)
    (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ),
    (∀ υ γ, |a υ γ| ≤ 1) → IsOrder p (productFormula a π H) (∑ γ, H γ) →
    ∀ t : ℝ, 0 ≤ t →
      (1 ≤ Υ →
        ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
          C * ((∑ γ, ‖H γ‖) * t) ^ (p + 1) * Real.exp (t * Υ * ∑ γ, ‖H γ‖)) ∧
      ((∀ γ, (H γ)ᴴ = -H γ) →
        ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
          C * ((∑ γ, ‖H γ‖) * t) ^ (p + 1))

/-- **CSTWZ Eq. (23) and Corollary 7**, with explicit constants. For `p ≥ 1` and `Υ` there is
`C` such that for every product formula (15) with `|a_{(υ,γ)}| ≤ 1`, anti-Hermitian `H_γ`, of
order `p` for `H = ∑_γ H_γ`, every `t ≥ 0` and every number of steps `r ≥ 1`:
(23) `‖𝒮(t/r)^r − e^{tH}‖ ≤ r ‖𝒮(t/r) − e^{(t/r)H}‖ ≤ C (∑_γ ‖H_γ‖ t)^{p+1} / r^p`, and
(25) for every `ε > 0`, `r ≥ C (∑_γ ‖H_γ‖ t)^{1+1/p} / ε^{1/p}` gives `‖𝒮(t/r)^r − e^{tH}‖ ≤ ε`. -/
def Corollary7 : Prop :=
  ∀ p Υ : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ)
    (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ),
    (∀ υ γ, |a υ γ| ≤ 1) → (∀ γ, (H γ)ᴴ = -H γ) →
    IsOrder p (productFormula a π H) (∑ γ, H γ) →
    ∀ t : ℝ, 0 ≤ t → ∀ r : ℕ, 1 ≤ r →
      ‖productFormula a π H (t / r) ^ r - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
          r * ‖productFormula a π H (t / r) - NormedSpace.exp ((t / r) • ∑ γ, H γ)‖ ∧
      r * ‖productFormula a π H (t / r) - NormedSpace.exp ((t / r) • ∑ γ, H γ)‖ ≤
          C * ((∑ γ, ‖H γ‖) * t) ^ (p + 1) / r ^ p ∧
      ∀ ε : ℝ, 0 < ε →
        C * ((∑ γ, ‖H γ‖) * t) ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p) ≤ r →
        ‖productFormula a π H (t / r) ^ r - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤ ε

/-- CSTWZ Eq. (13): the Lie–Trotter formula `𝒮₁(t) = e^{tH_Γ} ⋯ e^{tH₁}` (the product formula
(15) with one stage, all coefficients `1` and `π₁` the identity) is of first order. -/
def LieTrotterFirstOrder : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (H : Fin Γ → Matrix ι ι ℂ),
    IsOrder 1 (productFormula (fun (_ : Fin 1) (_ : Fin Γ) => (1 : ℝ)) (fun _ => 1) H)
      (∑ γ, H γ)

/-- **LL Eq. (5.17)**: for Hermitian `H₁, H₂`, `H = H₁ + H₂` and a time step `Δt ≥ 0`,
`‖e^{−iΔtH} − e^{−iΔtH₁} e^{−iΔtH₂}‖ ≤ (Δt²/2) ‖[H₁, H₂]‖ ≤ (Δt)² ν²`, `ν = max{‖H₁‖, ‖H₂‖}`.
`e^{−iΔtH}` is written `exp (Δt • -(i • H))`. -/
def Eq517 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H₁ H₂ : Matrix ι ι ℂ) (Δt : ℝ),
    H₁.IsHermitian → H₂.IsHermitian → 0 ≤ Δt →
    ‖NormedSpace.exp (Δt • -(Complex.I • (H₁ + H₂))) -
        NormedSpace.exp (Δt • -(Complex.I • H₁)) * NormedSpace.exp (Δt • -(Complex.I • H₂))‖ ≤
      Δt ^ 2 / 2 * ‖H₁ * H₂ - H₂ * H₁‖ ∧
    Δt ^ 2 / 2 * ‖H₁ * H₂ - H₂ * H₁‖ ≤ (Δt * max ‖H₁‖ ‖H₂‖) ^ 2

/-- **LL Eqs. (5.4)–(5.5)**, with the constants of (5.17): for Hermitian `H₁, H₂`, `t ≥ 0` and
`L ≥ 1` steps of length `t/L`,
`‖e^{−itH} − (e^{−i(t/L)H₁} e^{−i(t/L)H₂})^L‖ ≤ (t²/(2L)) ‖[H₁, H₂]‖ ≤ (tν)²/L`, and for every
`ε > 0`, `L ≥ (tν)²/ε` gives error at most `ε`. -/
def Eqs54_55 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H₁ H₂ : Matrix ι ι ℂ) (t : ℝ) (L : ℕ),
    H₁.IsHermitian → H₂.IsHermitian → 0 ≤ t → 1 ≤ L →
    ‖NormedSpace.exp (t • -(Complex.I • (H₁ + H₂))) -
        (NormedSpace.exp ((t / L) • -(Complex.I • H₁)) *
          NormedSpace.exp ((t / L) • -(Complex.I • H₂))) ^ L‖ ≤
      t ^ 2 / (2 * L) * ‖H₁ * H₂ - H₂ * H₁‖ ∧
    t ^ 2 / (2 * L) * ‖H₁ * H₂ - H₂ * H₁‖ ≤ (t * max ‖H₁‖ ‖H₂‖) ^ 2 / L ∧
    ∀ ε : ℝ, 0 < ε → (t * max ‖H₁‖ ‖H₂‖) ^ 2 / ε ≤ L →
      ‖NormedSpace.exp (t • -(Complex.I • (H₁ + H₂))) -
          (NormedSpace.exp ((t / L) • -(Complex.I • H₁)) *
            NormedSpace.exp ((t / L) • -(Complex.I • H₂))) ^ L‖ ≤ ε

/-- **The block's first-order bound**: there is `C` such that for Hermitian `H₁, …, H_m`, any
`Λ ≥ max_j ‖H_j‖`, `t ≥ 0` and `r ≥ 1`,
`‖(e^{iH₁t/r} ⋯ e^{iH_m t/r})^r − e^{iHt}‖ ≤ C (mΛt)²/r`, `H = ∑_j H_j`. -/
def BlockFirstOrder : Prop :=
  ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (H : Fin m → Matrix ι ι ℂ)
    (Λ t : ℝ) (r : ℕ),
    (∀ j, (H j).IsHermitian) → (∀ j, ‖H j‖ ≤ Λ) → 0 ≤ t → 1 ≤ r →
    ‖(List.ofFn fun j => NormedSpace.exp ((t / r) • (Complex.I • H j))).prod ^ r -
        NormedSpace.exp (t • (Complex.I • ∑ j, H j))‖ ≤
      C * (m * Λ * t) ^ 2 / r

/-- **The block's limit**: for Hermitian `H₁, …, H_m` and every real `t`,
`(e^{iH₁t/r} ⋯ e^{iH_m t/r})^r → e^{iHt}` as `r → ∞`. -/
def BlockLimit : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (H : Fin m → Matrix ι ι ℂ) (t : ℝ),
    (∀ j, (H j).IsHermitian) →
    Tendsto (fun r : ℕ => (List.ofFn fun j => NormedSpace.exp ((t / r) • (Complex.I • H j))).prod ^ r)
      atTop (𝓝 (NormedSpace.exp (t • (Complex.I • ∑ j, H j))))

/-- **NC Theorem 4.3** (Trotter formula), Eq. (4.98): for Hermitian `A, B` and every real `t`,
`lim_{n→∞} (e^{iAt/n} e^{iBt/n})^n = e^{i(A+B)t}`. -/
def NCTheorem43 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (t : ℝ),
    A.IsHermitian → B.IsHermitian →
    Tendsto (fun n : ℕ => (NormedSpace.exp ((t / n) • (Complex.I • A)) *
        NormedSpace.exp ((t / n) • (Complex.I • B))) ^ n)
      atTop (𝓝 (NormedSpace.exp (t • (Complex.I • (A + B)))))

/-- The statement of item `TROTTER`: CSTWZ Lemma 6, Eq. (23) and Corollary 7, the first order
of the Lie–Trotter formula (13), LL Eqs. (5.17) and (5.4)–(5.5), the block's first-order bound
and limit, and NC Theorem 4.3. -/
def Statement : Prop :=
  Lemma6 ∧ Corollary7 ∧ LieTrotterFirstOrder ∧ Eq517 ∧ Eqs54_55 ∧ BlockFirstOrder ∧
    BlockLimit ∧ NCTheorem43

end QCertBench.TROTTER
