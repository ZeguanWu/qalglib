import QCertBench.TROTTER.Statement

/-!
# TROTTERCOMM: Trotter error with commutator scaling (statement)

Item `TROTTERCOMM` (`items/TROTTERCOMM/ITEM.md`), library block `trottercomm`, the target of family
TROTTER. It uses item `TROTTER`'s product formula `productFormula` (CSTWZ (15)) and order condition
`IsOrder` (CSTWZ (16)). This file defines `α̃_comm` and states the claims; it proves nothing.
`QCertBench.TROTTERCOMM.Main` proves `statement : Statement`.

## Source

A. M. Childs, Y. Su, M. C. Tran, N. Wiebe, S. Zhu, *A theory of Trotter error*,
arXiv:1912.08854v3 (library source `CSTWZ19`; printed page = PDF page), checked on rendered pages
13, 14, 21, 22 and 51–54 (2026-11-11):
* p. 13: "Throughout this paper, we fix `Υ`, `π_υ` and assume that the coefficients `a_{(υ,γ)}` are
  uniformly bounded by 1 in absolute value."
* p. 22, **Theorem 11** (Trotter error with commutator scaling): "Let `H = ∑_{γ=1}^Γ H_γ` be an
  operator consisting of `Γ` summands and `t ≥ 0`. Let `𝒮(t) = ∏_{υ=1}^Υ ∏_{γ=1}^Γ e^{t a_{(υ,γ)}
  H_{π_υ(γ)}}` be a `p`th-order product formula. Define `α̃_comm = ∑_{γ_1,γ_2,…,γ_{p+1}=1}^Γ
  ‖[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]‖`. Then, the additive Trotter error and the multiplicative
  Trotter error, defined respectively by `𝒮(t) = e^{tH} + 𝒜(t)` and `𝒮(t) = e^{tH}(I + ℳ(t))`, can
  be asymptotically bounded as (54) `‖𝒜(t)‖ = 𝒪(α̃_comm t^{p+1} e^{2tΥ ∑_{γ=1}^Γ ‖H_γ‖})`,
  `‖ℳ(t)‖ = 𝒪(α̃_comm t^{p+1} e^{2tΥ ∑_{γ=1}^Γ ‖H_γ‖})`. Furthermore, if the `H_γ` are
  anti-Hermitian, corresponding to physical Hamiltonians, we have (55) `‖𝒜(t)‖ = 𝒪(α̃_comm t^{p+1})`,
  `‖ℳ(t)‖ = 𝒪(α̃_comm t^{p+1})`."
* p. 22, **Corollary 12** (Trotter number with commutator scaling): "… with `H_γ` anti-Hermitian
  and `t ≥ 0`. Let `𝒮(t)` … be a `p`th-order product formula. Define `α̃_comm` …. Then, we have
  `‖𝒮^r(t/r) − e^{tH}‖ = 𝒪(ε)`, provided that (56) `r = 𝒪(α̃_comm^{1/p} t^{1+1/p}/ε^{1/p})`."
* App. C, pp. 51–54: the proof for the additive error; (188)–(189) give the bound
  `2Υ ∑_γ α_comm(…, H_γ) t^{p+1}/(p+1)!`, and (190)–(191) bound each `α_comm(…, H_γ)` by
  `p! Υ^p ∑_{γ_2,…,γ_{p+1}} ‖[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_γ]]‖`, so the constant is
  `2Υ^{p+1}/(p+1)`; pp. 52–53 improve the exponent "from 4 to 2"; p. 53, for the multiplicative
  error, "we obtain a bound on the multiplicative error similar to the additive bound".
* p. 14, (23)–(24): Corollary 7's argument, `‖𝒮^r(t/r) − e^{tH}‖ ≤ r ‖𝒮(t/r) − e^{(t/r)H}‖`, and the
  choice of `r`; Corollary 12 has no proof of its own.

## Model (each point is a reading choice in `ITEM.md`)

* Operators are complex matrices on a finite type `ι` with Mathlib's L2 operator (spectral) norm,
  `e^X` is `NormedSpace.exp X`, and the product formula is item `TROTTER`'s `productFormula a π H`
  with real coefficients `a`, permutations `π` and `Υ` stages (indices `0`-based). "`p`th-order" is
  item `TROTTER`'s `IsOrder p`; anti-Hermitian is `(H γ)ᴴ = −H γ`.
* `α̃_comm` is `alphaTilde H p`, the sum over all `g : Fin (p + 1) → Fin Γ` of `‖nestedComm H g‖`,
  where `g 0, g 1, …, g p` are `γ_1, γ_2, …, γ_{p+1}` and `nestedComm H g` is
  `[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]` with `[X, Y] = XY − YX`.
* `𝒜(t) = 𝒮(t) − e^{tH}` and `ℳ(t) = e^{−tH}𝒮(t) − I`, the unique operators with
  `𝒮(t) = e^{tH} + 𝒜(t)` and `𝒮(t) = e^{tH}(I + ℳ(t))`.
* The `𝒪` of (54)–(55) is the explicit constant `2Υ^{p+1}/(p+1)` the source's proof gives, for
  every `t ≥ 0`; the `𝒪` of Corollary 12 is a constant `C` chosen after `p` and `Υ`, before the
  dimension, the summands, `t`, `ε` and `r`, and "`= 𝒪(ε)` provided `r = 𝒪(…)`" is "error `≤ ε`
  whenever the integer `r ≥ 1` is at least `C α̃_comm^{1/p} t^{1+1/p}/ε^{1/p}`".
* `p ≥ 1`, the source's implicit positive order (Theorem 10 and Corollary 12's `1/p`).
-/

namespace QCertBench.TROTTERCOMM

open Matrix
open scoped Matrix.Norms.L2Operator
open QCertBench.TROTTER (productFormula IsOrder)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : ℕ}

/-- The nested commutator `[H_{γ_{n+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]` of CSTWZ's `α̃_comm`, for
`g : Fin (n + 1) → Fin Γ` with `g 0 = γ_1` (innermost) and `g (Fin.last n) = γ_{n+1}`
(outermost); `[X, Y] = XY − YX`. -/
def nestedComm (H : Fin Γ → Matrix ι ι ℂ) : {n : ℕ} → (Fin (n + 1) → Fin Γ) → Matrix ι ι ℂ
  | 0, g => H (g 0)
  | n + 1, g =>
    H (g (Fin.last (n + 1))) * nestedComm H (fun i : Fin (n + 1) => g i.castSucc) -
      nestedComm H (fun i : Fin (n + 1) => g i.castSucc) * H (g (Fin.last (n + 1)))

/-- **CSTWZ Theorem 11**: `α̃_comm = ∑_{γ_1, …, γ_{p+1}} ‖[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]‖`. -/
noncomputable def alphaTilde (H : Fin Γ → Matrix ι ι ℂ) (p : ℕ) : ℝ :=
  ∑ g : Fin (p + 1) → Fin Γ, ‖nestedComm H g‖

/-- **CSTWZ Theorem 11**, (54)–(55), with the constant of its proof (App. C, (188)–(191)). For
`p ≥ 1` and `Υ`, every product formula (15) with `|a_{(υ,γ)}| ≤ 1` that is of order `p` for
`H = ∑_γ H_γ`, and every `t ≥ 0`, the additive error `𝒜(t) = 𝒮(t) − e^{tH}` and the multiplicative
error `ℳ(t) = e^{−tH}𝒮(t) − I` satisfy
(54) `‖𝒜(t)‖, ‖ℳ(t)‖ ≤ (2Υ^{p+1}/(p+1)) α̃_comm t^{p+1} e^{2tΥ ∑_γ ‖H_γ‖}`, and
(55) `‖𝒜(t)‖, ‖ℳ(t)‖ ≤ (2Υ^{p+1}/(p+1)) α̃_comm t^{p+1}` if every `H_γ` is anti-Hermitian. -/
def Theorem11 : Prop :=
  ∀ p Υ : ℕ, 1 ≤ p → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ)
    (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ),
    (∀ υ γ, |a υ γ| ≤ 1) → IsOrder p (productFormula a π H) (∑ γ, H γ) →
    ∀ t : ℝ, 0 ≤ t →
      (‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
          2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) *
            Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) ∧
        ‖NormedSpace.exp (-t • ∑ γ, H γ) * productFormula a π H t - 1‖ ≤
          2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) *
            Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖)) ∧
      ((∀ γ, (H γ)ᴴ = -H γ) →
        ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
            2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) ∧
          ‖NormedSpace.exp (-t • ∑ γ, H γ) * productFormula a π H t - 1‖ ≤
            2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1))

/-- **CSTWZ Corollary 12**, (56): for `p ≥ 1` and `Υ` there is `C` such that for every product formula
(15) with `|a_{(υ,γ)}| ≤ 1` and anti-Hermitian `H_γ` that is of order `p` for `H = ∑_γ H_γ`, every
`t ≥ 0`, every `ε > 0` and every number of steps `r ≥ 1` with
`r ≥ C α̃_comm^{1/p} t^{1+1/p}/ε^{1/p}`, `‖𝒮(t/r)^r − e^{tH}‖ ≤ ε`. -/
def Corollary12 : Prop :=
  ∀ p Υ : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ)
    (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ),
    (∀ υ γ, |a υ γ| ≤ 1) → (∀ γ, (H γ)ᴴ = -H γ) →
    IsOrder p (productFormula a π H) (∑ γ, H γ) →
    ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ r : ℕ, 1 ≤ r →
      C * alphaTilde H p ^ ((1 : ℝ) / p) * t ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p) ≤ r →
      ‖productFormula a π H (t / r) ^ r - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤ ε

/-- The statement of item `TROTTERCOMM`: CSTWZ Theorem 11 and Corollary 12. -/
def Statement : Prop :=
  Theorem11 ∧ Corollary12

end QCertBench.TROTTERCOMM
