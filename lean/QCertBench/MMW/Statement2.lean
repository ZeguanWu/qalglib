import QCertBench.MMW.Statement
import QCertBench.MMW.Defs2
import QCertBench.FLAGGED.GoldenThompson

/-!
# MMW: the regret bounds and the primal-dual round counts, given Golden–Thompson (statement 2)

Item `MMW` (`items/MMW/ITEM.md`, reading choices R10–R16), library block `mmw` (family SDP). The
frozen `Statement.lean` is unchanged (AGENTS.md §2 rule 1). This file states the claims that rest on
the Golden–Thompson inequality, which the owner decided on 2026-11-12 to take as true with the flag
"proof not found yet" (`items/FLAGGED_RESULTS.md`; `QCertBench.FLAGGED.GoldenThompson`). Nothing
here assumes it: `QCertBench.MMW.Main2` proves `statement2 : GoldenThompson → Statement2`, so the
inequality is an explicit hypothesis of every claim below.

## Sources

Kale07 (Princeton TR-804-07): Figure 3.1, Theorem 10 with its proof and Corollary 3 (printed
pp. 24–25). BS16 (arXiv:1609.05537v5): Eqs. (17)–(19), Algorithm 6, Lemma 7, Theorem 8 with its
proof (pp. 10–12). AGGW17 (arXiv:1705.01843v4): Algorithm 1, Theorem 2, Algorithm 2, Definition 4,
Theorem 5 and Meta-Algorithm 1 (pp. 12–14), quoted from Arora–Kale's journal version (Theorems
3.1 and 4.7). Checked on rendered pages (2026-11-12).

## What is stated

* `KaleTheorem10` (Kale07 (3.1)) and `KaleCorollary3` (Kale07 (3.2), (3.3)): losses with
  `0 ⪯ M_t ⪯ I` or `−I ⪯ M_t ⪯ 0`, `0 < ε ≤ 1/2`, the iterates with `η = ε`:
  `(1 − ε) Σ_{⪰0} M_t • P_t + (1 + ε) Σ_{⪯0} M_t • P_t` is at most `Σ_t v*M_t v + ln n/ε` for every
  unit vector `v`, at most `Σ_t M_t • P + ln n/ε` for every density matrix `P`, and at most
  `λ_n(Σ_t M_t) + ln n/ε` (stated for every eigenvalue, so for the least one).
* `BSLemma7` (BS16 (21)): losses with `0 ⪯ M_t ⪯ I`, `0 < ε < 1/2`, `ε′ = −ln(1 − ε)`:
  `Σ_t tr(M_t ρ_t) ≤ (1 + ε) λ_n(Σ_t M_t) + ln n/ε`.
* `AGGWTheorem2`: losses with `−I ⪯ M_t ⪯ I`, `0 < η ≤ 1`:
  `Σ_t Tr(M_t ρ_t) ≤ λ_min(Σ_t M_t) + η Σ_t Tr(M_t² ρ_t) + ln n/η`.
* `BSTheorem8`: Algorithm 6 (with Lemma 7's `ε′ = −ln(1 − ε)`, issue SDP-3(b)) run with an
  exact Oracle for `T ≥ 16R⁴ ln n/(α²δ²)` rounds, `T ≥ 1`, without failing: `ȳ = (δα/R)e₁ + (1/T)Σ_t y_t`
  is dual feasible with objective at most `α(1 + δ)`; under `ω ≤ (4/3)R(1 + ε)`, which the proof
  needs (issue SDP-3(a); `ITEM.md` R14).
* `AGGWTheorem5`: Meta-Algorithm 1 with an `ε/3`-approximate Oracle of width at most `w`, on
  `n ≥ 2` (for `n = 1` the printed `T` is `0` and the claim fails; `ITEM.md` R15): if no round fails,
  `ȳ = (ε/R)e₁ + (1/T)Σ_t y_t` is dual feasible with objective at most `α + ε`; if round `t` fails,
  a scaled `sX^{(t)}`, `0 ≤ s ≤ 1` (`s > 0` when `D_α` is non-empty), is primal feasible with objective
  at least `α`.

Rounds are indexed from `0` (R4): the source's round `t + 1` is index `t`, and `Σ_{t=1}^{T}` is
`Σ_{t<T}`. `n` is the number of rows, `Fintype.card ι`.

Not stated (`ITEM.md`, R16): Kale07 Theorems 13 and 16 (left out for size; Figure 4.1's
`ℓ ≥ δα/(4R)` allows `ε = δα/(2ℓR)` up to `2`, while the proof applies (3.3), which needs
`ε ≤ 1/2`: issue SDP-3(d)), Kale07 Theorem 11 and Corollary 4 (gains), and the running times.
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY QCertBench.FLAGGED
open scoped ComplexOrder

universe u v

noncomputable section

/-! ## The losses of a run (Kale07 Theorem 10) -/

section Losses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected loss of round `t`, `M_t • P_t`, with the iterates of rate `η`. -/
def roundLoss (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (t : ℕ) : ℝ :=
  ip (M t) (mmwIterate η M t)

open Classical in
/-- `Σ_{⪰0} M_t • P_t`: the sum over the rounds `t < T` with `M_t ⪰ 0` (Kale07 (3.1)). -/
def lossPos (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (T : ℕ) : ℝ :=
  ∑ t ∈ (Finset.range T).filter (fun t => (M t).PosSemidef), roundLoss η M t

open Classical in
/-- `Σ_{⪯0} M_t • P_t`: the sum over the rounds `t < T` with `M_t ⪯ 0` (Kale07 (3.1)). -/
def lossNeg (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (T : ℕ) : ℝ :=
  ∑ t ∈ (Finset.range T).filter (fun t => (-M t).PosSemidef), roundLoss η M t

/-- The left side of Kale07 (3.1)–(3.3), `(1 − ε) Σ_{⪰0} M_t • P_t + (1 + ε) Σ_{⪯0} M_t • P_t`, for
the iterates with `η = ε` (Figure 3.1). -/
def kaleLHS (ε : ℝ) (M : ℕ → Matrix ι ι ℂ) (T : ℕ) : ℝ :=
  (1 - ε) * lossPos ε M T + (1 + ε) * lossNeg ε M T

end Losses

/-! ## The primal-dual runs (BS16 Algorithm 6; AGGW17 Meta-Algorithm 1) -/

section Runs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The output `ȳ = c e_{j₀} + (1/T) Σ_{t<T} y_t` (BS16 Theorem 8 with `c = δα/R`; AGGW17
Meta-Algorithm 1 with `c = ε/R`; `e_{j₀}` is the source's `e₁`, the constraint `A_{j₀} = I`). -/
def avgDual (j₀ : κ) (c : ℝ) (y : ℕ → κ → ℝ) (T : ℕ) : κ → ℝ :=
  c • Pi.single j₀ 1 + (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, y t

/-- BS16 Algorithm 6, step 3: `M_t = (Σ_j A_j y_{t,j} − C + ωI)/2ω`. -/
def bsLoss (P : SDP ι κ) (ω : ℝ) (y : ℕ → κ → ℝ) (t : ℕ) : Matrix ι ι ℂ :=
  ((1 / (2 * ω) : ℝ) : ℂ) • (P.slack (y t) + ((ω : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))

/-- BS16 Algorithm 6, steps 4–5, with Lemma 7's `ε′ = −ln(1 − ε)` (SDP-3(b)): the state `ρ_t` given
to the Oracle in round `t`. -/
def bsState (P : SDP ι κ) (ε ω : ℝ) (y : ℕ → κ → ℝ) (t : ℕ) : Matrix ι ι ℂ :=
  mmwIterate (-Real.log (1 - ε)) (bsLoss P ω y) t

/-- AGGW17 Meta-Algorithm 1: `M_t = (Σ_j y_{t,j} A_j − C)/w`. -/
def aggwLoss (P : SDP ι κ) (w : ℝ) (y : ℕ → κ → ℝ) (t : ℕ) : Matrix ι ι ℂ :=
  ((1 / w : ℝ) : ℂ) • P.slack (y t)

/-- AGGW17 Meta-Algorithm 1: the state `ρ_t = exp(−η Σ_{τ<t} M_τ)/Tr(·)`. -/
def aggwState (P : SDP ι κ) (η w : ℝ) (y : ℕ → κ → ℝ) (t : ℕ) : Matrix ι ι ℂ :=
  mmwIterate η (aggwLoss P w y) t

end Runs

/-- AGGW17 Meta-Algorithm 1: `T = ⌈9w²R² ln(n)/ε²⌉`. -/
def aggwRounds (n w R ε : ℝ) : ℕ :=
  ⌈9 * w ^ 2 * R ^ 2 * Real.log n / ε ^ 2⌉₊

/-- AGGW17 Meta-Algorithm 1: `η = √(ln(n)/T)`. -/
def aggwRate (n : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (Real.log n / T)

/-! ## The claims -/

/-- **Kale07 Theorem 10**, (3.1): for every unit vector `v`,
`(1 − ε) Σ_{⪰0} M_t • P_t + (1 + ε) Σ_{⪯0} M_t • P_t ≤ Σ_{t<T} v*M_t v + ln n/ε`. -/
def KaleTheorem10 : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : ℕ → Matrix ι ι ℂ),
    (∀ t, InInterval (M t) 0 1 ∨ InInterval (M t) (-1) 0) →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ (T : ℕ) (v : ι → ℂ), star v ⬝ᵥ v = 1 →
      kaleLHS ε M T ≤
        (∑ t ∈ Finset.range T, (star v ⬝ᵥ (M t *ᵥ v)).re) + Real.log (Fintype.card ι) / ε

/-- **Kale07 Corollary 3**: (3.2) for every density matrix `P`, and (3.3) with `λ_n(Σ_t M_t)`, stated
for every eigenvalue of `Σ_{t<T} M_t`. -/
def KaleCorollary3 : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : ℕ → Matrix ι ι ℂ),
    (∀ t, InInterval (M t) 0 1 ∨ InInterval (M t) (-1) 0) →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ T : ℕ,
      (∀ Q : Matrix ι ι ℂ, IsDensity Q →
          kaleLHS ε M T ≤
            (∑ t ∈ Finset.range T, ip (M t) Q) + Real.log (Fintype.card ι) / ε) ∧
        ∀ (hS : (accLoss M T).IsHermitian) (i : ι),
          kaleLHS ε M T ≤ hS.eigenvalues i + Real.log (Fintype.card ι) / ε

/-- **BS16 Lemma 7**, (21): for `0 ⪯ M_t ⪯ I`, `0 < ε < 1/2` and `ε′ = −ln(1 − ε)`,
`Σ_{t<T} tr(M_t ρ_t) ≤ (1 + ε) λ_n(Σ_{t<T} M_t) + ln(n)/ε`, stated for every eigenvalue. -/
def BSLemma7 : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : ℕ → Matrix ι ι ℂ),
    (∀ t, InInterval (M t) 0 1) →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ (T : ℕ) (hS : (accLoss M T).IsHermitian) (i : ι),
      ∑ t ∈ Finset.range T, ip (M t) (mmwIterate (-Real.log (1 - ε)) M t) ≤
        (1 + ε) * hS.eigenvalues i + Real.log (Fintype.card ι) / ε

/-- **AGGW17 Theorem 2** (Arora–Kale's Theorem 3.1): for `−I ⪯ M_t ⪯ I` and `0 < η ≤ 1`,
`Σ_{t<T} Tr(M_t ρ_t) ≤ λ_min(Σ_{t<T} M_t) + η Σ_{t<T} Tr(M_t² ρ_t) + ln(n)/η`, stated for every
eigenvalue. -/
def AGGWTheorem2 : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : ℕ → Matrix ι ι ℂ),
    (∀ t, InInterval (M t) (-1) 1) →
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ (T : ℕ) (hS : (accLoss M T).IsHermitian) (i : ι),
      ∑ t ∈ Finset.range T, ip (M t) (mmwIterate η M t) ≤
        hS.eigenvalues i + η * (∑ t ∈ Finset.range T, ip (M t ^ 2) (mmwIterate η M t)) +
          Real.log (Fintype.card ι) / η

/-- **BS16 Theorem 8**, as its proof supports it: an SDP with Hermitian data, `‖A_j‖ ≤ 1`, `‖C‖ ≤ 1`
(Eq. (3)), `A_{j₀} = I` and `b_{j₀} = R > 0` (the proof, p. 11); a guess `α > 0`, `δ > 0` with
`ε = δα/(2R²) < 1/2`; `ω > 0` bounding `‖Σ_j y_j A_j − C‖` on `D_α` (Eq. (19))
with `ω ≤ (4/3)R(1 + ε)` (SDP-3(a)); `T ≥ 1` rounds with `T ≥ 16R⁴ ln(n)/(α²δ²)`; and answers `y_t`
of the exact Oracle (`y_t ∈ D_α` with (18) for the state `ρ_t`) in every round `t < T`. Then
`ȳ = (δα/R)e_{j₀} + (1/T) Σ_{t<T} y_t` is dual feasible with objective at most `α(1 + δ)`. -/
def BSTheorem8 : Prop :=
  ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (P : SDP ι κ) (j₀ : κ) (R α δ ω : ℝ) (T : ℕ) (y : ℕ → κ → ℝ),
    P.IsHermitianData → P.A j₀ = 1 → P.b j₀ = R → 0 < R → (∀ j, NormLE (P.A j) 1) → NormLE P.C 1 →
    0 < α → 0 < δ →
    δ * α / (2 * R ^ 2) < 1 / 2 →
    0 < ω → (∀ z ∈ P.dualBox α, NormLE (P.slack z) ω) →
    ω ≤ 4 / 3 * R * (1 + δ * α / (2 * R ^ 2)) →
    1 ≤ T → 16 * R ^ 4 * Real.log (Fintype.card ι) / (α ^ 2 * δ ^ 2) ≤ T →
    (∀ t < T, y t ∈ P.polytope α 0 (bsState P (δ * α / (2 * R ^ 2)) ω y t)) →
      P.DualFeasible (avgDual j₀ (δ * α / R) y T) ∧
        P.dualValue (avgDual j₀ (δ * α / R) y T) ≤ α * (1 + δ)

/-- **AGGW17 Theorem 5** (Arora–Kale's Theorem 4.7), on `n ≥ 2`: an SDP with Hermitian data,
`A_{j₀} = I`, `b_{j₀} = R > 0`, `‖A_j‖ ≤ 1` and `‖C‖ ≤ 1`; a guess `α ∈ [−R, R]`; `ε > 0`; an
`ε/3`-approximate Oracle (Algorithm 2, on `X ⪰ 0`) whose answers have width at most `w > 0`;
`T = ⌈9w²R² ln(n)/ε²⌉` and `η = √(ln(n)/T)`; the states `ρ_t` built from the answers `y_t`, and the
candidates `X_t = Rρ_t`. If the Oracle answers `y_t` in every round `t < T`, then
`ȳ = (ε/R)e_{j₀} + (1/T) Σ_{t<T} y_t` is dual feasible with objective at most `α + ε`. If it fails in
round `t`, then `sX_t` is primal feasible with objective at least `α` for some `0 ≤ s ≤ 1`, with
`s > 0` when `D_α` is non-empty. -/
def AGGWTheorem5 : Prop :=
  ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (P : SDP ι κ) (j₀ : κ) (R α ε w : ℝ) (O : Matrix ι ι ℂ → Option (κ → ℝ)) (y : ℕ → κ → ℝ),
    P.IsHermitianData → P.A j₀ = 1 → P.b j₀ = R → 0 < R →
    (∀ j, NormLE (P.A j) 1) → NormLE P.C 1 → -R ≤ α → α ≤ R → 0 < ε →
    P.IsOracleOn α (ε / 3) O → P.HasWidth O w → 0 < w → 2 ≤ Fintype.card ι →
      ((∀ t < aggwRounds (Fintype.card ι) w R ε,
          O (R • aggwState P (aggwRate (Fintype.card ι) (aggwRounds (Fintype.card ι) w R ε)) w y t) =
            some (y t)) →
        P.DualFeasible (avgDual j₀ (ε / R) y (aggwRounds (Fintype.card ι) w R ε)) ∧
          P.dualValue (avgDual j₀ (ε / R) y (aggwRounds (Fintype.card ι) w R ε)) ≤ α + ε) ∧
      ∀ t : ℕ,
        O (R • aggwState P (aggwRate (Fintype.card ι) (aggwRounds (Fintype.card ι) w R ε)) w y t) =
            none →
          ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ((P.dualBox α).Nonempty → 0 < s) ∧
            P.PrimalFeasible
              (s • R • aggwState P (aggwRate (Fintype.card ι) (aggwRounds (Fintype.card ι) w R ε)) w
                y t) ∧
            α ≤ P.primalValue
              (s • R • aggwState P (aggwRate (Fintype.card ι) (aggwRounds (Fintype.card ι) w R ε)) w
                y t)

/-- **MMW statement 2**: the six claims. `QCertBench.MMW.Main2` proves
`statement2 : GoldenThompson → Statement2`. -/
def Statement2 : Prop :=
  KaleTheorem10.{u} ∧ KaleCorollary3.{u} ∧ BSLemma7.{u} ∧ AGGWTheorem2.{u} ∧
    BSTheorem8.{u, v} ∧ AGGWTheorem5.{u, v}

end

end QCertBench.MMW
