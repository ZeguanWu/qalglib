import QCertBench.AGGWSDP.Defs

/-!
# AGGWSDP: the 2-sparse oracle core (statement)

Item `AGGWSDP` (`items/AGGWSDP/ITEM.md`), library block `aggwsdp` (family SDP), in part. The definitions are in
`QCertBench.AGGWSDP.Defs` (and item MMW's `QCertBench.MMW.Defs`); this file states the item's claims and proves
nothing. `QCertBench.AGGWSDP.Main` proves `statement : Statement`.

## Source

AGGW17 (arXiv:1705.01843v4): the SDP (1) and its normalization (p. 3), `P̃(ã, c')` and `θ`-approximations
(p. 14), Lemma 6 with its proof (p. 15), Lemma 15 with its proof and the two bullets after it (p. 23), Figure 1
(p. 24), Lemma 16 (simple version) with its proof and Figure 2 (pp. 24–25). Checked on rendered pages
(2026-11-13).

## What is stated (reading choices R1–R9 in `ITEM.md`)

* `Lemma6`: for a candidate `X ⪰ 0` with `0 < Tr X ≤ R`, `r ≥ 1`, `θ ≥ 0` and `θ`-approximations `ã`, `c̃` of
  `Tr(A_j ρ)`, `Tr(Cρ)` (`ρ = X/Tr X`), with `c' = c̃ − (r + 1)θ`:
  `P_0(X) ∩ {Σ_j y_j ≤ r} ⊆ P̃(ã, c') ⊆ P_{4Rrθ}(X)`.
* `Lemma15`: if `y ∈ P̃(ã, c')`, then some 2-sparse `y′ ∈ P̃(ã, c')` has `‖y′‖₁ = ‖y‖₁`.
* `Bullets` (p. 23, "by Lemma 6 and Lemma 15"): under Lemma 6's hypotheses, with `p_j = (b_j, ã_j)`: if
  `P_0(X) ∩ {Σ_j y_j ≤ r}` is non-empty (and `α < 0` or `c' > 0`, the text's "from now on"), some convex
  combination of two of the `p_j` lies in `G`; if `P_{4Rrθ}(X) ∩ {Σ_j y_j ≤ r}` is empty, no convex combination of
  the `p_j` lies in `G`.
* `Lemma16` (simple version): the algorithm `oracle2` (steps 1–4 of the proof, `Defs.lean`) returns, if it does not
  fail, either `q = 0` with `α ≥ 0`, `c' ≤ 0` (step 1) or a 2-sparse `q ≥ 0` with `‖q‖₁ = 1` and
  `Σ_j q_j p_j ∈ G`; and it fails only if no such 2-sparse `q` exists. It uses at most `C·m` calls to the
  subroutine giving the entries of `ã` and at most `C·(m + 1)` other operations, for one constant `C` chosen
  before everything else (`O(m)`, the classical cost).

Not stated (`ITEM.md`, R1): the quantum `Õ(√m)` form of Lemma 16 and its general version (with App. C's
generalized minimum finding); Theorem 1 and the rest of §2.2, App. B, C and D (later items; Theorem 1 also needs
AK16 Theorems 4.7 and 3.1, unread, and BCK15 Lemmas 9–10).
-/

namespace QCertBench.AGGWSDP

open Matrix QCertBench.MMW
open scoped ComplexOrder

universe u v

/-- **AGGW17 Lemma 6** (p. 15). -/
def Lemma6 : Prop :=
  ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] (P : SDP ι κ)
    (X : Matrix ι ι ℂ) (R r α θ : ℝ) (ã : κ → ℝ) (ctil : ℝ),
    P.IsHermitianData → (∀ j, NormLE (P.A j) 1) → NormLE P.C 1 →
    X.PosSemidef → 0 < X.trace.re → X.trace.re ≤ R → 1 ≤ r → 0 ≤ θ → IsApprox P X θ ã ctil →
      P.polytope α 0 X ∩ sumAtMost r ⊆ approxPolytope P.b α r ã (ctil - (r + 1) * θ) ∧
        approxPolytope P.b α r ã (ctil - (r + 1) * θ) ⊆ P.polytope α (4 * R * r * θ) X

/-- **AGGW17 Lemma 15** (p. 23). -/
def Lemma15 : Prop :=
  ∀ (κ : Type v) [Fintype κ] (b ã : κ → ℝ) (α r c' : ℝ) (y : κ → ℝ),
    y ∈ approxPolytope b α r ã c' →
      ∃ y' : κ → ℝ, y' ∈ approxPolytope b α r ã c' ∧ TwoSparse y' ∧ l1norm y' = l1norm y

/-- **The two bullets after AGGW17 Lemma 15** (p. 23), with `p_j = (b_j, ã_j)` and `c' = c̃ − (r + 1)θ`. -/
def Bullets : Prop :=
  ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] (P : SDP ι κ)
    (X : Matrix ι ι ℂ) (R r α θ : ℝ) (ã : κ → ℝ) (ctil : ℝ),
    P.IsHermitianData → (∀ j, NormLE (P.A j) 1) → NormLE P.C 1 →
    X.PosSemidef → 0 < X.trace.re → X.trace.re ≤ R → 1 ≤ r → 0 ≤ θ → IsApprox P X θ ã ctil →
      ((α < 0 ∨ 0 < ctil - (r + 1) * θ) → (P.polytope α 0 X ∩ sumAtMost r).Nonempty →
          ∃ q : κ → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ TwoSparse q ∧
            combo P.b ã q ∈ regionG α (ctil - (r + 1) * θ) r) ∧
        (P.polytope α (4 * R * r * θ) X ∩ sumAtMost r = ∅ →
          ∀ q : κ → ℝ, (∀ j, 0 ≤ q j) → ∑ j, q j = 1 →
            combo P.b ã q ∉ regionG α (ctil - (r + 1) * θ) r)

/-- **AGGW17 Lemma 16 (simple version)** (pp. 24–25), with its classical cost. -/
def Lemma16 : Prop :=
  (∃ C : ℕ, ∀ (m : ℕ) (b ã : Fin m → ℝ) (α c' r : ℝ),
      (oracle2 b ã α c' r).queries ≤ C * m ∧ (oracle2 b ã α c' r).ops ≤ C * (m + 1)) ∧
    ∀ (m : ℕ) (b ã : Fin m → ℝ) (α c' r : ℝ), 0 < r →
      (∀ q, (oracle2 b ã α c' r).out = some q →
          (0 ≤ α ∧ c' ≤ 0 ∧ q = 0) ∨
            ((∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ TwoSparse q ∧ combo b ã q ∈ regionG α c' r)) ∧
        ((oracle2 b ã α c' r).out = none →
          ¬ ∃ q : Fin m → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ TwoSparse q ∧
            combo b ã q ∈ regionG α c' r)

/-- **The statement of item `AGGWSDP`**. -/
def Statement : Prop :=
  Lemma6.{u, v} ∧ Lemma15.{v} ∧ Bullets.{u, v} ∧ Lemma16

end QCertBench.AGGWSDP
