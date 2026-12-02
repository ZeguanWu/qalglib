import QCertBench.MMW.Defs2

/-!
# AGGWSDP: the 2-sparse oracle core of van Apeldoorn–Gilyén–Gribling–de Wolf (definitions)

Item `AGGWSDP` (`items/AGGWSDP/ITEM.md`), library block `aggwsdp` (family SDP), in part: AGGW17
(arXiv:1705.01843v4) Lemma 6 (p. 15), Lemma 15 (p. 23), the two bullets after it (p. 23) and Lemma 16, simple
version (pp. 24–25), with the classical cost. The SDP, its polytopes `P_ε(X)` and the trace pairing `ip` are item
MMW's (`QCertBench.MMW.Defs`).

* **The approximate polytope** `P̃(ã, c') = {y : bᵀy ≤ α, Σ_j y_j ≤ r, Σ_j ã_j y_j ≥ c', y ≥ 0}` (p. 14), with
  `c' = c̃ − (r + 1)θ` for `θ`-approximations `ã_j` of `Tr(A_j ρ)` and `c̃` of `Tr(Cρ)`, `ρ = X/Tr(X)` (p. 14).
* **The region `G`** (p. 23): `G_N` is the upper-left quadrant of the plane at `g_N = (α/N, c'/N)`, and
  `G = ⋃_{N ∈ (0, r]} G_N`.
* **The algorithm of Lemma 16 (simple version)** (pp. 24–25), with the points `p_j = (b_j, ã_j)`, `j ∈ [m]`:
  1. if `α ≥ 0` and `c' ≤ 0`, return `q = 0` (then `y = 0` is a solution);
  2. search the points for one in `G`; if `p_i ∈ G`, return `q = e_i`;
  3. with the corner `(α/r, c'/r)` and the edges `L₁`, `L₂` of `G` (Figure 1, cases (a), (b), (d)), find `j`
     minimizing the angle `∠ℓ_jL₁` and `k` minimizing `∠L₂ℓ_k` (`ℓ_i` the segment from the corner to `p_i`); if
     `∠ℓ_jL₁ + ∠L₁L₂ + ∠L₂ℓ_k ≤ π`, return the convex combination `q` of `e_j`, `e_k` whose point is on the line
     of `L₁`;
  4. otherwise output "Fail".

  Angles are counterclockwise angles in `[0, 2π)` between directions in the plane (identified with `ℂ`). The
  test of step 2 is "on which side of the two lines a point lies" (p. 25). The cost is counted along the same
  program: one query per point read in the search and in each minimization (the subroutine that gives `ã_j`), and
  one operation per constant-time step (`ITEM.md`, R6, R7).
-/

namespace QCertBench.AGGWSDP

open Matrix QCertBench.MMW
open scoped ComplexOrder

noncomputable section

/-! ## The approximate polytope (AGGW17 p. 14) -/

section Polytope

variable {κ : Type*} [Fintype κ]

/-- **The polytope `P̃(ã, c')`** (AGGW17 p. 14): `bᵀy ≤ α`, `Σ_j y_j ≤ r`, `Σ_j ã_j y_j ≥ c'`, `y ≥ 0`. -/
def approxPolytope (b : κ → ℝ) (α r : ℝ) (ã : κ → ℝ) (c' : ℝ) : Set (κ → ℝ) :=
  {y | ∑ j, b j * y j ≤ α ∧ ∑ j, y j ≤ r ∧ c' ≤ ∑ j, ã j * y j ∧ ∀ j, 0 ≤ y j}

/-- `{y ∈ ℝ^m : Σ_j y_j ≤ r}` (AGGW17 p. 14). -/
def sumAtMost (r : ℝ) : Set (κ → ℝ) := {y | ∑ j, y j ≤ r}

/-- `‖y‖₁ = Σ_j |y_j|`. -/
def l1norm (y : κ → ℝ) : ℝ := ∑ j, |y j|

open Classical in
/-- **`y` is 2-sparse**: at most two non-zero entries. -/
def TwoSparse (y : κ → ℝ) : Prop := (Finset.univ.filter fun j => y j ≠ 0).card ≤ 2

/-- The point `Σ_j q_j p_j` for the points `p_j = (b_j, ã_j)` of the plane (AGGW17 p. 23). -/
def combo (b ã q : κ → ℝ) : ℝ × ℝ := (∑ j, q j * b j, ∑ j, q j * ã j)

end Polytope

/-! ## Approximations of the traces (AGGW17 p. 14) -/

section Approx

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- `ρ = X/Tr(X)`. -/
def normalized (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := (X.trace.re)⁻¹ • X

/-- **`θ`-approximations** (AGGW17 p. 14): `|ã_j − Tr(A_j ρ)| ≤ θ` for every `j` and `|c̃ − Tr(Cρ)| ≤ θ`, with
`ρ = X/Tr(X)`. Here `ctil` is `c̃`. -/
def IsApprox (P : SDP ι κ) (X : Matrix ι ι ℂ) (θ : ℝ) (ã : κ → ℝ) (ctil : ℝ) : Prop :=
  (∀ j, |ã j - ip (P.A j) (normalized X)| ≤ θ) ∧ |ctil - ip P.C (normalized X)| ≤ θ

end Approx

/-! ## The region `G` (AGGW17 p. 23, Figure 1) -/

/-- **`G_N`**: the upper-left quadrant of the plane starting at `g_N = (α/N, c'/N)`. -/
def quadrant (α c' N : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ α / N ∧ c' / N ≤ p.2}

/-- **`G = ⋃_{N ∈ (0, r]} G_N`**. -/
def regionG (α c' r : ℝ) : Set (ℝ × ℝ) := ⋃ N ∈ Set.Ioc (0 : ℝ) r, quadrant α c' N

/-! ## Directions and angles in the plane -/

/-- A point of the plane as a complex number. -/
def toC (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

/-- The cross product `a × b = a_x b_y − a_y b_x`. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- **The counterclockwise angle from the direction `a` to the direction `b`**, in `[0, 2π)`. -/
def ccwAngle (a b : ℂ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg (b * (starRingEnd ℂ) a))

/-- The corner point `(α/r, c'/r)` of `G` (AGGW17 p. 25). -/
def corner (α c' r : ℝ) : ℂ := ⟨α / r, c' / r⟩

/-- The direction of the edge `L₂` of `G` (Figures 1–2): up in cases (a) `α < 0, c' < 0` and (b) `α < 0, c' ≥ 0`;
along `λ(α, c')` in case (d) `α ≥ 0, c' > 0`. -/
def edgeL2 (α c' : ℝ) : ℂ := if α < 0 then Complex.I else ⟨α, c'⟩

/-- The direction of the edge `L₁` of `G` (Figures 1–2): along `λ(α, c')` in case (a); to the left in cases (b)
and (d). -/
def edgeL1 (α c' : ℝ) : ℂ := if α < 0 ∧ c' < 0 then ⟨α, c'⟩ else -1

/-- Step 2's test (AGGW17 p. 25, "on which side of the two lines a point lies"): `p − g` is on the left of `L₂`
and on the right of `L₁`, `g` the corner. -/
def inGTest (α c' r : ℝ) (p : ℂ) : Prop :=
  0 ≤ cross (edgeL2 α c') (p - corner α c' r) ∧ 0 ≤ cross (p - corner α c' r) (edgeL1 α c')

/-! ## The algorithm of Lemma 16 (simple version) with its cost -/

/-- A run of a classical algorithm: its output, its number of queries (calls to the subroutine that gives the
entries of `ã`) and its number of other operations. -/
structure Run (β : Type*) where
  out : β
  queries : ℕ
  ops : ℕ

section Algorithm

variable {m : ℕ}

open Classical in
/-- **Step 2: the search** through the points in the order of `js`, one query and one test per point read; it
stops at the first point found in `G`. -/
def searchStep (α c' r : ℝ) (b ã : Fin m → ℝ) : List (Fin m) → Run (Option (Fin m))
  | [] => ⟨none, 0, 0⟩
  | j :: js =>
    if inGTest α c' r (toC (b j, ã j)) then ⟨some j, 1, 1⟩
    else
      let s := searchStep α c' r b ã js
      ⟨s.out, s.queries + 1, s.ops + 1⟩

open Classical in
/-- **A minimization** of `key` over the points in `js`, one query, one key evaluation and one comparison per point;
ties keep the earlier point. -/
def argminStep (key : Fin m → ℝ) : List (Fin m) → Run (Option (Fin m))
  | [] => ⟨none, 0, 0⟩
  | j :: js =>
    let s := argminStep key js
    ⟨match s.out with
      | none => some j
      | some k => if key j ≤ key k then some j else some k,
      s.queries + 1, s.ops + 2⟩

/-- The vector from the corner to `p_j = (b_j, ã_j)`. -/
def dir (α c' r : ℝ) (b ã : Fin m → ℝ) (j : Fin m) : ℂ := toC (b j, ã j) - corner α c' r

/-- The convex combination `q = (1 − t) e_j + t e_k` whose point `(1 − t) p_j + t p_k` is on the line of `L₁`:
`t = (L₁ × ℓ_j)/(L₁ × ℓ_j − L₁ × ℓ_k)` ("the coefficients of the convex combination q are then easy to compute",
AGGW17 p. 25). -/
def comboTwo (α c' r : ℝ) (b ã : Fin m → ℝ) (j k : Fin m) : Fin m → ℝ :=
  let t := cross (edgeL1 α c') (dir α c' r b ã j) /
    (cross (edgeL1 α c') (dir α c' r b ã j) - cross (edgeL1 α c') (dir α c' r b ã k))
  (1 - t) • Pi.single j 1 + t • Pi.single k 1

open Classical in
/-- **The algorithm of AGGW17 Lemma 16 (simple version)** for the points `p_j = (b_j, ã_j)`, the guess `α`, the
bound `c'` and the sum bound `r`. `some q` returns `q`; `none` is "Fail". Step 3 uses the angles
`∠ℓ_jL₁ = ccwAngle L₁ ℓ_j`, `∠L₂ℓ_k = ccwAngle ℓ_k L₂` and `∠L₁L₂ = ccwAngle L₂ L₁`. -/
def oracle2 (b ã : Fin m → ℝ) (α c' r : ℝ) : Run (Option (Fin m → ℝ)) :=
  if 0 ≤ α ∧ c' ≤ 0 then ⟨some 0, 0, 1⟩
  else
    let s := searchStep α c' r b ã (List.finRange m)
    match s.out with
    | some i => ⟨some (Pi.single i 1), s.queries, s.ops + 2⟩
    | none =>
      let key1 : Fin m → ℝ := fun j => ccwAngle (edgeL1 α c') (dir α c' r b ã j)
      let key2 : Fin m → ℝ := fun k => ccwAngle (dir α c' r b ã k) (edgeL2 α c')
      let angL1L2 := ccwAngle (edgeL2 α c') (edgeL1 α c')
      let mj := argminStep key1 (List.finRange m)
      let mk := argminStep key2 (List.finRange m)
      let nq := s.queries + mj.queries + mk.queries
      let no := s.ops + mj.ops + mk.ops + 5
      match mj.out, mk.out with
      | some j, some k =>
        if key1 j + angL1L2 + key2 k ≤ Real.pi then ⟨some (comboTwo α c' r b ã j k), nq, no⟩
        else ⟨none, nq, no⟩
      | _, _ => ⟨none, nq, no⟩

end Algorithm

end

end QCertBench.AGGWSDP
