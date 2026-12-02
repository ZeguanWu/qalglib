import QCertBench.SSOHAM.Statement

/-!
# SSOPATH: the rate of change and the length of the eigenpath of SSO19 (statement)

Item `SSOPATH` (`items/SSOPATH/ITEM.md`), library block `ssopath` (library version 2026-11-22, wave 10), family
`SSOQLSP`. It builds on item `SSOHAM`'s frozen definitions (`QCertBench.SSOHAM.Model`): `Amat` (`A(s)`), `bbar`
(`|b̄⟩`), `xs` (`|x(s)⟩ = solState (A(s)) |b̄⟩`), `xpos` (`solState ((1 − s)1 + sA) |b⟩`), `gapStar` (`Δ*`), `sNat`
(`s(v)`), `va`, `vb`, `Lstar` (`L*`). This file defines the right side of Eq. (15) and states the block's claims; it
proves nothing. `QCertBench.SSOPATH.Main` proves `statement : Statement`.

## Source

SSO19 = Y. Subaşı, R. D. Somma, D. Orsucci, arXiv:1805.10549**v2** (PRL 122, 060504). Formulas checked on
2026-11-22 against the TeX source of v2 and the layout text of its PDF; equation numbers are the PDF's.
* Supp. p. 6, under the assumption `⟨x(s)|∂_s x(s)⟩ = 0`:
  (15) `|∂_s x(s)⟩ = (1/A(s))(Z ⊗ 1 − X ⊗ A)|x(s)⟩ + β(s)|x(s)⟩` with `β(s) ∈ ℝ`;
  (16) `|∂_s x(s)⟩ = P_x^⊥ (1/A(s))(−Z ⊗ 1 + X ⊗ A)|x(s)⟩` with `P_x^⊥ = 1 − |x(s)⟩⟨x(s)|`;
  (17) `‖|∂_s x(s)⟩‖ ≤ √2 ‖1/A(s)‖ ≤ √(2/((1 − s)² + (s/κ)²))`, "using simple norm properties".
  After (17): if the assumption fails, `|x(s)⟩` is to be redefined with a phase factor `e^{iφ(s)}`, and the bound
  (17) is asserted to still apply (no proof).
* Supp. p. 6, natural parametrization: `‖|∂_v x(s(v))⟩‖` bounded by a constant, e.g. `1`, obtained from (17) by
  requiring (18) `∂_v s = √(((1 − s)² + (s/κ)²)/2)`.
* Supp. p. 6, path length: (23) `L := ∫_0^1 ds ‖|∂_s x(s)⟩‖ = ∫_{v_a}^{v_b} dv ‖|∂_v x(v)⟩‖`; from (18),
  `‖|∂_v x(v)⟩‖ ≤ 1` and (24) `L ≤ ∫_{v_a}^{v_b} dv = v_b − v_a`; (25) `v_b − v_a ≤ √2 log(12κ) = L*`.
* p. 3: for the eigenstate `|0⟩ ⊗ |x(s)⟩` of the second algorithm, the path length and the norm of the rate of
  change are the same as for `|x(s)⟩`.
* Supp. p. 8, the case `A > 0` with `A(s) = (1 − s)1 + sA` (Eq. (36)): the bounds for the path length of the general
  case are asserted to hold as well (no proof).

## What is stated (each point is a reading choice in `ITEM.md`)

`Statement := GeneralPath ∧ PosPath`. Both apply one predicate, `PathFacts κ M G c`, to a family of matrices `M`
(for `A(s)`), the matrix `G = −∂_s M(s)` and the vector `c` (for `|b̄⟩`), with the path `x(s) = solState (M s) c`:
* the general family: `M = Amat A`, `G = Z ⊗ 1 − X ⊗ A` (`Gmat`), `c = |b̄⟩`, so `x(s)` is SSOHAM's `xs A b s`;
  also `∂_s A(s) = −G`, `G² = 1 + 1 ⊗ A²` and `‖G‖ ≤ √2`, the "simple norm properties" behind (17);
* the `A > 0` family (issue SSO-14): `M = LTQLSP.Af A`, `G = 1 − A` (`Gpos`), `c = |b⟩`, so `x(s)` is SSOHAM's
  `xpos A b s`; also `∂_s A(s) = A − 1` and `‖1 − A‖ ≤ 1`.

`PathFacts κ M G c`, the block's (1)–(4):
* (1) Eq. (15): for `s ∈ [0, 1]`, `x` has the derivative `xdot = M(s)⁻¹G x(s) + β(s) x(s)` with the real
  `β(s) = −Re⟨x(s)|M(s)⁻¹G x(s)⟩`, and `β(s) = −∂_s log‖M(s)⁻¹c‖` (SSO19's `β`, read from the normalization; the
  closed form is ours); `xdot` is continuous on `[0, 1]`. Eq. (16) with the sign of (15): `P_x^⊥ xdot =
  P_x^⊥ M(s)⁻¹G x(s)`; the printed (16) has the factor `−G` (issue SSO-6).
* (2) Eq. (17) in the phase-free form (issue SSO-7): `‖P_x^⊥ xdot‖ ≤ √2 ‖M(s)⁻¹‖ ≤ √(2/Δ*(s))`.
* (3) the natural parametrization: for `v ∈ [v_a, v_b]`, `v ↦ x(s(v))` has the derivative
  `xvel v = √(Δ*(s(v))/2) xdot(s(v))` (Eq. (18)), with `‖P_x^⊥ xvel v‖ ≤ 1`, and `xvel` is continuous on
  `[v_a, v_b]`; the path length `L = ∫_0^1 ‖P_x^⊥ xdot‖ ds` (`pathLength`) equals `∫_{v_a}^{v_b} ‖P_x^⊥ xvel‖ dv`
  (Eq. (23)), which is at most `v_b − v_a` (Eq. (24)), and `L ≤ L*` (Eq. (25)).
* (4) p. 3: `|0⟩|x(s)⟩` has the derivative `|0⟩ xdot` in `s` and `|0⟩ xvel` in `v`, with the same projected norms,
  and `v ↦ |0⟩ xvel v` is continuous on `[v_a, v_b]`.

**Not stated** (reasons in `ITEM.md`): the existence of the phase `φ(s)` after (17) (issue SSO-7; block `rmweak`
states its angle bound with `‖P^⊥ ∂_s ψ‖`, the quantity stated here); the angle bound and Eq. (8) (blocks
`rmweak`, `ssoqlsp`).

Norms are the `L2` operator norm on matrices (`Matrix.Norms.L2Operator`) and the Euclidean norm on states.

Auto-approved (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SSOPATH

open Matrix Set QCertBench.CIRCUIT QCertBench.SSOHAM
open QCertBench.DENSITY (kron)
open QCertBench.LTQLSP (Qb Af IsPDQLSPMatrix)
open QCertBench.QLSP (IsQLSPMatrix solState)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {n N : ℕ}

/-! ## `G = −∂_s A(s)` for the two families -/

/-- **`G = Z ⊗ 1 − X ⊗ A`**, the factor in Eq. (15); `∂_s A(s) = −Z ⊗ 1 + X ⊗ A = −G` (issue SSO-6). -/
def Gmat (A : Op n) : Op (1 + n) :=
  kron (op1 PAULI.pauliZMat) (1 : Op n) - kron (op1 pauliXMat) A

/-- **`G = 1 − A`** for the `A > 0` family: `∂_s A(s) = A − 1` for `A(s) = (1 − s)1 + sA` (Eq. (36)). -/
def Gpos (A : Op n) : Op n :=
  1 - A

/-! ## The rate of change, for a family `M`, `G = −∂_s M(s)` and a vector `c` -/

/-- **`β(s)` of Eq. (15)**: `−Re⟨x(s)|M(s)⁻¹G|x(s)⟩` for `x(s) = solState (M s) c`. `PathFacts` states that it is
`−∂_s log‖M(s)⁻¹c‖`. -/
def beta (M : ℝ → Op N) (G : Op N) (c : State N) (s : ℝ) : ℝ :=
  -(⟪solState (M s) c, act (M s)⁻¹ (act G (solState (M s) c))⟫_ℂ).re

/-- **The right side of Eq. (15)**: `M(s)⁻¹G|x(s)⟩ + β(s)|x(s)⟩`. -/
def xdot (M : ℝ → Op N) (G : Op N) (c : State N) (s : ℝ) : State N :=
  act (M s)⁻¹ (act G (solState (M s) c)) + beta M G c s • solState (M s) c

/-- **The rate in the natural parametrization**: `∂_v s · xdot(s(v)) = √(Δ*(s(v))/2) xdot(s(v))` (Eq. (18)). -/
def xvel (κ : ℝ) (M : ℝ → Op N) (G : Op N) (c : State N) (v : ℝ) : State N :=
  Real.sqrt (gapStar κ (sNat κ v) / 2) • xdot M G c (sNat κ v)

/-- `‖P_x^⊥ ∂_s|x(s)⟩‖`, with `P_x^⊥ = 1 − |x(s)⟩⟨x(s)|` (`LTQLSP.Qb`): the integrand of Eq. (23). -/
def rateS (M : ℝ → Op N) (G : Op N) (c : State N) (s : ℝ) : ℝ :=
  ‖act (Qb (solState (M s) c)) (xdot M G c s)‖

/-- `‖P_x^⊥ ∂_v|x(s(v))⟩‖`: the integrand of the second line of Eq. (23). -/
def rateV (κ : ℝ) (M : ℝ → Op N) (G : Op N) (c : State N) (v : ℝ) : ℝ :=
  ‖act (Qb (solState (M (sNat κ v)) c)) (xvel κ M G c v)‖

/-- **The path length** `L = ∫_0^1 ‖P_x^⊥ ∂_s|x(s)⟩‖ ds` of Eq. (23), in the phase-free form (issue SSO-7). -/
def pathLength (M : ℝ → Op N) (G : Op N) (c : State N) : ℝ :=
  ∫ s in (0 : ℝ)..1, rateS M G c s

/-! ## The claims -/

/-- **The block's (1)–(4)** for the path `x(s) = solState (M s) c`, where `G` is `−∂_s M(s)`:
* (1) Eq. (15): for `s ∈ [0, 1]`, `β(s) = −∂_s log‖M(s)⁻¹c‖` and `∂_s x(s) = xdot s`; `xdot` is continuous on
  `[0, 1]`; Eq. (16) with the sign of (15): `P_x^⊥ ∂_s x(s) = P_x^⊥ M(s)⁻¹G x(s)` (issue SSO-6);
* (2) Eq. (17): `‖P_x^⊥ ∂_s x(s)‖ ≤ √2 ‖M(s)⁻¹‖ ≤ √(2/Δ*(s))` (issue SSO-7);
* (3) Eqs. (18), (23)–(25): for `v ∈ [v_a, v_b]`, `∂_v x(s(v)) = xvel v` with `‖P_x^⊥ xvel v‖ ≤ 1`, `xvel` continuous
  on `[v_a, v_b]`; `L = ∫_{v_a}^{v_b} ‖P_x^⊥ xvel‖ ≤ v_b − v_a` and `L ≤ L*`;
* (4) p. 3: the same derivatives and projected norms for `|0⟩|x(s)⟩`, and `|0⟩ xvel` continuous. -/
def PathFacts (κ : ℝ) (M : ℝ → Op N) (G : Op N) (c : State N) : Prop :=
  -- (1) Eq. (15)
  (∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => Real.log ‖act (M u)⁻¹ c‖) (-beta M G c s) s ∧
      HasDerivAt (fun u => solState (M u) c) (xdot M G c s) s) ∧
  ContinuousOn (xdot M G c) (Icc 0 1) ∧
  -- (1) Eq. (16), with the sign of (15)
  (∀ s ∈ Icc (0 : ℝ) 1,
      act (Qb (solState (M s) c)) (xdot M G c s) =
        act (Qb (solState (M s) c)) (act (M s)⁻¹ (act G (solState (M s) c)))) ∧
  -- (2) Eq. (17)
  (∀ s ∈ Icc (0 : ℝ) 1,
      rateS M G c s ≤ Real.sqrt 2 * ‖(M s)⁻¹‖ ∧
      Real.sqrt 2 * ‖(M s)⁻¹‖ ≤ Real.sqrt (2 / gapStar κ s)) ∧
  -- (3) Eq. (18): the natural parametrization
  (∀ v ∈ Icc (va κ) (vb κ),
      HasDerivAt (fun w => solState (M (sNat κ w)) c) (xvel κ M G c v) v ∧
      rateV κ M G c v ≤ 1) ∧
  ContinuousOn (xvel κ M G c) (Icc (va κ) (vb κ)) ∧
  -- (3) Eqs. (23)–(25): the path length
  pathLength M G c = (∫ v in va κ..vb κ, rateV κ M G c v) ∧
  (∫ v in va κ..vb κ, rateV κ M G c v) ≤ vb κ - va κ ∧
  pathLength M G c ≤ Lstar κ ∧
  -- (4) p. 3: the eigenstate `|0⟩|x(s)⟩` of the second algorithm
  (∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => tensor (ket (0 : Qubits 1)) (solState (M u) c))
        (tensor (ket (0 : Qubits 1)) (xdot M G c s)) s ∧
      ‖act (Qb (tensor (ket (0 : Qubits 1)) (solState (M s) c)))
          (tensor (ket (0 : Qubits 1)) (xdot M G c s))‖ = rateS M G c s) ∧
  (∀ v ∈ Icc (va κ) (vb κ),
      HasDerivAt (fun w => tensor (ket (0 : Qubits 1)) (solState (M (sNat κ w)) c))
        (tensor (ket (0 : Qubits 1)) (xvel κ M G c v)) v ∧
      ‖act (Qb (tensor (ket (0 : Qubits 1)) (solState (M (sNat κ v)) c)))
          (tensor (ket (0 : Qubits 1)) (xvel κ M G c v))‖ = rateV κ M G c v) ∧
  ContinuousOn (fun v => tensor (ket (0 : Qubits 1)) (xvel κ M G c v)) (Icc (va κ) (vb κ))

/-- **The general family** (Supp. p. 6; block's (1)–(4)): for `A` with the QLSP promise and a unit `b`,
`∂_s A(s) = −Z ⊗ 1 + X ⊗ A = −G` for every real `s`, `G² = 1 + 1 ⊗ A²` and `‖G‖ ≤ √2`, and `PathFacts` holds for
`M = A(s)`, `G`, `c = |b̄⟩`, whose path is `xs A b`. -/
def GeneralPath : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (A : Op n) (b : State n), IsQLSPMatrix κ A → ‖b‖ = 1 →
    (∀ s : ℝ, HasDerivAt (Amat A) (-Gmat A) s) ∧
    Gmat A * Gmat A = 1 + kron (1 : Op 1) (A * A) ∧
    ‖Gmat A‖ ≤ Real.sqrt 2 ∧
    PathFacts κ (Amat A) (Gmat A) (bbar b)

/-- **The `A > 0` family** (Supp. p. 8, issue SSO-14; block's (4)): for `A` with eigenvalues in `[1/κ, 1]` and a unit
`b`, `∂_s A(s) = A − 1 = −G` for `A(s) = (1 − s)1 + sA` and every real `s`, `‖G‖ = ‖1 − A‖ ≤ 1`, and `PathFacts`
holds for `M = (1 − s)1 + sA`, `G`, `c = |b⟩`, whose path is `xpos A b`. -/
def PosPath : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (A : Op n) (b : State n), IsPDQLSPMatrix κ A → ‖b‖ = 1 →
    (∀ s : ℝ, HasDerivAt (Af A) (-Gpos A) s) ∧
    ‖Gpos A‖ ≤ 1 ∧
    PathFacts κ (Af A) (Gpos A) b

/-- The statement of item `SSOPATH` (library block `ssopath`). -/
def Statement : Prop :=
  GeneralPath ∧ PosPath

end

end QCertBench.SSOPATH
