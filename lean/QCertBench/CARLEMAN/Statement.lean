import QCertBench.CARLEMANLIN.Statement

/-!
# CARLEMAN: the hard instance for `R ≥ √2` (LKK20 Lemma 8) — statement

Item `CARLEMAN` (`items/CARLEMAN/ITEM.md`), library block `carleman` (family CARLEMAN). The scope was
agreed with the coordinating session after the size check: Lemma 8 alone (R1). This file states; it
proves nothing. `QCertBench.CARLEMAN.Main` proves `statement : Statement`.

## Source

J.-P. Liu, H. Ø. Kolden, H. K. Krovi, N. F. Loureiro, K. Trivisa, A. M. Childs, *Efficient quantum
algorithm for dissipative nonlinear differential equations*, arXiv:2011.03185**v4** (library source
`LKK20`), §2 (p. 4, Problem 1 and (2.2)) and §5.2 (pp. 24–26, Lemma 8 and its proof). Formulas checked
against rendered pages 4 and 24–26 on 2026-11-11.

* **Lemma 8** (p. 24): "There exists an instance of the quantum quadratic ODE problem as defined in
  Problem 1 with `R ≥ √2`, and two states of a qubit with overlap `1 − ε` (for `0 < ε < 1 − 3/√10`) as
  possible initial conditions, such that the two final states after evolution time `T = O(log(1/ε))`
  have an overlap no larger than `3/√10`."
* The proof: (5.1) `du₁/dt = −u₁ + ru₁²`, `du₂/dt = −u₂ + ru₂²`, `‖u_in‖ = 1`, so `R = r`; (5.2) the
  solutions `uᵢ(t) = 1/(R − eᵗ(R − 1/uᵢ(0)))`; (5.3) the blow-up time `t* = log(R/(R − 1/u₂(0)))`;
  (5.5)–(5.7) `|φ(0)⟩ = (|0⟩ + |1⟩)/√2`, `|ψ(0)⟩ = cos(θ + π/4)|0⟩ + sin(θ + π/4)|1⟩`, overlap
  `cos θ = 1 − ε`; (5.13) a time `T` with `K(T) = w(T)/v(T) ≥ 2`; (5.15) the overlap
  `(K + 1)/√(2K² + 2) ≤ 3/√10`; (5.16)–(5.17) `T < t* < log(1 + 1/(√(2ε − ε²) − ε))`, "Therefore
  `T = O(log(1/ε))`".

## Model (each point is a reading choice listed in `ITEM.md`)

* **The instance** (R2): (5.1) on `ℝ²` in item CARLEMANLIN's representation of (2.1): `F₂ = F2r R`
  with `(F₂ w)ᵢ = R w_{(i,i)}` (so `F₂u^{⊗2} = R(u₁², u₂²)`), `F₁ = −I`, `F₀ = 0`. It is in Problem 1:
  `F₁ = −I` is diagonal with every eigenvalue `−1` (`Re λ₁ = −1`, and `⟨v, F₁v⟩ = −‖v‖²`, so item
  CARLEMANLIN's `ℓ = −1`); `F₂` has one nonzero entry per row and column; `‖F₂‖ = R`; and for a unit
  `u_in`, (2.2) gives `R` (item CARLEMANLIN's `Rnum` with `ℓ = −1`, `f₀ = 0`).
* **"There exists an instance … with `R ≥ √2`"** (R3) is read as the proof shows it: for every
  `R ≥ √2`, the instance (5.1) with that `R`, as Theorem 2 ("Assume `R ≥ √2`. Then there is an
  instance …") uses it.
* **States** (R4): real unit vectors of `ℝ²`; the overlap is the inner product; a final state is
  `u(T)/‖u(T)‖`. "Overlap no larger than `3/√10`" is `|⟨·,·⟩| ≤ 3/√10`.
* **Solutions** (R5): item CARLEMANLIN's `SolvesQuad` on `[0, T]`. The claim gives solutions for both
  initial states and bounds the overlap for every solution, so "the two final states" are determined.
* **`T = O(log(1/ε))`** (R6): a constant `C` chosen before `R` and `ε`, with `T ≤ C log(1/ε)`, and also
  the explicit bound (5.17) that the proof prints, `T < log(1 + 1/(√(2ε − ε²) − ε))`.
-/

namespace QCertBench.CARLEMAN

open QCertBench.CARLEMANLIN
open scoped RealInnerProductSpace

/-- **(5.1)'s quadratic term**: `F₂ : ℝ^{2²} → ℝ²`, `(F₂ w)ᵢ = R w_{(i,i)}`, so `F₂u^{⊗2} = R(u₁², u₂²)`. -/
noncomputable def F2r (R : ℝ) : Vec2 2 →L[ℝ] Vec 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun i => R * w (i, i)
      map_add' := fun x y => by
        ext i
        simp [mul_add]
      map_smul' := fun c x => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

/-- **(5.1)'s linear term**: `F₁ = −I`. -/
noncomputable def F1neg : Vec 2 →L[ℝ] Vec 2 :=
  -ContinuousLinearMap.id ℝ (Vec 2)

/-- **LKK20 Lemma 8** in the readings R2–R6. There is a constant `C` such that for every `R ≥ √2`:
the instance (5.1) has `‖F₂‖ = R`, `⟨v, F₁v⟩ = −‖v‖²` and the value `R` of (2.2) for every unit
initial state; and for every `0 < ε < 1 − 3/√10` there are unit states `φ`, `ψ` with overlap `1 − ε`
and a time `0 < T < log(1 + 1/(√(2ε − ε²) − ε))`, `T ≤ C log(1/ε)`, such that (5.1) has solutions on
`[0, T]` from `φ` and from `ψ`, and for any such solutions the final states are defined and have
overlap at most `3/√10`. -/
def Lemma8 : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, Real.sqrt 2 ≤ R →
    ‖F2r R‖ = R ∧ (∀ v : Vec 2, ⟪v, F1neg v⟫ = -1 * ‖v‖ ^ 2) ∧
      (∀ uin : Vec 2, ‖uin‖ = 1 → Rnum (F2r R) uin (-1) 0 = R) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 - 3 / Real.sqrt 10 →
        ∃ (φ ψ : Vec 2) (T : ℝ), ‖φ‖ = 1 ∧ ‖ψ‖ = 1 ∧ ⟪φ, ψ⟫ = 1 - ε ∧
          0 < T ∧ T < Real.log (1 + 1 / (Real.sqrt (2 * ε - ε ^ 2) - ε)) ∧
          T ≤ C * Real.log (1 / ε) ∧
          (∃ uφ uψ : ℝ → Vec 2, SolvesQuad (F2r R) F1neg (fun _ => 0) φ T uφ ∧
            SolvesQuad (F2r R) F1neg (fun _ => 0) ψ T uψ) ∧
          ∀ uφ uψ : ℝ → Vec 2, SolvesQuad (F2r R) F1neg (fun _ => 0) φ T uφ →
            SolvesQuad (F2r R) F1neg (fun _ => 0) ψ T uψ →
              uφ T ≠ 0 ∧ uψ T ≠ 0 ∧
                |⟪‖uφ T‖⁻¹ • uφ T, ‖uψ T‖⁻¹ • uψ T⟫| ≤ 3 / Real.sqrt 10

/-- The statement of item `CARLEMAN`: LKK20 Lemma 8. -/
def Statement : Prop :=
  Lemma8

end QCertBench.CARLEMAN
