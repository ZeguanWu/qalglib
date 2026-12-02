import QCertBench.SIGNALSHIFT.Basic
import QCertBench.SIGNALSHIFT.Statement
import QCertBench.PATTERNSEM.Steps

/-!
# SIGNALSHIFT: DKP07 Eq. (6) (proof of `ZShift`)

The `(X, Y)` basis at `α + π` is the basis at `α` with the outcomes swapped:
`|±_{α+π}⟩ = |∓_α⟩`, exactly (`ketPlane_XY_add_pi`). So the dependent angle `(-1)^s α + tπ` with
outcome `b` gives the same vector as the angle `(-1)^s α` with outcome `b + t`
(`ketPlane_planeAngle_XY`), and the step of `ᵗ[M_i^α]ˢ` for the outcome map `σ` is the step of
`⁰[M_i^α]ˢ` for `σ` with the outcome of `i` shifted by `t_σ` (`step_zshift`).
-/

namespace QCertBench.SIGNALSHIFT

open QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.OPENGRAPH

universe u

/-- **`|±_{α+π}⟩ = |∓_α⟩`** (DKP07 p. 10). -/
lemma ketPlane_XY_add_pi (α : ℝ) (b : Fin 2) :
    ketPlane .XY (α + Real.pi) b = ketPlane .XY α (b + 1) := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have he : Complex.exp (((α : ℂ) + (Real.pi : ℂ)) * Complex.I) =
      -Complex.exp ((α : ℂ) * Complex.I) := by
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have h11 : (1 : Fin 2) + 1 = 0 := rfl
  fin_cases b
  · simp [ketPlane, ketTP, h4, he, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_eq_add_neg]
  · simp [ketPlane, ketTP, h4, he, h11, Real.cos_pi_div_four, Real.sin_pi_div_four,
      sub_eq_add_neg]

/-- The dependent angle with Z-signal value `c` and outcome `b` gives the basis vector of the
angle with Z-signal value `0` and outcome `b + c`. -/
lemma ketPlane_planeAngle_XY (α : ℝ) (a c b : Fin 2) :
    ketPlane .XY (planeAngle .XY α a c) b = ketPlane .XY (planeAngle .XY α a 0) (b + c) := by
  fin_cases c
  · simp [planeAngle]
  · simp [planeAngle, actZ, ketPlane_XY_add_pi]

/-- **DKP07 Eq. (6) on a branch**: the step of `ᵗ[M_i^α]ˢ` for the outcome map `σ` is the step of
`⁰[M_i^α]ˢ` for `σ` with the outcome of `i` replaced by `σ i + t_σ`. -/
theorem step_zshift {Q : Type*} [DecidableEq Q] (σ : Q → Fin 2) (i : Q) (α : ℝ) (s t : Signal Q)
    (S : Finset Q) (hs : i ∉ s.dom) :
    step σ (.M i .XY α s t) S =
      step (Function.update σ i (σ i + t.eval σ)) (.M i .XY α s Signal.zero) S := by
  have hs' := eval_update_of_not_mem s σ hs (σ i + t.eval σ)
  have hk : ketPlane .XY (planeAngle .XY α (s.eval σ) (t.eval σ)) (σ i) =
      ketPlane .XY (planeAngle .XY α (s.eval (Function.update σ i (σ i + t.eval σ)))
        ((Signal.zero : Signal Q).eval (Function.update σ i (σ i + t.eval σ))))
        (Function.update σ i (σ i + t.eval σ) i) := by
    rw [hs', Signal.eval_zero, Function.update_self, ketPlane_planeAngle_XY]
  simp only [step, hk]

/-- **The claim `ZShift`.** -/
theorem zShift : ZShift.{u} :=
  ⟨ketPlane_XY_add_pi, fun _ _ σ i α s t S hs _ => step_zshift σ i α s t S hs⟩

end QCertBench.SIGNALSHIFT
