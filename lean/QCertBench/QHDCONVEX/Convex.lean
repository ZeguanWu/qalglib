import QCertBench.QHDCONVEX.Statement

/-!
# QHDCONVEX: the convexity step (LHLW23 (B.23))

For a differentiable convex `f`, `f(x) + ∇f(x)·(y − x) ≤ f(y)` (through the convex function
`s ↦ f(x + s(y − x))` on `ℝ` and its slope from `0` to `1`). With `y = x*`:
`f(x) − f(x*) ≤ ∇f(x)·(x − x*)`, the inequality "`f(x) ≤ x·∇f(x)`" of (B.23) after the shift of R3.
A local minimizer of a convex function is a global one (Mathlib), so `f ≥ f(x*)`.
-/

namespace QCertBench.QHDCONVEX

open Set

/-- The gradient inequality of a convex function. -/
lemma convex_grad_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) {x : E} (hd : DifferentiableAt ℝ f x) (y : E) :
    f x + fderiv ℝ f x (y - x) ≤ f y := by
  set g : ℝ → ℝ := fun s => f (s • (y - x) + x) with hg_def
  have hgc : ConvexOn ℝ univ g := by
    have h := hconv.comp_affineMap (AffineMap.lineMap x y)
    rw [preimage_univ] at h
    convert h using 1
    funext s
    simp [hg_def, AffineMap.lineMap_apply]
  have hline : HasDerivAt (fun s : ℝ => s • (y - x) + x) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).add_const x
  have hgd : HasDerivAt g (fderiv ℝ f x (y - x)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h := hgc.le_slope_of_hasDerivWithinAt_Ioi (mem_univ 0) (mem_univ 1) zero_lt_one
    hgd.hasDerivWithinAt
  rw [slope_def_field] at h
  simp only [hg_def, one_smul, sub_add_cancel, zero_smul, zero_add, sub_zero, div_one] at h
  linarith

variable {d : ℕ} {f : Rd d → ℝ} {xstar : Rd d}

/-- `x*` is a global minimizer. -/
lemma le_of_objective (h : IsObjective f xstar) (y : Rd d) : f xstar ≤ f y :=
  IsMinOn.of_isLocalMin_of_convex_univ h.isLocalMin h.convex y

/-- **(B.23)'s convexity step**, shifted: `f(x) − f(x*) ≤ ∇f(x)·(x − x*)`. -/
lemma sub_le_fderiv (h : IsObjective f xstar) (x : Rd d) :
    f x - f xstar ≤ fderiv ℝ f x (x - xstar) := by
  have hg := convex_grad_le h.convex (h.contDiff.differentiable one_ne_zero x) xstar
  have hneg : fderiv ℝ f x (xstar - x) = -fderiv ℝ f x (x - xstar) := by
    rw [← map_neg, neg_sub]
  linarith

end QCertBench.QHDCONVEX
