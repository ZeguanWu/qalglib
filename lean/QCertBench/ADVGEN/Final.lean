import QCertBench.ADVGEN.Pairing
import QCertBench.DENSITY.Basic

/-!
# ADVGEN: the progress function at the end

`HLS07` §3, item 3: `W^T ≤ (2√(ε(1-ε)) + 2ε)‖Γ‖`, and `W^T ≤ 2√(ε(1-ε))‖Γ‖` for Boolean output. This is the
new step of the source, the one that uses the measurement and not only the distinguishing of two states.

With `u_x = δ_x|ψ_x^T⟩`, let `g_x = Π_{f(x)} u_x` and `b_x = (I - Π_{f(x)}) u_x`, the rows of the source's
`X₀` and `X₀^⊥`.

* `a² + b² = 1` and `a² ≥ 1 - ε` for `a = ‖X₀‖_F`, `b = ‖X₀^⊥‖_F` (`sum_good_add_sum_bad`, `sum_good_ge`), as
  on p. 9.
* For `f(x) ≠ f(y)` the projectors are orthogonal, so `⟨g_x|g_y⟩ = 0` (`inner_good_good`), and
  `⟨u_x|u_y⟩ = ⟨g_x|b_y⟩ + ⟨b_x|g_y⟩ + ⟨b_x|b_y⟩`. For `f(x) = f(y)`, `Γ[x, y] = 0`. So
  `∑ Γ[x, y]⟨u_x|u_y⟩` is the sum of three pairings (`pairing_split`).
* `norm_pairing_le` bounds them by `‖Γ‖ (ab + ab + b²)`.
* For Boolean output, `⟨b_x|b_y⟩ = 0` when `f(x) ≠ f(y)`, so the third pairing is absent; this is the source's
  "only present for `|Σ_O| > 2`".
* `2ab + 2b² ≤ 2√(ε(1-ε)) + 2ε` for `b² ≤ ε ≤ 1/2`, the source's "maximum … is the boundary case".

**A local difference from the printed route, recorded in `ITEM.md`.** The source bounds the trace norm of
`ρ^{(T)} ∘ F` and so has to subtract the term `∑_{i ≥ 1} X_i X_i^*`, which gives its `2b²`. Only the pairing
with `Γ` is needed, and `Γ` vanishes on the entries that term exists to remove, so `2ab + b²` is what this
argument gives. The statement keeps the source's constant.
-/

namespace QCertBench.ADVGEN

open Matrix Finset QCertBench.DENSITY QCertBench.HELSTROM QCertBench.ADVPOS
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

/-! ## Projective measurements on vectors -/

section Projectors

variable {W α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
  {μ : α → Matrix W W ℂ}

/-- `opAct` of a product is the composition. -/
lemma opAct_mul (M N : Matrix W W ℂ) (ψ : EuclideanSpace ℂ W) :
    opAct (M * N) ψ = opAct M (opAct N ψ) := by
  have h := map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W)) M N
  simp only [opAct, h]
  rfl

/-- `opAct` of a Hermitian matrix moves across the inner product. -/
lemma inner_opAct_left {M : Matrix W W ℂ} (hM : M.IsHermitian) (ψ φ : EuclideanSpace ℂ W) :
    ⟪opAct M ψ, φ⟫_ℂ = ⟪ψ, opAct M φ⟫_ℂ := by
  have h1 : star (opAct M) = opAct (star M) :=
    (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W)) M).symm
  have h2 : star M = M := hM
  rw [h2, ContinuousLinearMap.star_eq_adjoint] at h1
  rw [← ContinuousLinearMap.adjoint_inner_right, h1]

omit [DecidableEq α] in
lemma proj_isHermitian (hμ : IsProjective μ) (a : α) : (μ a).IsHermitian :=
  (hμ.1.1 a).1

omit [DecidableEq α] in
lemma proj_idem (hμ : IsProjective μ) (a : α) (ψ : EuclideanSpace ℂ W) :
    opAct (μ a) (opAct (μ a) ψ) = opAct (μ a) ψ := by
  rw [← opAct_mul, hμ.2 a]

omit [DecidableEq α] in
/-- The projectors sum to the identity on vectors. -/
lemma proj_sum_apply (hμ : IsProjective μ) (ψ : EuclideanSpace ℂ W) :
    ∑ c, opAct (μ c) ψ = ψ := by
  have h := map_sum (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W)) μ Finset.univ
  rw [hμ.1.2, map_one] at h
  have h' := congrArg (fun T : EuclideanSpace ℂ W →L[ℂ] EuclideanSpace ℂ W => T ψ) h
  simp only [_root_.sum_apply] at h'
  exact h'.symm.trans rfl

omit [DecidableEq α] in
/-- `‖Πψ‖² = ⟨ψ|Π|ψ⟩`. -/
lemma proj_norm_sq (hμ : IsProjective μ) (a : α) (ψ : EuclideanSpace ℂ W) :
    ⟪opAct (μ a) ψ, opAct (μ a) ψ⟫_ℂ = ⟪ψ, opAct (μ a) ψ⟫_ℂ := by
  rw [inner_opAct_left (proj_isHermitian hμ a), proj_idem hμ]

/-- The squares of the projected norms sum to the squared norm. -/
lemma proj_sum_norm_sq (hμ : IsProjective μ) (ψ : EuclideanSpace ℂ W) :
    ∑ c, ‖opAct (μ c) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h : ((∑ c, ‖opAct (μ c) ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc ∑ c, (‖opAct (μ c) ψ‖ : ℂ) ^ 2
        = ∑ c, ⟪ψ, opAct (μ c) ψ⟫_ℂ := Finset.sum_congr rfl fun c _ => by
          rw [← proj_norm_sq hμ, inner_self_eq_norm_sq_to_K]
          rfl
      _ = ⟪ψ, ∑ c, opAct (μ c) ψ⟫_ℂ := (inner_sum _ _ _).symm
      _ = (‖ψ‖ : ℂ) ^ 2 := by
          rw [proj_sum_apply hμ, inner_self_eq_norm_sq_to_K]
          rfl
  exact_mod_cast h

/-- **`HLS07`, p. 9**: "`Π_{z₁} Π_{z₂} = 0` for `z₁ ≠ z₂`". The source lists this with the other properties
of its projectors. It follows from `Π² = Π` and `∑ Π = I`. -/
lemma proj_orth (hμ : IsProjective μ) {a b : α} (hab : a ≠ b) (φ : EuclideanSpace ℂ W) :
    opAct (μ a) (opAct (μ b) φ) = 0 := by
  set ψ := opAct (μ b) φ with hψ
  have hb : opAct (μ b) ψ = ψ := proj_idem hμ b φ
  have hsum := proj_sum_norm_sq hμ ψ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hb] at hsum
  have hzero : ∑ c ∈ Finset.univ.erase b, ‖opAct (μ c) ψ‖ ^ 2 = 0 := by linarith
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by positivity).1 hzero a
    (Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩)
  simpa using ha

lemma proj_inner_orth (hμ : IsProjective μ) {a b : α} (hab : a ≠ b)
    (ψ φ : EuclideanSpace ℂ W) : ⟪opAct (μ a) ψ, opAct (μ b) φ⟫_ℂ = 0 := by
  rw [inner_opAct_left (proj_isHermitian hμ a), proj_orth hμ hab, inner_zero_right]

/-- The source's output probability: `‖Π_a|ψ⟩‖²` (§2.2, p. 6) is `HELSTROM`'s `⟨μ(a), |ψ⟩⟨ψ|⟩`. -/
lemma proj_outcomeProb_eq (hμ : IsProjective μ) (a : α) (ψ : EuclideanSpace ℂ W) :
    outcomeProb μ (ketbra ψ) a = ‖opAct (μ a) ψ‖ ^ 2 := by
  have h1 : hsInner (μ a) (ketbra ψ) = ⟪ψ, opAct (μ a) ψ⟫_ℂ := by
    simp only [hsInner, (proj_isHermitian hμ a).eq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      ketbra_apply, PiLp.inner_apply, RCLike.inner_apply, opAct_apply, Finset.sum_mul,
      Complex.star_def]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have h2 : ⟪ψ, opAct (μ a) ψ⟫_ℂ = ((‖opAct (μ a) ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← proj_norm_sq hμ, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [outcomeProb, h1, h2, Complex.ofReal_re]

end Projectors

/-! ## The real inequality -/

/-- **`HLS07`, p. 9**: "the maximum of the expression `2ab + 2b²` under these constraints is the boundary
case `a = √(1 - ε)`", for `ε ≤ 1/2`, in the form of the product `ab`. -/
lemma mul_le_sqrt {a b ε : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hsum : a ^ 2 + b ^ 2 = 1) (hb2 : b ^ 2 ≤ ε)
    (hε : ε ≤ 1 / 2) : a * b ≤ √(ε * (1 - ε)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have ha2 : a ^ 2 = 1 - b ^ 2 := by linarith
  have h0 : 0 ≤ b ^ 2 := sq_nonneg b
  rw [mul_pow, ha2]
  nlinarith [mul_nonneg (sub_nonneg.2 hb2) (by linarith : (0 : ℝ) ≤ 1 - ε - b ^ 2)]

/-! ## The end of the algorithm -/

section End

variable {W I α : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype α]
  [DecidableEq α] {μ : α → Matrix W W ℂ} {f : I → α}

/-- The row of the source's `X₀` at `x`: `Π_{f(x)} u_x`. -/
def good (μ : α → Matrix W W ℂ) (f : I → α) (u : I → EuclideanSpace ℂ W) (x : I) :
    EuclideanSpace ℂ W :=
  opAct (μ (f x)) (u x)

/-- The row of the source's `X₀^⊥` at `x`: `(I - Π_{f(x)}) u_x`. -/
def bad (μ : α → Matrix W W ℂ) (f : I → α) (u : I → EuclideanSpace ℂ W) (x : I) :
    EuclideanSpace ℂ W :=
  u x - good μ f u x

omit [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] in
lemma good_add_bad (u : I → EuclideanSpace ℂ W) (x : I) : good μ f u x + bad μ f u x = u x := by
  simp [bad]

omit [Fintype I] [DecidableEq I] in
lemma norm_sq_good_add_bad (hμ : IsProjective μ) (u : I → EuclideanSpace ℂ W) (x : I) :
    ‖good μ f u x‖ ^ 2 + ‖bad μ f u x‖ ^ 2 = ‖u x‖ ^ 2 := by
  have horth : ⟪good μ f u x, bad μ f u x⟫_ℂ = 0 := by
    rw [bad, inner_sub_right, good, proj_norm_sq hμ, inner_opAct_left (proj_isHermitian hμ _), sub_self]
  have h := @norm_add_sq ℂ _ _ _ _ (good μ f u x) (bad μ f u x)
  rw [good_add_bad, horth] at h
  simp only [map_zero, mul_zero, add_zero] at h
  linarith

omit [Fintype I] [DecidableEq I] in
lemma inner_good_good (hμ : IsProjective μ) (u : I → EuclideanSpace ℂ W) {x y : I}
    (h : f x ≠ f y) : ⟪good μ f u x, good μ f u y⟫_ℂ = 0 :=
  proj_inner_orth hμ h _ _

omit [Fintype I] [DecidableEq I] in
/-- The source's "only present for `|Σ_O| > 2`": with two outcomes, `I - Π_{f(x)} = Π_{f(y)}` for
`f(x) ≠ f(y)`, so the two bad parts lie in orthogonal ranges. -/
lemma inner_bad_bad (hμ : IsProjective μ) (hα : Fintype.card α = 2) (u : I → EuclideanSpace ℂ W)
    {x y : I} (h : f x ≠ f y) : ⟪bad μ f u x, bad μ f u y⟫_ℂ = 0 := by
  have huniv : (Finset.univ : Finset α) = {f x, f y} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, hα, Finset.card_pair h]
  have hsum : ∀ ψ : EuclideanSpace ℂ W, opAct (μ (f x)) ψ + opAct (μ (f y)) ψ = ψ := by
    intro ψ
    have := proj_sum_apply hμ ψ
    rwa [huniv, Finset.sum_pair h] at this
  have hbx : bad μ f u x = opAct (μ (f y)) (u x) := by
    rw [bad, good]
    exact sub_eq_of_eq_add' (hsum (u x)).symm
  have hby : bad μ f u y = opAct (μ (f x)) (u y) := by
    have h' := hsum (u y)
    rw [add_comm] at h'
    rw [bad, good]
    exact sub_eq_of_eq_add' h'.symm
  rw [hbx, hby]
  exact proj_inner_orth hμ h.symm _ _

omit [DecidableEq I] [Fintype α] [DecidableEq α] [Fintype W] [DecidableEq W] in
lemma pairing_congr {W : Type*} [Fintype W] {Γ : Matrix I I ℂ} {r s r' s' : I → EuclideanSpace ℂ W}
    (h : ∀ x y, Γ x y * ⟪r x, s y⟫_ℂ = Γ x y * ⟪r' x, s' y⟫_ℂ) :
    pairing Γ r s = pairing Γ r' s' :=
  Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y

omit [DecidableEq I] in
/-- **`HLS07`, p. 9**, with `Γ = Γ ∘ F`: the pairing splits into the three pairings of `X₀` and `X₀^⊥`. -/
lemma pairing_split (hμ : IsProjective μ) {Γ : Matrix I I ℂ} (hΓ : ∀ x y, f x = f y → Γ x y = 0)
    (u : I → EuclideanSpace ℂ W) :
    pairing Γ u u = pairing Γ (good μ f u) (bad μ f u) + pairing Γ (bad μ f u) (good μ f u) +
      pairing Γ (bad μ f u) (bad μ f u) := by
  simp only [pairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : f x = f y
  · simp [hΓ x y h]
  · have hxy : ⟪u x, u y⟫_ℂ = ⟪good μ f u x + bad μ f u x, good μ f u y + bad μ f u y⟫_ℂ := by
      rw [good_add_bad, good_add_bad]
    rw [hxy, inner_add_left, inner_add_right, inner_add_right, inner_good_good hμ u h]
    ring

omit [DecidableEq I] in
/-- The sums of squares: the source's `a² + b² = ‖δ‖²`. -/
lemma sum_good_add_sum_bad (hμ : IsProjective μ) (u : I → EuclideanSpace ℂ W) :
    ∑ x, ‖good μ f u x‖ ^ 2 + ∑ x, ‖bad μ f u x‖ ^ 2 = ∑ x, ‖u x‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => norm_sq_good_add_bad hμ u x

variable {A : Algorithm W} {Q : I → Matrix W W ℂ} {δ : I → ℂ} {ε : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] in
lemma good_scaled (x : I) :
    good μ f (scaled A Q δ A.queries) x =
      δ x • opAct (μ (f x)) (A.finalState (Q x)) := by
  simp [good, scaled, Algorithm.finalState]

omit [DecidableEq I] in
lemma sum_scaled (hQ : ∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) (hδ : ∑ x, ‖δ x‖ ^ 2 = 1) (t : ℕ) :
    ∑ x, ‖scaled A Q δ t x‖ ^ 2 = 1 := by
  rw [← hδ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [scaled, norm_smul, A.norm_stateAfter (hQ x)]
  simp

omit [DecidableEq I] in
/-- **`HLS07`, p. 9**: `a² ≥ 1 - ε`. -/
lemma sum_good_ge (hμ : IsProjective μ) (hδ : ∑ x, ‖δ x‖ ^ 2 = 1)
    (hA : ComputesOn A Q μ f Set.univ ε) :
    1 - ε ≤ ∑ x, ‖good μ f (scaled A Q δ A.queries) x‖ ^ 2 := by
  calc 1 - ε = ∑ x, ‖δ x‖ ^ 2 * (1 - ε) := by rw [← Finset.sum_mul, hδ, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [good_scaled, norm_smul, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← proj_outcomeProb_eq hμ]
        exact hA x (Set.mem_univ x)

omit [DecidableEq I] in
/-- The numbers `a`, `b` of `HLS07`, p. 9: `b² ≤ ε`, `a² + b² = 1`. -/
lemma final_constraints (hQ : ∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) (hμ : IsProjective μ)
    (hδ : ∑ x, ‖δ x‖ ^ 2 = 1) (hA : ComputesOn A Q μ f Set.univ ε) :
    (√(∑ x, ‖good μ f (scaled A Q δ A.queries) x‖ ^ 2)) ^ 2 +
        (√(∑ x, ‖bad μ f (scaled A Q δ A.queries) x‖ ^ 2)) ^ 2 = 1 ∧
      (√(∑ x, ‖bad μ f (scaled A Q δ A.queries) x‖ ^ 2)) ^ 2 ≤ ε := by
  have h1 := sum_good_add_sum_bad (f := f) hμ (scaled A Q δ A.queries)
  rw [sum_scaled hQ hδ] at h1
  have h2 := sum_good_ge (f := f) hμ hδ hA
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  exact ⟨h1, by linarith⟩

/-- **`HLS07` §3, item 3**, through the three pairings. -/
theorem progress_final_le (hQ : ∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) (hμ : IsProjective μ)
    {Γ : Matrix I I ℂ} (hΓ : ∀ x y, f x = f y → Γ x y = 0) (hδ : ∑ x, ‖δ x‖ ^ 2 = 1)
    (hε : ε ≤ 1 / 2) (hA : ComputesOn A Q μ f Set.univ ε) :
    progress A Q Γ δ A.queries ≤ (2 * √(ε * (1 - ε)) + 2 * ε) * ‖Γ‖ := by
  set u := scaled A Q δ A.queries with hu
  set a := √(∑ x, ‖good μ f u x‖ ^ 2) with ha
  set b := √(∑ x, ‖bad μ f u x‖ ^ 2) with hb
  obtain ⟨hab, hbε⟩ := final_constraints (f := f) hQ hμ hδ hA
  have hprod : a * b ≤ √(ε * (1 - ε)) :=
    mul_le_sqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hab hbε hε
  have h1 := norm_pairing_le Γ (good μ f u) (bad μ f u)
  have h2 := norm_pairing_le Γ (bad μ f u) (good μ f u)
  have h3 := norm_pairing_self_le Γ (bad μ f u)
  have hb2 : ∑ x, ‖bad μ f u x‖ ^ 2 ≤ ε := by
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at hbε
  have hnorm : ‖pairing Γ u u‖ ≤ ‖Γ‖ * (a * b + b * a + ∑ x, ‖bad μ f u x‖ ^ 2) := by
    rw [pairing_split hμ hΓ u, mul_add, mul_add]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hs : 0 ≤ ∑ x, ‖bad μ f u x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  rw [progress_eq]
  refine (Complex.re_le_norm _).trans (hnorm.trans ?_)
  rw [mul_comm ‖Γ‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  linarith [mul_comm a b]

/-- **`HLS07` §3**, end of item 3, for `|Σ_O| = 2`. -/
theorem progress_final_le_boolean (hα : Fintype.card α = 2)
    (hQ : ∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) (hμ : IsProjective μ)
    {Γ : Matrix I I ℂ} (hΓ : ∀ x y, f x = f y → Γ x y = 0) (hδ : ∑ x, ‖δ x‖ ^ 2 = 1)
    (hε : ε ≤ 1 / 2) (hA : ComputesOn A Q μ f Set.univ ε) :
    progress A Q Γ δ A.queries ≤ 2 * √(ε * (1 - ε)) * ‖Γ‖ := by
  set u := scaled A Q δ A.queries with hu
  set a := √(∑ x, ‖good μ f u x‖ ^ 2) with ha
  set b := √(∑ x, ‖bad μ f u x‖ ^ 2) with hb
  obtain ⟨hab, hbε⟩ := final_constraints (f := f) hQ hμ hδ hA
  have hprod : a * b ≤ √(ε * (1 - ε)) :=
    mul_le_sqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hab hbε hε
  have h1 := norm_pairing_le Γ (good μ f u) (bad μ f u)
  have h2 := norm_pairing_le Γ (bad μ f u) (good μ f u)
  have hzero : pairing Γ (bad μ f u) (bad μ f u) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases h : f x = f y
    · simp [hΓ x y h]
    · rw [inner_bad_bad hμ hα u h, mul_zero]
  have hnorm : ‖pairing Γ u u‖ ≤ ‖Γ‖ * (a * b + b * a) := by
    rw [pairing_split hμ hΓ u, hzero, add_zero, mul_add]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [progress_eq]
  refine (Complex.re_le_norm _).trans (hnorm.trans ?_)
  rw [mul_comm ‖Γ‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  linarith [mul_comm a b]

end End

theorem progressEnd_claim : ProgressEnd := by
  intro W I α _ _ _ _ _ _ A Q μ f Γ δ ε hQ hμ _ hΓ hδ _ hε hA
  exact progress_final_le hQ hμ hΓ hδ hε hA

theorem progressEndBoolean_claim : ProgressEndBoolean := by
  intro W I α _ _ _ _ _ _ A Q μ f Γ δ ε hα hQ hμ _ hΓ hδ _ hε hA
  exact progress_final_le_boolean hα hQ hμ hΓ hδ hε hA

end

end QCertBench.ADVGEN
