import QCertBench.SZEGEDYSPEC.Singular
import QCertBench.MARKOV.Search

/-!
# SZEGEDYSPEC: the walk of a Markov chain and its phase gap

* `walkA_apply`, `walkB_apply`, `orthonormal_walkA`, `orthonormal_walkB`, `discrBlock_walk`:
  Sze04 (4)–(5) and p. 5, for the walk `(P, P)` (§6): orthonormal, with discriminant `√(p_xy p_yx)`.
* `singular_le_one`: the singular values of `D` are at most `1` (MNRS p. 7), by Lemma 5.
* `angular`: MNRS p. 7's remark, from Theorem 1 (`noOther`, rows 2–4) and the singular-value form.
* `halfDiscr_eq`: MNRS p. 7, `√(p_xy p_yx) = √π_x p_xy / √π_y` for a reversible chain.
* `singular_le_lam`: MNRS p. 11, a singular value `σ < 1` of `D(P)` is `|λ|` for an eigenvalue
  `λ ≠ 1` of `P`, so `σ ≤ max |λ| = 1 − δ`.
* `phaseGap_bound`: MNRS p. 11, `Δ(P) ≥ 2 sin θ₁ ≥ 2√δ`.
-/

namespace QCertBench.SZEGEDYSPEC

open scoped InnerProductSpace ComplexConjugate
open Matrix
open QCertBench.JORDANROT (refl reflProd)

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem walkA_apply (P : Matrix X X ℝ) (x a b : X) :
    walkA P x (a, b) = if a = x then (Real.sqrt (P x b) : ℂ) else 0 := by
  simp only [walkA]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : a = x
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun y _ => by simp [h]

theorem walkB_apply (P : Matrix X X ℝ) (y a b : X) :
    walkB P y (a, b) = if b = y then (Real.sqrt (P y a) : ℂ) else 0 := by
  simp only [walkB]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : b = y
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => by simp [h]

omit [DecidableEq X] in
theorem inner_prod_eq (f g : EuclideanSpace ℂ (X × X)) :
    ⟪f, g⟫_ℂ = ∑ a, ∑ b, star (f (a, b)) * g (a, b) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem sqrt_mul_sqrt_complex {p : ℝ} (hp : 0 ≤ p) :
    star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]

theorem orthonormal_walkA {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) :
    Orthonormal ℂ (walkA P) := by
  obtain ⟨hP0, hP1⟩ := mem_rowStochastic_iff_sum.1 hP
  rw [orthonormal_iff_ite]
  intro x x'
  rw [inner_prod_eq]
  simp_rw [walkA_apply]
  by_cases h : x = x'
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      simp_rw [sqrt_mul_sqrt_complex (hP0 _ _)]
      rw [← Complex.ofReal_sum, hP1, Complex.ofReal_one]
    · intro a _ ha
      simp [ha]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases ha : a = x
    · subst ha
      simp [h]
    · simp [ha]

theorem orthonormal_walkB {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) :
    Orthonormal ℂ (walkB P) := by
  obtain ⟨hP0, hP1⟩ := mem_rowStochastic_iff_sum.1 hP
  rw [orthonormal_iff_ite]
  intro y y'
  rw [inner_prod_eq]
  simp_rw [walkB_apply]
  by_cases h : y = y'
  · subst h
    rw [ite_eq_left rfl]
    have : ∀ a, ∑ b, star (if b = y then (Real.sqrt (P y a) : ℂ) else 0) *
        (if b = y then (Real.sqrt (P y a) : ℂ) else 0) = (P y a : ℂ) := by
      intro a
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        exact sqrt_mul_sqrt_complex (hP0 _ _)
      · intro b _ hb
        simp [hb]
      · simp
    simp_rw [this]
    rw [← Complex.ofReal_sum, hP1, Complex.ofReal_one]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = y
    · subst hb
      simp [h]
    · simp [hb]

theorem inner_walkA_walkB {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (x y : X) :
    ⟪walkA P x, walkB P y⟫_ℂ = (Real.sqrt (P x y * P y x) : ℂ) := by
  obtain ⟨hP0, -⟩ := mem_rowStochastic_iff_sum.1 hP
  rw [inner_prod_eq, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp only [walkA_apply, walkB_apply, ite_true]
    rw [Real.sqrt_mul (hP0 x y), Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  · intro b _ hb
    simp [walkB_apply, hb]
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [walkA_apply, ha]
  · simp

/-- **The discriminant of the walk is `√(p_xy p_yx)`.** -/
theorem discrBlock_walk {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) :
    discrBlock (walkA P) (walkB P) = halfDiscr P := by
  ext x y
  rw [discrBlock, Matrix.of_apply, inner_walkA_walkB hP, halfDiscr, Matrix.of_apply]

/-- A positive singular value of `X` is an eigenvalue of `M`. -/
theorem hasEigenvalue_of_singular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {v : ι → H}
    {w : κ → H} (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {σ : ℝ} (hσ : 0 < σ)
    (h : IsSingularValue (discrBlock v w) σ) :
    Module.End.HasEigenvalue (Matrix.toLin' (discr v w)) σ := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have h0 : Module.finrank ℂ (eigM v w σ) = 0 := by rw [eigM, hbot, finrank_bot]
  rw [finrank_eigM_sv hv hw hσ, svMult, Submodule.finrank_eq_zero] at h0
  exact (Module.End.hasEigenvalue_iff.1 h.2) h0

/-- An eigenvalue `σ > 0` of `M` is a singular value of `X`. -/
theorem singular_of_hasEigenvalue {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {v : ι → H}
    {w : κ → H} (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {σ : ℝ} (hσ : 0 < σ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' (discr v w)) σ) :
    IsSingularValue (discrBlock v w) σ := by
  refine ⟨hσ.le, ?_⟩
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have h0 : svMult (discrBlock v w) σ = 0 := by rw [svMult, hbot, finrank_bot]
  rw [← finrank_eigM_sv hv hw hσ, Submodule.finrank_eq_zero] at h0
  exact (Module.End.hasEigenvalue_iff.1 h) h0

/-- **The singular values of `D` are at most `1`** (MNRS p. 7, from Sze04 Lemma 5). -/
theorem singular_le_one {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) {σ : ℝ}
    (h : IsSingularValue (halfDiscr P) σ) : σ ≤ 1 := by
  rcases h.1.lt_or_eq with hσ | hσ
  · rw [← discrBlock_walk hP] at h
    obtain ⟨l, hl, -, hl1⟩ := eig_real (orthonormal_walkA hP) (orthonormal_walkB hP)
      (hasEigenvalue_of_singular (orthonormal_walkA hP) (orthonormal_walkB hP) hσ h)
    rw [Complex.ofReal_inj.1 hl]
    exact hl1
  · rw [← hσ]; norm_num

/-- For a square matrix, `0` is a singular value as soon as `X` or `X†` has a kernel. -/
theorem singular_zero {X' : Matrix X X ℂ}
    (h : LinearMap.ker (Matrix.toLin' X'ᴴ) ≠ ⊥ ∨ LinearMap.ker (Matrix.toLin' X') ≠ ⊥) :
    IsSingularValue X' 0 := by
  have hker : LinearMap.ker (Matrix.toLin' X') ≠ ⊥ := by
    rcases h with h | h
    · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at ha
      have hdet : X'ᴴ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha0, ha⟩
      rw [Matrix.det_conjTranspose, star_eq_zero] at hdet
      obtain ⟨b, hb0, hb⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      exact fun hbot => hb0 ((Submodule.mem_bot ℂ).1
        (hbot ▸ (LinearMap.mem_ker.2 (by rw [Matrix.toLin'_apply]; exact hb))))
    · exact h
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hb
  refine ⟨le_rfl, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hb0⟩⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hb,
    Matrix.mulVec_zero]
  simp

/-- **MNRS's remark** (p. 7): every eigenvalue `z ≠ 1` of the walk is `e^{iφ}` with
`Δ(P) ≤ φ ≤ 2π − Δ(P)`. -/
theorem angular {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) {z : ℂ}
    (hz : Module.End.HasEigenvalue
      ((walkOp (walkA P) (walkB P) : _ →L[ℂ] _) : EuclideanSpace ℂ (X × X) →ₗ[ℂ] _) z)
    (hz1 : z ≠ 1) :
    ∃ φ ∈ Set.Icc (phaseGap P) (2 * Real.pi - phaseGap P),
      z = Complex.exp ((φ : ℂ) * Complex.I) := by
  have hv := orthonormal_walkA hP
  have hw := orthonormal_walkB hP
  set S := {θ : ℝ | θ ∈ Set.Ioc 0 (Real.pi / 2) ∧ IsSingularValue (halfDiscr P) (Real.cos θ)}
  have hbdd : BddBelow S := ⟨0, fun θ hθ => hθ.1.1.le⟩
  have hΔ : phaseGap P = 2 * sInf S := rfl
  obtain ⟨y, hy⟩ := hz.exists_hasEigenvector
  have hyAB := eigenspace_le_sup (v := walkA P) (w := walkB P) z hz1 hy.1
  have hon : eigOn (walkA P) (walkB P) z ≠ ⊥ := by
    intro hbot
    have : y ∈ eigOn (walkA P) (walkB P) z := ⟨hy.1, hyAB⟩
    rw [hbot] at this
    exact hy.2 ((Submodule.mem_bot ℂ).1 this)
  rcases noOther hv hw z hon with h1 | hm | ⟨l, hl0, hl1, hl, hzl⟩
  · exact absurd h1 hz1
  · -- `z = −1`: then `0` is a singular value, `π/2 ∈ S`, and `φ = π`
    subst hm
    have hd := (singularForm hv hw).2.2.2.2.2.2
    have hdim := (dimensions hv hw).2.2
    have hne : Module.finrank ℂ (eigM (walkA P) (walkB P) 0) ≠ 0 := by
      rw [← hdim]
      intro h0
      exact hon (Submodule.finrank_eq_zero.1 h0)
    rw [hd] at hne
    have hsv : IsSingularValue (halfDiscr P) 0 := by
      rw [← discrBlock_walk hP]
      refine singular_zero ?_
      by_contra hc
      push Not at hc
      apply hne
      simp [hc.1, hc.2]
    have hmem : Real.pi / 2 ∈ S := ⟨⟨by positivity, le_rfl⟩, by rw [Real.cos_pi_div_two]; exact hsv⟩
    have hle := csInf_le hbdd hmem
    refine ⟨Real.pi, ⟨by rw [hΔ]; linarith, by rw [hΔ]; linarith⟩, ?_⟩
    rw [Complex.exp_pi_mul_I]
  · -- rows 2 and 3: `θ = arccos λ ∈ S`
    set θ := Real.arccos l with hθ
    have hcos : Real.cos θ = l := Real.cos_arccos (by linarith) hl1.le
    have hθ0 : 0 < θ := Real.arccos_pos.2 hl1
    have hθ1 : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 hl0
    have hsv : IsSingularValue (halfDiscr P) (Real.cos θ) := by
      rw [hcos, ← discrBlock_walk hP]
      exact singular_of_hasEigenvalue hv hw hl0 hl
    have hmem : θ ∈ S := ⟨⟨hθ0, hθ1.le⟩, hsv⟩
    have hle := csInf_le hbdd hmem
    obtain ⟨h2, h3⟩ := eigRow_exp hθ0 hθ1
    rw [hcos] at h2 h3
    rcases hzl with rfl | rfl
    · refine ⟨2 * Real.pi - 2 * θ, ⟨by rw [hΔ]; linarith, by rw [hΔ]; linarith⟩, ?_⟩
      rw [h2]
      have : ((2 * Real.pi - 2 * θ : ℝ) : ℂ) * Complex.I =
          (-(2 * θ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · refine ⟨2 * θ, ⟨by rw [hΔ]; linarith, by rw [hΔ]; linarith⟩, ?_⟩
      rw [h3]

/-- `D(P) = diag(π)^{1/2} P diag(π)^{−1/2}` for a reversible chain with `π > 0` (MNRS p. 7). -/
theorem halfDiscr_eq {P : Matrix X X ℝ} {π : X → ℝ} (hP : P ∈ rowStochastic ℝ X)
    (hπ : ∀ x, 0 < π x) (hrev : MARKOV.IsReversible π P) :
    halfDiscr P = Matrix.of (fun x y => ((Real.sqrt (π x) * P x y / Real.sqrt (π y) : ℝ) : ℂ)) := by
  obtain ⟨hP0, -⟩ := mem_rowStochastic_iff_sum.1 hP
  ext x y
  rw [halfDiscr, Matrix.of_apply, Matrix.of_apply]
  congr 1
  have hy := Real.sqrt_pos.2 (hπ y)
  have hval : P x y * P y x = (Real.sqrt (π x) * P x y / Real.sqrt (π y)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (hπ x).le, Real.sq_sqrt (hπ y).le]
    rw [eq_div_iff (hπ y).ne']
    linear_combination (-P x y) * hrev x y
  rw [hval, Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hP0 x y)) hy.le)]

end QCertBench.SZEGEDYSPEC
