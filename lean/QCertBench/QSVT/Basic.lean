import QCertBench.QSVT.Statement

/-!
# QSVT: basic facts

The closed form of the phase operators (`PhaseForm`, the content of GSLW (26), (28)), facts on
projectors and unitaries, and what Definition 11's data gives: the expansions of `Π`, `Π̃`, `A`, the
actions `A ψ_j = ς_j ψ̃_j`, `A† ψ̃_j = ς_j ψ_j`, and `ς_j ≤ 1`.
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### The phase operators -/

/-- **GSLW (26), (28)**: `e^{iφ(2Π−I)} = e^{iφ}Π + e^{−iφ}(I−Π)`. -/
theorem phaseOp_eq (P : E →L[ℂ] E) (φ : ℝ) (hP : IsStarProjection P) :
    phaseOp P φ = Complex.exp ((φ : ℂ) * Complex.I) • P +
      Complex.exp (-((φ : ℂ) * Complex.I)) • (1 - P) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, hQP, sub_zero]
  set c : ℂ := (φ : ℂ) * Complex.I with hc
  have hx : c • JORDANROT.refl P = c • P + (-c) • (1 - P) := by
    unfold JORDANROT.refl
    module
  have hpow : ∀ k : ℕ, (c • P + (-c) • (1 - P)) ^ k = c ^ k • P + (-c) ^ k • (1 - P) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [add_mul, mul_add, smul_mul_smul_comm, hPP, hPQ, hQP, hQQ, smul_zero, add_zero,
        zero_add, pow_succ]
  have h1 : HasSum (fun n : ℕ => c ^ n / (n.factorial : ℂ)) (Complex.exp c) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  have h2 : HasSum (fun n : ℕ => (-c) ^ n / (n.factorial : ℂ)) (Complex.exp (-c)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-c)
  have h3 := (h1.smul_const P).add (h2.smul_const (1 - P))
  unfold phaseOp
  rw [hx, NormedSpace.exp_eq_tsum ℂ]
  simp only [hpow]
  rw [← h3.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [smul_add, smul_smul, div_eq_inv_mul]

/-- `e^{iφ(2Π−I)}` on a vector of `img Π`. -/
theorem phaseOp_fix {P : E →L[ℂ] E} (φ : ℝ) (hP : IsStarProjection P) {x : E} (hx : P x = x) :
    phaseOp P φ x = Complex.exp ((φ : ℂ) * Complex.I) • x := by
  rw [phaseOp_eq P φ hP]
  simp [hx]

/-- `e^{iφ(2Π−I)}` on a vector of `ker Π`. -/
theorem phaseOp_kill {P : E →L[ℂ] E} (φ : ℝ) (hP : IsStarProjection P) {x : E} (hx : P x = 0) :
    phaseOp P φ x = Complex.exp (-((φ : ℂ) * Complex.I)) • x := by
  rw [phaseOp_eq P φ hP]
  simp [hx]

/-! ### Adjoints, projectors and unitaries -/

theorem inner_star_left (T : E →L[ℂ] E) (x y : E) : ⟪star T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem inner_star_right (T : E →L[ℂ] E) (x y : E) : ⟪x, star T y⟫_ℂ = ⟪T x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem proj_proj {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) : P (P x) = P x :=
  congrArg (fun T : E →L[ℂ] E => T x) hP.isIdempotentElem.eq

theorem proj_inner {P : E →L[ℂ] E} (hP : IsStarProjection P) (x y : E) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  have h : star P = P := hP.isSelfAdjoint
  conv_rhs => rw [← h]
  rw [inner_star_right]

theorem proj_compl_proj {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) : P ((1 - P) x) = 0 := by
  simp [proj_proj hP]

theorem inner_proj_compl {P : E →L[ℂ] E} (hP : IsStarProjection P) (x y : E) :
    ⟪P x, (1 - P) y⟫_ℂ = 0 := by
  rw [proj_inner hP, proj_compl_proj hP, inner_zero_right]

/-- `‖x‖² = ‖Px‖² + ‖(I−P)x‖²`. -/
theorem norm_sq_split {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (P x) ((1 - P) x)
    (inner_proj_compl hP x x)
  have hx : P x + (1 - P) x = x := by simp
  rw [hx] at h
  nlinarith [h]

theorem norm_proj_le {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  have h := norm_sq_split hP x
  have h' := sq_nonneg ‖(1 - P) x‖
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

theorem star_U_U {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (x : E) : star U (U x) = x :=
  congrArg (fun T : E →L[ℂ] E => T x) (Unitary.star_mul_self_of_mem hU)

theorem U_star_U {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (x : E) : U (star U x) = x :=
  congrArg (fun T : E →L[ℂ] E => T x) (Unitary.mul_star_self_of_mem hU)

theorem inner_U_U {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (x y : E) :
    ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← inner_star_right, star_U_U hU]

theorem norm_U {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (x : E) : ‖U x‖ = ‖x‖ := by
  have h := inner_U_U hU x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

theorem star_mem_unitary {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    star U ∈ unitary (E →L[ℂ] E) :=
  Unitary.star_mem hU

/-! ### Expansions in an orthonormal family -/

theorem expand_of_mem_span {d : ℕ} {ψ : ℕ → E} (hor : Orthonormal ℂ (fun i : Fin d => ψ i)) {v : E}
    (hv : v ∈ Submodule.span ℂ (Set.range fun i : Fin d => ψ i)) :
    v = ∑ i ∈ Finset.range d, ⟪ψ i, v⟫_ℂ • ψ i := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [Finset.sum_range, Finset.sum_eq_single j]
    · have : ⟪ψ (j : ℕ), ψ (j : ℕ)⟫_ℂ = 1 := by
        have := (orthonormal_iff_ite.mp hor) j j
        simpa using this
      rw [this, one_smul]
    · intro i _ hij
      have := (orthonormal_iff_ite.mp hor) i j
      simp only [hij, ite_false] at this
      rw [this, zero_smul]
    · simp
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_add_right, add_smul]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, smul_smul]

/-! ### Definition 11's data -/

namespace IsSVD

variable {Pi Pit A : E →L[ℂ] E} {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}

theorem orth (h : IsSVD Pi Pit A d dt ς ψ ψt) : Orthonormal ℂ (fun i : Fin d => ψ i) := h.1

theorem orthT (h : IsSVD Pi Pit A d dt ς ψ ψt) : Orthonormal ℂ (fun i : Fin dt => ψt i) := h.2.2.1

theorem nonneg (h : IsSVD Pi Pit A d dt ς ψ ψt) (i : ℕ) : 0 ≤ ς i := h.2.2.2.2.1 i

theorem anti (h : IsSVD Pi Pit A d dt ς ψ ψt) : Antitone ς := h.2.2.2.2.2.1

theorem zero_of_ge (h : IsSVD Pi Pit A d dt ς ψ ψt) {i : ℕ} (hi : min d dt ≤ i) : ς i = 0 :=
  h.2.2.2.2.2.2.1 i hi

theorem A_eq (h : IsSVD Pi Pit A d dt ς ψ ψt) :
    A = ∑ i ∈ Finset.range (min d dt), (ς i : ℂ) • InnerProductSpace.rankOne ℂ (ψt i) (ψ i) :=
  h.2.2.2.2.2.2.2

theorem inner_ψ (h : IsSVD Pi Pit A d dt ς ψ ψt) {i j : ℕ} (hi : i < d) (hj : j < d) :
    ⟪ψ i, ψ j⟫_ℂ = if i = j then 1 else 0 := by
  have := (orthonormal_iff_ite.mp h.orth) ⟨i, hi⟩ ⟨j, hj⟩
  simpa [Fin.ext_iff] using this

theorem inner_ψt (h : IsSVD Pi Pit A d dt ς ψ ψt) {i j : ℕ} (hi : i < dt) (hj : j < dt) :
    ⟪ψt i, ψt j⟫_ℂ = if i = j then 1 else 0 := by
  have := (orthonormal_iff_ite.mp h.orthT) ⟨i, hi⟩ ⟨j, hj⟩
  simpa [Fin.ext_iff] using this

theorem norm_ψ (h : IsSVD Pi Pit A d dt ς ψ ψt) {i : ℕ} (hi : i < d) : ‖ψ i‖ = 1 :=
  h.orth.1 ⟨i, hi⟩

theorem norm_ψt (h : IsSVD Pi Pit A d dt ς ψ ψt) {i : ℕ} (hi : i < dt) : ‖ψt i‖ = 1 :=
  h.orthT.1 ⟨i, hi⟩

theorem fix (h : IsSVD Pi Pit A d dt ς ψ ψt) (hP : IsStarProjection Pi) {i : ℕ} (hi : i < d) :
    Pi (ψ i) = ψ i := by
  have hm : ψ i ∈ LinearMap.range (Pi : E →ₗ[ℂ] E) := by
    rw [← h.2.1]
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨y, hy⟩ := hm
  have hy' : Pi y = ψ i := hy
  rw [← hy', proj_proj hP]

theorem fixT (h : IsSVD Pi Pit A d dt ς ψ ψt) (hP : IsStarProjection Pit) {i : ℕ} (hi : i < dt) :
    Pit (ψt i) = ψt i := by
  have hm : ψt i ∈ LinearMap.range (Pit : E →ₗ[ℂ] E) := by
    rw [← h.2.2.2.1]
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨y, hy⟩ := hm
  have hy' : Pit y = ψt i := hy
  rw [← hy', proj_proj hP]

/-- `Πx = ∑_{i<d} ⟨ψ_i|x⟩ψ_i`. -/
theorem pi_apply (h : IsSVD Pi Pit A d dt ς ψ ψt) (hP : IsStarProjection Pi) (x : E) :
    Pi x = ∑ i ∈ Finset.range d, ⟪ψ i, x⟫_ℂ • ψ i := by
  have hm : Pi x ∈ Submodule.span ℂ (Set.range fun i : Fin d => ψ i) := by
    rw [h.2.1]; exact ⟨x, rfl⟩
  conv_lhs => rw [expand_of_mem_span h.orth hm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← proj_inner hP, h.fix hP (Finset.mem_range.mp hi)]

/-- `Π̃x = ∑_{i<d̃} ⟨ψ̃_i|x⟩ψ̃_i`. -/
theorem pit_apply (h : IsSVD Pi Pit A d dt ς ψ ψt) (hP : IsStarProjection Pit) (x : E) :
    Pit x = ∑ i ∈ Finset.range dt, ⟪ψt i, x⟫_ℂ • ψt i := by
  have hm : Pit x ∈ Submodule.span ℂ (Set.range fun i : Fin dt => ψt i) := by
    rw [h.2.2.2.1]; exact ⟨x, rfl⟩
  conv_lhs => rw [expand_of_mem_span h.orthT hm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← proj_inner hP, h.fixT hP (Finset.mem_range.mp hi)]

theorem A_apply (h : IsSVD Pi Pit A d dt ς ψ ψt) (x : E) :
    A x = ∑ i ∈ Finset.range (min d dt), (ς i : ℂ) • ⟪ψ i, x⟫_ℂ • ψt i := by
  rw [h.A_eq, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [InnerProductSpace.rankOne_apply]

/-- `Aψ_j = ς_jψ̃_j` for `j < d`; for `j ≥ d_min` both sides vanish. -/
theorem A_ψ (h : IsSVD Pi Pit A d dt ς ψ ψt) {j : ℕ} (hj : j < d) :
    A (ψ j) = (ς j : ℂ) • ψt j := by
  rw [h.A_apply]
  by_cases hm : j < min d dt
  · rw [Finset.sum_eq_single j]
    · rw [h.inner_ψ hj hj]; simp
    · intro i hi hij
      have hi' : i < d := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)
      simp [h.inner_ψ hi' hj, hij]
    · intro hn; exact absurd (Finset.mem_range.mpr hm) hn
  · have h0 : ς j = 0 := h.zero_of_ge (not_lt.mp hm)
    rw [h0, Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hi' : i < min d dt := Finset.mem_range.mp hi
      have hij : i ≠ j := fun e => hm (e ▸ hi')
      simp [h.inner_ψ (lt_of_lt_of_le hi' (min_le_left _ _)) hj, hij]

/-- `A†ψ̃_j = ς_jψ_j` for `j < d̃`; for `j ≥ d_min` both sides vanish. -/
theorem Astar_ψt (h : IsSVD Pi Pit A d dt ς ψ ψt) {j : ℕ} (hj : j < dt) :
    star A (ψt j) = (ς j : ℂ) • ψ j := by
  refine ext_inner_right ℂ fun y => ?_
  rw [inner_star_left, h.A_apply, inner_sum, inner_smul_left, Complex.conj_ofReal]
  by_cases hm : j < min d dt
  · rw [Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_smul_right, h.inner_ψt hj hj]; simp
    · intro i hi hij
      have hi' : i < dt := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)
      rw [inner_smul_right, inner_smul_right, h.inner_ψt hj hi']; simp [Ne.symm hij]
    · intro hn; exact absurd (Finset.mem_range.mpr hm) hn
  · have h0 : ς j = 0 := h.zero_of_ge (not_lt.mp hm)
    rw [h0, Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hi' : i < min d dt := Finset.mem_range.mp hi
      have hij : i ≠ j := fun e => hm (e ▸ hi')
      rw [inner_smul_right, inner_smul_right,
        h.inner_ψt hj (lt_of_lt_of_le hi' (min_le_right _ _))]
      simp [Ne.symm hij]

end IsSVD

/-! ### The projected unitary `A = Π̃UΠ` -/

section Projected

variable {U Pi Pit : E →L[ℂ] E} {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}

/-- `Π̃Uψ_j = ς_jψ̃_j`, the first equality of (29). -/
theorem pit_U_ψ (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) (hP : IsStarProjection Pi) {j : ℕ}
    (hj : j < d) : Pit (U (ψ j)) = (ς j : ℂ) • ψt j := by
  have := h.A_ψ hj
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h.fix hP hj] at this
  exact this

/-- `ΠU†ψ̃_j = ς_jψ_j`, the step of (30). -/
theorem pi_Ustar_ψt (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) {j : ℕ} (hj : j < dt) :
    Pi (star U (ψt j)) = (ς j : ℂ) • ψ j := by
  have := h.Astar_ψt hj
  rw [star_mul, star_mul, hP.isSelfAdjoint.star_eq, hPt.isSelfAdjoint.star_eq,
    mul_apply_eq_comp, mul_apply_eq_comp, h.fixT hPt hj] at this
  exact this

theorem IsSVD.lt_of_ne_zero {Pi Pit A : E →L[ℂ] E} (h : IsSVD Pi Pit A d dt ς ψ ψt) {j : ℕ}
    (hs : ς j ≠ 0) : j < min d dt := by
  by_contra hn
  exact hs (h.zero_of_ge (not_lt.mp hn))

/-- `‖ς_j ψ̃_j‖ = ς_j`, also where `ς_j = 0` and `ψ̃_j` is not a vector of the basis. -/
theorem norm_smul_ψt {Pi Pit A : E →L[ℂ] E} (h : IsSVD Pi Pit A d dt ς ψ ψt) (j : ℕ) :
    ‖(ς j : ℂ) • ψt j‖ = ς j := by
  by_cases hs : ς j = 0
  · simp [hs]
  · have hj := lt_of_lt_of_le (h.lt_of_ne_zero hs) (min_le_right _ _)
    rw [norm_smul, h.norm_ψt hj, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h.nonneg j)]

/-- The same for `ς_j ψ_j`. -/
theorem norm_smul_ψ {Pi Pit A : E →L[ℂ] E} (h : IsSVD Pi Pit A d dt ς ψ ψt) (j : ℕ) :
    ‖(ς j : ℂ) • ψ j‖ = ς j := by
  by_cases hs : ς j = 0
  · simp [hs]
  · have hj := lt_of_lt_of_le (h.lt_of_ne_zero hs) (min_le_left _ _)
    rw [norm_smul, h.norm_ψ hj, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h.nonneg j)]

/-- `ς_j ≤ 1`: the singular values of a projected unitary are at most `1`. -/
theorem sv_le_one (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) (j : ℕ) :
    ς j ≤ 1 := by
  by_cases hs : ς j = 0
  · rw [hs]; exact zero_le_one
  · have hj := lt_of_lt_of_le (h.lt_of_ne_zero hs) (min_le_left _ _)
    rw [← norm_smul_ψt h j, ← pit_U_ψ h hP hj]
    calc ‖Pit (U (ψ j))‖ ≤ ‖U (ψ j)‖ := norm_proj_le hPt _
      _ = 1 := by rw [norm_U hU, h.norm_ψ hj]

/-- `‖(I−Π̃)Uψ_j‖² = 1 − ς_j²`. -/
theorem norm_sq_compl_U (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {j : ℕ}
    (hj : j < d) : ‖(1 - Pit) (U (ψ j))‖ ^ 2 = 1 - ς j ^ 2 := by
  have := norm_sq_split hPt (U (ψ j))
  rw [pit_U_ψ h hP hj, norm_smul_ψt h, norm_U hU, h.norm_ψ hj] at this
  linarith

/-- `‖(I−Π)U†ψ̃_j‖² = 1 − ς_j²`. -/
theorem norm_sq_compl_Ustar (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {j : ℕ}
    (hj : j < dt) : ‖(1 - Pi) (star U (ψt j))‖ ^ 2 = 1 - ς j ^ 2 := by
  have := norm_sq_split hP (star U (ψt j))
  rw [pi_Ustar_ψt h hP hPt hj, norm_smul_ψ h, norm_U (star_mem_unitary hU), h.norm_ψt hj] at this
  linarith

/-- `Uψ_j = ς_jψ̃_j + (I−Π̃)Uψ_j`, (29) before the normalization. -/
theorem U_ψ_split (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) (hP : IsStarProjection Pi) {j : ℕ}
    (hj : j < d) : U (ψ j) = (ς j : ℂ) • ψt j + (1 - Pit) (U (ψ j)) := by
  rw [← pit_U_ψ h hP hj]; simp

/-- `U†ψ̃_j = ς_jψ_j + (I−Π)U†ψ̃_j`. -/
theorem Ustar_ψt_split (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) {j : ℕ} (hj : j < dt) :
    star U (ψt j) = (ς j : ℂ) • ψ j + (1 - Pi) (star U (ψt j)) := by
  rw [← pi_Ustar_ψt h hP hPt hj]; simp

/-- `√(1 − x²) ≠ 0` for `0 ≤ x < 1`. -/
theorem sqrt_ne_zero {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : (√(1 - x ^ 2) : ℝ) ≠ 0 := by
  have : 0 < 1 - x ^ 2 := by nlinarith
  exact (Real.sqrt_pos.mpr this).ne'

theorem sqrt_mul_self_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (√(1 - x ^ 2) : ℝ) * √(1 - x ^ 2) = 1 - x ^ 2 :=
  Real.mul_self_sqrt (by nlinarith)

/-- `√(1 − ς²) ψ_i^⊥ = (I−Π)U†ψ̃_i` when `ς_i < 1`. -/
theorem smul_psiPerp {i : ℕ} (h0 : 0 ≤ ς i) (h1 : ς i < 1) :
    ((√(1 - ς i ^ 2) : ℝ) : ℂ) • psiPerp U Pi ς ψt i = (1 - Pi) (star U (ψt i)) := by
  have hs : ((√(1 - ς i ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt_ne_zero h0 h1
  rw [psiPerp, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- `√(1 − ς²) ψ̃_i^⊥ = (I−Π̃)Uψ_i` when `ς_i < 1`. -/
theorem smul_psitPerp {i : ℕ} (h0 : 0 ≤ ς i) (h1 : ς i < 1) :
    ((√(1 - ς i ^ 2) : ℝ) : ℂ) • psitPerp U Pit ς ψ i = (1 - Pit) (U (ψ i)) := by
  have hs : ((√(1 - ς i ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt_ne_zero h0 h1
  rw [psitPerp, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- The second column of (24): `Uψ_i^⊥ = √(1−ς²)ψ̃_i − ς_iψ̃_i^⊥`, (30). -/
theorem U_psiPerp (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {i : ℕ}
    (hd : i < d) (hdt : i < dt) (h1 : ς i < 1) :
    U (psiPerp U Pi ς ψt i) =
      ((√(1 - ς i ^ 2) : ℝ) : ℂ) • ψt i - (ς i : ℂ) • psitPerp U Pit ς ψ i := by
  have h0 := h.nonneg i
  have hs : ((√(1 - ς i ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt_ne_zero h0 h1
  have hss : ((√(1 - ς i ^ 2) : ℝ) : ℂ) * ((√(1 - ς i ^ 2) : ℝ) : ℂ) = 1 - (ς i : ℂ) ^ 2 := by
    have := sqrt_mul_self_eq h0 h1.le
    exact_mod_cast this
  refine smul_right_injective E hs ?_
  simp only
  rw [← map_smul, smul_psiPerp h0 h1, smul_sub, smul_smul, hss, smul_comm _ (ς i : ℂ),
    smul_psitPerp h0 h1]
  have h2 : (1 - Pi) (star U (ψt i)) = star U (ψt i) - (ς i : ℂ) • ψ i := by
    rw [← pi_Ustar_ψt h hP hPt hdt]; simp
  have h3 : (1 - Pit) (U (ψ i)) = U (ψ i) - (ς i : ℂ) • ψt i := by
    rw [← pit_U_ψ h hP hd]; simp
  rw [h2, h3, map_sub, map_smul, U_star_U hU]
  module

/-- The second row of (24), for `U†`: `U†ψ̃_i^⊥ = √(1−ς²)ψ_i − ς_iψ_i^⊥`. -/
theorem Ustar_psitPerp (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {i : ℕ}
    (hd : i < d) (hdt : i < dt) (h1 : ς i < 1) :
    star U (psitPerp U Pit ς ψ i) =
      ((√(1 - ς i ^ 2) : ℝ) : ℂ) • ψ i - (ς i : ℂ) • psiPerp U Pi ς ψt i := by
  have h0 := h.nonneg i
  have hs : ((√(1 - ς i ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt_ne_zero h0 h1
  have hss : ((√(1 - ς i ^ 2) : ℝ) : ℂ) * ((√(1 - ς i ^ 2) : ℝ) : ℂ) = 1 - (ς i : ℂ) ^ 2 := by
    have := sqrt_mul_self_eq h0 h1.le
    exact_mod_cast this
  refine smul_right_injective E hs ?_
  simp only
  rw [← map_smul, smul_psitPerp h0 h1, smul_sub, smul_smul, hss, smul_comm _ (ς i : ℂ),
    smul_psiPerp h0 h1]
  have h2 : (1 - Pi) (star U (ψt i)) = star U (ψt i) - (ς i : ℂ) • ψ i := by
    rw [← pi_Ustar_ψt h hP hPt hdt]; simp
  have h3 : (1 - Pit) (U (ψ i)) = U (ψ i) - (ς i : ℂ) • ψt i := by
    rw [← pit_U_ψ h hP hd]; simp
  rw [h2, h3, map_sub, map_smul, star_U_U hU]
  module

end Projected

end

end QCertBench.QSVT
