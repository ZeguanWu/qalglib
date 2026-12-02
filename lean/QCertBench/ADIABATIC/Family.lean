import QCertBench.ADIABATIC.Param
import QCertBench.ADIABATIC.Band

/-!
# ADIABATIC: the family `P(s)` and the twiddle operation

JRS07 (arXiv:quant-ph/0603175v3) §III and Lemma 2.
* `local_rep`: near `s₀`, within `[0, T]`, `P(s)` is JRS07's integral of `H(s)` along the circle on
  the diameter `[b₋(s₀), b₊(s₀)]`. A circle off the spectrum circles what lies in its disc; the gap
  of (iii) and the continuity of `b±` match that to the prescribed band of `H(s)`.
* `contDiffOn_projAt`: `P ∈ C²`, with `Param.contDiffOn_gc` (JRS07 §III; RIESZ-3).
* `twiddle_props`: for Hermitian `A` and `X`, `X̃ := DG(A)[X]` is JRS07's twiddle, since
  `DG(A)[X] = (2πi)⁻¹∮ R_z X R_z dz` (`RIESZ.hasDerivAt_rieszIntegral`). Lemma 2 for it:
  `[A, X̃] = PX - XP` and `PX̃P = QX̃Q = 0`. JRS07 prove the second by a double contour integral; here
  `G(A + εX)` is a projection commuting with `A + εX` for small `ε`, so `X̃` is the derivative of a
  family of projections: `RIESZ.offDiagonal` (Eq. (5)) gives the off-diagonal form, and
  differentiating the commutator gives the first. Hermitian `X` is all the proof needs.
* `exists_family`: everything the rest of the proof uses about `P`, `Ṗ`, `P̈` and `Y := (Ṗ)~`.
-/

namespace QCertBench.ADIABATIC

open Set Matrix Filter Topology QCertBench.CAUCHY QCertBench.RIESZ
open scoped Matrix.Norms.L2Operator

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _

theorem isUnit_sub_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {z : ℂ}
    (h : ∀ j, z ≠ (hA.eigenvalues j : ℂ)) : IsUnit (A - z • (1 : Matrix ι ι ℂ)) := by
  have hinv : (z • (1 : Matrix ι ι ℂ) - A) * hermFun hA (fun u => (z - u)⁻¹) = 1 := by
    rw [hermFun_sub_id hA, hermFun_mul, ← hermFun_one hA]
    exact hermFun_congr hA fun j => mul_inv_cancel₀ (sub_ne_zero.2 (h j))
  have hu : IsUnit (z • (1 : Matrix ι ι ℂ) - A) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hinv)
  have e : A - z • (1 : Matrix ι ι ℂ) = -(z • (1 : Matrix ι ι ℂ) - A) := by abel
  rw [e]
  exact hu.neg

theorem not_isUnit_eigen {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    ¬ IsUnit (A - (hA.eigenvalues j : ℂ) • (1 : Matrix ι ι ℂ)) := by
  intro hu
  have hmem : ((hA.eigenvalues j : ℝ) : ℂ) ∈ spectrum ℂ A := eigenvalue_mem_realSpectrum hA j
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem
  apply hmem
  have e : (hA.eigenvalues j : ℂ) • (1 : Matrix ι ι ℂ) - A =
      -(A - (hA.eigenvalues j : ℂ) • (1 : Matrix ι ι ℂ)) := by abel
  rw [e]
  exact hu.neg

/-- The center of the circle on the diameter `[lo, hi]`. -/
noncomputable def ctr (lo hi : ℝ) : ℂ := ((lo + hi) / 2 : ℝ)

/-- The radius of the circle on the diameter `[lo, hi]`. -/
noncomputable def rad (lo hi : ℝ) : ℝ := (hi - lo) / 2

theorem dist_ofReal_ofReal (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x - y| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

variable {H H' H'' : ℝ → Matrix ι ι ℂ} {bm bp : ℝ → ℝ} {T g₀ : ℝ}

theorem continuousOn_of_isC2 {f f' f'' : ℝ → Matrix ι ι ℂ} (h : IsC2On T f f' f'') :
    ContinuousOn f (Icc 0 T) := fun s hs => (h.hasDeriv s hs).continuousWithinAt

theorem continuousOn'_of_isC2 {f f' f'' : ℝ → Matrix ι ι ℂ} (h : IsC2On T f f' f'') :
    ContinuousOn f' (Icc 0 T) := fun s hs => (h.hasDeriv' s hs).continuousWithinAt

/-- **The band across `s`.** Near `s₀`, `H(s)` keeps its spectrum off the circle at `s₀`, and `P(s)`
is the integral along that circle. -/
theorem local_rep (hc : GeneralConditions T g₀ H H' H'' bm bp) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 T) :
    ∀ᶠ s in 𝓝[Icc 0 T] s₀, H s ∈ goodSet (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)) ∧
      projAt H bm bp s = gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)) (H s) := by
  have hlt := hc.bm_lt_bp s₀ hs₀
  have hg₀ := hc.g₀_pos
  generalize hcm : bm s₀ = cm at hlt ⊢
  generalize hcp : bp s₀ = cp at hlt ⊢
  have hA₀ := hc.isHermitian s₀ hs₀
  have hgap₀ : ∀ j, g₀ < |cp - hA₀.eigenvalues j| ∧ g₀ < |cm - hA₀.eigenvalues j| := fun j => by
    have := hc.gap s₀ hs₀ _ (eigenvalue_mem_realSpectrum hA₀ j)
    rwa [hcp, hcm] at this
  have hε : 0 < g₀ / 2 := half_pos hg₀
  have hRpos : 0 < rad cm cp := by
    rw [rad]
    linarith
  let K : Set ℂ := Metric.sphere (ctr cm cp) (rad cm cp) ∪
    (Metric.closedBall (cm : ℂ) (g₀ / 2) ∪ Metric.closedBall (cp : ℂ) (g₀ / 2))
  have hK : IsCompact K :=
    (isCompact_sphere _ _).union ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
  have hK0 : ∀ z ∈ K, IsUnit (H s₀ - z • (1 : Matrix ι ι ℂ)) := by
    intro z hz
    refine isUnit_sub_smul hA₀ fun j hzj => ?_
    subst hzj
    obtain ⟨h1, h2⟩ := hgap₀ j
    rcases hz with hz | hz | hz
    · rw [Metric.mem_sphere, ctr, dist_ofReal_ofReal, rad] at hz
      rcases (abs_eq (by linarith)).1 hz with h | h
      · have : hA₀.eigenvalues j = cp := by linarith
        rw [this, sub_self, abs_zero] at h1
        linarith
      · have : hA₀.eigenvalues j = cm := by linarith
        rw [this, sub_self, abs_zero] at h2
        linarith
    · rw [Metric.mem_closedBall, dist_ofReal_ofReal, abs_sub_comm] at hz
      linarith
    · rw [Metric.mem_closedBall, dist_ofReal_ofReal, abs_sub_comm] at hz
      linarith
  obtain ⟨r, hr, M, hM⟩ := exists_resolvent_bound hK hK0
  have near1 : ∀ᶠ s in 𝓝[Icc 0 T] s₀, dist (H s) (H s₀) < r :=
    Metric.continuousWithinAt_iff'.1 (continuousOn_of_isC2 hc.isC2 s₀ hs₀) r hr
  have near2 : ∀ᶠ s in 𝓝[Icc 0 T] s₀, dist (bm s) (bm s₀) < g₀ / 2 :=
    Metric.continuousWithinAt_iff'.1 (hc.continuousOn_bm s₀ hs₀) _ hε
  have near3 : ∀ᶠ s in 𝓝[Icc 0 T] s₀, dist (bp s) (bp s₀) < g₀ / 2 :=
    Metric.continuousWithinAt_iff'.1 (hc.continuousOn_bp s₀ hs₀) _ hε
  rw [hcm] at near2
  rw [hcp] at near3
  filter_upwards [near1, near2, near3, self_mem_nhdsWithin] with s h1 h2 h3 hs
  have hA := hc.isHermitian s hs
  have hunit : ∀ z ∈ K, IsUnit (H s - z • (1 : Matrix ι ι ℂ)) := fun z hz => (hM (H s) h1 z hz).1
  have hgood : H s ∈ goodSet (ctr cm cp) (rad cm cp) := fun t _ =>
    hunit _ (Or.inl (circleMap_mem_sphere _ hRpos.le t))
  refine ⟨hgood, ?_⟩
  rw [Real.dist_eq, abs_lt] at h2 h3
  have heig : ∀ j, g₀ / 2 < |hA.eigenvalues j - cm| ∧ g₀ / 2 < |hA.eigenvalues j - cp| := by
    intro j
    have hn : ((hA.eigenvalues j : ℝ) : ℂ) ∉ K := fun hj => not_isUnit_eigen hA j (hunit _ hj)
    constructor
    · by_contra hle
      push Not at hle
      exact hn (Or.inr (Or.inl (by rwa [Metric.mem_closedBall, dist_ofReal_ofReal])))
    · by_contra hle
      push Not at hle
      exact hn (Or.inr (Or.inr (by rwa [Metric.mem_closedBall, dist_ofReal_ofReal])))
  have hband : ∀ j, hA.eigenvalues j ∈ Icc (bm s) (bp s) ↔ hA.eigenvalues j ∈ Icc cm cp := by
    intro j
    obtain ⟨h4, h5⟩ := heig j
    rw [mem_Icc, mem_Icc]
    constructor
    · rintro ⟨h6, h7⟩
      rcases lt_abs.1 h4 with h8 | h8
      · rcases lt_abs.1 h5 with h9 | h9 <;> constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      · linarith [h2.1, h2.2]
    · rintro ⟨h6, h7⟩
      rcases lt_abs.1 h4 with h8 | h8
      · rcases lt_abs.1 h5 with h9 | h9
        · linarith [h3.1, h3.2]
        · constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      · linarith
  have hne : ∀ j, hA.eigenvalues j ≠ cm ∧ hA.eigenvalues j ≠ cp := by
    intro j
    obtain ⟨h4, h5⟩ := heig j
    constructor
    · rintro h
      rw [h, sub_self, abs_zero] at h4
      linarith
    · rintro h
      rw [h, sub_self, abs_zero] at h5
      linarith
  have hE : Encircles hA (circleMap (ctr cm cp) (rad cm cp)) 0 (2 * Real.pi) (Icc cm cp) :=
    bandEncircles _ hA cm cp hlt hne
  rw [gc_eq_rieszIntegral _ _ hgood, rieszIntegral_eq_hermFun hE, projAt, bandProjection_eq hA]
  refine hermFun_congr hA fun j => ?_
  by_cases hj : hA.eigenvalues j ∈ Icc cm cp
  · rw [ind_ofReal_of_mem hj, ind_ofReal_of_mem ((hband j).2 hj)]
  · rw [ind_ofReal_of_notMem hj, ind_ofReal_of_notMem fun h => hj ((hband j).1 h)]

/-! ### From and to `IsC2On` -/

theorem contDiffOn_of_isC2 {f f' f'' : ℝ → Matrix ι ι ℂ} (hT : 0 < T) (h : IsC2On T f f' f'') :
    ContDiffOn ℝ 2 f (Icc 0 T) := by
  have hu := uniqueDiffOn_Icc hT
  have h1 : ContDiffOn ℝ 1 f' (Icc 0 T) := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun s hs => (h.hasDeriv' s hs).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact h.continuousOn''.congr fun s hs => (h.hasDeriv' s hs).derivWithin (hu s hs)
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨fun s hs => (h.hasDeriv s hs).differentiableWithinAt, by simp, ?_⟩
  exact h1.congr fun s hs => (h.hasDeriv s hs).derivWithin (hu s hs)

theorem isC2On_of_contDiffOn {f : ℝ → Matrix ι ι ℂ} (hT : 0 < T)
    (h : ContDiffOn ℝ 2 f (Icc 0 T)) :
    IsC2On T f (derivWithin f (Icc 0 T)) (derivWithin (derivWithin f (Icc 0 T)) (Icc 0 T)) := by
  have hu := uniqueDiffOn_Icc hT
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc 0 T)) (Icc 0 T) :=
    h.derivWithin hu (by norm_num)
  exact
    { hasDeriv := fun s hs => (h.differentiableOn (by simp) s hs).hasDerivWithinAt
      hasDeriv' := fun s hs => (h1.differentiableOn (by simp) s hs).hasDerivWithinAt
      continuousOn'' := h1.continuousOn_derivWithin hu le_rfl }

/-- **`P ∈ C²`** (JRS07 §III; RIESZ-3). -/
theorem contDiffOn_projAt (hc : GeneralConditions T g₀ H H' H'' bm bp) :
    ContDiffOn ℝ 2 (projAt H bm bp) (Icc 0 T) := by
  intro s₀ hs₀
  have hloc := local_rep hc hs₀
  have hH : ContDiffWithinAt ℝ 2 H (Icc 0 T) s₀ := contDiffOn_of_isC2 hc.T_pos hc.isC2 s₀ hs₀
  have hgood := (hloc.self_of_nhdsWithin hs₀).1
  have hG : ContDiffAt ℝ 2 (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s₀) := by
    have := contDiffOn_gc (ι := ι) (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)) 2
    exact_mod_cast this.contDiffAt ((isOpen_goodSet _ _).mem_nhds hgood)
  exact (hG.comp_contDiffWithinAt s₀ hH).congr_of_eventuallyEq (hloc.mono fun s h => h.2)
    (hloc.self_of_nhdsWithin hs₀).2

/-! ### Hermitian derivatives -/

theorem deriv_isHermitian {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {S : Set ℝ} {s : ℝ}
    (hu : UniqueDiffWithinAt ℝ S s) (hs : s ∈ S) (hf : ∀ t ∈ S, (f t)ᴴ = f t)
    (hd : HasDerivWithinAt f f' S s) : f'ᴴ = f' := by
  have h1 : HasDerivWithinAt f (star f') S s :=
    hd.star.congr (fun t ht => by rw [Matrix.star_eq_conjTranspose, hf t ht])
      (by rw [Matrix.star_eq_conjTranspose, hf s hs])
  rw [← Matrix.star_eq_conjTranspose]
  exact hu.eq_deriv _ h1 hd

/-! ### Pure algebra of blocks -/

theorem blocks_of_offDiag {P Y : Matrix ι ι ℂ} (hi : P * P = P)
    (h : Y = P * Y * (1 - P) + (1 - P) * Y * P) : P * Y * P = 0 ∧ (1 - P) * Y * (1 - P) = 0 := by
  have hq1 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hi, sub_self]
  have hq2 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
  constructor
  · calc P * Y * P = P * (P * Y * (1 - P) + (1 - P) * Y * P) * P := by rw [← h]
      _ = P * P * Y * ((1 - P) * P) + (P * (1 - P)) * Y * (P * P) := by noncomm_ring
      _ = 0 := by rw [hq1, hq2]; simp
  · calc (1 - P) * Y * (1 - P) = (1 - P) * (P * Y * (1 - P) + (1 - P) * Y * P) * (1 - P) := by rw [← h]
      _ = ((1 - P) * P) * Y * ((1 - P) * (1 - P)) + (1 - P) * (1 - P) * Y * (P * (1 - P)) := by
          noncomm_ring
      _ = 0 := by rw [hq1, hq2]; simp

/-! ### The twiddle at one matrix -/

/-- A Hermitian matrix whose spectrum avoids a circle: the circle encircles the disc's part. -/
theorem encircles_of_good {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : B ∈ goodSet c R) :
    Encircles hB (circleMap c R) 0 (2 * Real.pi) {x : ℝ | (x : ℂ) ∈ Metric.ball c R} := by
  refine encircles_circle hB hR (fun j hj => hj) fun j hj hcb => ?_
  have hsph : ((hB.eigenvalues j : ℝ) : ℂ) ∈ Metric.sphere c |R| := by
    rw [abs_of_pos hR, Metric.mem_sphere]
    exact le_antisymm (Metric.mem_closedBall.1 hcb) (not_lt.1 fun h => hj (Metric.mem_ball.2 h))
  rw [← range_circleMap] at hsph
  obtain ⟨t₀, ht₀⟩ := hsph
  obtain ⟨t, ht, e⟩ := (periodic_circleMap c R).exists_mem_Ico₀ Real.two_pi_pos t₀
  have hu := hg t (Ico_subset_Icc_self ht)
  rw [← e, ht₀] at hu
  exact not_isUnit_eigen hB j hu

theorem gc_props {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : B ∈ goodSet c R) :
    gc c R B * gc c R B = gc c R B ∧ (gc c R B)ᴴ = gc c R B ∧ gc c R B * B = B * gc c R B := by
  have hE := encircles_of_good hB hR hg
  rw [gc_eq_rieszIntegral c R hg]
  exact ⟨hE.idempotent, hE.isHermitian, hE.comm⟩

/-- **JRS07 Lemma 2**, for Hermitian `A` and `X`, with `X̃ = DG(A)[X]` and `P = G(A)`. -/
theorem twiddle_props {A X : Matrix ι ι ℂ} (hA : A.IsHermitian) (hX : Xᴴ = X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hgood : A ∈ goodSet c R) :
    A * fderiv ℝ (gc c R) A X - fderiv ℝ (gc c R) A X * A = gc c R A * X - X * gc c R A ∧
      gc c R A * fderiv ℝ (gc c R) A X * gc c R A = 0 ∧
      (1 - gc c R A) * fderiv ℝ (gc c R) A X * (1 - gc c R A) = 0 ∧
      (fderiv ℝ (gc c R) A X)ᴴ = fderiv ℝ (gc c R) A X := by
  set Y := fderiv ℝ (gc c R) A X with hY
  let l : ℝ → Matrix ι ι ℂ := fun ε => A + ε • X
  have hl0 : l 0 = A := by simp [l]
  have hl : HasDerivAt l X 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add A
    simpa [l] using this
  let Ue : Set ℝ := l ⁻¹' goodSet c R
  have hUo : IsOpen Ue := by
    have hcl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
    exact (isOpen_goodSet c R).preimage hcl
  have h0 : (0 : ℝ) ∈ Ue := by
    show l 0 ∈ goodSet c R
    rwa [hl0]
  have hmemU : Ue ∈ 𝓝 (0 : ℝ) := hUo.mem_nhds h0
  have hlH : ∀ ε, (l ε).IsHermitian := fun ε => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq, hX,
      star_trivial]
  have hG : HasFDerivAt (gc c R) (fderiv ℝ (gc c R) A) A := by
    have h1 := contDiffOn_gc (ι := ι) c R 1
    have h2 : ContDiffAt ℝ 1 (gc c R) A := by
      exact_mod_cast h1.contDiffAt ((isOpen_goodSet c R).mem_nhds hgood)
    exact (h2.differentiableAt (by simp)).hasFDerivAt
  have hf : HasDerivAt (fun ε => gc c R (l ε)) Y 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := gc c R) (f := l) 0 hG hl hl0.symm
  have hP : ∀ ε ∈ Ue, gc c R (l ε) * gc c R (l ε) = gc c R (l ε) ∧
      (gc c R (l ε))ᴴ = gc c R (l ε) ∧ gc c R (l ε) * l ε = l ε * gc c R (l ε) :=
    fun ε hε => gc_props (hlH ε) hR hε
  have hP0 := gc_props hA hR hgood
  have hf0 : gc c R (l 0) = gc c R A := by rw [hl0]
  -- off-diagonal, by Eq. (5)
  have hoff := offDiagonal (Matrix ι ι ℂ) Ue (fun ε => gc c R (l ε)) Y 0 h0
    (hUo.uniqueDiffWithinAt h0) (fun t ht => (hP t ht).1) hf.hasDerivWithinAt
  simp only [hf0] at hoff
  obtain ⟨hb1, hb2⟩ := blocks_of_offDiag hP0.1 hoff
  refine ⟨?_, hb1, hb2, ?_⟩
  · -- the commutator
    have hg := (hl.fun_mul hf).sub (hf.fun_mul hl)
    have hg0 : (fun ε => l ε * gc c R (l ε) - gc c R (l ε) * l ε) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hmemU] with ε hε
      rw [(hP ε hε).2.2, sub_self]
    have hzero := hg.unique ((hasDerivAt_const (0 : ℝ) (0 : Matrix ι ι ℂ)).congr_of_eventuallyEq hg0)
    rw [hf0, hl0] at hzero
    have e : A * Y - Y * A - (gc c R A * X - X * gc c R A) =
        X * gc c R A + A * Y - (Y * A + gc c R A * X) := by abel
    rw [← sub_eq_zero, e, hzero]
  · exact deriv_isHermitian (hUo.uniqueDiffWithinAt h0) h0 (fun t ht => (hP t ht).2.1)
      hf.hasDerivWithinAt

/-- Two off-diagonal solutions of the same commutator equation agree. -/
theorem eq_of_offDiag {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Set ℝ) {g : ℝ} (hg0 : 0 ≤ g)
    (hgap : GapFor hA S g) {Y₁ Y₂ : Matrix ι ι ℂ}
    (h1 : hermFun hA (ind S) * Y₁ * hermFun hA (ind S) = 0)
    (h2 : (1 - hermFun hA (ind S)) * Y₁ * (1 - hermFun hA (ind S)) = 0)
    (h3 : hermFun hA (ind S) * Y₂ * hermFun hA (ind S) = 0)
    (h4 : (1 - hermFun hA (ind S)) * Y₂ * (1 - hermFun hA (ind S)) = 0)
    (h5 : A * Y₁ - Y₁ * A = A * Y₂ - Y₂ * A) : Y₁ = Y₂ := by
  have hz : A * (Y₁ - Y₂) - (Y₁ - Y₂) * A = 0 := by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, h5, sub_self]
  have hb1 := norm_block_le hA S hg0 hgap (Y₁ - Y₂)
  have hb2 := norm_block_le' hA S hg0 hgap (Y₁ - Y₂)
  rw [hz] at hb1 hb2
  simp only [mul_zero, zero_mul, norm_zero, zero_div] at hb1 hb2
  have e : ∀ Q : Matrix ι ι ℂ, Q * (Y₁ - Y₂) * Q = Q * Y₁ * Q - Q * Y₂ * Q := fun Q => by
    noncomm_ring
  have hn : ‖Y₁ - Y₂‖ ≤ 0 := by
    refine norm_le_of_blocks (hermFun_ind_isHermitian hA S) (hermFun_ind_idempotent hA S) ?_ ?_
      le_rfl hb1 hb2
    · rw [e, h1, h3, sub_self]
    · rw [e, h2, h4, sub_self]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hn)

/-! ### The twiddle along the family -/

/-- JRS07's `(Ṗ)~(s)`, along the circle at `s`. -/
noncomputable def twid (H : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (P' : ℝ → Matrix ι ι ℂ) (s : ℝ) :
    Matrix ι ι ℂ :=
  fderiv ℝ (gc (ctr (bm s) (bp s)) (rad (bm s) (bp s))) (H s) (P' s)

/-- What the rest of the proof uses about `P`, its derivatives, and `Y = (Ṗ)~`. -/
theorem exists_family (hc : GeneralConditions T g₀ H H' H'' bm bp) :
    ∃ P' P'' Y Y' : ℝ → Matrix ι ι ℂ, IsC2On T (projAt H bm bp) P' P'' ∧
      (∀ s ∈ Icc 0 T, HasDerivWithinAt Y (Y' s) (Icc 0 T) s) ∧
      ContinuousOn Y (Icc 0 T) ∧ ContinuousOn Y' (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T,
        H s * Y s - Y s * H s = projAt H bm bp s * P' s - P' s * projAt H bm bp s ∧
        projAt H bm bp s * Y s * projAt H bm bp s = 0 ∧
        (1 - projAt H bm bp s) * Y s * (1 - projAt H bm bp s) = 0 ∧
        (Y s)ᴴ = Y s := by
  have hT := hc.T_pos
  have hu := uniqueDiffOn_Icc hT
  have hPc := contDiffOn_projAt hc
  have hP2 := isC2On_of_contDiffOn hT hPc
  set P := projAt H bm bp with hPdef
  set P' := derivWithin P (Icc 0 T) with hP'def
  have hP'1 : ContDiffOn ℝ 1 P' (Icc 0 T) := hPc.derivWithin hu (by norm_num)
  have hPherm : ∀ s ∈ Icc 0 T, (P s)ᴴ = P s := fun s hs => by
    rw [hPdef, projAt, bandProjection_eq (hc.isHermitian s hs)]
    exact hermFun_ind_isHermitian _ _
  have hP'herm : ∀ s ∈ Icc 0 T, (P' s)ᴴ = P' s := fun s hs =>
    deriv_isHermitian (hu s hs) hs hPherm (hP2.hasDeriv s hs)
  -- the twiddle at `s`, along a circle at `s₀`, for `s` near `s₀`
  have hat : ∀ s₀ ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      H s ∈ goodSet (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)) →
      P s = gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)) (H s) →
      H s * fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s) (P' s) -
          fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s) (P' s) * H s =
          P s * P' s - P' s * P s ∧
        P s * fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s) (P' s) * P s = 0 ∧
        (1 - P s) * fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s) (P' s) *
          (1 - P s) = 0 ∧
        (fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s) (P' s))ᴴ =
          fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s) (P' s) := by
    intro s₀ hs₀ s hs hg hp
    have hR : 0 < rad (bm s₀) (bp s₀) := by
      have := hc.bm_lt_bp s₀ hs₀
      rw [rad]
      linarith
    rw [hp]
    exact twiddle_props (hc.isHermitian s hs) (hP'herm s hs) hR hg
  have hself : ∀ s ∈ Icc 0 T, _ := fun s hs => (local_rep hc hs).self_of_nhdsWithin hs
  have htwid : ∀ s ∈ Icc 0 T,
      H s * twid H bm bp P' s - twid H bm bp P' s * H s = P s * P' s - P' s * P s ∧
        P s * twid H bm bp P' s * P s = 0 ∧
        (1 - P s) * twid H bm bp P' s * (1 - P s) = 0 ∧
        (twid H bm bp P' s)ᴴ = twid H bm bp P' s := fun s hs =>
    hat s hs s hs (hself s hs).1 (hself s hs).2
  have hC1 : ContDiffOn ℝ 1 (twid H bm bp P') (Icc 0 T) := by
    intro s₀ hs₀
    have hloc := local_rep hc hs₀
    have hH : ContDiffWithinAt ℝ 1 H (Icc 0 T) s₀ :=
      (contDiffOn_of_isC2 hT hc.isC2 s₀ hs₀).of_le (by norm_num)
    have hgood := (hloc.self_of_nhdsWithin hs₀).1
    have hDG : ContDiffAt ℝ 1 (fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)))) (H s₀) := by
      have h2 := contDiffOn_gc (ι := ι) (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)) 2
      have h3 := h2.fderiv_of_isOpen (m := 1) (isOpen_goodSet _ _) (by norm_num)
      exact h3.contDiffAt ((isOpen_goodSet _ _).mem_nhds hgood)
    have hlocal : ContDiffWithinAt ℝ 1 (fun s =>
        fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s) (P' s)) (Icc 0 T) s₀ :=
      (hDG.comp_contDiffWithinAt s₀ hH).clm_apply (hP'1 s₀ hs₀)
    have heq : ∀ s ∈ Icc 0 T,
        H s ∈ goodSet (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)) →
        P s = gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀)) (H s) →
        twid H bm bp P' s =
          fderiv ℝ (gc (ctr (bm s₀) (bp s₀)) (rad (bm s₀) (bp s₀))) (H s) (P' s) := by
      intro s hs hg hp
      have hA := hc.isHermitian s hs
      have hPs : P s = hermFun hA (ind (Icc (bm s) (bp s))) := by
        rw [hPdef, projAt, bandProjection_eq hA]
      obtain ⟨a1, a2, a3, -⟩ := htwid s hs
      obtain ⟨b1, b2, b3, -⟩ := hat s₀ hs₀ s hs hg hp
      rw [hPs] at a2 a3 b2 b3
      exact eq_of_offDiag hA (Icc (bm s) (bp s)) (bandGap_nonneg _ _ _) (gapFor_bandGap hA _ _)
        a2 a3 b2 b3 (a1.trans b1.symm)
    refine hlocal.congr_of_eventuallyEq ?_ (heq s₀ hs₀ hgood (hloc.self_of_nhdsWithin hs₀).2)
    filter_upwards [hloc, self_mem_nhdsWithin] with s h hs
    exact heq s hs h.1 h.2
  refine ⟨P', _, twid H bm bp P', derivWithin (twid H bm bp P') (Icc 0 T), hP2, ?_, hC1.continuousOn,
    hC1.continuousOn_derivWithin hu le_rfl, htwid⟩
  exact fun s hs => (hC1.differentiableOn (by simp) s hs).hasDerivWithinAt

end QCertBench.ADIABATIC
