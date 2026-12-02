import QCertBench.QSVT.Main

/-!
# SVROBUST: the enlarged space

The proof of GSLW Lemma 22 works on `ℂ^{4(d+d̃)}`, four blocks of `ℂ^{d+d̃}`, with `A` in the top-left
block and `Π`, `Π̃` projecting onto the first `d`, `d̃` coordinates. Here the four blocks are four copies
of `E`: `F E = PiLp 2 (fun _ : Fin 4 => E)`. `E` is the first block through `emb` (`ι`), and
`lift T = ι T ι†` carries operators, projectors and singular value decompositions there, with the
same norm and the same `f^{(SV)}`.
-/

namespace QCertBench.SVROBUST

open scoped InnerProductSpace
open QCertBench.QSVT

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable (E) in
/-- Four copies of `E` with the `ℓ²` inner product: GSLW's `ℂ^{4(d+d̃)}`, block by block. -/
abbrev F := PiLp 2 (fun _ : Fin 4 => E)

/-- The operator on `F E` whose block `i` is `g i` of the four blocks. -/
def blk (g : Fin 4 → (Fin 4 → E) →ₗ[ℂ] E) : F E →L[ℂ] F E :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (Fin 4 → E)).symm.toLinearMap ∘ₗ LinearMap.pi g ∘ₗ
      (WithLp.linearEquiv 2 ℂ (Fin 4 → E)).toLinearMap)

theorem blk_apply (g : Fin 4 → (Fin 4 → E) →ₗ[ℂ] E) (v : F E) (i : Fin 4) :
    blk g v i = g i v.ofLp := rfl

/-- `ι`: `E` as the first block of `F E`. -/
def emb : E →L[ℂ] F E :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (Fin 4 → E)).symm.toLinearMap ∘ₗ
      LinearMap.single ℂ (fun _ : Fin 4 => E) 0)

theorem emb_apply (x : E) (i : Fin 4) : emb x i = (Pi.single (0 : Fin 4) x : Fin 4 → E) i := rfl

/-- `ι†`: the first block. -/
def pr : F E →L[ℂ] E := PiLp.proj 2 (fun _ : Fin 4 => E) 0

theorem pr_apply (v : F E) : pr v = v 0 := rfl

theorem pr_emb (x : E) : pr (emb x) = x := by
  simp [pr_apply, emb_apply]

theorem inner_emb_left (x : E) (v : F E) : ⟪emb x, v⟫_ℂ = ⟪x, pr v⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, emb_apply, pr_apply]

theorem inner_emb_right (v : F E) (x : E) : ⟪v, emb x⟫_ℂ = ⟪pr v, x⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, emb_apply, pr_apply]

theorem inner_emb_emb (x y : E) : ⟪emb x, emb y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_emb_left, pr_emb]

theorem norm_emb (x : E) : ‖emb x‖ = ‖x‖ := by
  have h := inner_emb_emb x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖emb x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

theorem norm_pr_apply_le (v : F E) : ‖pr v‖ ≤ ‖v‖ := by
  rw [pr_apply]
  exact PiLp.norm_apply_le v 0

/-! ### Lifted operators -/

/-- `ι T ι†`: `T` on the first block, `0` on the others. -/
def lift (T : E →L[ℂ] E) : F E →L[ℂ] F E := emb.comp (T.comp pr)

theorem lift_apply (T : E →L[ℂ] E) (v : F E) : lift T v = emb (T (pr v)) := rfl

theorem lift_emb (T : E →L[ℂ] E) (x : E) : lift T (emb x) = emb (T x) := by
  rw [lift_apply, pr_emb]

theorem lift_mul (S T : E →L[ℂ] E) : lift S * lift T = lift (S * T) := by
  ext v : 1
  show lift S (lift T v) = lift (S * T) v
  rw [lift_apply, lift_apply, lift_apply, pr_emb]
  rfl

theorem lift_sub (S T : E →L[ℂ] E) : lift (S - T) = lift S - lift T := by
  ext v : 1
  simp only [lift_apply, _root_.sub_apply, map_sub]

theorem lift_smul (c : ℂ) (T : E →L[ℂ] E) : lift (c • T) = c • lift T := by
  ext v : 1
  simp only [lift_apply, _root_.smul_apply, map_smul]

theorem lift_sum {ι : Type*} (s : Finset ι) (T : ι → E →L[ℂ] E) :
    lift (∑ i ∈ s, T i) = ∑ i ∈ s, lift (T i) := by
  ext v : 1
  simp only [lift_apply, _root_.sum_apply, map_sum]

/-- `‖ι T ι†‖ = ‖T‖`. -/
theorem norm_lift (T : E →L[ℂ] E) : ‖lift T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [lift_apply, norm_emb]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_pr_apply_le v) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (lift T).le_opNorm (emb x)
    rwa [lift_emb, norm_emb, norm_emb] at h

theorem star_lift (T : E →L[ℂ] E) : star (lift T) = lift (star T) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  rw [lift_apply, lift_apply, inner_emb_left, inner_emb_right, inner_star_left]

theorem isStarProjection_lift {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    IsStarProjection (lift P) := by
  rw [isStarProjection_iff] at hP ⊢
  refine ⟨?_, ?_⟩
  · show lift P * lift P = lift P
    rw [lift_mul, hP.1.eq]
  · show star (lift P) = lift P
    rw [star_lift, hP.2.star_eq]

/-- The range of `ι P ι†` is `ι` of the range of `P`. -/
theorem range_lift (P : E →L[ℂ] E) :
    LinearMap.range (lift P : F E →ₗ[ℂ] F E) =
      (LinearMap.range (P : E →ₗ[ℂ] E)).map ((emb : E →L[ℂ] F E) : E →ₗ[ℂ] F E) := by
  ext v
  simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨P (pr w), ⟨pr w, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨emb z, lift_emb P z⟩

/-! ### Decompositions and `f^{(SV)}` on the first block -/

theorem rankOne_emb (a b : E) :
    InnerProductSpace.rankOne ℂ (emb a) (emb b) = lift (InnerProductSpace.rankOne ℂ a b) := by
  ext v : 1
  simp only [InnerProductSpace.rankOne_apply, lift_apply, inner_emb_left, map_smul]

variable {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}

theorem svOdd_emb (f : ℝ → ℂ) :
    svOdd f d dt ς (fun i => emb (ψ i)) (fun i => emb (ψt i)) = lift (svOdd f d dt ς ψ ψt) := by
  simp only [svOdd, lift_sum, lift_smul, rankOne_emb]

theorem svEven_emb (f : ℝ → ℂ) :
    svEven f d ς (fun i => emb (ψ i)) = lift (svEven f d ς ψ) := by
  simp only [svEven, lift_sum, lift_smul, rankOne_emb]

theorem orthonormal_emb {m : ℕ} {φ : ℕ → E} (h : Orthonormal ℂ (fun i : Fin m => φ i)) :
    Orthonormal ℂ (fun i : Fin m => emb (φ i)) := by
  rw [orthonormal_iff_ite] at h ⊢
  intro i j
  rw [inner_emb_emb]
  exact h i j

theorem span_emb {m : ℕ} {φ : ℕ → E} {P : E →L[ℂ] E}
    (h : Submodule.span ℂ (Set.range fun i : Fin m => φ i) = LinearMap.range (P : E →ₗ[ℂ] E)) :
    Submodule.span ℂ (Set.range fun i : Fin m => emb (φ i)) =
      LinearMap.range (lift P : F E →ₗ[ℂ] F E) := by
  have hr : (Set.range fun i : Fin m => emb (φ i)) =
      ((emb : E →L[ℂ] F E) : E →ₗ[ℂ] F E) '' Set.range fun i : Fin m => φ i := by
    rw [← Set.range_comp]
    rfl
  rw [hr, Submodule.span_image, h, range_lift]

/-- A decomposition of `A` gives one of `ι A ι†` between `img ιΠι†` and `img ιΠ̃ι†`, with the same
values and the vectors `ιψ_i`, `ιψ̃_i`. -/
theorem isSVD_lift {Pi Pit A : E →L[ℂ] E} (h : IsSVD Pi Pit A d dt ς ψ ψt) :
    IsSVD (lift Pi) (lift Pit) (lift A) d dt ς (fun i => emb (ψ i)) (fun i => emb (ψt i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨orthonormal_emb h1, span_emb h2, orthonormal_emb h3, span_emb h4, h5, h6, h7, ?_⟩
  rw [h8, lift_sum]
  simp only [lift_smul, rankOne_emb]

/-- A decomposition of `A` gives one of `rA` for `r ≥ 0`, with values `rς_i`. -/
theorem isSVD_smul {Pi Pit A : E →L[ℂ] E} (h : IsSVD Pi Pit A d dt ς ψ ψt) {r : ℝ} (hr : 0 ≤ r) :
    IsSVD Pi Pit ((r : ℂ) • A) d dt (fun i => r * ς i) ψ ψt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, fun i => mul_nonneg hr (h5 i), fun i j hij => ?_, fun i hi => ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (h6 hij) hr
  · simp [h7 i hi]
  · rw [h8, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, Complex.ofReal_mul]

/-- A decomposition of `A` makes `A` a map `img Π → img Π̃`: `Π̃AΠ = A`. -/
theorem isSVD_compress {Pi Pit A : E →L[ℂ] E} (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (h : IsSVD Pi Pit A d dt ς ψ ψt) : Pit * A * Pi = A := by
  ext x : 1
  show Pit (A (Pi x)) = A x
  rw [h.A_apply, h.A_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i < d := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)
  have hidt : i < dt := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)
  rw [map_smul, map_smul, h.fixT hPt hidt, ← proj_inner hP, h.fix hP hid]

end

end QCertBench.SVROBUST
