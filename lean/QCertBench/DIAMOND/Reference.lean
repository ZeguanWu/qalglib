import QCertBench.DIAMOND.Tensor
import QCertBench.DIAMOND.Statement
import QCertBench.DENSITY.Basic

/-!
# DIAMOND: the reference system (TQI Lemma 3.45, Theorem 3.46)

* `exists_isometry_mul`, `exists_isometry_vec`, `outer_eq_conj`: Lemma 3.45's isometries. For
  `dim Z ≥ dim X`, every `x ∈ X ⊗ Z` is `(1 ⊗ U)u` with `U ∈ U(X, Z)` and `u ∈ X ⊗ X`. TQI takes
  `U` from a Schmidt decomposition; here it comes from the polar decomposition of the `Z × X`
  coefficient matrix (SVD's `exists_polar`), which is the same singular value decomposition;
* `traceNorm_outer_of_norm`, `traceNorm_ketbra`: `‖uv*‖₁ = 1` for unit vectors, `‖uu*‖₁ = ‖u‖²`;
* `traceNorm_tensorId_le_of_card_le`: the case `dim Z ≤ dim X` (an isometry `Z → X`);
* `traceNorm_tensorId_outer_le`, `traceNorm_tensorId_le`: the case `dim Z ≥ dim X` on rank-one
  inputs, then on all inputs through the singular value decomposition (Proposition 3.38);
* `reference`: the claim `Reference` (Theorem 3.46), and `maximum`, `unitSphere`.
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.FIDELITY
  QCertBench.SVD QCertBench.DENSITY
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## Lemma 3.45: the isometries -/

/-- For `card X ≤ card Z`, every `G ∈ L(X, Z)` is `UK` with an isometry `U ∈ U(X, Z)`: with an
embedding isometry `E`, the polar decomposition `GE* = S √(EG*GE*)` and `√(EPE*) = E√PE*` give
`G = (SE) √(G*G)`. -/
theorem exists_isometry_mul {Z : Type*} [Fintype Z] [DecidableEq Z] (G : Matrix Z X ℂ)
    (h : Fintype.card X ≤ Fintype.card Z) :
    ∃ U : Matrix Z X ℂ, Uᴴ * U = 1 ∧ ∃ K : Matrix X X ℂ, G = U * K := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  have hE := embedIso_isometry f
  set E := embedIso f
  obtain ⟨S, hS, hpolar⟩ := exists_polar (G * Eᴴ)
  have h1 : (G * Eᴴ)ᴴ * (G * Eᴴ) = E * (Gᴴ * G) * Eᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h2 : cfc Real.sqrt ((G * Eᴴ)ᴴ * (G * Eᴴ)) = E * cfc Real.sqrt (Gᴴ * G) * Eᴴ := by
    rw [h1, sqrt_isometry_conj hE (posSemidef_conjTranspose_mul_self G)]
  refine ⟨S * E, ?_, cfc Real.sqrt (Gᴴ * G), ?_⟩
  · rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Sᴴ S E, conjTranspose_mul_self_of_mem hS, Matrix.one_mul, hE]
  · calc G = G * Eᴴ * E := by rw [Matrix.mul_assoc, hE, Matrix.mul_one]
      _ = S * (E * cfc Real.sqrt (Gᴴ * G) * Eᴴ) * E := by rw [← h2, ← hpolar]
      _ = S * E * cfc Real.sqrt (Gᴴ * G) := by simp only [Matrix.mul_assoc, hE, Matrix.mul_one]

/-- **Lemma 3.45's isometry** for one vector: if `card X ≤ card Z`, then `x = (1_X ⊗ U)u` for an
isometry `U ∈ U(X, Z)` and some `u ∈ X ⊗ X`. -/
theorem exists_isometry_vec {Z : Type*} [Fintype Z] [DecidableEq Z] (x : EuclideanSpace ℂ (X × Z))
    (h : Fintype.card X ≤ Fintype.card Z) :
    ∃ U : Matrix Z X ℂ, Uᴴ * U = 1 ∧ ∃ u : EuclideanSpace ℂ (X × X),
      ∀ a z, x (a, z) = ∑ b, U z b * u (a, b) := by
  obtain ⟨U, hU, K, hK⟩ := exists_isometry_mul (Matrix.of fun z a => x (a, z)) h
  refine ⟨U, hU, WithLp.toLp 2 fun p => K p.2 p.1, fun a z => ?_⟩
  have := congrFun (congrFun hK z) a
  simp only [of_apply, mul_apply] at this
  simpa using this

omit [DecidableEq X] in
/-- If `x = (1 ⊗ U)u` and `y = (1 ⊗ V)v`, then `xy* = (1 ⊗ U)uv*(1 ⊗ V)*`. -/
theorem outer_eq_conj {Z : Type*} {x y : EuclideanSpace ℂ (X × Z)} {U V : Matrix Z X ℂ}
    {u v : EuclideanSpace ℂ (X × X)} (hx : ∀ a z, x (a, z) = ∑ b, U z b * u (a, b))
    (hy : ∀ a z, y (a, z) = ∑ b, V z b * v (a, b)) [DecidableEq X] :
    outer x y = ((1 : Matrix X X ℂ) ⊗ₖ U) * outer u v * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ := by
  ext ⟨a, z⟩ ⟨a', z'⟩
  rw [one_kronecker_mul_mul_apply]
  simp only [outer, of_apply, hx, hy, star_sum, star_mul', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring

/-- `‖vw*‖₁ = 1` for unit vectors `v`, `w`. -/
theorem traceNorm_outer_of_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {v w : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : traceNorm (outer v w) = 1 := by
  have h := traceNorm_eq_sum_of_outer (outer v w) (fun _ : Unit => (1 : ℝ)) (fun _ => v)
    (fun _ => w) (fun _ => zero_le_one) ⟨fun _ => hv, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    ⟨fun _ => hw, fun i j hij => absurd (Subsingleton.elim i j) hij⟩ (by simp)
  simpa using h

/-- `‖uu*‖₁ = ‖u‖²`. -/
theorem traceNorm_ketbra {ι : Type*} [Fintype ι] [DecidableEq ι] (u : EuclideanSpace ℂ ι) :
    traceNorm (ketbra u) = ‖u‖ ^ 2 := by
  rw [traceNorm_of_posSemidef (posSemidef_ketbra u), trace_ketbra, Complex.ofReal_re]

/-! ## Theorem 3.46 -/

/-- The case `dim Z ≤ dim X` of Theorem 3.46, for every input: with an isometry `W ∈ U(Z, X)`,
`M = (1 ⊗ W*)((1 ⊗ W)M(1 ⊗ W)*)(1 ⊗ W*)*`. -/
theorem traceNorm_tensorId_le_of_card_le (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) {Z : Type*}
    [Fintype Z] [DecidableEq Z] (h : Fintype.card Z ≤ Fintype.card X)
    (M : Matrix (X × Z) (X × Z) ℂ) :
    traceNorm (tensorId Φ Z M) ≤ diamondNorm Φ * traceNorm M := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  have hW := embedIso_isometry f
  set Wm := embedIso f
  set M'' := ((1 : Matrix X X ℂ) ⊗ₖ Wm) * M * ((1 : Matrix X X ℂ) ⊗ₖ Wm)ᴴ with hM''
  have hk : ((1 : Matrix X X ℂ) ⊗ₖ Wmᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ Wm) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hW, one_kronecker_one]
  have hk' : ((1 : Matrix X X ℂ) ⊗ₖ Wm)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ Wmᴴ)ᴴ = 1 := by
    rw [← conjTranspose_mul, hk, conjTranspose_one]
  have hM : M = ((1 : Matrix X X ℂ) ⊗ₖ Wmᴴ) * M'' * ((1 : Matrix X X ℂ) ⊗ₖ Wmᴴ)ᴴ := by
    rw [hM'']
    simp only [← Matrix.mul_assoc, hk, Matrix.one_mul]
    rw [Matrix.mul_assoc, hk', Matrix.mul_one]
  have hn : ‖(1 : Matrix Y Y ℂ) ⊗ₖ Wmᴴ‖ ≤ 1 := by
    rw [show (1 : Matrix Y Y ℂ) ⊗ₖ Wmᴴ = ((1 : Matrix Y Y ℂ) ⊗ₖ Wm)ᴴ by
      rw [conjTranspose_kronecker, conjTranspose_one], l2_opNorm_conjTranspose]
    exact norm_le_one_of_isometry (one_kronecker_isometry hW)
  rw [hM, tensorId_conj]
  calc traceNorm (((1 : Matrix Y Y ℂ) ⊗ₖ Wmᴴ) * tensorId Φ X M'' * ((1 : Matrix Y Y ℂ) ⊗ₖ Wmᴴ)ᴴ)
      ≤ ‖(1 : Matrix Y Y ℂ) ⊗ₖ Wmᴴ‖ * ‖(1 : Matrix Y Y ℂ) ⊗ₖ Wmᴴ‖ *
          traceNorm (tensorId Φ X M'') := traceNorm_mul_mul_le _ _ _
    _ ≤ 1 * 1 * traceNorm (tensorId Φ X M'') := by gcongr; exact traceNorm_nonneg _
    _ ≤ diamondNorm Φ * traceNorm M'' := by
        rw [one_mul, one_mul]
        exact traceNorm_apply_le (tensorId Φ X) M''
    _ = diamondNorm Φ * traceNorm (((1 : Matrix X X ℂ) ⊗ₖ Wmᴴ) * M'' *
          ((1 : Matrix X X ℂ) ⊗ₖ Wmᴴ)ᴴ) := by
        rw [← hM, hM'', traceNorm_isometry_mul_mul (one_kronecker_isometry hW)
          (one_kronecker_isometry hW)]

/-- The case `dim Z ≥ dim X` of Theorem 3.46 on a rank-one input, by Lemma 3.45: (3.263). -/
theorem traceNorm_tensorId_outer_le (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) {Z : Type*} [Fintype Z]
    [DecidableEq Z] (h : Fintype.card X ≤ Fintype.card Z) (x y : EuclideanSpace ℂ (X × Z)) :
    traceNorm (tensorId Φ Z (outer x y)) ≤ diamondNorm Φ * traceNorm (outer x y) := by
  obtain ⟨U, hU, u, hu⟩ := exists_isometry_vec x h
  obtain ⟨V, hV, v, hv⟩ := exists_isometry_vec y h
  rw [outer_eq_conj hu hv, tensorId_conj,
    traceNorm_isometry_mul_mul (one_kronecker_isometry (X := Y) hU)
      (one_kronecker_isometry (X := Y) hV),
    traceNorm_isometry_mul_mul (one_kronecker_isometry (X := X) hU)
      (one_kronecker_isometry (X := X) hV)]
  exact traceNorm_apply_le (tensorId Φ X) _

/-- `‖(Φ ⊗ 1_{L(Z)})(M)‖₁ ≤ |||Φ|||₁ ‖M‖₁` for every `Z` and `M`: Theorem 3.46, with Proposition
3.38's reduction to rank-one inputs through the singular value decomposition. -/
theorem traceNorm_tensorId_le (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) {Z : Type*} [Fintype Z]
    [DecidableEq Z] (M : Matrix (X × Z) (X × Z) ℂ) :
    traceNorm (tensorId Φ Z M) ≤ diamondNorm Φ * traceNorm M := by
  rcases le_total (Fintype.card X) (Fintype.card Z) with h | h
  · obtain ⟨k, σ, v, w, hσ, hv, hw, hM⟩ := exists_outer_pos M
    have hnorm : traceNorm M = ∑ j, σ j :=
      traceNorm_eq_sum_of_outer M σ v w (fun j => (hσ j).le) hv hw hM
    rw [hnorm, hM, map_sum]
    calc traceNorm (∑ j, tensorId Φ Z ((σ j : ℂ) • outer (v j) (w j)))
        ≤ ∑ j, traceNorm (tensorId Φ Z ((σ j : ℂ) • outer (v j) (w j))) := traceNorm_sum_le _ _
      _ ≤ ∑ j, diamondNorm Φ * σ j := Finset.sum_le_sum fun j _ => by
          rw [map_smul, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ j).le]
          have h1 := traceNorm_tensorId_outer_le Φ h (v j) (w j)
          rw [traceNorm_outer_of_norm (hv.1 j) (hw.1 j), mul_one] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (hσ j).le
          linarith [mul_comm (σ j) (diamondNorm Φ)]
      _ = diamondNorm Φ * ∑ j, σ j := by rw [Finset.mul_sum]
  · exact traceNorm_tensorId_le_of_card_le Φ h M

theorem diamondNorm_nonneg (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : 0 ≤ diamondNorm Φ :=
  inducedTraceNorm_nonneg _

/-- **TQI (3.265)**: `‖Φ ⊗ 1_{L(Z)}‖₁ ≤ |||Φ|||₁`. -/
theorem inducedTraceNorm_tensorId_le (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (Z : Type*) [Fintype Z]
    [DecidableEq Z] : inducedTraceNorm (tensorId Φ Z) ≤ diamondNorm Φ :=
  inducedTraceNorm_le (diamondNorm_nonneg Φ) (traceNorm_tensorId_le Φ)

/-- **TQI (3.269)–(3.270)**: equality when `dim Z ≥ dim X`. -/
theorem diamondNorm_le_inducedTraceNorm_tensorId (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    {Z : Type*} [Fintype Z] [DecidableEq Z] (h : Fintype.card X ≤ Fintype.card Z) :
    diamondNorm Φ ≤ inducedTraceNorm (tensorId Φ Z) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  have hE := embedIso_isometry f
  show inducedTraceNorm (tensorId Φ X) ≤ _
  refine inducedTraceNorm_le (inducedTraceNorm_nonneg _) fun M => ?_
  have e1 := traceNorm_isometry_mul_mul (one_kronecker_isometry (X := Y) hE)
    (one_kronecker_isometry (X := Y) hE) (tensorId Φ X M)
  have e2 := traceNorm_isometry_mul_mul (one_kronecker_isometry (X := X) hE)
    (one_kronecker_isometry (X := X) hE) M
  rw [← e1, ← tensorId_conj, ← e2]
  exact traceNorm_apply_le _ _

/-- **The claim `Reference`** (TQI Theorem 3.46). -/
theorem reference : Reference := fun _ _ _ _ _ _ _ _ _ Φ =>
  ⟨inducedTraceNorm_tensorId_le Φ _, fun h =>
    le_antisymm (inducedTraceNorm_tensorId_le Φ _) (diamondNorm_le_inducedTraceNorm_tensorId Φ h)⟩

/-- **The claim `Maximum`**. -/
theorem maximum : Maximum := fun X _ _ _ _ _ Φ =>
  ⟨isGreatest_inducedTraceNorm Φ, isGreatest_inducedTraceNorm (tensorId Φ X)⟩

/-- A matrix of trace norm `1` on a nonempty index: a pure state. -/
theorem exists_traceNorm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ M : Matrix ι ι ℂ, traceNorm M = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨ketbra (EuclideanSpace.single i 1), ?_⟩
  rw [traceNorm_ketbra, (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ι)).1 i]
  norm_num

/-- **The claim `UnitSphere`** (Cam18 (A2)): the maximum over `‖M‖₁ ≤ 1` is attained on the sphere,
by scaling a maximizer, or by any point of the sphere when the maximum is `0`. -/
theorem unitSphere : UnitSphere := by
  intro X Y _ _ _ _ _ Φ
  obtain ⟨⟨M₀, hM₀, hval0⟩, hub⟩ := isGreatest_inducedTraceNorm (tensorId Φ X)
  have hval : traceNorm (tensorId Φ X M₀) = diamondNorm Φ := hval0
  have hub' : ∀ M, traceNorm M ≤ 1 → traceNorm (tensorId Φ X M) ≤ diamondNorm Φ :=
    fun M hM => hub ⟨M, hM, rfl⟩
  refine ⟨?_, fun r ⟨M, hM, hr⟩ => hr ▸ hub' M hM.le⟩
  by_cases h0 : M₀ = 0
  · obtain ⟨M₁, hM₁⟩ := exists_traceNorm_eq_one (ι := X × X)
    refine ⟨M₁, hM₁, le_antisymm (hub' M₁ hM₁.le) ?_⟩
    have : diamondNorm Φ = 0 := by
      rw [← hval, h0, map_zero, traceNorm_zero]
    rw [this]
    exact traceNorm_nonneg _
  · set t := traceNorm M₀ with ht_def
    have ht : 0 < t := lt_of_le_of_ne (traceNorm_nonneg M₀)
      (Ne.symm fun h => h0 ((FIDELITY.traceNorm_eq_zero_iff M₀).1 h))
    have hnorm : ‖((t⁻¹ : ℝ) : ℂ)‖ = t⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    refine ⟨((t⁻¹ : ℝ) : ℂ) • M₀, ?_, ?_⟩
    · show traceNorm _ = 1
      rw [traceNorm_smul, hnorm, ← ht_def, inv_mul_cancel₀ ht.ne']
    · refine le_antisymm (hub' _ (by rw [traceNorm_smul, hnorm, ← ht_def,
        inv_mul_cancel₀ ht.ne'])) ?_
      show diamondNorm Φ ≤ traceNorm (tensorId Φ X (((t⁻¹ : ℝ) : ℂ) • M₀))
      rw [map_smul, traceNorm_smul, hnorm, hval]
      have h1 : 1 ≤ t⁻¹ := one_le_inv₀ ht |>.2 hM₀
      have h2 := diamondNorm_nonneg Φ
      nlinarith

end

end QCertBench.DIAMOND
