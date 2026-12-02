import QCertBench.JORDAN.Statement

/-!
# JORDAN: sanity checks for the statement

Everything here is proved; nothing here is part of the statement.

1. **The hypotheses are the block's "orthogonal projectors", and they can hold.** A continuous
   linear map is a star projection exactly when it is the orthogonal projection onto a subspace
   (`isStarProjection_iff`, Mathlib's `isStarProjection_iff_eq_starProjection`), so ROT2's
   `K.starProjection` satisfies the hypothesis (`starProjection_isStarProjection`). `0` is one, on
   every space. On the block's `ℂ^N`, a Hermitian idempotent matrix is one
   (`matrix_isStarProjection`, through Mathlib's star-algebra isomorphism `toEuclideanCLM`).
2. **The two-dimensional clause is satisfiable and needed.** In `ℂ²`, with `P = |e₀⟩⟨e₀|` and
   `Q = |h⟩⟨h|`, `h = (e₀ + e₁)/√2`, the single block `ℂ²` at angle `π/4` is a Jordan
   decomposition (`example_decomposition`), and no line is invariant under both, so every Jordan
   decomposition of this pair has a two-dimensional block (`example_needs_two_dim`).
3. **The angle clause is not trivial.** If `P ∘ Q = 0` (orthogonal ranges), no subspace is a
   two-dimensional block at an angle in `(0, π/2)` (`not_isAngleBlock_of_mul_eq_zero`); for
   `P = |e₀⟩⟨e₀|`, `Q = |e₁⟩⟨e₁|` in `ℂ²` the whole plane is not one (`orthogonal_lines`), so this
   pair needs two one-dimensional blocks. Degenerate angles go to one-dimensional blocks (R7).
-/

namespace QCertBench.JORDAN

open scoped InnerProductSpace

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The hypothesis `IsStarProjection P` says exactly that `P` is the orthogonal projection onto
some subspace. -/
theorem isStarProjection_iff (P : E →L[ℂ] E) :
    IsStarProjection P ↔
      ∃ (K : Submodule ℂ E) (_ : K.HasOrthogonalProjection), P = K.starProjection :=
  isStarProjection_iff_eq_starProjection

/-- ROT2's projections `K.starProjection` satisfy the hypothesis. -/
theorem starProjection_isStarProjection (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    IsStarProjection K.starProjection :=
  isStarProjection_starProjection

/-- The hypotheses hold together on every space, for `P = Q = 0`. -/
theorem zero_isStarProjection : IsStarProjection (0 : E →L[ℂ] E) :=
  IsStarProjection.zero (E →L[ℂ] E)

/-- If `P ∘ Q = 0`, no subspace is a block on which `P` and `Q` project onto lines at an angle in
`(0, π/2)`: the two lines would be orthogonal. -/
theorem not_isAngleBlock_of_mul_eq_zero {P Q : E →L[ℂ] E} (hP : IsStarProjection P)
    (hPQ : P * Q = 0) (V : Submodule ℂ E) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ¬ IsAngleBlock P Q V θ := by
  rintro ⟨v, w, hv, hw, hv1, hw1, hvw, hPQV⟩
  have hPv : P v = v := by
    rw [(hPQV v hv).1, inner_self_eq_norm_sq_to_K, hv1]
    simp
  have hQw : Q w = w := by
    rw [(hPQV w hw).2, inner_self_eq_norm_sq_to_K, hw1]
    simp
  have hsym := hP.isSelfAdjoint.isSymmetric
  have h0 : ⟪v, w⟫_ℂ = 0 := by
    calc ⟪v, w⟫_ℂ = ⟪P v, Q w⟫_ℂ := by rw [hPv, hQw]
      _ = ⟪v, P (Q w)⟫_ℂ := hsym v (Q w)
      _ = 0 := by
        rw [show P (Q w) = (P * Q) w from rfl, hPQ]
        simp
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [hvw] at h0
  exact hcos.ne' (by exact_mod_cast h0)

end General

section Matrix

/-- On the block's `ℂ^N`: a Hermitian idempotent matrix is an orthogonal projector of
`EuclideanSpace ℂ (Fin N)` in the sense of the statement. -/
theorem matrix_isStarProjection {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (h1 : A * A = A)
    (h2 : A.conjTranspose = A) :
    IsStarProjection (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) A) :=
  (⟨h1, by rwa [IsSelfAdjoint, Matrix.star_eq_conjTranspose]⟩ : IsStarProjection A).map
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ))

end Matrix

section Example

/-- The plane `ℂ²`. -/
local notation "C2" => EuclideanSpace ℂ (Fin 2)

/-- `|e₀⟩`. -/
def e0 : C2 := EuclideanSpace.single 0 1

/-- `|e₁⟩`. -/
def e1 : C2 := EuclideanSpace.single 1 1

/-- `|h⟩ = (|e₀⟩ + |e₁⟩)/√2`. -/
def hvec : C2 := ((Real.sqrt 2)⁻¹ : ℂ) • (e0 + e1)

/-- `P = |e₀⟩⟨e₀|`. -/
def P0 : C2 →L[ℂ] C2 := InnerProductSpace.rankOne ℂ e0 e0

/-- `Q = |h⟩⟨h|`. -/
def Qh : C2 →L[ℂ] C2 := InnerProductSpace.rankOne ℂ hvec hvec

/-- `Q' = |e₁⟩⟨e₁|`. -/
def Q1 : C2 →L[ℂ] C2 := InnerProductSpace.rankOne ℂ e1 e1

theorem e0_apply (j : Fin 2) : e0 j = if j = 0 then 1 else 0 := by
  fin_cases j <;> simp [e0]

theorem e1_apply (j : Fin 2) : e1 j = if j = 1 then 1 else 0 := by
  fin_cases j <;> simp [e1]

theorem sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem hvec_apply (j : Fin 2) : hvec j = ((Real.sqrt 2)⁻¹ : ℂ) := by
  fin_cases j <;> simp [hvec, e0, e1]

theorem inner_e0 (u : C2) : ⟪e0, u⟫_ℂ = u 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

theorem inner_e1 (u : C2) : ⟪e1, u⟫_ℂ = u 1 := by
  simp [e1, EuclideanSpace.inner_single_left]

theorem inner_hvec (u : C2) : ⟪hvec, u⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) * (u 0 + u 1) := by
  rw [hvec, inner_smul_left, inner_add_left, inner_e0, inner_e1]
  simp [Complex.conj_ofReal]

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

theorem norm_hvec : ‖hvec‖ = 1 := by
  have h2 : ⟪hvec, hvec⟫_ℂ = 1 := by
    rw [inner_hvec, hvec_apply, hvec_apply, ← two_mul, ← mul_assoc, mul_right_comm,
      sqrt2_inv_sq]
    norm_num
  have h4 : ‖hvec‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2]
    simp
  nlinarith [norm_nonneg hvec]

theorem P0_isStarProjection : IsStarProjection P0 :=
  InnerProductSpace.isStarProjection_rankOne_self norm_e0

theorem Qh_isStarProjection : IsStarProjection Qh :=
  InnerProductSpace.isStarProjection_rankOne_self norm_hvec

theorem Q1_isStarProjection : IsStarProjection Q1 :=
  InnerProductSpace.isStarProjection_rankOne_self norm_e1

theorem finrank_top_C2 : Module.finrank ℂ (⊤ : Submodule ℂ C2) = 2 := by
  rw [finrank_top, finrank_euclideanSpace_fin]

/-- In `ℂ²`, `P = |e₀⟩⟨e₀|` and `Q = |h⟩⟨h|` project onto lines at angle `π/4` on the whole plane. -/
theorem example_isAngleBlock : IsAngleBlock P0 Qh ⊤ (Real.pi / 4) := by
  refine ⟨e0, hvec, Submodule.mem_top, Submodule.mem_top, norm_e0, norm_hvec, ?_, ?_⟩
  · rw [inner_e0, hvec_apply, Real.cos_pi_div_four]
    have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      field_simp
      linarith
    rw [← this, Complex.ofReal_inv]
  · intro x _
    exact ⟨rfl, rfl⟩

/-- The single block `ℂ²` at angle `π/4` is a Jordan decomposition of `P = |e₀⟩⟨e₀|`,
`Q = |h⟩⟨h|`: the two-dimensional clause can hold. -/
theorem example_decomposition :
    IsJordanDecomposition P0 Qh (fun _ : Fin 1 => (⊤ : Submodule ℂ C2)) := by
  refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, iSup_const, fun _ => ?_⟩
  refine ⟨fun x _ => Submodule.mem_top, fun x _ => Submodule.mem_top, Or.inr ⟨finrank_top_C2, ?_⟩⟩
  refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, example_isAngleBlock⟩

theorem C2_ext_zero {u : C2} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext j
  fin_cases j <;> simp [h0, h1]

/-- No line of `ℂ²` is invariant under both `P = |e₀⟩⟨e₀|` and `Q = |h⟩⟨h|`. -/
theorem example_no_common_line (u : C2) (hu : u ≠ 0) (hP : P0 u ∈ ℂ ∙ u)
    (hQ : Qh u ∈ ℂ ∙ u) : False := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hP
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hQ
  have hP' : ∀ j, a * u j = u 0 * e0 j := by
    intro j
    have := congrArg (fun z : C2 => z j) ha
    simpa [P0, inner_e0] using this
  have hQ' : ∀ j, b * u j = ((Real.sqrt 2)⁻¹ : ℂ) * (u 0 + u 1) * ((Real.sqrt 2)⁻¹ : ℂ) := by
    intro j
    have := congrArg (fun z : C2 => z j) hb
    simpa [Qh, inner_hvec, hvec_apply] using this
  have hPa0 : a * u 0 = u 0 := by simpa [e0_apply] using hP' 0
  have hPa1 : a * u 1 = 0 := by simpa [e0_apply] using hP' 1
  have hQb0 := hQ' 0
  have hQb1 := hQ' 1
  have hhalf : ((Real.sqrt 2)⁻¹ : ℂ) * (u 0 + u 1) * ((Real.sqrt 2)⁻¹ : ℂ) = (u 0 + u 1) / 2 := by
    rw [mul_comm, ← mul_assoc, sqrt2_inv_sq]
    ring
  rw [hhalf] at hQb0 hQb1
  by_cases h1 : u 1 = 0
  · -- then `(u 0)/2 = b · 0 = 0`
    rw [h1, mul_zero, add_zero] at hQb1
    have h0 : u 0 = 0 := by linear_combination -2 * hQb1
    exact hu (C2_ext_zero h0 h1)
  · -- then `a = 0`, so `u 0 = 0`, and `(u 1)/2 = b · u 0 = 0`
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp hPa1 with h | h
      · exact h
      · exact absurd h h1
    have h0 : u 0 = 0 := by rw [ha0, zero_mul] at hPa0; exact hPa0.symm
    rw [h0, mul_zero, zero_add] at hQb0
    exact h1 (by linear_combination -2 * hQb0)

/-- Every Jordan decomposition of `P = |e₀⟩⟨e₀|`, `Q = |h⟩⟨h|` has a two-dimensional block. -/
theorem example_needs_two_dim {n : ℕ} (V : Fin n → Submodule ℂ C2)
    (hV : IsJordanDecomposition P0 Qh V) :
    ∃ i, Module.finrank ℂ (V i) = 2 ∧
      ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), IsAngleBlock P0 Qh (V i) θ := by
  obtain ⟨-, hsup, hblock⟩ := hV
  have hn : n ≠ 0 := by
    rintro rfl
    have : (⊤ : Submodule ℂ C2) = ⊥ := by rw [← hsup]; exact iSup_of_empty _
    have h1 := congrArg (fun K : Submodule ℂ C2 => Module.finrank ℂ K) this
    simp only [finrank_top_C2, finrank_bot] at h1
    exact absurd h1 (by norm_num)
  refine ⟨⟨0, Nat.pos_of_ne_zero hn⟩, ?_⟩
  obtain ⟨hPinv, hQinv, hdim⟩ := hblock ⟨0, Nat.pos_of_ne_zero hn⟩
  rcases hdim with h1 | h2
  · exfalso
    obtain ⟨v, hv0, hspan⟩ := finrank_eq_one_iff'.mp h1
    have hmem : ∀ y ∈ V ⟨0, Nat.pos_of_ne_zero hn⟩, y ∈ ℂ ∙ (v : C2) := by
      intro y hy
      obtain ⟨c, hc⟩ := hspan ⟨y, hy⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by simpa using congrArg Subtype.val hc⟩
    refine example_no_common_line (v : C2) ?_ (hmem _ (hPinv _ v.2)) (hmem _ (hQinv _ v.2))
    exact fun h => hv0 (Subtype.ext h)
  · exact h2

/-- `P = |e₀⟩⟨e₀|` and `Q = |e₁⟩⟨e₁|` project onto orthogonal lines; the plane `ℂ²` is not a
two-dimensional block for them at any angle in `(0, π/2)`. -/
theorem orthogonal_lines {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ¬ IsAngleBlock P0 Q1 ⊤ θ := by
  refine not_isAngleBlock_of_mul_eq_zero P0_isStarProjection ?_ ⊤ hθ
  ext x j
  simp [P0, Q1, inner_e0, e1_apply]

end Example

end

end QCertBench.JORDAN
