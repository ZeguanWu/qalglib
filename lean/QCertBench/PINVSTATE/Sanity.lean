import QCertBench.PINVSTATE.Defs
import QCertBench.SVD.Sanity
import QCertBench.QLSP.Model

/-!
# PINVSTATE: sanity checks (not claims of the item)

These lemmas check that the frozen definitions of `QCertBench.PINVSTATE.Defs` mean what CGJ
(arXiv:1804.01973v2) p. 12 and Corollary 31 (p. 37) say. They are not claims of the item, which
claims no theorem.
* **`pinv` is the Moore–Penrose inverse.** `isPenrose_pinv` gives Penrose's four equations for
  every `m × n` matrix, so `AA⁺A = A` in particular. They determine the matrix
  (`IsPenrose.unique`).
* **CGJ's formula does not depend on the decomposition.** `pinv_eq_of_decomp`: every
  decomposition `A = ∑_i σ_i |u_i⟩⟨v_i|` with real `σ_i` and orthonormal families gives
  `A⁺ = ∑_i σ_i⁻¹ |v_i⟩⟨u_i|`. This covers item SVD's form `σ_i ≥ 0`, where a term with
  `σ_i = 0` contributes `0` (Lean's `0⁻¹ = 0`).
* **The projectors.** `AA⁺ = Π_col(A)` (`mul_pinv_eq_colProj`) and `A⁺A = Π_col(A†)`; so
  `H⁺H = Π_col(H)` for Hermitian `H` (`pinv_mul_eq_colProj`). `col(A)` is the range of `A`
  (`colSpace_eq_range`).
* **The invertible case agrees with item QLSP.** `H⁺ = H⁻¹` for invertible `H` (`pinv_eq_inv`).
  Then `pinvState` is QLSP's `solState` (`pinvState_eq_solState`), and QLSP's spectrum condition
  with `κ ≥ 2` gives `IsPinvMatrix` (`isPinvMatrix_of_isQLSPMatrix`). A unit vector in `col(H)`
  meets `ColOverlap 1` (`colOverlap_one_of_mem`).
* **The target is a unit vector** when `Π_col(A)|ψ⟩ ≠ 0` (`norm_pinvState`).
* **The hypotheses hold together, with a kernel** (`hyps_hold`).
  - `H₀ = diag(0, 1)` satisfies `IsPinvMatrix κ` for every `κ ≥ 2`, and `H₀|0⟩ = 0`.
  - For every `γ ∈ (0, 1]`, `ψ_γ = √(1 − γ)|0⟩ + √γ|1⟩` is a unit vector with
    `‖Π_col(H₀)ψ_γ‖ = √γ`, so `ColOverlap γ` holds, and for `γ < 1` it is not in `col(H₀)`.
  - The target is `H₀⁺ψ_γ/‖H₀⁺ψ_γ‖ = |1⟩`. This is the example of issue PINVSTATE-1, at
    `γ = 1/2`.
-/

namespace QCertBench.PINVSTATE

open Matrix
open scoped InnerProductSpace

section Family

variable {m n o ι : Type*} [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n]
  [DecidableEq o] [Fintype ι] [DecidableEq ι]

omit [Fintype m] [DecidableEq m] [DecidableEq n] [DecidableEq o] in
/-- Products over a shared orthonormal family:
`(∑_i a_i |x_i⟩⟨y_i|)(∑_j b_j |y_j⟩⟨z_j|) = ∑_i a_i b_i |x_i⟩⟨z_i|`. -/
lemma sum_outer_mul_sum_outer (a b : ι → ℂ) (x : ι → EuclideanSpace ℂ m)
    {y : ι → EuclideanSpace ℂ n} (hy : Orthonormal ℂ y) (z : ι → EuclideanSpace ℂ o) :
    (∑ i, a i • SVD.outer (x i) (y i)) * (∑ j, b j • SVD.outer (y j) (z j)) =
      ∑ i, (a i * b i) • SVD.outer (x i) (z i) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, SVD.outer_mul_outer, orthonormal_iff_ite.1 hy i i,
      ite_eq_left rfl, one_smul, smul_smul]
  · intro j _ hj
    rw [Matrix.smul_mul, Matrix.mul_smul, SVD.outer_mul_outer, orthonormal_iff_ite.1 hy i j,
      ite_eq_right (Ne.symm hj), zero_smul, smul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [Fintype m] [DecidableEq m] in
/-- `(∑_j c_j |x_j⟩⟨y_j|) |y_i⟩ = c_i |x_i⟩` for an orthonormal family `{y_j}`. -/
lemma toEuclideanLin_sum_outer_apply (c : ι → ℂ) (x : ι → EuclideanSpace ℂ m)
    {y : ι → EuclideanSpace ℂ n} (hy : Orthonormal ℂ y) (i : ι) :
    toEuclideanLin (∑ j, c j • SVD.outer (x j) (y j)) (y i) = c i • x i := by
  rw [SVD.toEuclideanLin_sum_outer]
  simp [orthonormal_iff_ite.1 hy]

/-- Penrose's four equations: `ABA = A`, `BAB = B`, `(AB)† = AB`, `(BA)† = BA`. -/
def IsPenrose (A : Matrix m n ℂ) (B : Matrix n m ℂ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ (A * B)ᴴ = A * B ∧ (B * A)ᴴ = B * A

omit [DecidableEq m] [DecidableEq n] in
/-- Penrose's equations determine the pseudoinverse. -/
lemma IsPenrose.unique {A : Matrix m n ℂ} {B C : Matrix n m ℂ} (hB : IsPenrose A B)
    (hC : IsPenrose A C) : B = C := by
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  obtain ⟨hC1, hC2, hC3, hC4⟩ := hC
  have key1 : B = B * A * C := by
    calc B = B * (A * B)ᴴ := by rw [hB3, ← Matrix.mul_assoc, hB2]
    _ = B * Bᴴ * (A * C * A)ᴴ := by rw [hC1]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = B * (A * B)ᴴ * (A * C)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = B * A * C := by rw [hB3, hC3, ← Matrix.mul_assoc B A B, hB2, Matrix.mul_assoc]
  have key2 : C = B * A * C := by
    calc C = (C * A)ᴴ * C := by rw [hC4, hC2]
    _ = (A * B * A)ᴴ * Cᴴ * C := by rw [hB1, conjTranspose_mul]
    _ = (B * A)ᴴ * (C * A)ᴴ * C := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = B * A * C := by rw [hB4, hC4, Matrix.mul_assoc (B * A) (C * A) C, hC2]
  exact key1.trans key2.symm

private lemma mul_inv_mul_self' (x : ℂ) : x * x⁻¹ * x = x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [mul_inv_cancel₀ h, one_mul]

private lemma inv_mul_inv_self' (x : ℂ) : x⁻¹ * x * x⁻¹ = x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [inv_mul_cancel₀ h, one_mul]

omit [DecidableEq m] [DecidableEq n] in
/-- CGJ's formula satisfies Penrose's equations for every decomposition
`∑_i σ_i |u_i⟩⟨v_i|` with real `σ_i` and orthonormal families. -/
lemma isPenrose_sum (σ : ι → ℝ) {u : ι → EuclideanSpace ℂ m} {v : ι → EuclideanSpace ℂ n}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    IsPenrose (∑ i, (σ i : ℂ) • SVD.outer (u i) (v i))
      (∑ i, ((σ i : ℂ))⁻¹ • SVD.outer (v i) (u i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_outer_mul_sum_outer _ _ u hv u, sum_outer_mul_sum_outer _ _ u hu v]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_inv_mul_self']
  · rw [sum_outer_mul_sum_outer _ _ v hu v, sum_outer_mul_sum_outer _ _ v hv u]
    exact Finset.sum_congr rfl fun i _ => by rw [inv_mul_inv_self']
  · rw [sum_outer_mul_sum_outer _ _ u hv u]
    simp [conjTranspose_sum, conjTranspose_smul, SVD.conjTranspose_outer]
  · rw [sum_outer_mul_sum_outer _ _ v hu v]
    simp [conjTranspose_sum, conjTranspose_smul, SVD.conjTranspose_outer]

omit [Fintype m] [DecidableEq m] in
/-- `col(A)`, the span of the columns of `A`, is the range of `A`. -/
lemma colSpace_eq_range (A : Matrix m n ℂ) :
    colSpace A = LinearMap.range (toEuclideanLin A) := by
  have hcol : ∀ x : EuclideanSpace ℂ n,
      toEuclideanLin A x = ∑ j, x j • (WithLp.toLp 2 (Aᵀ j) : EuclideanSpace ℂ m) := by
    intro x
    apply WithLp.ofLp_injective 2
    ext i
    simp [mulVec, dotProduct, mul_comm]
  apply le_antisymm
  · rw [colSpace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨EuclideanSpace.single j 1, ?_⟩
    rw [hcol]
    simp [PiLp.single_apply]
  · rintro _ ⟨x, rfl⟩
    rw [hcol]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

omit [Fintype n] [DecidableEq n] in
/-- `Π_col(A)` acts as the orthogonal projection onto `col(A)`. -/
lemma toEuclideanLin_colProj (A : Matrix m n ℂ) (x : EuclideanSpace ℂ m) :
    toEuclideanLin (colProj A) x = (colSpace A).starProjection x := by
  simp [colProj]

/-- For `B = ∑_i c_i |x_i⟩⟨y_i|` with `c_i ≠ 0` and orthonormal families,
`Π_col(B) = ∑_i |x_i⟩⟨x_i|`. -/
lemma colProj_eq_of_decomp (B : Matrix m n ℂ) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    {x : ι → EuclideanSpace ℂ m} {y : ι → EuclideanSpace ℂ n} (hx : Orthonormal ℂ x)
    (hy : Orthonormal ℂ y) (hB : B = ∑ i, c i • SVD.outer (x i) (y i)) :
    colProj B = ∑ i, SVD.outer (x i) (x i) := by
  subst hB
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun z => ?_
  have hP : toEuclideanLin (∑ i, SVD.outer (x i) (x i)) z = ∑ i, ⟪x i, z⟫_ℂ • x i := by
    simp only [map_sum, LinearMap.sum_apply, SVD.toEuclideanLin_outer]
  rw [toEuclideanLin_colProj, hP]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [colSpace_eq_range]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨(c i)⁻¹ • y i, ?_⟩
    rw [map_smul, toEuclideanLin_sum_outer_apply c x hy i, smul_smul, inv_mul_cancel₀ (hc i),
      one_smul]
  · intro w hw
    rw [colSpace_eq_range] at hw
    obtain ⟨t, rfl⟩ := hw
    rw [SVD.toEuclideanLin_sum_outer, inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : ∑ i, ⟪⟪x i, z⟫_ℂ • x i, x j⟫_ℂ = ⟪z, x j⟫_ℂ := by
      simp [orthonormal_iff_ite.1 hx]
    rw [inner_smul_right, inner_sub_left, sum_inner, h, sub_self, mul_zero]

end Family

section Pinv

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Penrose's equations for `A⁺`**, for every `m × n` matrix (rectangular included):
`AA⁺A = A`, `A⁺AA⁺ = A⁺`, and `AA⁺`, `A⁺A` are Hermitian. -/
theorem isPenrose_pinv (A : Matrix m n ℂ) : IsPenrose A (pinv A) := by
  have h := isPenrose_sum (SVDecomp.some A).σ (SVDecomp.some A).orthonormal_u
    (SVDecomp.some A).orthonormal_v
  rw [← (SVDecomp.some A).eq_sum] at h
  exact h

/-- `HH⁺H = H` (Penrose's first equation), for every matrix. -/
theorem mul_pinv_mul (A : Matrix m n ℂ) : A * pinv A * A = A :=
  (isPenrose_pinv A).1

/-- **CGJ's formula for any decomposition** (p. 12): if `A = ∑_i σ_i |u_i⟩⟨v_i|` with real `σ_i`
and orthonormal `{u_i}`, `{v_i}`, then `A⁺ = ∑_i σ_i⁻¹ |v_i⟩⟨u_i|`. -/
theorem pinv_eq_of_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix m n ℂ)
    (σ : ι → ℝ) {u : ι → EuclideanSpace ℂ m} {v : ι → EuclideanSpace ℂ n}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hA : A = ∑ i, (σ i : ℂ) • SVD.outer (u i) (v i)) :
    pinv A = ∑ i, ((σ i : ℂ))⁻¹ • SVD.outer (v i) (u i) := by
  refine (isPenrose_pinv A).unique ?_
  subst hA
  exact isPenrose_sum σ hu hv

omit [DecidableEq m] [DecidableEq n] in
/-- The decomposition's singular values are nonzero as complex numbers. -/
lemma SVDecomp.σ_ne_zero {A : Matrix m n ℂ} (d : SVDecomp A) (i : Fin d.k) :
    ((d.σ i : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (d.σ_pos i).ne'

omit [DecidableEq m] [DecidableEq n] in
/-- `AA⁺ = ∑_i |u_i⟩⟨u_i|` for the decomposition used by `pinv`. -/
lemma SVDecomp.mul_pinvOf {A : Matrix m n ℂ} (d : SVDecomp A) :
    A * d.pinvOf = ∑ i, SVD.outer (d.u i) (d.u i) := by
  have h := sum_outer_mul_sum_outer (fun i => (d.σ i : ℂ)) (fun i => ((d.σ i : ℂ))⁻¹) d.u
    d.orthonormal_v d.u
  rw [← d.eq_sum] at h
  rw [SVDecomp.pinvOf, h]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_inv_cancel₀ (d.σ_ne_zero i), one_smul]

omit [DecidableEq m] [DecidableEq n] in
/-- `A⁺A = ∑_i |v_i⟩⟨v_i|` for the decomposition used by `pinv`. -/
lemma SVDecomp.pinvOf_mul {A : Matrix m n ℂ} (d : SVDecomp A) :
    d.pinvOf * A = ∑ i, SVD.outer (d.v i) (d.v i) := by
  have h := sum_outer_mul_sum_outer (fun i => ((d.σ i : ℂ))⁻¹) (fun i => (d.σ i : ℂ)) d.v
    d.orthonormal_u d.v
  rw [← d.eq_sum] at h
  rw [SVDecomp.pinvOf, h]
  exact Finset.sum_congr rfl fun i _ => by rw [inv_mul_cancel₀ (d.σ_ne_zero i), one_smul]

omit [DecidableEq m] [DecidableEq n] in
/-- `A† = ∑_i σ_i |v_i⟩⟨u_i|`. -/
lemma SVDecomp.conjTranspose_eq {A : Matrix m n ℂ} (d : SVDecomp A) :
    Aᴴ = ∑ i, (d.σ i : ℂ) • SVD.outer (d.v i) (d.u i) := by
  conv_lhs => rw [d.eq_sum]
  simp [conjTranspose_sum, conjTranspose_smul, SVD.conjTranspose_outer]

/-- **`AA⁺ = Π_col(A)`**, for every matrix. -/
theorem mul_pinv_eq_colProj (A : Matrix m n ℂ) : A * pinv A = colProj A := by
  rw [colProj_eq_of_decomp A _ (SVDecomp.some A).σ_ne_zero (SVDecomp.some A).orthonormal_u
    (SVDecomp.some A).orthonormal_v (SVDecomp.some A).eq_sum]
  exact (SVDecomp.some A).mul_pinvOf

/-- **`A⁺A = Π_col(A†)`**, the projector onto the range of `A†`, for every matrix. (Over `ℂ` this is
not CGJ's `row(A)`, the span of the unconjugated rows; Astra's review N4.) -/
theorem pinv_mul_eq_colProj_conjTranspose (A : Matrix m n ℂ) : pinv A * A = colProj Aᴴ := by
  rw [colProj_eq_of_decomp Aᴴ _ (SVDecomp.some A).σ_ne_zero (SVDecomp.some A).orthonormal_v
    (SVDecomp.some A).orthonormal_u (SVDecomp.some A).conjTranspose_eq]
  exact (SVDecomp.some A).pinvOf_mul

/-- **`H⁺H = Π_col(H)`** for Hermitian `H`. -/
theorem pinv_mul_eq_colProj {H : Matrix n n ℂ} (hH : H.IsHermitian) : pinv H * H = colProj H := by
  rw [pinv_mul_eq_colProj_conjTranspose, hH.eq]

/-- **`H⁺ = H⁻¹` for invertible `H`.** -/
theorem pinv_eq_inv {A : Matrix n n ℂ} (hA : IsUnit A) : pinv A = A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have h1 := mul_pinv_mul A
  calc pinv A = A⁻¹ * A * pinv A * (A * A⁻¹) := by
        rw [nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_one]
  _ = A⁻¹ * (A * pinv A * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
  _ = A⁻¹ := by rw [h1, nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- **The target is a unit vector** when `Π_col(A)|ψ⟩ ≠ 0`. -/
theorem norm_pinvState (A : Matrix m n ℂ) {ψ : EuclideanSpace ℂ m}
    (hψ : toEuclideanLin (colProj A) ψ ≠ 0) : ‖pinvState A ψ‖ = 1 := by
  have hx : toEuclideanLin (pinv A) ψ ≠ 0 := by
    intro h
    apply hψ
    rw [← mul_pinv_eq_colProj, SVD.toEuclideanLin_mul_apply, h, map_zero]
  unfold pinvState
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- A unit vector in `col(H)` meets Corollary 31's condition with `γ = 1` (Theorem 30's case). -/
theorem colOverlap_one_of_mem {H : Matrix n n ℂ} {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1)
    (hmem : ψ ∈ colSpace H) : ColOverlap 1 H ψ := by
  unfold ColOverlap
  rw [toEuclideanLin_colProj, Submodule.starProjection_eq_self_iff.2 hmem, hψ, Real.sqrt_one]

end Pinv

section QLSP

/-- For invertible `A`, `pinvState` is item QLSP's `solState` `A⁻¹|b⟩/‖A⁻¹|b⟩‖`. -/
theorem pinvState_eq_solState {q : ℕ} (A : CIRCUIT.Op q) (b : CIRCUIT.State q) (hA : IsUnit A) :
    pinvState A b = QLSP.solState A b := by
  have h : ∀ x, CIRCUIT.act A⁻¹ x = toEuclideanLin A⁻¹ x := fun _ => rfl
  simp only [pinvState, QLSP.solState, pinv_eq_inv hA, h]

/-- Item QLSP's matrices with `κ ≥ 2` (Theorem 30's) meet Corollary 31's condition. -/
theorem isPinvMatrix_of_isQLSPMatrix {q : ℕ} {κ : ℝ} {A : CIRCUIT.Op q}
    (h : QLSP.IsQLSPMatrix κ A) (hκ : 2 ≤ κ) : IsPinvMatrix κ A :=
  ⟨hκ, h.2.1, Set.sdiff_subset.trans h.2.2⟩

end QLSP

section Example

/-- `H₀ = diag(0, 1)`. -/
def H₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]

/-- `|1⟩`. -/
noncomputable abbrev e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- `H₀ = |1⟩⟨1|`, a decomposition with one term `σ = 1`. -/
lemma H₀_eq : H₀ = ∑ _i : Fin 1, ((1 : ℝ) : ℂ) • SVD.outer e₁ e₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H₀, SVD.outer, e₁]

/-- `ψ_γ = √(1 − γ)|0⟩ + √γ|1⟩`. -/
noncomputable def ψ (γ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((√(1 - γ) : ℝ) : ℂ), ((√γ : ℝ) : ℂ)]

lemma isPinvMatrix_H₀ {κ : ℝ} (hκ : 2 ≤ κ) : IsPinvMatrix κ H₀ := by
  refine ⟨hκ, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H₀]
  · have key : ∀ r : ℝ, r ≠ 0 → r ≠ 1 →
        IsUnit (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r - H₀) := by
      intro r h0 h1
      have h : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r - H₀ =
          diagonal ![(r : ℂ), (r : ℂ) - 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [H₀, Matrix.algebraMap_matrix_apply]
      rw [h, isUnit_diagonal, Pi.isUnit_iff]
      intro i
      fin_cases i
      · simpa using h0
      · simpa [sub_eq_zero] using h1
    rintro r ⟨hr, hr0⟩
    have hr0 : r ≠ 0 := hr0
    have h1 : r = 1 := by
      by_contra h1
      exact (spectrum.mem_iff.1 hr) (key r hr0 h1)
    subst h1
    refine Or.inr ⟨?_, le_rfl⟩
    rw [inv_le_one₀ (by linarith)]
    linarith

lemma H₀_kernel : toEuclideanLin H₀ (EuclideanSpace.single 0 1) = 0 := by
  rw [H₀_eq, SVD.toEuclideanLin_sum_outer]
  simp [e₁, EuclideanSpace.inner_single_left]

lemma colProj_H₀ : colProj H₀ = ∑ _i : Fin 1, SVD.outer e₁ e₁ :=
  colProj_eq_of_decomp H₀ _ (fun _ => by simp) (SVD.orthonormal_single 1)
    (SVD.orthonormal_single 1) H₀_eq

lemma pinv_H₀ : pinv H₀ = ∑ _i : Fin 1, (((1 : ℝ) : ℂ))⁻¹ • SVD.outer e₁ e₁ :=
  pinv_eq_of_decomp H₀ _ (SVD.orthonormal_single 1) (SVD.orthonormal_single 1) H₀_eq

lemma norm_e₁ : ‖e₁‖ = 1 :=
  (SVD.orthonormal_single (1 : Fin 2)).1 0

lemma inner_e₁_ψ (γ : ℝ) : ⟪e₁, ψ γ⟫_ℂ = ((√γ : ℝ) : ℂ) := by
  simp [e₁, ψ, EuclideanSpace.inner_single_left]

lemma norm_ψ {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : ‖ψ γ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [ψ, Fin.sum_univ_two, Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.2 h1)]

lemma colProj_H₀_ψ (γ : ℝ) : toEuclideanLin (colProj H₀) (ψ γ) = ((√γ : ℝ) : ℂ) • e₁ := by
  rw [colProj_H₀]
  simp [SVD.toEuclideanLin_outer, inner_e₁_ψ]

lemma norm_colProj_H₀_ψ (γ : ℝ) : ‖toEuclideanLin (colProj H₀) (ψ γ)‖ = √γ := by
  rw [colProj_H₀_ψ, norm_smul, norm_e₁, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

lemma pinvState_H₀_ψ {γ : ℝ} (h0 : 0 < γ) : pinvState H₀ (ψ γ) = e₁ := by
  have hx : toEuclideanLin (pinv H₀) (ψ γ) = ((√γ : ℝ) : ℂ) • e₁ := by
    rw [pinv_H₀]
    simp [SVD.toEuclideanLin_outer, inner_e₁_ψ]
  have hs : (√γ : ℝ) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  unfold pinvState
  rw [hx, norm_smul, norm_e₁, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hs),
    one_smul]

/-- **The hypotheses hold together, with a kernel**, for every `κ ≥ 2` and `γ ∈ (0, 1]`: `H₀`
meets `IsPinvMatrix κ` and has `H₀|0⟩ = 0`; `ψ_γ` is a unit vector with
`‖Π_col(H₀)ψ_γ‖ = √γ`, so it meets `ColOverlap γ`, and for `γ < 1` it is not in `col(H₀)`
(`ColOverlap 1` fails); the target `H₀⁺ψ_γ/‖H₀⁺ψ_γ‖` is the unit vector `|1⟩`. -/
theorem hyps_hold {κ γ : ℝ} (hκ : 2 ≤ κ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsPinvMatrix κ H₀ ∧ toEuclideanLin H₀ (EuclideanSpace.single 0 1) = 0 ∧
      ‖ψ γ‖ = 1 ∧ ColOverlap γ H₀ (ψ γ) ∧ (γ < 1 → ¬ ColOverlap 1 H₀ (ψ γ)) ∧
      pinvState H₀ (ψ γ) = e₁ ∧ ‖pinvState H₀ (ψ γ)‖ = 1 := by
  refine ⟨isPinvMatrix_H₀ hκ, H₀_kernel, norm_ψ hγ0.le hγ1, ?_, ?_, pinvState_H₀_ψ hγ0, ?_⟩
  · unfold ColOverlap
    rw [norm_colProj_H₀_ψ γ]
  · intro hlt h
    unfold ColOverlap at h
    rw [norm_colProj_H₀_ψ γ, Real.sqrt_one] at h
    have := Real.sqrt_lt_sqrt hγ0.le hlt
    rw [Real.sqrt_one] at this
    linarith
  · rw [pinvState_H₀_ψ hγ0, norm_e₁]

end Example

end QCertBench.PINVSTATE
