import QCertBench.BACKTRACK.Statement
import QCertBench.ELECWALK.Basic

/-!
# BACKTRACK: the tree, the states `ψ_x`, the reflections

* The tree: children are one level deeper, so a vertex is not its own child, and vertices of one part
  have disjoint `H_x`.
* `psi_apply`: the coordinates of `ψ_x`; `psi_inner_self`, `psi_inner_of_ne`: the `ψ_x` of one part are
  orthonormal.
* `projSum`: `S_T = ∑_{x ∈ T} |ψ_x⟩⟨ψ_x|` is a star projection for `T` inside one part, and
  `reflA = refl (1 − S_A)`, `reflB = refl (1 − S_B)` (JORDANROT's `refl P = 2P − I`).
* `reflAL`, `reflBL`: the reflections as linear isometries; `encodeL`: the encoding as one.
-/

namespace QCertBench.BACKTRACK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.JORDANROT Matrix

universe u

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type u} [Fintype V] {root : V} {parent : V → V} {depth : V → ℕ}

/-! ## The tree -/

lemma mem_children {x y : V} : y ∈ children root parent x ↔ y ≠ root ∧ parent y = x := by
  simp [children]

lemma root_not_mem_children (x : V) : root ∉ children root parent x := by
  simp [children]

lemma children_disjoint {x x' : V} (h : x ≠ x') :
    Disjoint (children root parent x) (children root parent x') := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  rw [mem_children] at hy hy'
  exact h (hy.2.symm.trans hy'.2)

namespace IsRootedTree

variable (ht : IsRootedTree root parent depth)
include ht

lemma depth_child {x y : V} (h : y ∈ children root parent x) : depth y = depth x + 1 := by
  rw [mem_children] at h
  rw [ht.depth_parent y h.1, h.2]

lemma eq_root_of_depth_eq_zero {x : V} (h : depth x = 0) : x = root := by
  by_contra hx
  rw [ht.depth_parent x hx] at h
  omega

lemma not_mem_children_self (x : V) : x ∉ children root parent x := fun h => by
  have := ht.depth_child h
  omega

lemma even_child {x y : V} (h : y ∈ children root parent x) :
    (Even (depth y) ↔ ¬ Even (depth x)) := by
  rw [ht.depth_child h, Nat.even_add_one]

end IsRootedTree

/-! ## Coordinates -/

lemma bvec_apply (x z : V) : bvec x z = if z = x then 1 else 0 := by
  simp [bvec]

lemma sum_bvec_apply (S : Finset V) (z : V) :
    (∑ y ∈ S, bvec y) z = if z ∈ S then 1 else 0 := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [bvec_apply]
  rw [Finset.sum_ite_eq]

variable (root parent)

/-- The (real) coordinate of `ψ_x` at `z`. -/
def psiCoef (n : ℕ) (x z : V) : ℝ :=
  if x = root then
    (Real.sqrt (1 + degree root parent root * n))⁻¹ *
      ((if z = root then 1 else 0) + Real.sqrt n * (if z ∈ children root parent root then 1 else 0))
  else
    (Real.sqrt (degree root parent x))⁻¹ *
      ((if z = x then 1 else 0) + (if z ∈ children root parent x then 1 else 0))

variable {root parent}

lemma psi_apply (n : ℕ) (x z : V) :
    psi root parent n x z = (psiCoef root parent n x z : ℂ) := by
  by_cases hx : x = root
  · rw [psi, psiCoef, if_pos hx, if_pos hx]
    simp only [PiLp.smul_apply, PiLp.add_apply, sum_bvec_apply, bvec_apply, smul_eq_mul]
    push_cast
    split_ifs <;> simp
  · rw [psi, psiCoef, if_neg hx, if_neg hx]
    simp only [PiLp.smul_apply, PiLp.add_apply, sum_bvec_apply, bvec_apply, smul_eq_mul]
    push_cast
    split_ifs <;> simp

lemma inner_psi (n : ℕ) (x : V) (v : EuclideanSpace ℂ V) :
    ⟪psi root parent n x, v⟫_ℂ = ∑ z, (psiCoef root parent n x z : ℂ) * v z := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [psi_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-- `ψ_x` lives on `H_x = span({x} ∪ children)`. -/
lemma psiCoef_ne_zero {n : ℕ} {x z : V} (h : psiCoef root parent n x z ≠ 0) :
    z = x ∨ z ∈ children root parent x := by
  unfold psiCoef at h
  split_ifs at h with hx h1 h2 h3 h4 <;> simp_all

/-! ## The states of one part are orthonormal -/

/-- Same parity: the two vertices are in the same part. -/
def SameParity (depth : V → ℕ) (x x' : V) : Prop := (Even (depth x) ↔ Even (depth x'))

/-- The spaces `H_x` and `H_{x'}` of two vertices of one part share no basis vector. -/
lemma mem_H_disjoint (ht : IsRootedTree root parent depth) {x x' : V} (hne : x ≠ x')
    (hp : SameParity depth x x') {z : V} (h1 : z = x ∨ z ∈ children root parent x)
    (h2 : z = x' ∨ z ∈ children root parent x') : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hne (h1.symm.trans h2)
  · rw [h1] at h2
    have h3 := ht.even_child h2
    unfold SameParity at hp
    rw [hp] at h3
    exact iff_not_self h3
  · rw [h2] at h1
    have h3 := ht.even_child h1
    unfold SameParity at hp
    rw [← hp] at h3
    exact iff_not_self h3
  · exact Finset.disjoint_left.1 (children_disjoint hne) h1 h2

lemma psiCoef_disjoint (ht : IsRootedTree root parent depth) {n : ℕ} {x x' : V} (hne : x ≠ x')
    (hp : SameParity depth x x') (z : V) :
    psiCoef root parent n x z = 0 ∨ psiCoef root parent n x' z = 0 := by
  by_contra hc
  rw [not_or] at hc
  exact mem_H_disjoint ht hne hp (psiCoef_ne_zero hc.1) (psiCoef_ne_zero hc.2)

lemma psi_inner_of_ne (ht : IsRootedTree root parent depth) {n : ℕ} {x x' : V} (hne : x ≠ x')
    (hp : SameParity depth x x') : ⟪psi root parent n x, psi root parent n x'⟫_ℂ = 0 := by
  rw [inner_psi]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [psi_apply]
  rcases psiCoef_disjoint (n := n) ht hne hp z with h | h <;> simp [h]

lemma sum_sq_indicator {x : V} {S : Finset V} (hx : x ∉ S) (a : ℝ) :
    ∑ z, ((if z = x then (1 : ℝ) else 0) + a * (if z ∈ S then 1 else 0)) ^ 2 = 1 + a ^ 2 * S.card := by
  have h : ∀ z, ((if z = x then (1 : ℝ) else 0) + a * (if z ∈ S then 1 else 0)) ^ 2 =
      (if z = x then 1 else 0) + a ^ 2 * (if z ∈ S then 1 else 0) := by
    intro z
    by_cases h1 : z = x
    · subst h1; simp [hx]
    · by_cases h2 : z ∈ S <;> simp [h1, h2]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq']
  simp [Finset.sum_boole]

lemma psi_norm_sq (ht : IsRootedTree root parent depth) (n : ℕ) (x : V) :
    ∑ z, psiCoef root parent n x z ^ 2 = 1 := by
  unfold psiCoef
  split_ifs with hx
  · simp only [mul_pow]
    rw [← Finset.mul_sum, sum_sq_indicator (root_not_mem_children root), inv_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hd : degree root parent root = (children root parent root).card := by simp [degree]
    rw [hd]
    have : (0 : ℝ) < 1 + ((children root parent root).card : ℝ) * n := by positivity
    field_simp
  · simp only [mul_pow]
    have h := sum_sq_indicator (ht.not_mem_children_self x) 1
    simp only [one_mul, one_pow] at h
    rw [← Finset.mul_sum, h, inv_pow, Real.sq_sqrt (by positivity)]
    have hd : degree root parent x = (children root parent x).card + 1 := by simp [degree, hx]
    rw [hd]
    push_cast
    have : (0 : ℝ) < (children root parent x).card + 1 := by positivity
    field_simp
    ring

lemma psi_inner_self (ht : IsRootedTree root parent depth) (n : ℕ) (x : V) :
    ⟪psi root parent n x, psi root parent n x⟫_ℂ = 1 := by
  rw [inner_psi]
  simp_rw [psi_apply, ← Complex.ofReal_mul, ← sq]
  rw [← Complex.ofReal_sum, psi_norm_sq ht, Complex.ofReal_one]

lemma psi_inner (ht : IsRootedTree root parent depth) (n : ℕ) {T : Finset V}
    (hT : ∀ x ∈ T, ∀ x' ∈ T, SameParity depth x x') {x x' : V} (hx : x ∈ T) (hx' : x' ∈ T) :
    ⟪psi root parent n x, psi root parent n x'⟫_ℂ = if x = x' then 1 else 0 := by
  split_ifs with h
  · subst h; exact psi_inner_self ht n x
  · exact psi_inner_of_ne ht h (hT x hx x' hx')

/-! ## The projections -/

variable (root parent)

/-- `S_T = ∑_{x ∈ T} |ψ_x⟩⟨ψ_x|`. -/
def projSum (n : ℕ) (T : Finset V) : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  ∑ x ∈ T, InnerProductSpace.rankOne ℂ (psi root parent n x) (psi root parent n x)

variable {root parent}

lemma projSum_apply (n : ℕ) (T : Finset V) (v : EuclideanSpace ℂ V) :
    projSum root parent n T v = ∑ x ∈ T, ⟪psi root parent n x, v⟫_ℂ • psi root parent n x := by
  simp [projSum, ContinuousLinearMap.sum_apply]

lemma projSum_isStarProjection (ht : IsRootedTree root parent depth) (n : ℕ) {T : Finset V}
    (hT : ∀ x ∈ T, ∀ x' ∈ T, SameParity depth x x') :
    IsStarProjection (projSum root parent n T) := by
  refine ⟨?_, ?_⟩
  · show projSum root parent n T * projSum root parent n T = projSum root parent n T
    ext1 v
    rw [ContinuousLinearMap.mul_apply, projSum_apply, projSum_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1
    rw [inner_sum]
    simp_rw [inner_smul_right]
    rw [Finset.sum_congr rfl fun y hy => by rw [psi_inner ht n hT hx hy]]
    simp [hx]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    simp only [ContinuousLinearMap.coe_coe, projSum_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, inner_conj_symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

variable (root parent depth)

/-- `Π_A = I − S_A`, the projection on the invariant space of `R_A`. -/
def projA (n : ℕ) (M : Finset V) : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  1 - projSum root parent n (Finset.univ.filter fun x => Even (depth x) ∧ x ∉ M)

/-- `Π_B = I − S_B`. -/
def projB (n : ℕ) (M : Finset V) : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  1 - projSum root parent n (Finset.univ.filter fun x => ¬ Even (depth x) ∧ x ∉ M)

variable {root parent depth}

lemma projA_isStarProjection (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) :
    IsStarProjection (projA root parent depth n M) :=
  (projSum_isStarProjection ht n fun x hx x' hx' => by
    simp only [Finset.mem_filter] at hx hx'
    unfold SameParity; tauto).one_sub

lemma projB_isStarProjection (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) :
    IsStarProjection (projB root parent depth n M) :=
  (projSum_isStarProjection ht n fun x hx x' hx' => by
    simp only [Finset.mem_filter] at hx hx'
    unfold SameParity; tauto).one_sub

lemma reflA_eq (n : ℕ) (M : Finset V) (v : EuclideanSpace ℂ V) :
    reflA root parent depth n M v = JORDANROT.refl (projA root parent depth n M) v := by
  rw [reflA, JORDANROT.refl, projA, ← projSum_apply]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_sub]
  module

lemma reflB_eq (n : ℕ) (M : Finset V) (v : EuclideanSpace ℂ V) :
    reflB root parent depth n M v = JORDANROT.refl (projB root parent depth n M) v := by
  rw [reflB, JORDANROT.refl, projB, ← projSum_apply]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_sub]
  module

/-- `R_A` as a linear isometry. -/
def reflAL (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) :
    EuclideanSpace ℂ V →ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  LinearMap.isometryOfInner (JORDANROT.refl (projA root parent depth n M)).toLinearMap
    (EFFGAP.refl_inner (projA_isStarProjection ht n M))

/-- `R_B` as a linear isometry. -/
def reflBL (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) :
    EuclideanSpace ℂ V →ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  LinearMap.isometryOfInner (JORDANROT.refl (projB root parent depth n M)).toLinearMap
    (EFFGAP.refl_inner (projB_isStarProjection ht n M))

lemma reflAL_apply (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) (v) :
    reflAL ht n M v = reflA root parent depth n M v := by
  rw [reflA_eq]; rfl

lemma reflBL_apply (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) (v) :
    reflBL ht n M v = reflB root parent depth n M v := by
  rw [reflB_eq]; rfl

/-! ## The encoding -/

section Encode

variable {q : ℕ} (enc : V ↪ Qubits q)

lemma orthonormal_ket : Orthonormal ℂ (fun x : V => (ket (enc x) : State q)) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Qubits q)).comp _ enc.injective

lemma inner_encode (u v : EuclideanSpace ℂ V) : ⟪encode enc u, encode enc v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [encode, encode, (orthonormal_ket enc).inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [RCLike.inner_apply, mul_comm]

lemma encode_add (u v : EuclideanSpace ℂ V) : encode enc (u + v) = encode enc u + encode enc v := by
  simp only [encode, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

lemma encode_smul (c : ℂ) (v : EuclideanSpace ℂ V) : encode enc (c • v) = c • encode enc v := by
  simp only [encode, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- `encode` as a linear isometry. -/
def encodeL : EuclideanSpace ℂ V →ₗᵢ[ℂ] State q :=
  LinearMap.isometryOfInner
    { toFun := encode enc
      map_add' := encode_add enc
      map_smul' := encode_smul enc }
    (inner_encode enc)

@[simp] lemma encodeL_apply (v : EuclideanSpace ℂ V) : encodeL enc v = encode enc v := rfl

lemma norm_encode (v : EuclideanSpace ℂ V) : ‖encode enc v‖ = ‖v‖ :=
  (encodeL enc).norm_map v

end Encode

end

end QCertBench.BACKTRACK
