import QCertBench.DIAMOND.Induced
import QCertBench.CPTP.Theorems

/-!
# DIAMOND: the algebra of `Φ ⊗ 1_{L(Z)}`

* `tensorId_add`, `tensorId_sub`, `tensorId_neg`, `tensorId_comp`: `Φ ↦ Φ ⊗ 1` is linear and respects
  composition (TQI (1.115));
* `one_kronecker_mul_mul_apply`, `tensorId_conj`: `(Φ ⊗ 1_{L(Z')})((1 ⊗ U) M (1 ⊗ V)*) =
  (1 ⊗ U)(Φ ⊗ 1_{L(Z)})(M)(1 ⊗ V)*` for any `U, V ∈ L(Z, Z')`, the identity TQI uses in (3.263) and
  (3.269);
* `one_kronecker_isometry`: `1 ⊗ U` is an isometry when `U` is;
* `embedIso`: the isometry of an embedding of alphabets.
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.CPTP QCertBench.TRACEDIST
open scoped Kronecker

noncomputable section

variable {X Y W : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W]
  [DecidableEq W]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
theorem tensorId_apply (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (Z : Type*)
    (P : Matrix (X × Z) (X × Z) ℂ) (p q : Y × Z) :
    tensorId Φ Z P p q = Φ (Matrix.of fun x x' => P (x, p.2) (x', q.2)) p.1 q.1 :=
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
theorem tensorId_add (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (Z : Type*) :
    tensorId (Φ + Ψ) Z = tensorId Φ Z + tensorId Ψ Z :=
  LinearMap.ext fun _ => Matrix.ext fun _ _ => rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
theorem tensorId_neg (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (Z : Type*) :
    tensorId (-Φ) Z = -tensorId Φ Z :=
  LinearMap.ext fun _ => Matrix.ext fun _ _ => rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
theorem tensorId_sub (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (Z : Type*) :
    tensorId (Φ - Ψ) Z = tensorId Φ Z - tensorId Ψ Z :=
  LinearMap.ext fun _ => Matrix.ext fun _ _ => rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
theorem tensorId_comp (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (Ψ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ)
    (Z : Type*) : tensorId (Ψ ∘ₗ Φ) Z = tensorId Ψ Z ∘ₗ tensorId Φ Z :=
  LinearMap.ext fun _ => Matrix.ext fun _ _ => rfl

omit [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] in
/-- The entries of `(1 ⊗ U) P (1 ⊗ V)*`. -/
theorem one_kronecker_mul_mul_apply {Z Z' : Type*} [Fintype Z] (U V : Matrix Z' Z ℂ)
    (P : Matrix (Y × Z) (Y × Z) ℂ) (y y' : Y) (z z' : Z') :
    (((1 : Matrix Y Y ℂ) ⊗ₖ U) * P * ((1 : Matrix Y Y ℂ) ⊗ₖ V)ᴴ) (y, z) (y', z') =
      ∑ a, ∑ b, U z a * P (y, a) (y', b) * star (V z' b) := by
  have h : (((1 : Matrix Y Y ℂ) ⊗ₖ U) * P * ((1 : Matrix Y Y ℂ) ⊗ₖ V)ᴴ) (y, z) (y', z') =
      (U * (Matrix.of fun a b => P (y, a) (y', b)) * Vᴴ) z z' := by
    simp [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
      mul_ite, ite_mul, apply_ite (star : ℂ → ℂ), Finset.sum_ite_eq]
  rw [h, mul_apply]
  simp only [mul_apply, conjTranspose_apply, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype W] [DecidableEq W] in
/-- **`(Φ ⊗ 1_{L(Z')})((1 ⊗ U) M (1 ⊗ V)*) = (1 ⊗ U)(Φ ⊗ 1_{L(Z)})(M)(1 ⊗ V)*`** for all
`U, V ∈ L(Z, Z')` (the step of TQI (3.263) and (3.269)). -/
theorem tensorId_conj (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) {Z Z' : Type*} [Fintype Z]
    (U V : Matrix Z' Z ℂ) (M : Matrix (X × Z) (X × Z) ℂ) :
    tensorId Φ Z' (((1 : Matrix X X ℂ) ⊗ₖ U) * M * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ U) * tensorId Φ Z M * ((1 : Matrix Y Y ℂ) ⊗ₖ V)ᴴ := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  have hblock : (Matrix.of fun x x' =>
      (((1 : Matrix X X ℂ) ⊗ₖ U) * M * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ) (x, z) (x', z')) =
      ∑ a, ∑ b, (U z a * star (V z' b)) • Matrix.of fun x x' => M (x, a) (x', b) := by
    ext x x'
    rw [of_apply, one_kronecker_mul_mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [tensorId_apply, one_kronecker_mul_mul_apply]
  dsimp only
  rw [hblock]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorId_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- `1 ⊗ U` is an isometry when `U` is. -/
theorem one_kronecker_isometry {Z Z' : Type*} [Fintype Z'] [DecidableEq Z] {U : Matrix Z' Z ℂ}
    (hU : Uᴴ * U = 1) : ((1 : Matrix X X ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ U) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, hU,
    one_kronecker_one]

/-- The isometry `e_{f(a)} e_a*` of an embedding `f : X ↪ Z`. -/
def embedIso {Z : Type*} [DecidableEq Z] (f : X ↪ Z) : Matrix Z X ℂ :=
  Matrix.of fun z a => if z = f a then 1 else 0

omit [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
theorem embedIso_isometry {Z : Type*} [Fintype Z] [DecidableEq Z] (f : X ↪ Z) :
    (embedIso f)ᴴ * embedIso f = 1 := by
  ext a b
  simp only [mul_apply, conjTranspose_apply, embedIso, of_apply, apply_ite (star : ℂ → ℂ),
    star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    one_apply, f.injective.eq_iff]

end

end QCertBench.DIAMOND
