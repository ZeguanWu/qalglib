import QCertBench.QDETBAL.Fixed

/-!
# QDETBAL: TOVPV09's detailed balance criterion in a basis

For a complete orthonormal basis `{|ψ_i⟩}` and weights `p_i ≥ 0` summing to `1`,
`σ = ∑_i p_i|ψ_i⟩⟨ψ_i|` has `σ^{1/2} = ∑_i √p_i|ψ_i⟩⟨ψ_i|` (uniqueness of the positive square
root, item FIDELITY), so `ℰ_σ[|ψ_n⟩⟨ψ_m|] = √(p_n p_m) ℰ[|ψ_n⟩⟨ψ_m|]`. Expanding operators in
`|ψ_a⟩⟨ψ_c|` (TOVPV09 p. 22, the computation of `Tr[ρ†ℰ_σ[φ]]`) and using that a Kraus map preserves
Hermiticity, the Hilbert–Schmidt symmetry of `ℰ_σ` is exactly (25) = (72).
-/

namespace QCertBench.QDETBAL

open Matrix QCertBench.CPTP QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]

/-! ### `|u⟩⟨v|` and `⟨u|M|v⟩` -/

omit [Fintype X] [DecidableEq X] in
theorem outer_apply (u v : EuclideanSpace ℂ X) (x y : X) : outer u v x y = u x * star (v y) :=
  rfl

omit [Fintype X] [DecidableEq X] in
theorem outer_self (u : EuclideanSpace ℂ X) : outer u u = ketbra u :=
  rfl

omit [Fintype X] [DecidableEq X] in
theorem outer_conjTranspose (u v : EuclideanSpace ℂ X) : (outer u v)ᴴ = outer v u := by
  ext x y
  simp only [conjTranspose_apply, outer_apply, star_mul', star_star]
  ring

omit [DecidableEq X] in
theorem outer_mul_outer (u v w z : EuclideanSpace ℂ X) :
    outer u v * outer w z = inner ℂ v w • outer u z := by
  ext x y
  simp only [mul_apply, outer_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.star_def]
  ring

omit [DecidableEq X] in
theorem outer_mul_mul_outer (u v w z : EuclideanSpace ℂ X) (M : Matrix X X ℂ) :
    outer u v * M * outer w z = braket v M w • outer u z := by
  ext x y
  simp only [mul_apply, outer_apply, Matrix.smul_apply, smul_eq_mul, braket, dotProduct, mulVec,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq X] in
theorem hsInner_outer (u v : EuclideanSpace ℂ X) (M : Matrix X X ℂ) :
    HELSTROM.hsInner (outer u v) M = braket u M v := by
  simp only [HELSTROM.hsInner, outer_conjTranspose, trace, diag_apply, mul_apply, outer_apply,
    braket, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  ring

omit [DecidableEq X] in
theorem star_braket (u v : EuclideanSpace ℂ X) (M : Matrix X X ℂ) :
    star (braket u M v) = braket v Mᴴ u := by
  simp only [braket, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq X] in
theorem braket_smul (u v : EuclideanSpace ℂ X) (c : ℂ) (M : Matrix X X ℂ) :
    braket u (c • M) v = c * braket u M v := by
  simp only [braket, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### An orthonormal basis -/

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Completeness: `∑_i |ψ_i⟩⟨ψ_i| = I`. -/
theorem sum_outer_self (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) :
    ∑ i, outer (b i) (b i) = 1 := by
  ext x y
  have h := b.sum_inner_mul_inner (EuclideanSpace.single x 1) (EuclideanSpace.single y 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul] at h
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [outer_apply, RCLike.star_def]
  rw [h]
  by_cases hxy : x = y
  · subst hxy
    simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hxy, Ne.symm hxy]

omit [DecidableEq ι] in
/-- `M = ∑_{a,c} ⟨ψ_a|M|ψ_c⟩ |ψ_a⟩⟨ψ_c|`. -/
theorem expand (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (M : Matrix X X ℂ) :
    M = ∑ a, ∑ c, braket (b a) M (b c) • outer (b a) (b c) := by
  calc M = (∑ a, outer (b a) (b a)) * M * (∑ c, outer (b c) (b c)) := by
        rw [sum_outer_self, Matrix.one_mul, Matrix.mul_one]
    _ = ∑ a, ∑ c, outer (b a) (b a) * M * outer (b c) (b c) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = _ := by simp only [outer_mul_mul_outer]

theorem diagState_mul_outer (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (q : ι → ℝ)
    (n m : ι) : diagState b q * outer (b n) (b m) = (q n : ℂ) • outer (b n) (b m) := by
  simp [diagState, ← outer_self, Finset.sum_mul, outer_mul_outer,
    orthonormal_iff_ite.1 b.orthonormal]

theorem outer_mul_diagState (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (q : ι → ℝ)
    (n m : ι) : outer (b n) (b m) * diagState b q = (q m : ℂ) • outer (b n) (b m) := by
  simp [diagState, ← outer_self, Finset.mul_sum, outer_mul_outer,
    orthonormal_iff_ite.1 b.orthonormal]

theorem diagState_mul_diagState (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (p q : ι → ℝ) :
    diagState b p * diagState b q = diagState b fun i => p i * q i := by
  rw [show diagState b p = ∑ i, (p i : ℂ) • outer (b i) (b i) from rfl,
    show (diagState b fun i => p i * q i) = ∑ i, ((p i * q i : ℝ) : ℂ) • ketbra (b i) from rfl,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, outer_mul_diagState, smul_smul, outer_self, Complex.ofReal_mul]

omit [DecidableEq X] [DecidableEq ι] in
theorem isDensity_diagState (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : IsDensity (diagState b p) :=
  isDensity_sum hp hsum fun i => isDensity_ketbra (b.orthonormal.1 i)

/-- `σ^{1/2} = ∑_i √p_i |ψ_i⟩⟨ψ_i|`. -/
theorem mpow_half_diagState (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    mpow (diagState b p) (1 / 2) = diagState b fun i => Real.sqrt (p i) := by
  rw [mpow_half]
  apply FIDELITY.sqrt_eq_of_mul_self
  · exact posSemidef_sum _ fun i _ =>
      (posSemidef_ketbra _).smul (Complex.zero_le_real.2 (Real.sqrt_nonneg _))
  · rw [diagState_mul_diagState]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hp i)

/-- `ℰ_σ[|ψ_n⟩⟨ψ_m|] = √(p_n p_m) ℰ[|ψ_n⟩⟨ψ_m|]`. -/
theorem inducedMap_outer (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (n m : ι) :
    inducedMap (diagState b p) E (outer (b n) (b m)) =
      ((Real.sqrt (p n * p m) : ℝ) : ℂ) • E (outer (b n) (b m)) := by
  rw [inducedMap_eq, LinearMap.comp_apply, gam, sandwich_apply, mpow_half_diagState b hp,
    diagState_mul_outer, Matrix.smul_mul, outer_mul_diagState, smul_smul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (hp n), map_smul]

omit [DecidableEq X] [DecidableEq ι] in
/-- A Kraus map preserves Hermiticity: `ℰ[M†] = ℰ[M]†`. -/
theorem kraus_conjTranspose {E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ} {r : ℕ}
    {A : Fin r → Matrix X X ℂ} (hK : IsKrausRep E A A) (M : Matrix X X ℂ) :
    E Mᴴ = (E M)ᴴ := by
  rw [hK, hK, conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `⟨ℰ_σ[|ψ_i⟩⟨ψ_j|], |ψ_n⟩⟨ψ_m|⟩ = √(p_i p_j)⟨ψ_m|ℰ[|ψ_j⟩⟨ψ_i|]|ψ_n⟩`. -/
theorem hsInner_inducedMap_outer (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) {E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ} {r : ℕ}
    {A : Fin r → Matrix X X ℂ} (hK : IsKrausRep E A A) (i j n m : ι) :
    HELSTROM.hsInner (inducedMap (diagState b p) E (outer (b i) (b j))) (outer (b n) (b m)) =
      ((Real.sqrt (p i * p j) : ℝ) : ℂ) * braket (b m) (E (outer (b j) (b i))) (b n) := by
  rw [← hsInner_star, hsInner_outer, inducedMap_outer b hp, braket_smul, star_mul',
    star_braket, ← kraus_conjTranspose hK, outer_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]

/-- `⟨|ψ_i⟩⟨ψ_j|, ℰ_σ[|ψ_n⟩⟨ψ_m|]⟩ = √(p_n p_m)⟨ψ_i|ℰ[|ψ_n⟩⟨ψ_m|]|ψ_j⟩`. -/
theorem hsInner_outer_inducedMap (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (i j n m : ι) :
    HELSTROM.hsInner (outer (b i) (b j)) (inducedMap (diagState b p) E (outer (b n) (b m))) =
      ((Real.sqrt (p n * p m) : ℝ) : ℂ) * braket (b i) (E (outer (b n) (b m))) (b j) := by
  rw [hsInner_outer, inducedMap_outer b hp, braket_smul]

/-- **Relation, part 2**: for a Kraus map, (25) holds exactly when `ℰ` obeys quantum detailed
balance with respect to `σ = ∑_i p_i|ψ_i⟩⟨ψ_i|`. -/
theorem basisCondition_iff (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) {p : ι → ℝ}
    {E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ} {r : ℕ} {A : Fin r → Matrix X X ℂ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hK : IsKrausRep E A A) :
    BasisCondition E b p ↔ IsQuantumDetailedBalance (diagState b p) E := by
  rw [IsQuantumDetailedBalance, and_iff_right (isDensity_diagState b hp hsum),
    hsAdjoint_eq_self_iff]
  constructor
  · intro hB N M
    rw [expand b N, expand b M]
    simp only [map_sum, map_smul, hsInner_sum_left, hsInner_sum_right, hsInner_smul_left,
      hsInner_smul_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [hsInner_inducedMap_outer b hp hK, hsInner_outer_inducedMap b hp]
    exact (hB d e a c).symm
  · intro hS i j n m
    have h := hS (outer (b i) (b j)) (outer (b n) (b m))
    rw [hsInner_inducedMap_outer b hp hK, hsInner_outer_inducedMap b hp] at h
    exact h.symm

theorem temmeCriterion : TemmeCriterion.{u, v} := by
  intro X _ _ ι _ b p E r A hp hsum hK hB
  classical
  have hq := (basisCondition_iff b hp hsum hK).1 hB
  exact ⟨hq, fun hE => temmeFixedPoint_of hE hq⟩

theorem relation : Relation.{u, v} := by
  refine ⟨fun X _ _ ρ L hρ => isDetailedBalance_iff hρ L, ?_⟩
  intro X _ _ ι _ b p E r A hp hsum hK
  classical
  exact basisCondition_iff b hp hsum hK

end

end QCertBench.QDETBAL
