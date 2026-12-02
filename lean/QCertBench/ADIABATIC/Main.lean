import QCertBench.ADIABATIC.Bounds
import QCertBench.ADIABATIC.Regular
import QCertBench.ADIABATIC.SanityDefs

/-!
# ADIABATIC: JRS07's Theorems 3 and 1

JRS07 (arXiv:quant-ph/0603175v3): "Theorem 3 now is a simple consequence of Eq. (11) and Lemma 7."
* `FamilyData`: `P`, `Ṗ`, `P̈`, `Y = (Ṗ)~`, `Ẏ`, from `exists_family`.
* `FamilyData.comm₁`, `comm₂`, `comm₃`: the commutator identities, by differentiating on `[0, T]`.
* `FamilyData.bounds`: Lemma 8 at `s`, in terms of `m(s)` and `g(s)`.
* `FamilyData.block_bounds`: `‖Q₀ΩP₀‖ ≤ A(s)` and `‖P₀ΩQ₀‖ ≤ A(s)`, with Kato's evolution `V`: Eq. (11)
  bounded with Lemma 8.
* `theorem3`: (8) and (9) turn the blocks into (6).
* `theorem1`: `A'(s) ≤ C/τ` on `[0, T]`.
-/

namespace QCertBench.ADIABATIC

open Set Matrix Filter Topology MeasureTheory QCertBench.CAUCHY QCertBench.RIESZ
open scoped Matrix.Norms.L2Operator InnerProductSpace

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _

local notation "op" => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)

theorem deriv_zero {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {S : Set ℝ} {s : ℝ}
    (hu : UniqueDiffWithinAt ℝ S s) (hf : ∀ t ∈ S, f t = 0) (hs : s ∈ S)
    (hd : HasDerivWithinAt f f' S s) : f' = 0 := by
  have h0 : HasDerivWithinAt f 0 S s :=
    (hasDerivWithinAt_const s S (0 : Matrix ι ι ℂ)).congr hf (hf s hs)
  exact hu.eq_deriv _ hd h0

variable {H H' H'' P' P'' Y Y' : ℝ → Matrix ι ι ℂ} {bm bp : ℝ → ℝ} {T g₀ : ℝ}

/-- What `exists_family` gives. -/
structure FamilyData (hc : GeneralConditions T g₀ H H' H'' bm bp)
    (P' P'' Y Y' : ℝ → Matrix ι ι ℂ) : Prop where
  isC2 : IsC2On T (projAt H bm bp) P' P''
  hasDerivY : ∀ s ∈ Icc 0 T, HasDerivWithinAt Y (Y' s) (Icc 0 T) s
  contY : ContinuousOn Y (Icc 0 T)
  contY' : ContinuousOn Y' (Icc 0 T)
  props : ∀ s ∈ Icc 0 T,
    H s * Y s - Y s * H s = projAt H bm bp s * P' s - P' s * projAt H bm bp s ∧
    projAt H bm bp s * Y s * projAt H bm bp s = 0 ∧
    (1 - projAt H bm bp s) * Y s * (1 - projAt H bm bp s) = 0 ∧
    (Y s)ᴴ = Y s

section

variable {hc : GeneralConditions T g₀ H H' H'' bm bp}

theorem projAt_eq (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T) :
    projAt H bm bp s = hermFun (hc.isHermitian s hs) (ind (Icc (bm s) (bp s))) := by
  rw [projAt, bandProjection_eq (hc.isHermitian s hs)]

theorem projAt_idem (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T) :
    projAt H bm bp s * projAt H bm bp s = projAt H bm bp s := by
  rw [projAt_eq hc hs, hermFun_ind_idempotent]

theorem projAt_herm (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (projAt H bm bp s)ᴴ = projAt H bm bp s := by
  rw [projAt_eq hc hs, hermFun_ind_isHermitian]

theorem projAt_comm (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T) :
    H s * projAt H bm bp s - projAt H bm bp s * H s = 0 := by
  rw [projAt_eq hc hs, hermFun_ind_comm, sub_self]

theorem FamilyData.uniq (_ : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    UniqueDiffWithinAt ℝ (Icc 0 T) s := uniqueDiffOn_Icc hc.T_pos s hs

/-- `[H, Ṗ] = [P, Ḣ]`. -/
theorem FamilyData.comm₁ (hd : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    H s * P' s - P' s * H s = projAt H bm bp s * H' s - H' s * projAt H bm bp s := by
  have h := deriv_zero (hd.uniq hs) (fun t ht => projAt_comm hc ht) hs
    (((hc.isC2.hasDeriv s hs).fun_mul (hd.isC2.hasDeriv s hs)).sub
      ((hd.isC2.hasDeriv s hs).fun_mul (hc.isC2.hasDeriv s hs)))
  have e : H s * P' s - P' s * H s - (projAt H bm bp s * H' s - H' s * projAt H bm bp s) =
      H' s * projAt H bm bp s + H s * P' s - (P' s * H s + projAt H bm bp s * H' s) := by abel
  rw [← sub_eq_zero, e, h]

/-- `[H, P̈] = [P, Ḧ] + 2[Ṗ, Ḣ]`. -/
theorem FamilyData.comm₂ (hd : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    H s * P'' s - P'' s * H s = projAt H bm bp s * H'' s - H'' s * projAt H bm bp s +
      (2 : ℂ) • (P' s * H' s - H' s * P' s) := by
  have h1 := (hc.isC2.hasDeriv s hs).fun_mul (hd.isC2.hasDeriv' s hs)
  have h2 := (hd.isC2.hasDeriv' s hs).fun_mul (hc.isC2.hasDeriv s hs)
  have h3 := (hd.isC2.hasDeriv s hs).fun_mul (hc.isC2.hasDeriv' s hs)
  have h4 := (hc.isC2.hasDeriv' s hs).fun_mul (hd.isC2.hasDeriv s hs)
  have h := deriv_zero (hd.uniq hs) (fun t ht => sub_eq_zero.2 (hd.comm₁ ht)) hs
    ((h1.sub h2).sub (h3.sub h4))
  rw [two_smul, ← sub_eq_zero, ← h]
  abel

/-- `[H, Ẏ] = [P, P̈] - [Ḣ, Y]`. -/
theorem FamilyData.comm₃ (hd : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    H s * Y' s - Y' s * H s = projAt H bm bp s * P'' s - P'' s * projAt H bm bp s -
      (H' s * Y s - Y s * H' s) := by
  have h1 := (hc.isC2.hasDeriv s hs).fun_mul (hd.hasDerivY s hs)
  have h2 := (hd.hasDerivY s hs).fun_mul (hc.isC2.hasDeriv s hs)
  have h3 := (hd.isC2.hasDeriv s hs).fun_mul (hd.isC2.hasDeriv' s hs)
  have h4 := (hd.isC2.hasDeriv' s hs).fun_mul (hd.isC2.hasDeriv s hs)
  have h := deriv_zero (hd.uniq hs) (fun t ht => sub_eq_zero.2 (hd.props t ht).1) hs
    ((h1.sub h2).sub (h3.sub h4))
  rw [← sub_eq_zero, ← h]
  abel

/-- Eq. (5) for `P`. -/
theorem FamilyData.offDiag (hd : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    projAt H bm bp s * P' s * projAt H bm bp s = 0 ∧
      (1 - projAt H bm bp s) * P' s * (1 - projAt H bm bp s) = 0 :=
  blocks_of_offDiag (projAt_idem hc hs)
    (offDiagonal (Matrix ι ι ℂ) (Icc 0 T) (projAt H bm bp) (P' s) s hs (hd.uniq hs)
      (fun _ ht => projAt_idem hc ht) (hd.isC2.hasDeriv s hs))

theorem FamilyData.herm' (hd : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    (P' s)ᴴ = P' s :=
  deriv_isHermitian (hd.uniq hs) hs (fun _ ht => projAt_herm hc ht) (hd.isC2.hasDeriv s hs)

theorem FamilyData.hermY' (hd : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    (Y' s)ᴴ = Y' s :=
  deriv_isHermitian (hd.uniq hs) hs (fun t ht => (hd.props t ht).2.2.2) (hd.hasDerivY s hs)

theorem sqrt_mul_self_count (H : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (s : ℝ) :
    √(count H bm bp s) * √(count H bm bp s) = count H bm bp s :=
  Real.mul_self_sqrt (count_nonneg H bm bp s)

/-- **Lemma 8 at `s`**, in terms of `m(s)` and `g(s)`. -/
theorem FamilyData.bounds (hd : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖P' s‖ ≤ √(count H bm bp s) * ‖H' s‖ / gapAt H bm bp s ∧
      ‖Y s‖ ≤ √(count H bm bp s) * ‖P' s‖ / gapAt H bm bp s ∧
      ‖(1 - projAt H bm bp s) * P'' s * projAt H bm bp s‖ ≤
        √(count H bm bp s) * ‖H'' s‖ / gapAt H bm bp s +
          4 * count H bm bp s * ‖H' s‖ ^ 2 / gapAt H bm bp s ^ 2 ∧
      ‖(1 - projAt H bm bp s) * Y' s * projAt H bm bp s‖ ≤
        √(count H bm bp s) * ‖(1 - projAt H bm bp s) * P'' s * projAt H bm bp s‖ / gapAt H bm bp s +
          2 * count H bm bp s * (‖H' s‖ * ‖P' s‖) / gapAt H bm bp s ^ 2 := by
  have hA := hc.isHermitian s hs
  have hP := projAt_eq hc hs
  have hcount : count H bm bp s = ((bandSet hA (Icc (bm s) (bp s))).card : ℝ) := by
    rw [count, bandCount_eq hA]
  have h1 := hd.offDiag hs
  have h2 := hd.comm₁ hs
  have h3 := hd.comm₂ hs
  obtain ⟨h4, h5, h6, -⟩ := hd.props s hs
  have h7 := hd.comm₃ hs
  rw [hP] at h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [hcount]
  exact lemma8 hA (Icc (bm s) (bp s)) (bandGap_nonneg _ _ _) (gapFor_bandGap hA _ _) h1.1 h1.2 h2 h3
    h5 h6 h4 h7

theorem FamilyData.continuous_blocks (hd : FamilyData hc P' P'' Y Y') :
    ContinuousOn (projAt H bm bp) (Icc 0 T) ∧ ContinuousOn P' (Icc 0 T) ∧
      ContinuousOn P'' (Icc 0 T) ∧ ContinuousOn H' (Icc 0 T) ∧ ContinuousOn H'' (Icc 0 T) :=
  ⟨continuousOn_of_isC2 hd.isC2, continuousOn'_of_isC2 hd.isC2, hd.isC2.continuousOn'',
    continuousOn'_of_isC2 hc.isC2, hc.isC2.continuousOn''⟩

theorem FamilyData.integrableP (hd : FamilyData hc P' P'' Y Y') {s : ℝ} (hs : s ∈ Icc 0 T) :
    IntervalIntegrable (integrandP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp))
      volume 0 s := by
  obtain ⟨c1, c2, c3, c4, -⟩ := hd.continuous_blocks
  have hq : ContinuousOn (fun u => 1 - projAt H bm bp u) (Icc 0 T) := continuousOn_const.sub c1
  have f1 : ContinuousOn (fun u => ‖(1 - projAt H bm bp u) * P'' u * projAt H bm bp u‖ + ‖P' u‖ ^ 2)
      (Icc 0 T) := (((hq.mul c3).mul c1).norm).add (c2.norm.pow 2)
  have f2 : ContinuousOn (fun u => ‖H' u‖ * ‖P' u‖) (Icc 0 T) := c4.norm.mul c2.norm
  have h1 := integrable_factor hc hs 0 1 1 f1
  have h2 := (integrable_factor hc hs 1 0 2 f2).const_mul 2
  have e : integrandP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) = fun u =>
      count H bm bp u ^ 0 * √(count H bm bp u) ^ 1 * (gapAt H bm bp u)⁻¹ ^ 1 *
        (‖(1 - projAt H bm bp u) * P'' u * projAt H bm bp u‖ + ‖P' u‖ ^ 2) +
      2 * (count H bm bp u ^ 1 * √(count H bm bp u) ^ 0 * (gapAt H bm bp u)⁻¹ ^ 2 *
        (‖H' u‖ * ‖P' u‖)) := by
    funext u
    simp only [integrandP, div_eq_mul_inv, inv_pow, pow_zero, pow_one]
    ring
  rw [e]
  exact h1.add h2

theorem integrableH_of (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IntervalIntegrable (integrandH H' H'' (count H bm bp) (gapAt H bm bp)) volume 0 s := by
  have c4 := continuousOn'_of_isC2 hc.isC2
  have c5 := hc.isC2.continuousOn''
  have h1 := integrable_factor hc hs 1 0 2 c5.norm
  have h2 := (integrable_factor hc hs 1 1 3 (c4.norm.pow 2)).const_mul 7
  have e : integrandH H' H'' (count H bm bp) (gapAt H bm bp) = fun u =>
      count H bm bp u ^ 1 * √(count H bm bp u) ^ 0 * (gapAt H bm bp u)⁻¹ ^ 2 * ‖H'' u‖ +
      7 * (count H bm bp u ^ 1 * √(count H bm bp u) ^ 1 * (gapAt H bm bp u)⁻¹ ^ 3 * ‖H' u‖ ^ 2) := by
    funext u
    simp only [integrandH, div_eq_mul_inv, inv_pow, pow_zero, pow_one]
    ring
  rw [e]
  exact h1.add h2

/-- The integrand of the core estimate is at most the first integrand. -/
theorem FamilyData.F_le (hd : FamilyData hc P' P'' Y Y') {u : ℝ} (hu : u ∈ Icc 0 T) :
    ‖(1 - projAt H bm bp u) * Y' u * projAt H bm bp u‖ + ‖Y u‖ * ‖P' u‖ ≤
      integrandP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) u := by
  obtain ⟨-, h2, -, h4⟩ := hd.bounds hu
  have ht := Real.sqrt_nonneg (count H bm bp u)
  have hg := gapAt_nonneg H bm bp u
  have h5 : ‖Y u‖ * ‖P' u‖ ≤ (√(count H bm bp u) * ‖P' u‖ / gapAt H bm bp u) * ‖P' u‖ :=
    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have e : integrandP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) u =
      (√(count H bm bp u) * ‖(1 - projAt H bm bp u) * P'' u * projAt H bm bp u‖ / gapAt H bm bp u +
        2 * count H bm bp u * (‖H' u‖ * ‖P' u‖) / gapAt H bm bp u ^ 2) +
      (√(count H bm bp u) * ‖P' u‖ / gapAt H bm bp u) * ‖P' u‖ := by
    simp only [integrandP, div_eq_mul_inv]
    ring
  rw [e]
  exact add_le_add h4 h5

/-- `‖PẎQ‖ = ‖QẎP‖`, since `Ẏ` is Hermitian. -/
theorem FamilyData.norm_swap (hd : FamilyData hc P' P'' Y Y') {u : ℝ} (hu : u ∈ Icc 0 T) :
    ‖projAt H bm bp u * Y' u * (1 - projAt H bm bp u)‖ =
      ‖(1 - projAt H bm bp u) * Y' u * projAt H bm bp u‖ := by
  have hs := projAt_herm hc hu
  have hq : (1 - projAt H bm bp u)ᴴ = 1 - projAt H bm bp u :=
    (one_sub_proj hs (projAt_idem hc hu)).1
  rw [← Matrix.l2_opNorm_conjTranspose ((1 - projAt H bm bp u) * Y' u * projAt H bm bp u),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hs, hq, hd.hermY' hu, mul_assoc]

end

/-! ### Kato's evolution for the family -/

theorem alg_intertwine {r e h v : Matrix ι ι ℂ} {κ : ℂ} (hrr : r * r = r) (hc : h * r - r * h = 0)
    (h1 : r * e * r = 0) (h2 : (1 - r) * e * (1 - r) = 0) :
    e * v + r * ((κ • h + (e * r - r * e)) * v) = (κ • h + (e * r - r * e)) * (r * v) := by
  have hcomm : h * r = r * h := sub_eq_zero.1 hc
  have h3 : e = r * e + e * r := by
    have e1 : (1 - r) * e * (1 - r) = e - r * e - e * r + r * e * r := by noncomm_ring
    rw [h1, add_zero, h2] at e1
    have e2 : e - r * e - e * r = 0 := e1.symm
    rw [sub_sub, sub_eq_zero] at e2
    exact e2
  have h4 : r * (e * r - r * e) = -(r * e) := by
    rw [mul_sub, ← mul_assoc r e r, h1, ← mul_assoc r r e, hrr, zero_sub]
  have h5 : (e * r - r * e) * r = e * r := by
    rw [sub_mul, mul_assoc e r r, hrr, h1, sub_zero]
  have h6 : r * (κ • h + (e * r - r * e)) = κ • (r * h) - r * e := by
    rw [mul_add, mul_smul_comm, h4, sub_eq_add_neg]
  have h7 : (κ • h + (e * r - r * e)) * r = κ • (h * r) + e * r := by
    rw [add_mul, smul_mul_assoc, h5]
  calc e * v + r * ((κ • h + (e * r - r * e)) * v)
      = e * v + (r * (κ • h + (e * r - r * e))) * v := by rw [mul_assoc]
    _ = (r * e + e * r) * v + (κ • (r * h) - r * e) * v := by rw [← h3, h6]
    _ = (κ • (h * r) + e * r) * v := by
        rw [hcomm, add_mul, sub_mul, add_mul, smul_mul_assoc]
        abel
    _ = _ := by rw [← h7, mul_assoc]

section Kato

variable {hc : GeneralConditions T g₀ H H' H'' bm bp}

/-- The generator of Kato's evolution, `-iτH_τ^A = -iτH + [Ṗ, P]`. -/
noncomputable def katoGen (H P' P : ℝ → Matrix ι ι ℂ) (τ s : ℝ) : Matrix ι ι ℂ :=
  (-(Complex.I * (τ : ℂ))) • H s + (P' s * P s - P s * P' s)

theorem star_smul_I {A : Matrix ι ι ℂ} (τ : ℝ) (hA : Aᴴ = A) :
    star ((-(Complex.I * (τ : ℂ))) • A) = -((-(Complex.I * (τ : ℂ))) • A) := by
  rw [star_smul, Matrix.star_eq_conjTranspose, hA, ← neg_smul]
  congr 1
  simp

theorem FamilyData.anti (hd : FamilyData hc P' P'' Y Y') (τ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    star (katoGen H P' (projAt H bm bp) τ s) = -katoGen H P' (projAt H bm bp) τ s := by
  have h1 := star_smul_I τ (hc.isHermitian s hs)
  have hp := projAt_herm hc hs
  have hp' := hd.herm' hs
  simp only [katoGen]
  rw [star_add, h1, star_sub, star_mul, star_mul, Matrix.star_eq_conjTranspose, hp,
    Matrix.star_eq_conjTranspose, hp', neg_add, neg_sub]

theorem FamilyData.contGen (hd : FamilyData hc P' P'' Y Y') (τ : ℝ) :
    ContinuousOn (katoGen H P' (projAt H bm bp) τ) (Icc 0 T) := by
  obtain ⟨c1, c2, -⟩ := hd.continuous_blocks
  exact ((continuousOn_of_isC2 hc.isC2).const_smul (-(Complex.I * (τ : ℂ)))).add ((c2.mul c1).sub (c1.mul c2))

/-- **JRS07 Lemma 1.** -/
theorem intertwine (hd : FamilyData hc P' P'' Y Y') (τ : ℝ) {V : ℝ → Matrix ι ι ℂ} (hV0 : V 0 = 1)
    (hV : ∀ s ∈ Icc 0 T, HasDerivWithinAt V (katoGen H P' (projAt H bm bp) τ s * V s) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, V s * projAt H bm bp 0 = projAt H bm bp s * V s := by
  refine eq_of_solves hc.T_pos (hd.contGen τ) (by rw [hV0, one_mul, mul_one]) (fun s hs => ?_)
    fun s hs => ?_
  · exact ((hV s hs).mul_const _).congr_deriv (mul_assoc _ _ _)
  · refine ((hd.isC2.hasDeriv s hs).fun_mul (hV s hs)).congr_deriv ?_
    exact alg_intertwine (projAt_idem hc hs) (projAt_comm hc hs) (hd.offDiag hs).1 (hd.offDiag hs).2

/-- The two blocks of the wave operator, bounded by the first form of `A(s)`. -/
theorem FamilyData.block_bounds (hd : FamilyData hc P' P'' Y Y') {τ : ℝ} (hτ : 0 < τ)
    {U V : ℝ → Matrix ι ι ℂ} (hU0 : U 0 = 1)
    (hU : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt U ((-(Complex.I * (τ : ℂ))) • (H s * U s)) (Icc 0 T) s)
    (hUu : ∀ s ∈ Icc 0 T, star (U s) * U s = 1) (hV0 : V 0 = 1)
    (hV : ∀ s ∈ Icc 0 T, HasDerivWithinAt V (katoGen H P' (projAt H bm bp) τ s * V s) (Icc 0 T) s)
    (hVu : ∀ s ∈ Icc 0 T, star (V s) * V s = 1 ∧ V s * star (V s) = 1) {s : ℝ}
    (hs : s ∈ Icc 0 T) :
    ‖(1 - projAt H bm bp 0) * (star (V s) * U s) * projAt H bm bp 0‖ ≤
        formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s ∧
      ‖projAt H bm bp 0 * (star (V s) * U s) * (1 - projAt H bm bp 0)‖ ≤
        formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s := by
  have hT := hc.T_pos
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hint := intertwine hd τ hV0 hV
  obtain ⟨c1, c2, -⟩ := hd.continuous_blocks
  have hPn : ∀ t ∈ Icc 0 T, ‖projAt H bm bp t‖ ≤ 1 := fun t ht =>
    norm_le_one_of_proj (projAt_herm hc ht) (projAt_idem hc ht)
  have hQp : ∀ t ∈ Icc 0 T, _ := fun t ht => one_sub_proj (projAt_herm hc ht) (projAt_idem hc ht)
  have hQn : ∀ t ∈ Icc 0 T, ‖1 - projAt H bm bp t‖ ≤ 1 := fun t ht =>
    norm_le_one_of_proj (hQp t ht).1 (hQp t ht).2
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hFc : ContinuousOn (fun u => ‖(1 - projAt H bm bp u) * Y' u * projAt H bm bp u‖ +
      ‖Y u‖ * ‖P' u‖) (Icc 0 T) :=
    (((continuousOn_const.sub c1).mul hd.contY').mul c1).norm.add (hd.contY.norm.mul c2.norm)
  have hIP := hd.integrableP hs
  -- the integral and the boundary terms
  have hfinal : ∀ K, K ≤ ∫ u in (0 : ℝ)..s,
      integrandP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) u →
      (1 / τ) * (‖Y s‖ + ‖Y 0‖ + K) ≤
        formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s := by
    intro K hK
    have h1 := (hd.bounds hs).2.1
    have h2 := (hd.bounds h00).2.1
    simp only [formP]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hmono : (∫ u in (0 : ℝ)..s, (‖(1 - projAt H bm bp u) * Y' u * projAt H bm bp u‖ +
      ‖Y u‖ * ‖P' u‖)) ≤ ∫ u in (0 : ℝ)..s,
      integrandP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) u :=
    intervalIntegral.integral_mono_on hs.1 ((hFc.mono hsub).intervalIntegrable_of_Icc hs.1) hIP
      fun u hu => hd.F_le (hsub hu)
  constructor
  · -- `R = P`
    refine (core_estimate hT hτ hU hV hU0 hV0 hUu hVu (fun t ht => hd.anti τ ht) (fun t ht => projAt_idem hc ht) hPn
      hQn (fun t ht => (hd.offDiag ht).1) hint (fun t ht => (hd.props t ht).1)
      (fun t ht => (hd.props t ht).2.1) (fun t ht => (hd.props t ht).2.2.1) hd.hasDerivY c1 c2
      hd.contY hd.contY' hs).trans ?_
    exact hfinal _ hmono
  · -- `R = 1 - P`: the same generator
    have hE : ∀ t, (-P' t) * (1 - projAt H bm bp t) - (1 - projAt H bm bp t) * (-P' t) =
        P' t * projAt H bm bp t - projAt H bm bp t * P' t := fun t => by noncomm_ring
    have h1 := core_estimate (R := fun t => 1 - projAt H bm bp t) (R' := fun t => -P' t) (Y := Y)
      (Y' := Y') hT hτ hU (fun t ht => by simpa only [hE, katoGen] using hV t ht) hU0 hV0 hUu hVu
      (fun t ht => by simpa only [hE, katoGen] using hd.anti τ ht)
      (fun t ht => (hQp t ht).2) hQn (fun t ht => by rw [sub_sub_cancel]; exact hPn t ht)
      (fun t ht => by
        have := (hd.offDiag ht).2
        rw [mul_neg, neg_mul, this, neg_zero])
      (fun t ht => by
        rw [mul_sub, mul_one, hint t ht, sub_mul, one_mul])
      (fun t ht => by
        rw [(hd.props t ht).1]
        noncomm_ring)
      (fun t ht => (hd.props t ht).2.2.1)
      (fun t ht => by
        rw [sub_sub_cancel]
        exact (hd.props t ht).2.1)
      hd.hasDerivY (continuousOn_const.sub c1) c2.neg hd.contY hd.contY' hs
    simp only [sub_sub_cancel, norm_neg] at h1
    refine h1.trans (hfinal _ (le_trans (le_of_eq ?_) hmono))
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hs.1] at hu
    rw [hd.norm_swap (hsub hu)]

end Kato

/-! ### Eqs. (8) and (9) -/

theorem transition_eq {U P : Matrix ι ι ℂ} (hs : Pᴴ = P) (hi : P * P = P) (ψ : EuclideanSpace ℂ ι) :
    transition U P ψ = ‖op ((1 - P) * U) ψ‖ ^ 2 := by
  have hq := one_sub_proj hs hi
  have e : op ((1 - P) * U) ψ = op (1 - P) (op U ψ) := op_mul_apply _ _ _
  have hqq : op (1 - P) (op (1 - P) (op U ψ)) = op (1 - P) (op U ψ) := by
    rw [← op_mul_apply, hq.2]
  have h : ⟪op U ψ, op (1 - P) (op U ψ)⟫_ℂ = ⟪op (1 - P) (op U ψ), op (1 - P) (op U ψ)⟫_ℂ := by
    calc ⟪op U ψ, op (1 - P) (op U ψ)⟫_ℂ = ⟪op U ψ, op (1 - P) (op (1 - P) (op U ψ))⟫_ℂ := by rw [hqq]
      _ = _ := by rw [← ContinuousLinearMap.adjoint_inner_left, star_op_eq hq.1]
  rw [transition, e, norm_sq_eq_re_inner (𝕜 := ℂ), h]
  rfl

/-- Eq. (9): `‖U P₀ U† - P‖ ≤ K` from the two blocks of `Ω = V†U`. -/
theorem norm_conj_sub_le {U V : Matrix ι ι ℂ} {P₀ P : Matrix ι ι ℂ} (hs : P₀ᴴ = P₀)
    (hi : P₀ * P₀ = P₀) (hUu : star U * U = 1) (hVu : star V * V = 1)
    (hVu' : V * star V = 1) (hint : V * P₀ = P * V) {K : ℝ} (hK : 0 ≤ K)
    (h1 : ‖(1 - P₀) * (star V * U) * P₀‖ ≤ K) (h2 : ‖P₀ * (star V * U) * (1 - P₀)‖ ≤ K) :
    ‖U * P₀ * Uᴴ - P‖ ≤ K := by
  set W := star V * U with hW
  have hUW : U = V * W := by rw [hW, ← mul_assoc, hVu', one_mul]
  have hP : P = V * P₀ * star V := by rw [hint, mul_assoc, hVu', mul_one]
  have hWs : star W * W = 1 := by
    rw [hW, star_mul, star_star]
    calc star U * V * (star V * U) = star U * (V * star V) * U := by simp only [mul_assoc]
      _ = 1 := by rw [hVu', mul_one, hUu]
  have hWs' : W * star W = 1 := mul_eq_one_comm.1 hWs
  have hVn : ‖V‖ ≤ 1 := HYBRID.norm_le_one_of_mem_unitaryGroup (mem_unitaryGroup_iff'.2 hVu)
  have hVsn : ‖star V‖ ≤ 1 := HYBRID.norm_le_one_of_mem_unitaryGroup
    (mem_unitaryGroup_iff'.2 (by rw [star_star]; exact hVu'))
  have hWn : ‖star W‖ ≤ 1 := HYBRID.norm_le_one_of_mem_unitaryGroup
    (mem_unitaryGroup_iff'.2 (by rw [star_star]; exact hWs'))
  have hq1 : (1 - P₀) * P₀ = 0 := by rw [sub_mul, one_mul, hi, sub_self]
  have hq2 : P₀ * (1 - P₀) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
  have hX : ‖W * P₀ - P₀ * W‖ ≤ K := by
    refine norm_le_of_blocks hs hi ?_ ?_ hK ?_ ?_
    · have : P₀ * (W * P₀ - P₀ * W) * P₀ = P₀ * W * (P₀ * P₀) - (P₀ * P₀) * W * P₀ := by noncomm_ring
      rw [this, hi, sub_self]
    · have : (1 - P₀) * (W * P₀ - P₀ * W) * (1 - P₀) =
          (1 - P₀) * W * (P₀ * (1 - P₀)) - ((1 - P₀) * P₀) * W * (1 - P₀) := by noncomm_ring
      rw [this, hq1, hq2]
      simp
    · have : (1 - P₀) * (W * P₀ - P₀ * W) * P₀ =
          (1 - P₀) * W * (P₀ * P₀) - ((1 - P₀) * P₀) * W * P₀ := by noncomm_ring
      rw [this, hi, hq1]
      simpa using h1
    · have : P₀ * (W * P₀ - P₀ * W) * (1 - P₀) =
          P₀ * W * (P₀ * (1 - P₀)) - (P₀ * P₀) * W * (1 - P₀) := by noncomm_ring
      rw [this, hi, hq2]
      simpa using h2
  have e : U * P₀ * Uᴴ - P = V * ((W * P₀ - P₀ * W) * star W) * star V := by
    rw [← Matrix.star_eq_conjTranspose, hP, hUW, star_mul]
    have e1 : (W * P₀ - P₀ * W) * star W = W * P₀ * star W - P₀ * (W * star W) := by noncomm_ring
    rw [e1, hWs', mul_one]
    noncomm_ring
  rw [e]
  refine (norm_sandwich hVn hVsn).trans ((norm_mul_le _ _).trans ?_)
  calc ‖W * P₀ - P₀ * W‖ * ‖star W‖ ≤ K * 1 := by
        gcongr
    _ = K := mul_one _

/-! ### Theorem 3 -/

section Conclusions

variable {hc : GeneralConditions T g₀ H H' H'' bm bp}

/-- The propagator's derivative in the form `core_estimate` uses. -/
theorem hasDeriv_of_isPropagator {τ : ℝ} {U : ℝ → Matrix ι ι ℂ} (hU : IsPropagator τ T H U)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt U ((-(Complex.I * (τ : ℂ))) • (H s * U s)) (Icc 0 T) s := by
  have := hU.2 s hs
  simpa [smul_mul_assoc] using this

theorem unitary_of_isPropagator (hc : GeneralConditions T g₀ H H' H'' bm bp) {τ : ℝ}
    {U : ℝ → Matrix ι ι ℂ} (hU : IsPropagator τ T H U) :
    ∀ s ∈ Icc 0 T, star (U s) * U s = 1 ∧ U s * star (U s) = 1 := by
  refine unitary_of_solves (G := fun s => (-(Complex.I * (τ : ℂ))) • H s) hc.T_pos
    ((continuous_const_smul (-(Complex.I * (τ : ℂ)))).comp_continuousOn (continuousOn_of_isC2 hc.isC2))
    (fun s hs => star_smul_I τ (hc.isHermitian s hs)) hU.1 fun s hs => ?_
  have := hU.2 s hs
  simpa using this

/-- **Eqs. (8), (9) and (11)**: the transition probability and the norm, by the first form. -/
theorem FamilyData.conclusions (hd : FamilyData hc P' P'' Y Y') {τ : ℝ} (hτ : 0 < τ)
    {U : ℝ → Matrix ι ι ℂ} (hU : IsPropagator τ T H U) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → ψ ∈ spectralSubspace (H 0) (Icc (bm 0) (bp 0)) →
      transition (U s) (projAt H bm bp s) ψ ≤
        formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s ^ 2) ∧
      ‖U s * projAt H bm bp 0 * (U s)ᴴ - projAt H bm bp s‖ ≤
        formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s := by
  have hT := hc.T_pos
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hUu := unitary_of_isPropagator hc hU
  obtain ⟨V, hV0, hV, hVu⟩ := exists_kato hT (hd.contGen τ) fun s hs => hd.anti τ hs
  obtain ⟨hb1, hb2⟩ := hd.block_bounds hτ hU.1 (fun s hs => hasDeriv_of_isPropagator hU hs)
    (fun s hs => (hUu s hs).1) hV0 hV hVu hs
  have hint := intertwine hd τ hV0 hV s hs
  have hA0 := (norm_nonneg _).trans hb1
  refine ⟨fun ψ hψ hmem => ?_, norm_conj_sub_le (projAt_herm hc h00) (projAt_idem hc h00)
    (hUu s hs).1 (hVu s hs).1 (hVu s hs).2 hint hA0 hb1 hb2⟩
  rw [transition_eq (projAt_herm hc hs) (projAt_idem hc hs)]
  have hP0 : op (projAt H bm bp 0) ψ = ψ := bandProjection_apply_of_mem hmem
  have e1 : (1 - projAt H bm bp s) * U s =
      V s * ((1 - projAt H bm bp 0) * (star (V s) * U s)) := by
    have e2 : (1 - projAt H bm bp s) * V s = V s * (1 - projAt H bm bp 0) := by
      rw [mul_sub, mul_one, hint, sub_mul, one_mul]
    calc (1 - projAt H bm bp s) * U s
        = (1 - projAt H bm bp s) * (V s * (star (V s) * U s)) := by
          rw [← mul_assoc (V s), (hVu s hs).2, one_mul]
      _ = (1 - projAt H bm bp s) * V s * (star (V s) * U s) := by rw [mul_assoc]
      _ = _ := by rw [e2, mul_assoc]
  have e3 : op ((1 - projAt H bm bp s) * U s) ψ =
      op (V s) (op ((1 - projAt H bm bp 0) * (star (V s) * U s) * projAt H bm bp 0) ψ) := by
    rw [e1, op_mul_apply (V s), op_mul_apply _ (projAt H bm bp 0), hP0]
  have hVn : ‖V s‖ ≤ 1 :=
    HYBRID.norm_le_one_of_mem_unitaryGroup (mem_unitaryGroup_iff'.2 (hVu s hs).1)
  have hle : ‖op ((1 - projAt H bm bp s) * U s) ψ‖ ≤
      formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s := by
    rw [e3]
    calc _ ≤ ‖V s‖ * ‖op ((1 - projAt H bm bp 0) * (star (V s) * U s) * projAt H bm bp 0) ψ‖ :=
          norm_op_apply_le _ _
      _ ≤ 1 * (‖(1 - projAt H bm bp 0) * (star (V s) * U s) * projAt H bm bp 0‖ * ‖ψ‖) := by
          gcongr
          exact norm_op_apply_le _ _
      _ ≤ _ := by
          rw [hψ, mul_one, one_mul]
          exact hb1
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **The two forms**: `A(s) ≤ A'(s)`, from Lemma 8 and `integrand_le`. -/
theorem FamilyData.form_le (hd : FamilyData hc P' P'' Y Y') {τ : ℝ} (hτ : 0 < τ) {s : ℝ}
    (hs : s ∈ Icc 0 T) :
    formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s ≤
      formH H' H'' (count H bm bp) (gapAt H bm bp) τ s := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hc.T_pos.le⟩
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hb : ∀ u ∈ Icc 0 T, √(count H bm bp u) * ‖P' u‖ / gapAt H bm bp u ≤
      count H bm bp u * ‖H' u‖ / gapAt H bm bp u ^ 2 := fun u hu =>
    boundary_le (Real.sqrt_nonneg _) (gapAt_nonneg _ _ _ _) (sqrt_mul_self_count H bm bp u)
      (hd.bounds hu).1
  have hint := intervalIntegral.integral_mono_on hs.1 (hd.integrableP hs) (integrableH_of hc hs)
    fun u hu => integrand_le (Real.sqrt_nonneg _) (gapAt_nonneg H bm bp u)
      (sqrt_mul_self_count H bm bp u) (norm_nonneg _) (norm_nonneg _) (hd.bounds (hsub hu)).1
      (hd.bounds (hsub hu)).2.2.1
  simp only [formP, formH]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hb 0 h00) (hb s hs)) (by positivity))
    (mul_le_mul_of_nonneg_left hint (by positivity))

end Conclusions

theorem theorem3 : Theorem3 ι := by
  intro H H' H'' bm bp T g₀ hc
  obtain ⟨P', P'', Y, Y', h1, h2, h3, h4, h5⟩ := exists_family hc
  have hd : FamilyData hc P' P'' Y Y' := ⟨h1, h2, h3, h4, h5⟩
  refine ⟨P', P'', h1, fun s hs => ⟨hd.integrableP hs, integrableH_of hc hs⟩,
    fun τ hτ U hU s hs => ?_⟩
  have h := hd.conclusions hτ hU hs
  exact ⟨h.1, h.2, hd.form_le hτ hs⟩

/-! ### Theorem 1 -/

theorem integrandH_nonneg (H' H'' : ℝ → Matrix ι ι ℂ) (H : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ)
    (u : ℝ) : 0 ≤ integrandH H' H'' (count H bm bp) (gapAt H bm bp) u := by
  have h1 := count_nonneg H bm bp u
  have h2 := gapAt_nonneg H bm bp u
  simp only [integrandH]
  positivity

theorem theorem1 : Theorem1 ι := by
  intro H H' H'' bm bp T g₀ hc
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hc.T_pos.le⟩
  have hTmem : T ∈ Icc 0 T := ⟨hc.T_pos.le, le_rfl⟩
  obtain ⟨P', P'', Y, Y', h1, h2, h3, h4, h5⟩ := exists_family hc
  have hd : FamilyData hc P' P'' Y Y' := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn'_of_isC2 hc.isC2).norm
  simp only [norm_norm] at hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h00)
  have hg₀ := hc.g₀_pos
  let K₁ : ℝ := (Fintype.card ι : ℝ) * K * g₀⁻¹ ^ 2
  have hb : ∀ u ∈ Icc 0 T, count H bm bp u * ‖H' u‖ / gapAt H bm bp u ^ 2 ≤ K₁ := fun u hu => by
    have h6 := count_le_card hc hu
    have h7 := count_nonneg H bm bp u
    have h8 := gapAt_inv_le hc hu
    have h9 : 0 ≤ (gapAt H bm bp u)⁻¹ := inv_nonneg.2 (gapAt_nonneg _ _ _ _)
    rw [div_eq_mul_inv, ← inv_pow]
    have h10 := hK u hu
    change _ ≤ (Fintype.card ι : ℝ) * K * g₀⁻¹ ^ 2
    gcongr
  refine ⟨K₁ + K₁ + ∫ u in (0 : ℝ)..T, integrandH H' H'' (count H bm bp) (gapAt H bm bp) u,
    fun τ hτ U hU s hs => ?_⟩
  have h6 := hd.conclusions hτ hU hs
  have hF : formH H' H'' (count H bm bp) (gapAt H bm bp) τ s ≤
      (K₁ + K₁ + ∫ u in (0 : ℝ)..T, integrandH H' H'' (count H bm bp) (gapAt H bm bp) u) / τ := by
    have hmono := intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hs.1 hs.2
      (Eventually.of_forall fun u => integrandH_nonneg H' H'' H bm bp u) (integrableH_of hc hTmem)
    have e : (K₁ + K₁ + ∫ u in (0 : ℝ)..T, integrandH H' H'' (count H bm bp) (gapAt H bm bp) u) / τ =
        (1 / τ) * (K₁ + K₁) +
          (1 / τ) * ∫ u in (0 : ℝ)..T, integrandH H' H'' (count H bm bp) (gapAt H bm bp) u := by
      ring
    rw [e]
    simp only [formH]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hb 0 h00) (hb s hs)) (by positivity))
      (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hP := (hd.form_le hτ hs).trans hF
  have hn : 0 ≤ formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s :=
    (norm_nonneg _).trans h6.2
  refine ⟨fun ψ hψ hmem => ?_, h6.2.trans hP⟩
  rw [← div_pow]
  exact (h6.1 ψ hψ hmem).trans (pow_le_pow_left₀ hn hP 2)

/-- **Item `ADIABATIC`:** JRS07's Theorems 3 and 1, for Hermitian matrices on `[0, T]`. -/
theorem statement (ι : Type u) [Fintype ι] [DecidableEq ι] : Statement ι :=
  ⟨theorem3, theorem1⟩

/-! ### Corollaries for later items (outside the frozen statement) -/

/-- JRS07's (6) with the second form of `A(s)`, in `Ḣ`, `Ḧ`, `m` and `g` alone. -/
theorem theorem3_formH (hc : GeneralConditions T g₀ H H' H'' bm bp) {τ : ℝ} (hτ : 0 < τ)
    {U : ℝ → Matrix ι ι ℂ} (hU : IsPropagator τ T H U) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → ψ ∈ spectralSubspace (H 0) (Icc (bm 0) (bp 0)) →
      transition (U s) (projAt H bm bp s) ψ ≤
        formH H' H'' (count H bm bp) (gapAt H bm bp) τ s ^ 2) ∧
      ‖U s * projAt H bm bp 0 * (U s)ᴴ - projAt H bm bp s‖ ≤
        formH H' H'' (count H bm bp) (gapAt H bm bp) τ s := by
  obtain ⟨P', P'', Y, Y', h1, h2, h3, h4, h5⟩ := exists_family hc
  have hd : FamilyData hc P' P'' Y Y' := ⟨h1, h2, h3, h4, h5⟩
  have h := hd.conclusions hτ hU hs
  have hle := hd.form_le hτ hs
  have hn := (norm_nonneg _).trans h.2
  exact ⟨fun ψ hψ hm => (h.1 ψ hψ hm).trans (pow_le_pow_left₀ hn hle 2), h.2.trans hle⟩

/-- The second form of the bound for any upper bound `m` of `m(s)` and any positive lower bound `g`
of the gap, with the integrand integrable (`ITEM.md`, R7). Later items know `g` as a lower bound. -/
theorem formH_le_of_bounds (hc : GeneralConditions T g₀ H H' H'' bm bp) {τ : ℝ} (hτ : 0 < τ)
    {m g : ℝ → ℝ} (hm : ∀ u ∈ Icc 0 T, count H bm bp u ≤ m u)
    (hg : ∀ u ∈ Icc 0 T, 0 < g u)
    (hgap : ∀ u ∈ Icc 0 T, ∀ x ∈ realSpectrum (H u) ∩ Icc (bm u) (bp u),
      ∀ y ∈ realSpectrum (H u) \ Icc (bm u) (bp u), g u ≤ |x - y|)
    {s : ℝ} (hs : s ∈ Icc 0 T) (hint : IntervalIntegrable (integrandH H' H'' m g) volume 0 s) :
    formH H' H'' (count H bm bp) (gapAt H bm bp) τ s ≤ formH H' H'' m g τ s := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hc.T_pos.le⟩
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hinv : ∀ u ∈ Icc 0 T, (gapAt H bm bp u)⁻¹ ≤ (g u)⁻¹ := fun u hu => by
    by_cases hne : (gapSet (H u) (bm u) (bp u)).Nonempty
    · refine inv_anti₀ (hg u hu) (le_csInf hne ?_)
      rintro d ⟨x, hx, y, hy, rfl⟩
      exact hgap u hu x hx y hy
    · rw [not_nonempty_iff_eq_empty] at hne
      have : gapAt H bm bp u = 0 := by
        show sInf (gapSet (H u) (bm u) (bp u)) = 0
        rw [hne, Real.sInf_empty]
      rw [this, _root_.inv_zero]
      exact (inv_pos.2 (hg u hu)).le
  have hpt : ∀ u ∈ Icc 0 T, ∀ X : ℝ, 0 ≤ X →
      count H bm bp u * X / gapAt H bm bp u ^ 2 ≤ m u * X / g u ^ 2 := fun u hu X hX => by
    have h1 := hm u hu
    have h2 := hinv u hu
    have h3 := count_nonneg H bm bp u
    have h4 : 0 ≤ (gapAt H bm bp u)⁻¹ := inv_nonneg.2 (gapAt_nonneg _ _ _ _)
    have h5 : 0 ≤ m u := h3.trans h1
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
    gcongr
  have hI : ∀ u ∈ Icc 0 s, integrandH H' H'' (count H bm bp) (gapAt H bm bp) u ≤
      integrandH H' H'' m g u := fun u hu => by
    have hu' := hsub hu
    have h1 := hm u hu'
    have h2 := hinv u hu'
    have h3 := count_nonneg H bm bp u
    have h4 : 0 ≤ (gapAt H bm bp u)⁻¹ := inv_nonneg.2 (gapAt_nonneg _ _ _ _)
    have h5 := hpt u hu' _ (norm_nonneg (H'' u))
    have h7 : 0 ≤ m u := h3.trans h1
    have h6 : 7 * count H bm bp u * √(count H bm bp u) * ‖H' u‖ ^ 2 / gapAt H bm bp u ^ 3 ≤
        7 * m u * √(m u) * ‖H' u‖ ^ 2 / g u ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
      gcongr
    exact add_le_add h5 h6
  simp only [formH]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (hpt 0 h00 _ (norm_nonneg _)) (hpt s hs _ (norm_nonneg _)))
      (by positivity))
    (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hs.1 (integrableH_of hc hs) hint hI) (by positivity))

end QCertBench.ADIABATIC
