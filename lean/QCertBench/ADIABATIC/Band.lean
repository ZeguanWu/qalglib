import QCertBench.ADIABATIC.Statement
import QCertBench.RIESZ.Main
import QCertBench.HYBRID.Basic

/-!
# ADIABATIC: the block bound behind JRS07's Lemma 7

One Hermitian matrix `A` and a part `S` of its spectrum, with `P = hermFun hA (ind S)` and
`Q = 1 - P`:
* `mem_realSpectrum_iff`, `bandProjection_eq`, `bandCount_eq`, `gapFor_bandGap`: the statement's
  `realSpectrum`, `bandProjection`, `bandCount` and `bandGap` in terms of Mathlib's eigenvalues;
* `norm_block_le`, `norm_block_le'`: `‖QZP‖ ≤ √m ‖Q[A, Z]P‖/g` and `‖PZQ‖ ≤ √m ‖P[A, Z]Q‖/g`, for any
  matrix `Z`;
* `norm_le_of_blocks`: an off-diagonal `Z` has `‖Z‖ ≤ max(‖QZP‖, ‖PZQ‖)`.

`norm_block_le` is JRS07's Lemma 7 (Eq. (19)) in the form that the proof needs. JRS07 write `Q X̃ P`
through the reduced resolvent, `QX̃P = -Σⱼ R̂_{λⱼ} X Pⱼ` (Eq. (12)), and take norms in `PX̃Q` by
orthogonality of the `Pⱼ`. Here `QZP = Σⱼ R̂_{λⱼ} Q[A, Z]P Pⱼ` for any `Z` (the same identity, with
`Q[A, Z]P` in place of `-QXP`), bounded by the triangle inequality and Cauchy–Schwarz on
`Σⱼ ‖Pⱼ v‖² ≤ ‖v‖²`. The constant `√m` is the same.
-/

namespace QCertBench.ADIABATIC

open Set Matrix QCertBench.CAUCHY QCertBench.RIESZ
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

local notation "op" => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)

theorem mem_realSpectrum_iff (hA : A.IsHermitian) {μ : ℝ} :
    μ ∈ realSpectrum A ↔ ∃ j, hA.eigenvalues j = μ := by
  show (μ : ℂ) ∈ spectrum ℂ A ↔ _
  rw [hA.spectrum_eq_image_range]
  constructor
  · rintro ⟨x, ⟨j, rfl⟩, h⟩
    exact ⟨j, Complex.ofReal_injective h⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, rfl⟩

theorem eigenvalue_mem_realSpectrum (hA : A.IsHermitian) (j : ι) :
    hA.eigenvalues j ∈ realSpectrum A :=
  (mem_realSpectrum_iff hA).2 ⟨j, rfl⟩

theorem bandProjection_eq (hA : A.IsHermitian) (lo hi : ℝ) :
    bandProjection A lo hi = hermFun hA (ind (Icc lo hi)) := by
  rw [bandProjection, ← toEuclideanCLM_hermFun_ind hA, StarAlgEquiv.symm_apply_apply]

theorem op_mul_apply (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : op (M * N) v = op M (op N v) := by
  rw [map_mul]
  rfl

theorem op_one_sub_apply (P : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : op (1 - P) v = v - op P v := by
  rw [map_sub, map_one]
  rfl

theorem map_add_apply_op (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    op M v + op N v = op (M + N) v := by
  rw [map_add]
  rfl

theorem norm_op_apply_le (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : ‖op M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM M]
  exact ContinuousLinearMap.le_opNorm _ _

theorem norm_le_of_forall_apply {M : Matrix ι ι ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v, ‖op M v‖ ≤ K * ‖v‖) : ‖M‖ ≤ K := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM M]
  exact ContinuousLinearMap.opNorm_le_bound _ hK h

theorem norm_hermFun_le (hA : A.IsHermitian) (f : ℂ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ j, ‖f (hA.eigenvalues j : ℂ)‖ ≤ K) : ‖hermFun hA f‖ ≤ K := by
  have hU : ‖(hA.eigenvectorUnitary : Matrix ι ι ℂ)‖ ≤ 1 :=
    HYBRID.norm_le_one_of_mem_unitaryGroup hA.eigenvectorUnitary.2
  have hU' : ‖star (hA.eigenvectorUnitary : Matrix ι ι ℂ)‖ ≤ 1 :=
    HYBRID.norm_le_one_of_mem_unitaryGroup (Unitary.star_mem hA.eigenvectorUnitary.2)
  have hD : ‖Matrix.diagonal fun j => f (hA.eigenvalues j : ℂ)‖ ≤ K := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hK).2 h
  rw [hermFun]
  calc _ ≤ ‖(hA.eigenvectorUnitary : Matrix ι ι ℂ)‖ * ‖Matrix.diagonal fun j => f (hA.eigenvalues j : ℂ)‖ *
        ‖star (hA.eigenvectorUnitary : Matrix ι ι ℂ)‖ := norm_mul₃_le
    _ ≤ 1 * K * 1 := by gcongr
    _ = K := by ring

/-- A Hermitian idempotent has norm at most `1`. -/
theorem norm_le_one_of_proj {P : Matrix ι ι ℂ} (hs : Pᴴ = P) (hi : P * P = P) : ‖P‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hs, hi] at h
  by_contra hlt
  push Not at hlt
  nlinarith

theorem one_sub_proj {P : Matrix ι ι ℂ} (hs : Pᴴ = P) (hi : P * P = P) :
    (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  refine ⟨by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hs], ?_⟩
  have : (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
  rw [this, hi]
  abel

theorem star_op_eq {P : Matrix ι ι ℂ} (hs : Pᴴ = P) : ContinuousLinearMap.adjoint (op P) = op P := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose, hs]

/-- The ranges of `P` and `Q = 1 - P` are orthogonal. -/
theorem inner_op_eq_zero {P : Matrix ι ι ℂ} (hs : Pᴴ = P) (hi : P * P = P)
    (x y : EuclideanSpace ℂ ι) : ⟪op (1 - P) x, op P y⟫_ℂ = 0 := by
  have hq := (one_sub_proj hs hi).1
  rw [← ContinuousLinearMap.adjoint_inner_right, star_op_eq hq, ← op_mul_apply]
  have : (1 - P) * P = 0 := by
    rw [sub_mul, one_mul, hi, sub_self]
  rw [this, map_zero]
  simp

/-- An off-diagonal `Z` has `‖Z‖ ≤ K` if both of its blocks do. JRS07 use this in Lemma 7's proof
and in Eq. (9). -/
theorem norm_le_of_blocks {P Z : Matrix ι ι ℂ} (hs : Pᴴ = P) (hi : P * P = P)
    (h1 : P * Z * P = 0) (h2 : (1 - P) * Z * (1 - P) = 0) {K : ℝ} (hK : 0 ≤ K)
    (h3 : ‖(1 - P) * Z * P‖ ≤ K) (h4 : ‖P * Z * (1 - P)‖ ≤ K) : ‖Z‖ ≤ K := by
  have hq := one_sub_proj hs hi
  have e : Z = (1 - P) * Z * P + P * Z * (1 - P) := by
    have e1 : (1 - P) * Z * (1 - P) = Z - P * Z - Z * P + P * Z * P := by noncomm_ring
    have e2 : (1 - P) * Z * P + P * Z * (1 - P) = Z * P + P * Z - P * Z * P - P * Z * P := by
      noncomm_ring
    rw [h1] at e1 e2
    rw [e2]
    rw [h2] at e1
    have : Z = P * Z + Z * P := by
      have e3 : Z - P * Z - Z * P = 0 := by simpa using e1.symm
      rw [sub_sub, sub_eq_zero] at e3
      exact e3
    rw [sub_zero, sub_zero, add_comm]
    exact this
  refine norm_le_of_forall_apply hK fun v => ?_
  have hsplit : ∀ w : EuclideanSpace ℂ ι, w = op (1 - P) w + op P w := fun w => by
    rw [op_one_sub_apply, sub_add_cancel]
  have hv : ‖v‖ * ‖v‖ = ‖op (1 - P) v‖ * ‖op (1 - P) v‖ + ‖op P v‖ * ‖op P v‖ := by
    conv_lhs => rw [hsplit v]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_op_eq_zero hs hi _ _)
  have ha : ‖op ((1 - P) * Z * P) v‖ ≤ K * ‖op P v‖ := by
    have : op ((1 - P) * Z * P) v = op ((1 - P) * Z * P) (op P v) := by
      rw [← op_mul_apply, mul_assoc ((1 - P) * Z) P P, hi]
    rw [this]
    exact (norm_op_apply_le _ _).trans (by gcongr)
  have hb : ‖op (P * Z * (1 - P)) v‖ ≤ K * ‖op (1 - P) v‖ := by
    have : op (P * Z * (1 - P)) v = op (P * Z * (1 - P)) (op (1 - P) v) := by
      rw [← op_mul_apply, mul_assoc (P * Z) (1 - P) (1 - P), hq.2]
    rw [this]
    exact (norm_op_apply_le _ _).trans (by gcongr)
  have ha' : op (1 - P) (op (Z * P) v) = op ((1 - P) * Z * P) v := by
    rw [← op_mul_apply, mul_assoc]
  have hb' : op P (op (Z * (1 - P)) v) = op (P * Z * (1 - P)) v := by
    rw [← op_mul_apply, mul_assoc]
  have hZ : op Z v = op (1 - P) (op (Z * P) v) + op P (op (Z * (1 - P)) v) := by
    rw [ha', hb', map_add_apply_op, ← e]
  have hsq : ‖op Z v‖ * ‖op Z v‖ =
      ‖op ((1 - P) * Z * P) v‖ * ‖op ((1 - P) * Z * P) v‖ +
        ‖op (P * Z * (1 - P)) v‖ * ‖op (P * Z * (1 - P)) v‖ := by
    rw [hZ, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_op_eq_zero hs hi _ _),
      ha', hb']
  have h5 : ‖op ((1 - P) * Z * P) v‖ * ‖op ((1 - P) * Z * P) v‖ ≤ (K * ‖op P v‖) * (K * ‖op P v‖) :=
    mul_self_le_mul_self (norm_nonneg _) ha
  have h6 : ‖op (P * Z * (1 - P)) v‖ * ‖op (P * Z * (1 - P)) v‖ ≤
      (K * ‖op (1 - P) v‖) * (K * ‖op (1 - P) v‖) :=
    mul_self_le_mul_self (norm_nonneg _) hb
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (mul_nonneg hK (norm_nonneg v))).2 ?_
  have e4 : K * ‖v‖ * (K * ‖v‖) = K * K * (‖v‖ * ‖v‖) := by ring
  rw [e4, hv, hsq]
  nlinarith

/-! ### The band -/

open Classical in
/-- The distinct eigenvalues of `A` in `S`, as a finite set. -/
noncomputable def bandSet (hA : A.IsHermitian) (S : Set ℝ) : Finset ℝ :=
  (Finset.univ.image hA.eigenvalues).filter (· ∈ S)

theorem mem_bandSet (hA : A.IsHermitian) {S : Set ℝ} {x : ℝ} :
    x ∈ bandSet hA S ↔ (∃ j, hA.eigenvalues j = x) ∧ x ∈ S := by
  simp [bandSet]

theorem bandCount_eq (hA : A.IsHermitian) (lo hi : ℝ) :
    bandCount A lo hi = (bandSet hA (Icc lo hi)).card := by
  have : realSpectrum A ∩ Icc lo hi = ↑(bandSet hA (Icc lo hi)) := by
    ext x
    rw [mem_inter_iff, mem_realSpectrum_iff hA, Finset.mem_coe, mem_bandSet]
  rw [bandCount, this, ncard_coe_finset]

theorem bandCount_le_card (hA : A.IsHermitian) (lo hi : ℝ) :
    bandCount A lo hi ≤ Fintype.card ι := by
  rw [bandCount_eq hA]
  refine (Finset.card_le_card (t := Finset.univ.image hA.eigenvalues) fun x hx => ?_).trans
    (Finset.card_image_le.trans_eq Finset.card_univ)
  obtain ⟨⟨j, rfl⟩, -⟩ := (mem_bandSet hA).1 hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- `g` is a positive lower bound of the distances from `S` to the rest of the spectrum. -/
def GapFor (hA : A.IsHermitian) (S : Set ℝ) (g : ℝ) : Prop :=
  ∀ i j, hA.eigenvalues i ∈ S → hA.eigenvalues j ∉ S →
    0 < g ∧ g ≤ |hA.eigenvalues i - hA.eigenvalues j|

theorem bandGap_nonneg (A : Matrix ι ι ℂ) (lo hi : ℝ) : 0 ≤ bandGap A lo hi := by
  apply Real.sInf_nonneg
  rintro d ⟨x, -, y, -, rfl⟩
  exact abs_nonneg _

/-- The set of distances in `bandGap`. -/
def gapSet (A : Matrix ι ι ℂ) (lo hi : ℝ) : Set ℝ :=
  {d | ∃ x ∈ realSpectrum A ∩ Icc lo hi, ∃ y ∈ realSpectrum A \ Icc lo hi, d = |x - y|}

theorem bandGap_eq (A : Matrix ι ι ℂ) (lo hi : ℝ) : bandGap A lo hi = sInf (gapSet A lo hi) := rfl

theorem bddBelow_gapSet (A : Matrix ι ι ℂ) (lo hi : ℝ) : BddBelow (gapSet A lo hi) :=
  ⟨0, by rintro d ⟨x, -, y, -, rfl⟩; exact abs_nonneg _⟩

theorem finite_gapSet (hA : A.IsHermitian) (lo hi : ℝ) : (gapSet A lo hi).Finite := by
  refine ((finite_range hA.eigenvalues).prod (finite_range hA.eigenvalues)).image
    (fun p : ℝ × ℝ => |p.1 - p.2|) |>.subset ?_
  rintro d ⟨x, ⟨hx, -⟩, y, ⟨hy, -⟩, rfl⟩
  obtain ⟨i, rfl⟩ := (mem_realSpectrum_iff hA).1 hx
  obtain ⟨j, rfl⟩ := (mem_realSpectrum_iff hA).1 hy
  exact ⟨(_, _), ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, rfl⟩

theorem gapFor_bandGap (hA : A.IsHermitian) (lo hi : ℝ) :
    GapFor hA (Icc lo hi) (bandGap A lo hi) := by
  intro i j hi' hj
  have hmem : |hA.eigenvalues i - hA.eigenvalues j| ∈ gapSet A lo hi :=
    ⟨_, ⟨eigenvalue_mem_realSpectrum hA i, hi'⟩, _, ⟨eigenvalue_mem_realSpectrum hA j, hj⟩, rfl⟩
  refine ⟨?_, csInf_le (bddBelow_gapSet A lo hi) hmem⟩
  obtain ⟨x, ⟨-, hx⟩, y, ⟨-, hy⟩, h⟩ := Set.Nonempty.csInf_mem ⟨_, hmem⟩ (finite_gapSet hA lo hi)
  rw [bandGap_eq, h, abs_pos, sub_ne_zero]
  rintro rfl
  exact hy hx

/-! ### `hermFun` on sums, and the pieces of the projection -/

theorem hermFun_zero (hA : A.IsHermitian) : hermFun hA (fun _ => 0) = 0 := by
  rw [hermFun_const, zero_smul]

theorem hermFun_add (hA : A.IsHermitian) (f f' : ℂ → ℂ) :
    hermFun hA (fun u => f u + f' u) = hermFun hA f + hermFun hA f' := by
  have h := hermFun_sub hA (fun u => f u + f' u) f'
  simp only [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem hermFun_sum (hA : A.IsHermitian) {κ : Type*} (F : Finset κ) (f : κ → ℂ → ℂ) :
    hermFun hA (fun u => ∑ x ∈ F, f x u) = ∑ x ∈ F, hermFun hA (f x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hermFun_zero hA
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hermFun_add, ih]

theorem hermFun_ind_isHermitian (hA : A.IsHermitian) (S : Set ℝ) :
    (hermFun hA (ind S))ᴴ = hermFun hA (ind S) := by
  rw [← Matrix.star_eq_conjTranspose, hermFun_ind_star]

theorem hermFun_ind_eq_sum (hA : A.IsHermitian) (S : Set ℝ) :
    hermFun hA (ind S) = ∑ x ∈ bandSet hA S, hermFun hA (ind {x}) := by
  rw [← hermFun_sum]
  refine hermFun_congr hA fun j => ?_
  by_cases hj : hA.eigenvalues j ∈ S
  · rw [ind_ofReal_of_mem hj, Finset.sum_eq_single (hA.eigenvalues j)]
    · exact (ind_ofReal_of_mem rfl).symm
    · intro b _ hb
      exact ind_ofReal_of_notMem (fun h => hb (mem_singleton_iff.1 h).symm)
    · intro h
      exact absurd ((mem_bandSet hA).2 ⟨⟨j, rfl⟩, hj⟩) h
  · rw [ind_ofReal_of_notMem hj, Finset.sum_eq_zero]
    intro x hx
    refine ind_ofReal_of_notMem fun h => hj ?_
    rw [mem_singleton_iff.1 h]
    exact ((mem_bandSet hA).1 hx).2

/-- `Σⱼ ‖Pⱼ v‖ ≤ √m ‖v‖`. -/
theorem sum_norm_le (hA : A.IsHermitian) (S : Set ℝ) (v : EuclideanSpace ℂ ι) :
    ∑ x ∈ bandSet hA S, ‖op (hermFun hA (ind {x})) v‖ ≤ √((bandSet hA S).card : ℝ) * ‖v‖ := by
  have hsq : ∀ x, ‖op (hermFun hA (ind {x})) v‖ ^ 2 = RCLike.re ⟪op (hermFun hA (ind {x})) v, v⟫_ℂ := by
    intro x
    have hT : op (hermFun hA (ind {x})) (op (hermFun hA (ind {x})) v) = op (hermFun hA (ind {x})) v := by
      rw [← op_mul_apply, hermFun_ind_idempotent]
    have hadj : ⟪op (hermFun hA (ind {x})) v, v⟫_ℂ =
        ⟪op (hermFun hA (ind {x})) v, op (hermFun hA (ind {x})) v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, star_op_eq (hermFun_ind_isHermitian hA {x}), hT]
    rw [hadj, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hP : op (hermFun hA (ind S)) = ∑ x ∈ bandSet hA S, op (hermFun hA (ind {x})) := by
    rw [hermFun_ind_eq_sum, map_sum]
  have hbes : ∑ x ∈ bandSet hA S, ‖op (hermFun hA (ind {x})) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [hsq]
    rw [← map_sum, ← sum_inner, ← _root_.sum_apply, ← hP]
    have h1 := re_inner_le_norm (𝕜 := ℂ) (op (hermFun hA (ind S)) v) v
    have h2 : ‖op (hermFun hA (ind S)) v‖ ≤ 1 * ‖v‖ :=
      (norm_op_apply_le _ _).trans (by
        gcongr
        exact norm_le_one_of_proj (hermFun_ind_isHermitian hA S) (hermFun_ind_idempotent hA S))
    nlinarith [norm_nonneg v, norm_nonneg (op (hermFun hA (ind S)) v)]
  have hcs := sq_sum_le_card_mul_sum_sq (s := bandSet hA S)
    (f := fun x => ‖op (hermFun hA (ind {x})) v‖)
  have hle : (∑ x ∈ bandSet hA S, ‖op (hermFun hA (ind {x})) v‖) ^ 2 ≤
      (bandSet hA S).card * ‖v‖ ^ 2 :=
    hcs.trans (by gcongr)
  have hmain := Real.le_sqrt_of_sq_le hle
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)] at hmain

open Classical in
/-- JRS07's reduced resolvent at `x`, `R̂_x = Q{[A - x]Q}⁻¹Q`. -/
noncomputable def reduced (hA : A.IsHermitian) (S : Set ℝ) (x : ℝ) : Matrix ι ι ℂ :=
  hermFun hA fun u => if u.re ∈ S then 0 else (u - x)⁻¹

theorem norm_reduced_le (hA : A.IsHermitian) {S : Set ℝ} {g : ℝ} (hg0 : 0 ≤ g)
    (hgap : GapFor hA S g) {x : ℝ} (hx : x ∈ bandSet hA S) : ‖reduced hA S x‖ ≤ g⁻¹ := by
  obtain ⟨⟨i, rfl⟩, hi⟩ := (mem_bandSet hA).1 hx
  refine norm_hermFun_le hA _ (inv_nonneg.2 hg0) fun j => ?_
  by_cases hj : hA.eigenvalues j ∈ S
  · simp [hj, inv_nonneg.2 hg0]
  · obtain ⟨hgpos, hle⟩ := hgap i j hi hj
    simp only [Complex.ofReal_re, hj, ite_false, norm_inv]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact inv_anti₀ hgpos hle

/-- **`‖QZP‖ ≤ √m ‖Q[A, Z]P‖/g`**, for any matrix `Z`: JRS07's Lemma 7. -/
theorem norm_block_le (hA : A.IsHermitian) (S : Set ℝ) {g : ℝ} (hg0 : 0 ≤ g) (hgap : GapFor hA S g)
    (Z : Matrix ι ι ℂ) :
    ‖(1 - hermFun hA (ind S)) * Z * hermFun hA (ind S)‖ ≤
      √((bandSet hA S).card : ℝ) *
        ‖(1 - hermFun hA (ind S)) * (A * Z - Z * A) * hermFun hA (ind S)‖ / g := by
  set P := hermFun hA (ind S) with hPdef
  set B := (1 - P) * (A * Z - Z * A) * P with hBdef
  have hPi : P * P = P := hermFun_ind_idempotent hA S
  have hPs : Pᴴ = P := hermFun_ind_isHermitian hA S
  have hQi : (1 - P) * (1 - P) = 1 - P := (one_sub_proj hPs hPi).2
  have hcomm : A * (1 - P) = (1 - P) * A := by
    have : P * A = A * P := hermFun_ind_comm hA S
    rw [mul_sub, sub_mul, mul_one, one_mul, this]
  have hpiece : ∀ x ∈ bandSet hA S, (1 - P) * Z * P * hermFun hA (ind {x}) =
      reduced hA S x * B * hermFun hA (ind {x}) := by
    intro x hx
    obtain ⟨⟨i, rfl⟩, hi⟩ := (mem_bandSet hA).1 hx
    set px := hermFun hA (ind {hA.eigenvalues i}) with hpx
    have hPp : P * px = px := by
      rw [hPdef, hpx, hermFun_mul]
      refine hermFun_congr hA fun j => ?_
      by_cases hj : hA.eigenvalues j = hA.eigenvalues i
      · rw [hj, ind_ofReal_of_mem hi, one_mul]
      · rw [ind_ofReal_of_notMem (fun h => hj (mem_singleton_iff.1 h)), mul_zero]
    have hAp : A * px = (hA.eigenvalues i : ℂ) • px := by
      have h1 : A * px = hermFun hA fun u => u * ind {hA.eigenvalues i} u := by
        conv_lhs => rw [← hermFun_id hA (H := A)]
        rw [hpx, hermFun_mul]
      have h2 : (hA.eigenvalues i : ℂ) • px =
          hermFun hA fun u => (hA.eigenvalues i : ℂ) * ind {hA.eigenvalues i} u := by
        rw [← hermFun_mul hA (fun _ => (hA.eigenvalues i : ℂ)), hermFun_const, smul_mul_assoc,
          one_mul]
      rw [h1, h2]
      refine hermFun_congr hA fun j => ?_
      by_cases hj : hA.eigenvalues j = hA.eigenvalues i
      · rw [hj]
      · rw [ind_ofReal_of_notMem (fun h => hj (mem_singleton_iff.1 h)), mul_zero, mul_zero]
    have hrA : reduced hA S (hA.eigenvalues i) * (A - (hA.eigenvalues i : ℂ) • 1) = 1 - P := by
      have h1 : A - (hA.eigenvalues i : ℂ) • (1 : Matrix ι ι ℂ) =
          hermFun hA fun u => u - (hA.eigenvalues i : ℂ) := by
        rw [hermFun_sub hA (fun u => u) (fun _ => (hA.eigenvalues i : ℂ)), hermFun_id, hermFun_const]
      have h2 : (1 : Matrix ι ι ℂ) - P = hermFun hA fun u => 1 - ind S u := by
        rw [hermFun_sub hA (fun _ => 1) (ind S), hermFun_one]
      rw [h1, h2, reduced, hermFun_mul]
      refine hermFun_congr hA fun j => ?_
      by_cases hj : hA.eigenvalues j ∈ S
      · simp [hj, ind_ofReal_of_mem hj]
      · have hne : ((hA.eigenvalues j : ℂ) - (hA.eigenvalues i : ℂ)) ≠ 0 := by
          rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
          rintro h
          exact hj (h ▸ hi)
        simp [hj, ind_ofReal_of_notMem hj, inv_mul_cancel₀ hne]
    have hB : B * px = (A - (hA.eigenvalues i : ℂ) • 1) * ((1 - P) * Z * px) := by
      rw [hBdef]
      calc (1 - P) * (A * Z - Z * A) * P * px = (1 - P) * (A * Z - Z * A) * (P * px) := by
            simp only [mul_assoc]
        _ = (1 - P) * (A * Z - Z * A) * px := by rw [hPp]
        _ = (1 - P) * A * (Z * px) - (1 - P) * Z * (A * px) := by
            simp only [mul_sub, sub_mul, mul_assoc]
        _ = A * (1 - P) * (Z * px) - (hA.eigenvalues i : ℂ) • ((1 - P) * Z * px) := by
            rw [hcomm, hAp, mul_smul_comm]
        _ = (A - (hA.eigenvalues i : ℂ) • 1) * ((1 - P) * Z * px) := by
            rw [sub_mul A _ _, smul_mul_assoc, one_mul]
            simp only [mul_assoc]
    calc (1 - P) * Z * P * px = (1 - P) * Z * (P * px) := by simp only [mul_assoc]
      _ = (1 - P) * ((1 - P) * Z * px) := by
          rw [hPp]
          simp only [← mul_assoc]
          rw [hQi]
      _ = reduced hA S (hA.eigenvalues i) * (A - (hA.eigenvalues i : ℂ) • 1) *
            ((1 - P) * Z * px) := by rw [hrA]
      _ = reduced hA S (hA.eigenvalues i) * B * px := by
          rw [mul_assoc (reduced hA S (hA.eigenvalues i)) B, hB, mul_assoc]
  have hsum : (1 - P) * Z * P =
      ∑ x ∈ bandSet hA S, reduced hA S x * B * hermFun hA (ind {x}) := by
    calc (1 - P) * Z * P = (1 - P) * Z * P * P := by rw [mul_assoc _ P P, hPi]
      _ = (1 - P) * Z * P * ∑ x ∈ bandSet hA S, hermFun hA (ind {x}) := by
          rw [← hermFun_ind_eq_sum hA S]
      _ = ∑ x ∈ bandSet hA S, (1 - P) * Z * P * hermFun hA (ind {x}) := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl hpiece
  have hK : 0 ≤ √((bandSet hA S).card : ℝ) * ‖B‖ / g := by positivity
  refine norm_le_of_forall_apply hK fun v => ?_
  rw [hsum, map_sum, _root_.sum_apply]
  calc ‖∑ x ∈ bandSet hA S, op (reduced hA S x * B * hermFun hA (ind {x})) v‖
      ≤ ∑ x ∈ bandSet hA S, ‖op (reduced hA S x * B * hermFun hA (ind {x})) v‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ bandSet hA S, g⁻¹ * ‖B‖ * ‖op (hermFun hA (ind {x})) v‖ := by
        refine Finset.sum_le_sum fun x hx => ?_
        have e : op (reduced hA S x * B * hermFun hA (ind {x})) v =
            op (reduced hA S x * B) (op (hermFun hA (ind {x})) v) := by
          rw [op_mul_apply]
        rw [e]
        refine (norm_op_apply_le _ _).trans ?_
        gcongr
        exact norm_mul_le_of_le (norm_reduced_le hA hg0 hgap hx) le_rfl
    _ = g⁻¹ * ‖B‖ * ∑ x ∈ bandSet hA S, ‖op (hermFun hA (ind {x})) v‖ := by
        rw [Finset.mul_sum]
    _ ≤ g⁻¹ * ‖B‖ * (√((bandSet hA S).card : ℝ) * ‖v‖) := by
        gcongr
        exact sum_norm_le hA S v
    _ = √((bandSet hA S).card : ℝ) * ‖B‖ / g * ‖v‖ := by
        rw [div_eq_mul_inv]
        ring

/-- `‖PZQ‖ ≤ √m ‖P[A, Z]Q‖/g`, by taking adjoints in `norm_block_le`. -/
theorem norm_block_le' (hA : A.IsHermitian) (S : Set ℝ) {g : ℝ} (hg0 : 0 ≤ g) (hgap : GapFor hA S g)
    (Z : Matrix ι ι ℂ) :
    ‖hermFun hA (ind S) * Z * (1 - hermFun hA (ind S))‖ ≤
      √((bandSet hA S).card : ℝ) *
        ‖hermFun hA (ind S) * (A * Z - Z * A) * (1 - hermFun hA (ind S))‖ / g := by
  have h := norm_block_le hA S hg0 hgap Zᴴ
  set P := hermFun hA (ind S) with hPdef
  have hPs : Pᴴ = P := hermFun_ind_isHermitian hA S
  have hQs : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPs]
  have hAs : Aᴴ = A := hA
  have e1 : (1 - P) * Zᴴ * P = (P * Z * (1 - P))ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPs, hQs, mul_assoc]
  have e2 : (1 - P) * (A * Zᴴ - Zᴴ * A) * P = -(P * (A * Z - Z * A) * (1 - P))ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPs, hQs, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAs]
    noncomm_ring
  rwa [e1, e2, norm_neg, Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h

end QCertBench.ADIABATIC
