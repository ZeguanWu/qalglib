import QCertBench.SZEGEDYDETECT.Sanity

/-!
# SZEGEDYDETECT: the absorbing chain, Lemma 1, and the walk on the unmarked vectors

* `absorb_empty`, `halfDiscr_absorb`, `absorbingChain`: `P' = P` for `G = ∅`, and
  `D = [[P₁, 0], [0, I]]` (Sze04 pp. 10, 12).
* `startVec_eq`, `startVec_eqB`, `norm_startVec`, `mu_startVec`, `lemma1`: Sze04 Lemma 1.
* `startVecOff_eq`, `startVec_sub`, `norm_sq_startVecOff`, `norm_sq_startVec_sub`: `u'` and `u − u'`.
* `LA`, `LB`, `Pm`: `L_A s = ∑_{i ∉ G} s_i v_i`, `L_B t = ∑_{j ∉ G} t_j w_j` for the walk of `P'`, and
  `X̂ = P₁` padded with zeros. `nu_LA`, `nu_LB`: `ν L_A s = 2 L_B X̂s − L_A s` and
  `ν L_B t = 4 L_B X̂²t − 2 L_A X̂t − L_B t`, from SZEGEDYSPEC's orthonormality and discriminant.
-/

namespace QCertBench.SZEGEDYDETECT

open scoped InnerProductSpace
open Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB walkOp proj halfDiscr)

noncomputable section

universe u

set_option linter.unusedSectionVars false

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The absorbing chain -/

theorem absorb_empty (P : Matrix X X ℝ) : absorb P ∅ = P := by
  ext i j
  simp [absorb]

lemma symm_entry {P : Matrix X X ℝ} (hsym : Pᵀ = P) (i j : X) : P j i = P i j := by
  have := congrFun (congrFun hsym i) j
  rwa [Matrix.transpose_apply] at this

theorem halfDiscr_absorb {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (hsym : Pᵀ = P)
    (G : Finset X) (i j : X) :
    halfDiscr (absorb P G) i j =
      if i ∈ G ∨ j ∈ G then (if i = j then 1 else 0) else ((P i j : ℝ) : ℂ) := by
  have h0 := (mem_rowStochastic.1 hP).1
  simp only [halfDiscr, Matrix.of_apply, absorb]
  by_cases hi : i ∈ G
  · by_cases hij : i = j
    · subst hij
      simp [hi]
    · have hji : ¬ j = i := fun h => hij h.symm
      by_cases hj : j ∈ G <;> simp [hi, hj, hij, hji]
  · by_cases hj : j ∈ G
    · have hij : ¬ i = j := fun h => hi (by rw [h]; exact hj)
      have hji : ¬ j = i := fun h => hij h.symm
      simp [hi, hj, hij, hji]
    · simp only [hi, hj, or_self, ite_false]
      rw [symm_entry hsym i j, Real.sqrt_mul_self (h0 i j)]

theorem absorbingChain : AbsorbingChain.{u} := by
  intro X _ _ P G hP hsym
  exact ⟨Sanity.absorb_stochastic hP G, fun h => by subst h; exact absorb_empty P,
    halfDiscr_absorb hP hsym G⟩

/-! ## Lemma 1 -/

lemma sqrt_div_eq {p : ℝ} (hp : 0 ≤ p) (n : ℝ) :
    ((Real.sqrt (p / n) : ℝ) : ℂ) = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (Real.sqrt p : ℂ) := by
  rw [Real.sqrt_div hp n]
  push_cast
  ring

/-- The coefficient `1/√n`. -/
abbrev cn (X : Type*) [Fintype X] : ℂ := (((Real.sqrt (Fintype.card X))⁻¹ : ℝ) : ℂ)

theorem startVec_eq {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) :
    startVec P = ∑ i, cn X • walkA P i := by
  have h0 := (mem_rowStochastic.1 hP).1
  simp only [startVec, walkA, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sqrt_div_eq (h0 i j)]

theorem startVec_eqB {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (hsym : Pᵀ = P) :
    startVec P = ∑ j, cn X • walkB P j := by
  have h0 := (mem_rowStochastic.1 hP).1
  simp only [startVec, walkB, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [sqrt_div_eq (h0 i j), symm_entry hsym]

/-- `‖∑_{i ∈ s} r v_i‖² = |s| r²` for an orthonormal family. -/
lemma norm_sq_sum_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    {v : ι → H} (hv : Orthonormal ℂ v) (s : Finset ι) (r : ℝ) :
    ‖∑ i ∈ s, ((r : ℝ) : ℂ) • v i‖ ^ 2 = s.card * r ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hv.inner_sum]
  simp only [Complex.conj_ofReal, Finset.sum_const, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, RCLike.re_to_complex,
    Complex.ofReal_re]
  ring

omit [DecidableEq X] in
lemma card_mul_inv_sq [Nonempty X] (k : ℕ) :
    (k : ℝ) * ((Real.sqrt (Fintype.card X))⁻¹) ^ 2 = k / Fintype.card X := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [inv_pow, Real.sq_sqrt hn.le, div_eq_mul_inv]

theorem norm_startVec [Nonempty X] {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) :
    ‖startVec P‖ = 1 := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h := norm_sq_sum_const (SZEGEDYSPEC.orthonormal_walkA hP) Finset.univ
    (Real.sqrt (Fintype.card X))⁻¹
  rw [← startVec_eq hP, Finset.card_univ, card_mul_inv_sq, div_self hn.ne'] at h
  rw [← Real.sqrt_sq (norm_nonneg (startVec P)), h, Real.sqrt_one]

/-- `proj v (∑ c • v i) = ∑ c • v i` for orthonormal `v`. -/
lemma proj_sum_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    [Fintype ι] {v : ι → H} (hv : Orthonormal ℂ v) (c : ℂ) :
    proj v (∑ i, c • v i) = ∑ i, c • v i := by
  rw [SZEGEDYSPEC.proj_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hv.inner_right_fintype (fun _ => c) k]

theorem mu_startVec {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (hsym : Pᵀ = P) :
    mu P (startVec P) = startVec P := by
  have hA : proj (walkA P) (startVec P) = startVec P := by
    rw [startVec_eq hP]; exact proj_sum_const (SZEGEDYSPEC.orthonormal_walkA hP) _
  have hB : proj (walkB P) (startVec P) = startVec P := by
    rw [startVec_eqB hP hsym]; exact proj_sum_const (SZEGEDYSPEC.orthonormal_walkB hP) _
  rw [mu, SZEGEDYSPEC.walkOp_eq, hA, hB]
  module

theorem lemma1 : Lemma1.{u} := by
  intro X _ _ _ P hP hsym
  exact ⟨startVec_eq hP, startVec_eqB hP hsym, norm_startVec hP, mu_startVec hP hsym⟩

theorem mu_pow_startVec {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (hsym : Pᵀ = P)
    (K : ℕ) : (mu P ^ K) (startVec P) = startVec P := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [pow_succ']
    exact (congrArg (mu P) ih).trans (mu_startVec hP hsym)

/-! ## `u'` and `u − u'` -/

theorem walkA_absorb {P : Matrix X X ℝ} {G : Finset X} {i : X} (hi : i ∉ G) :
    walkA (absorb P G) i = walkA P i := by
  simp [walkA, absorb, hi]

theorem startVecOff_eq {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (G : Finset X) :
    startVecOff P G = ∑ i ∈ Finset.univ.filter (· ∉ G), cn X • walkA P i := by
  have h0 := (mem_rowStochastic.1 hP).1
  simp only [startVecOff, walkA, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sqrt_div_eq (h0 i j)]

theorem startVec_sub {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (G : Finset X) :
    startVec P - startVecOff P G = ∑ i ∈ Finset.univ.filter (· ∈ G), cn X • walkA P i := by
  rw [startVec_eq hP, startVecOff_eq hP G, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (· ∈ G)]
  simp

theorem norm_sq_startVecOff [Nonempty X] {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (G : Finset X) :
    ‖startVecOff P G‖ ^ 2 = 1 - (G.card : ℝ) / Fintype.card X := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [startVecOff_eq hP G, norm_sq_sum_const (SZEGEDYSPEC.orthonormal_walkA hP), card_mul_inv_sq]
  have hG : (Finset.univ.filter (· ∉ G)) = Gᶜ := by ext; simp
  rw [hG, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ G)]
  field_simp

theorem norm_sq_startVec_sub [Nonempty X] {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (G : Finset X) :
    ‖startVec P - startVecOff P G‖ ^ 2 = (G.card : ℝ) / Fintype.card X := by
  rw [startVec_sub hP G, norm_sq_sum_const (SZEGEDYSPEC.orthonormal_walkA hP), card_mul_inv_sq]
  have hG : (Finset.univ.filter (· ∈ G)) = G := by ext; simp
  rw [hG]

/-! ## The walk on the unmarked vectors -/

/-- Coefficients off `G`, as complex numbers. -/
def offC (G : Finset X) (s : X → ℝ) (i : X) : ℂ :=
  if i ∈ G then 0 else ((s i : ℝ) : ℂ)

/-- `L_A s = ∑_{i ∉ G} s_i v_i`, `v_i` the vectors of the walk of `P'`. -/
def LA (P : Matrix X X ℝ) (G : Finset X) (s : X → ℝ) : EuclideanSpace ℂ (X × X) :=
  ∑ i, offC G s i • walkA (absorb P G) i

/-- `L_B t = ∑_{j ∉ G} t_j w_j`. -/
def LB (P : Matrix X X ℝ) (G : Finset X) (t : X → ℝ) : EuclideanSpace ℂ (X × X) :=
  ∑ j, offC G t j • walkB (absorb P G) j

/-- `X̂`: `P₁` padded with zeros on the rows and columns of `G`. -/
def Pm (P : Matrix X X ℝ) (G : Finset X) : Matrix X X ℝ :=
  Matrix.of fun i j => if i ∈ G ∨ j ∈ G then 0 else P i j

variable {P : Matrix X X ℝ} {G : Finset X}

lemma offC_add (s s' : X → ℝ) (i : X) : offC G (s + s') i = offC G s i + offC G s' i := by
  simp only [offC, Pi.add_apply]; split_ifs <;> push_cast <;> ring

lemma offC_smul (r : ℝ) (s : X → ℝ) (i : X) : offC G (r • s) i = (r : ℂ) * offC G s i := by
  simp only [offC, Pi.smul_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring

lemma offC_sub (s s' : X → ℝ) (i : X) : offC G (s - s') i = offC G s i - offC G s' i := by
  simp only [offC, Pi.sub_apply]; split_ifs <;> push_cast <;> ring

lemma LA_add (s s' : X → ℝ) : LA P G (s + s') = LA P G s + LA P G s' := by
  simp only [LA, offC_add, add_smul, Finset.sum_add_distrib]

lemma LA_sub (s s' : X → ℝ) : LA P G (s - s') = LA P G s - LA P G s' := by
  simp only [LA, offC_sub, sub_smul, Finset.sum_sub_distrib]

lemma LA_smul (r : ℝ) (s : X → ℝ) : LA P G (r • s) = (r : ℂ) • LA P G s := by
  simp only [LA, offC_smul, Finset.smul_sum, smul_smul]

lemma LB_add (t t' : X → ℝ) : LB P G (t + t') = LB P G t + LB P G t' := by
  simp only [LB, offC_add, add_smul, Finset.sum_add_distrib]

lemma LB_sub (t t' : X → ℝ) : LB P G (t - t') = LB P G t - LB P G t' := by
  simp only [LB, offC_sub, sub_smul, Finset.sum_sub_distrib]

lemma LB_smul (r : ℝ) (t : X → ℝ) : LB P G (r • t) = (r : ℂ) • LB P G t := by
  simp only [LB, offC_smul, Finset.smul_sum, smul_smul]

lemma LB_zero : LB P G 0 = 0 := by
  simp [LB, offC]

lemma Pm_transpose (hsym : Pᵀ = P) : (Pm P G)ᵀ = Pm P G := by
  ext i j
  simp only [Matrix.transpose_apply, Pm, Matrix.of_apply, or_comm]
  split_ifs
  · rfl
  · exact symm_entry hsym i j

lemma Pm_mulVec_of_mem (v : X → ℝ) {i : X} (hi : i ∈ G) : (Pm P G *ᵥ v) i = 0 := by
  simp [Pm, mulVec, dotProduct, hi]

omit [Fintype X] in
lemma offC_of_vanish {s : X → ℝ} (hs : ∀ i ∈ G, s i = 0) (i : X) : offC G s i = (s i : ℂ) := by
  by_cases hi : i ∈ G
  · simp [offC, hi, hs i hi]
  · simp [offC, hi]

section Inner

variable (hP : P ∈ rowStochastic ℝ X) (hsym : Pᵀ = P)
include hP

lemma orthoA : Orthonormal ℂ (walkA (absorb P G)) :=
  SZEGEDYSPEC.orthonormal_walkA (Sanity.absorb_stochastic hP G)

lemma orthoB : Orthonormal ℂ (walkB (absorb P G)) :=
  SZEGEDYSPEC.orthonormal_walkB (Sanity.absorb_stochastic hP G)

lemma inner_walkA_LA (k : X) (s : X → ℝ) : ⟪walkA (absorb P G) k, LA P G s⟫_ℂ = offC G s k :=
  (orthoA hP).inner_right_fintype _ k

lemma inner_walkB_LB (k : X) (t : X → ℝ) : ⟪walkB (absorb P G) k, LB P G t⟫_ℂ = offC G t k :=
  (orthoB hP).inner_right_fintype _ k

include hsym

lemma inner_vw (i j : X) :
    ⟪walkA (absorb P G) i, walkB (absorb P G) j⟫_ℂ =
      if i ∈ G ∨ j ∈ G then (if i = j then 1 else 0) else ((P i j : ℝ) : ℂ) := by
  rw [SZEGEDYSPEC.inner_walkA_walkB (Sanity.absorb_stochastic hP G), ← halfDiscr_absorb hP hsym]
  rfl

lemma inner_walkB_LA (j : X) (s : X → ℝ) :
    ⟪walkB (absorb P G) j, LA P G s⟫_ℂ = offC G (Pm P G *ᵥ s) j := by
  rw [LA, inner_sum]
  have hterm : ∀ i, ⟪walkB (absorb P G) j, offC G s i • walkA (absorb P G) i⟫_ℂ =
      offC G s i * (starRingEnd ℂ) ⟪walkA (absorb P G) i, walkB (absorb P G) j⟫_ℂ := fun i => by
    rw [inner_smul_right, inner_conj_symm]
  simp_rw [hterm, inner_vw hP hsym]
  simp only [offC, Pm, mulVec, dotProduct, Matrix.of_apply]
  by_cases hj : j ∈ G
  · simp only [hj, or_true, ite_true]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ G
    · simp [hi]
    · have hij : ¬ i = j := fun h => hi (by rw [h]; exact hj)
      simp [hi, hij]
  · simp only [hj, or_false, ite_false]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ G
    · simp [hi]
    · simp only [hi, hj, or_self, ite_false, Complex.conj_ofReal]
      rw [symm_entry hsym j i]
      push_cast
      ring

lemma inner_walkA_LB (i : X) (t : X → ℝ) :
    ⟪walkA (absorb P G) i, LB P G t⟫_ℂ = offC G (Pm P G *ᵥ t) i := by
  rw [LB, inner_sum]
  simp_rw [inner_smul_right, inner_vw hP hsym]
  simp only [offC, Pm, mulVec, dotProduct, Matrix.of_apply]
  by_cases hi : i ∈ G
  · simp only [hi, true_or, ite_true]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ G
    · simp [hj]
    · have hij : ¬ i = j := fun h => hj (by rw [← h]; exact hi)
      simp [hj, hij]
  · simp only [hi, false_or, ite_false]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ G
    · simp [hj]
    · simp only [hj, ite_false]
      push_cast
      ring

omit hsym in
lemma proj_v_LA (s : X → ℝ) : proj (walkA (absorb P G)) (LA P G s) = LA P G s := by
  rw [SZEGEDYSPEC.proj_eq_sum]
  simp_rw [inner_walkA_LA hP]
  rfl

omit hsym in
lemma proj_w_LB (t : X → ℝ) : proj (walkB (absorb P G)) (LB P G t) = LB P G t := by
  rw [SZEGEDYSPEC.proj_eq_sum]
  simp_rw [inner_walkB_LB hP]
  rfl

lemma proj_w_LA (s : X → ℝ) :
    proj (walkB (absorb P G)) (LA P G s) = LB P G (Pm P G *ᵥ s) := by
  rw [SZEGEDYSPEC.proj_eq_sum]
  simp_rw [inner_walkB_LA hP hsym]
  rfl

lemma proj_v_LB (t : X → ℝ) :
    proj (walkA (absorb P G)) (LB P G t) = LA P G (Pm P G *ᵥ t) := by
  rw [SZEGEDYSPEC.proj_eq_sum]
  simp_rw [inner_walkA_LB hP hsym]
  rfl

/-- `ν L_A s = 2 L_B X̂s − L_A s`. -/
theorem nu_LA (s : X → ℝ) :
    nu P G (LA P G s) = (2 : ℂ) • LB P G (Pm P G *ᵥ s) - LA P G s := by
  rw [nu, SZEGEDYSPEC.walkOp_eq, proj_v_LA hP, proj_w_LA hP hsym]
  module

/-- `ν L_B t = 4 L_B X̂²t − 2 L_A X̂t − L_B t`. -/
theorem nu_LB (t : X → ℝ) :
    nu P G (LB P G t) = (4 : ℂ) • LB P G (Pm P G *ᵥ (Pm P G *ᵥ t)) -
      (2 : ℂ) • LA P G (Pm P G *ᵥ t) - LB P G t := by
  rw [nu, SZEGEDYSPEC.walkOp_eq, proj_v_LB hP hsym, proj_w_LA hP hsym, proj_w_LB hP]
  module

omit hsym in
/-- `⟪L_A s, L_A s'⟫ = s ⬝ s'` for `s` vanishing on `G`. -/
lemma inner_LA_LA {s : X → ℝ} (hs : ∀ i ∈ G, s i = 0) (s' : X → ℝ) :
    ⟪LA P G s, LA P G s'⟫_ℂ = ((s ⬝ᵥ s' : ℝ) : ℂ) := by
  conv_lhs => rw [LA]
  rw [sum_inner]
  simp_rw [inner_smul_left, inner_walkA_LA hP, offC_of_vanish hs]
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ G
  · simp [offC, hi, hs i hi]
  · simp [offC, hi]

omit hsym in
lemma inner_LB_LB {t : X → ℝ} (ht : ∀ i ∈ G, t i = 0) (t' : X → ℝ) :
    ⟪LB P G t, LB P G t'⟫_ℂ = ((t ⬝ᵥ t' : ℝ) : ℂ) := by
  conv_lhs => rw [LB]
  rw [sum_inner]
  simp_rw [inner_smul_left, inner_walkB_LB hP, offC_of_vanish ht]
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ G
  · simp [offC, hi, ht i hi]
  · simp [offC, hi]

/-- `⟪L_A s, L_B t⟫ = s ⬝ X̂t` for `s` vanishing on `G`. -/
lemma inner_LA_LB {s : X → ℝ} (hs : ∀ i ∈ G, s i = 0) (t : X → ℝ) :
    ⟪LA P G s, LB P G t⟫_ℂ = ((s ⬝ᵥ (Pm P G *ᵥ t) : ℝ) : ℂ) := by
  conv_lhs => rw [LA]
  rw [sum_inner]
  simp_rw [inner_smul_left, inner_walkA_LB hP hsym, offC_of_vanish hs]
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ G
  · simp [offC, hi, hs i hi]
  · simp [offC, hi]

end Inner

/-- `u' = L_A c`, `c = (1/√n) 1_{[n] ∖ G}`. -/
def cvec (X : Type*) [Fintype X] [DecidableEq X] (G : Finset X) : X → ℝ :=
  fun i => if i ∈ G then 0 else (Real.sqrt (Fintype.card X))⁻¹

lemma cvec_vanish (i : X) (hi : i ∈ G) : cvec X G i = 0 := by
  simp [cvec, hi]

theorem startVecOff_eq_LA (hP : P ∈ rowStochastic ℝ X) :
    startVecOff P G = LA P G (cvec X G) := by
  rw [startVecOff_eq hP G, LA, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ G
  · simp [offC, hi]
  · simp [offC, hi, cvec, walkA_absorb hi]

end

end QCertBench.SZEGEDYDETECT
