import QCertBench.SPANALG.Basic

/-!
# SPANALG: witnesses, Lemma 2.2, and the minima of Definition 2.3

Proof module.

* `span_avail_eq_range`, `eval_eq_one_iff`: `f_P(x) = 1` iff `|t⟩ ∈ Range(AΠ(x))` iff there is a witness
  `AΠ(x)|w⟩ = |t⟩` (Lemma 2.2, first form).
* `eval_eq_zero_iff`: `f_P(x) = 0` iff there is a witness `⟨t|w'⟩ = 1`, `Π(x)A†|w'⟩ = 0`: a linear
  functional that vanishes on the span of the available vectors and not on `|t⟩` (the text after
  Lemma 2.2, p. 7).
* `lemma22_claim`: both forms.
* `exists_min_affine`, `wsizeAttained_claim`: a norm `‖L w‖` on an affine subspace has a minimum (the
  nearest point of a finite-dimensional subspace), so the minima of (2.5), (2.6) exist.
-/

namespace QCertBench.SPANALG

open Matrix Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace SpanProgram

variable {n : ℕ} {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (P : SpanProgram n ι I)

lemma proj_apply (x : Fin n → Fin 2) (w : I → ℂ) (i : I) :
    (P.Proj x *ᵥ w) i = if P.Avail x i then w i else 0 := by
  simp only [Proj, mulVec_diagonal]
  split_ifs <;> simp

lemma proj_conjTranspose (x : Fin n → Fin 2) : (P.Proj x)ᴴ = P.Proj x := by
  ext i j
  simp only [Proj, conjTranspose_apply, diagonal_apply]
  by_cases h : j = i
  · subst h
    split_ifs <;> simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp

lemma proj_proj (x : Fin n → Fin 2) (w : I → ℂ) : P.Proj x *ᵥ (P.Proj x *ᵥ w) = P.Proj x *ᵥ w := by
  funext i
  simp only [proj_apply]
  split_ifs <;> rfl

lemma one_sub_proj_apply (x : Fin n → Fin 2) (w : I → ℂ) (i : I) :
    ((1 - P.Proj x) *ᵥ w) i = if P.Avail x i then 0 else w i := by
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, proj_apply]
  split_ifs <;> simp

lemma A_mulVec (w : I → ℂ) : P.A *ᵥ w = ∑ i, w i • P.vec i := by
  funext k
  simp [A, mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma Ah_mulVec_apply (w : ι → ℂ) (i : I) : (P.Aᴴ *ᵥ w) i = ip (P.vec i) w := by
  simp [A, mulVec, dotProduct, conjTranspose_apply, ip_apply]

/-- **The first form of Lemma 2.2**: `Span{|v_i⟩ : i ∈ I(x)} = Range(AΠ(x))`. -/
lemma span_avail_eq_range (x : Fin n → Fin 2) :
    Submodule.span ℂ (P.vec '' {i | P.Avail x i}) = LinearMap.range (P.A * P.Proj x).mulVecLin := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    rw [Matrix.mulVecLin_apply, ← mulVec_mulVec]
    have hp : P.Proj x *ᵥ Pi.single i 1 = Pi.single i 1 := by
      funext j
      rw [proj_apply]
      by_cases hj : j = i
      · subst hj
        simp [show P.Avail x j from hi]
      · simp [hj]
    rw [hp, A_mulVec]
    simp [Pi.single_apply]
  · rintro _ ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, A_mulVec]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [proj_apply]
    split_ifs with h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
    · simp

lemma eval_eq_one_iff_mem (x : Fin n → Fin 2) :
    P.eval x = 1 ↔ P.target ∈ Submodule.span ℂ (P.vec '' {i | P.Avail x i}) := by
  unfold eval
  split_ifs with h
  · simp [h]
  · simp [h]

lemma eval_cases (x : Fin n → Fin 2) : P.eval x = 0 ∨ P.eval x = 1 := by
  unfold eval
  split_ifs <;> simp

lemma eval_eq_zero_iff_ne (x : Fin n → Fin 2) : P.eval x = 0 ↔ P.eval x ≠ 1 := by
  rcases P.eval_cases x with h | h <;> simp [h]

lemma eval_eq_one_iff (x : Fin n → Fin 2) : P.eval x = 1 ↔ ∃ w, P.IsWitness1 x w := by
  rw [eval_eq_one_iff_mem, span_avail_eq_range]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, by rw [IsWitness1, mulVec_mulVec]; exact hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, by rw [Matrix.mulVecLin_apply, ← mulVec_mulVec]; exact hw⟩

/-- A witness for `f_P(x) = 0` excludes `f_P(x) = 1`. -/
lemma eval_zero_of_witness0 {x : Fin n → Fin 2} {w : ι → ℂ} (hw : P.IsWitness0 x w) :
    P.eval x = 0 := by
  rw [eval_eq_zero_iff_ne]
  intro h1
  obtain ⟨u, hu⟩ := (P.eval_eq_one_iff x).1 h1
  have h := hw.1
  rw [← hu, mulVec_ip, mulVec_ip, proj_conjTranspose, hw.2, ip_zero_right] at h
  exact zero_ne_one h

/-- For `f_P(x) = 0` there is a witness `⟨t|w'⟩ = 1`, `Π(x)A†|w'⟩ = 0`. -/
lemma exists_witness0 {x : Fin n → Fin 2} (h : P.eval x = 0) : ∃ w, P.IsWitness0 x w := by
  have hnot : P.target ∉ Submodule.span ℂ (P.vec '' {i | P.Avail x i}) := by
    intro hm
    have := (P.eval_eq_one_iff_mem x).2 hm
    rw [h] at this
    exact absurd this (by decide)
  obtain ⟨f, hft, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  let g : (ι → ℂ) →ₗ[ℂ] ℂ := (f P.target)⁻¹ • f
  have hgt : g P.target = 1 := by simp [g, hft]
  have hgv : ∀ i, P.Avail x i → g (P.vec i) = 0 := by
    intro i hi
    have : P.vec i ∈ LinearMap.ker f := hker (Submodule.subset_span ⟨i, hi, rfl⟩)
    simp [g, LinearMap.mem_ker.1 this]
  let w : ι → ℂ := fun k => star (g (Pi.single k 1))
  have hw : ∀ v, ip w v = g v := by
    intro v
    rw [ip_apply]
    conv_rhs => rw [pi_eq_sum_univ v]
    simp only [map_sum, map_smul, smul_eq_mul, w, star_star]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  refine ⟨w, ?_, ?_⟩
  · rw [← star_ip, hw, hgt, star_one]
  · funext i
    rw [proj_apply]
    split_ifs with hi
    · rw [Ah_mulVec_apply, ← star_ip, hw, hgv i hi, star_zero]
      rfl
    · rfl

lemma eval_eq_zero_iff (x : Fin n → Fin 2) : P.eval x = 0 ↔ ∃ w, P.IsWitness0 x w :=
  ⟨P.exists_witness0, fun ⟨_, hw⟩ => P.eval_zero_of_witness0 hw⟩

end SpanProgram

/-! ## Lemma 2.2 -/

lemma vecMulVec_mulVec_apply {m : Type*} [Fintype m] (a b u : m → ℂ) (k : m) :
    (Matrix.vecMulVec a b *ᵥ u) k = a k * (b ⬝ᵥ u) := by
  simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem lemma22_claim : Lemma22 := by
  intro n ι I _ _ _ _ P x
  refine ⟨?_, fun ht => ?_⟩
  · rw [P.eval_eq_one_iff_mem, P.span_avail_eq_range]
  · have htt : (sqNorm P.target : ℂ) ≠ 0 := by
      exact_mod_cast (sqNorm_pos_of_ne_zero ht).ne'
    -- `(1 − |t⟩⟨t|/‖t‖²)u = u − (⟨t|u⟩/‖t‖²)|t⟩`
    have hPt : ∀ u : ι → ℂ, (1 - ((sqNorm P.target : ℂ)⁻¹) •
        Matrix.vecMulVec P.target (star P.target)) *ᵥ u =
          u - ((sqNorm P.target : ℂ)⁻¹ * ip P.target u) • P.target := by
      intro u
      funext k
      rw [sub_mulVec, one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, vecMulVec_mulVec_apply, smul_eq_mul, smul_eq_mul]
      simp only [ip]
      ring
    constructor
    · intro h0
      obtain ⟨w, hw1, hw2⟩ := P.exists_witness0 h0
      refine ⟨P.target - (sqNorm P.target : ℂ) • w, ?_⟩
      rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, hPt]
      have hip : ip P.target (P.target - (sqNorm P.target : ℂ) • w) = 0 := by
        rw [ip_sub_right, ip_smul_right, hw1, ip_self]
        ring
      rw [hip, mul_zero, zero_smul, sub_zero, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, hw2,
        smul_zero, sub_zero]
    · rintro ⟨u, hu⟩
      rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, hPt] at hu
      set w0 := P.target - (u - ((sqNorm P.target : ℂ)⁻¹ * ip P.target u) • P.target) with hw0
      have hw0A : P.Proj x *ᵥ (P.Aᴴ *ᵥ w0) = 0 := by
        rw [hw0, mulVec_sub, mulVec_sub, hu, sub_self]
      have hw0t : ip P.target w0 = (sqNorm P.target : ℂ) := by
        rw [hw0, ip_sub_right, ip_sub_right, ip_smul_right, ip_self]
        field_simp
        ring
      refine P.eval_zero_of_witness0 (w := ((sqNorm P.target : ℂ)⁻¹) • w0) ⟨?_, ?_⟩
      · rw [ip_smul_right, hw0t, inv_mul_cancel₀ htt]
      · rw [mulVec_smul, mulVec_smul, hw0A, smul_zero]

/-! ## The minima of Definition 2.3 -/

/-- A norm `‖L w‖` has a minimum on every affine subspace `w₀ + K`. -/
lemma exists_min_affine {E F : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (L : E →ₗ[ℂ] F) (K : Submodule ℂ E) (w0 : E) :
    ∃ k ∈ K, ∀ k' ∈ K, ‖L (w0 + k)‖ ≤ ‖L (w0 + k')‖ := by
  let K' : Submodule ℂ F := K.map L
  have hc : IsComplete (K' : Set F) := by
    rw [← completeSpace_coe_iff_isComplete]
    exact FiniteDimensional.complete ℂ K'
  obtain ⟨v, hv, hmin⟩ := Submodule.exists_norm_eq_iInf_of_complete_subspace K' hc (-L w0)
  obtain ⟨k, hk, rfl⟩ := Submodule.mem_map.1 hv
  refine ⟨k, hk, fun k' hk' => ?_⟩
  have h1 : ‖L (w0 + k)‖ = ‖-L w0 - L k‖ := by
    rw [map_add, ← norm_neg]
    congr 1
    abel
  have h2 : ‖L (w0 + k')‖ = ‖-L w0 - L k'‖ := by
    rw [map_add, ← norm_neg]
    congr 1
    abel
  rw [h1, h2, hmin]
  have hb : BddBelow (Set.range fun w : K' => ‖-L w0 - (w : F)‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hb ⟨L k', Submodule.mem_map_of_mem hk'⟩

/-- The squared length as the norm of a linear map into `EuclideanSpace`. -/
lemma sqNorm_mulVec_eq {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m'] (M : Matrix m m' ℂ)
    (w : m' → ℂ) :
    sqNorm (M *ᵥ w) = ‖(WithLp.linearEquiv 2 ℂ (m → ℂ)).symm.toLinearMap ∘ₗ M.mulVecLin $ w‖ ^ 2 := by
  rw [sqNorm_eq_norm_sq]
  rfl

namespace SpanProgram

variable {n : ℕ} {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (P : SpanProgram n ι I)

/-- The minimum of (2.5) exists. -/
lemma isLeast_one {x : Fin n → Fin 2} (s : Fin n → ℝ) (h : P.eval x = 1) :
    IsLeast {r | ∃ w, P.IsWitness1 x w ∧ r = sqNorm (P.Smat s *ᵥ w)} (P.wsize s x) := by
  obtain ⟨w0, hw0⟩ := (P.eval_eq_one_iff x).1 h
  let L := (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm.toLinearMap ∘ₗ (P.Smat s).mulVecLin
  obtain ⟨k, hk, hmin⟩ := exists_min_affine L (LinearMap.ker (P.A * P.Proj x).mulVecLin) w0
  have hwit : ∀ k ∈ LinearMap.ker (P.A * P.Proj x).mulVecLin, P.IsWitness1 x (w0 + k) := by
    intro k hk
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hk
    rw [IsWitness1, mulVec_mulVec, mulVec_add, hk, add_zero, ← mulVec_mulVec]
    exact hw0
  have hleast : IsLeast {r | ∃ w, P.IsWitness1 x w ∧ r = sqNorm (P.Smat s *ᵥ w)}
      (sqNorm (P.Smat s *ᵥ (w0 + k))) := by
    refine ⟨⟨w0 + k, hwit k hk, rfl⟩, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    have hk' : w - w0 ∈ LinearMap.ker (P.A * P.Proj x).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec]
      rw [IsWitness1] at hw
      rw [hw, hw0, sub_self]
    have := hmin _ hk'
    rw [add_sub_cancel] at this
    rw [sqNorm_mulVec_eq, sqNorm_mulVec_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hw : P.wsize s x = sqNorm (P.Smat s *ᵥ (w0 + k)) := by
    unfold wsize
    rw [ite_eq_left h, hleast.csInf_eq]
  rw [hw]
  exact hleast

/-- The witnesses for `f_P(x) = 0` with `⟨t|w'⟩ = 0` in place of `1`: a subspace. -/
def zeroWitnessDir (x : Fin n → Fin 2) : Submodule ℂ (ι → ℂ) where
  carrier := {k | ip P.target k = 0 ∧ P.Proj x *ᵥ (P.Aᴴ *ᵥ k) = 0}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨by rw [ip_add_right, ha1, hb1, add_zero], ?_⟩
    rw [mulVec_add, mulVec_add, ha2, hb2, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    refine ⟨by rw [ip_smul_right, ha1, mul_zero], ?_⟩
    rw [mulVec_smul, mulVec_smul, ha2, smul_zero]

/-- The minimum of (2.6) exists. -/
lemma isLeast_zero {x : Fin n → Fin 2} (s : Fin n → ℝ) (h : P.eval x = 0) :
    IsLeast {r | ∃ w, P.IsWitness0 x w ∧ r = sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ w))} (P.wsize s x) := by
  obtain ⟨w0, hw0⟩ := P.exists_witness0 h
  let L := (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm.toLinearMap ∘ₗ (P.Smat s * P.Aᴴ).mulVecLin
  obtain ⟨k, hk, hmin⟩ := exists_min_affine L (P.zeroWitnessDir x) w0
  have hwit : ∀ k ∈ P.zeroWitnessDir x, P.IsWitness0 x (w0 + k) := by
    rintro k ⟨hk1, hk2⟩
    refine ⟨by rw [ip_add_right, hw0.1, hk1, add_zero], ?_⟩
    rw [mulVec_add, mulVec_add, hw0.2, hk2, add_zero]
  have hcost : ∀ w : ι → ℂ, sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ w)) = ‖L w‖ ^ 2 := by
    intro w
    rw [mulVec_mulVec, sqNorm_mulVec_eq]
  have hleast : IsLeast {r | ∃ w, P.IsWitness0 x w ∧ r = sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ w))}
      (sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ (w0 + k)))) := by
    refine ⟨⟨w0 + k, hwit k hk, rfl⟩, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    have hk' : w - w0 ∈ P.zeroWitnessDir x := by
      refine ⟨by rw [ip_sub_right, hw.1, hw0.1, sub_self], ?_⟩
      rw [mulVec_sub, mulVec_sub, hw.2, hw0.2, sub_self]
    have := hmin _ hk'
    rw [add_sub_cancel] at this
    rw [hcost, hcost]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hw : P.wsize s x = sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ (w0 + k))) := by
    unfold wsize
    rw [ite_eq_right (by rw [h]; decide), hleast.csInf_eq]
  rw [hw]
  exact hleast

lemma wsize_nonneg (s : Fin n → ℝ) (x : Fin n → Fin 2) : 0 ≤ P.wsize s x := by
  rcases P.eval_cases x with h | h
  · obtain ⟨⟨w, -, hw⟩, -⟩ := P.isLeast_zero s h
    rw [hw]
    exact sqNorm_nonneg _
  · obtain ⟨⟨w, -, hw⟩, -⟩ := P.isLeast_one s h
    rw [hw]
    exact sqNorm_nonneg _

/-- An optimal witness for `f_P(x) = 1`. -/
lemma exists_opt_one {x : Fin n → Fin 2} (s : Fin n → ℝ) (h : P.eval x = 1) :
    ∃ w, P.IsWitness1 x w ∧ sqNorm (P.Smat s *ᵥ w) = P.wsize s x := by
  obtain ⟨⟨w, hw, he⟩, -⟩ := P.isLeast_one s h
  exact ⟨w, hw, he.symm⟩

/-- An optimal witness for `f_P(x) = 0`. -/
lemma exists_opt_zero {x : Fin n → Fin 2} (s : Fin n → ℝ) (h : P.eval x = 0) :
    ∃ w, P.IsWitness0 x w ∧ sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ w)) = P.wsize s x := by
  obtain ⟨⟨w, hw, he⟩, -⟩ := P.isLeast_zero s h
  exact ⟨w, hw, he.symm⟩

lemma wsize_le_one {x : Fin n → Fin 2} (s : Fin n → ℝ) (h : P.eval x = 1) {w : I → ℂ}
    (hw : P.IsWitness1 x w) : P.wsize s x ≤ sqNorm (P.Smat s *ᵥ w) :=
  (P.isLeast_one s h).2 ⟨w, hw, rfl⟩

lemma wsize_le_zero {x : Fin n → Fin 2} (s : Fin n → ℝ) {w : ι → ℂ} (hw : P.IsWitness0 x w) :
    P.wsize s x ≤ sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ w)) :=
  (P.isLeast_zero s (P.eval_zero_of_witness0 hw)).2 ⟨w, hw, rfl⟩

lemma wsize_le_wsizeOn (s : Fin n → ℝ) {D : Finset (Fin n → Fin 2)} {x : Fin n → Fin 2}
    (hx : x ∈ D) : P.wsize s x ≤ P.wsizeOn s D := by
  unfold wsizeOn
  exact le_ciSup (f := fun y : D => P.wsize s y) (Set.finite_range _).bddAbove ⟨x, hx⟩

lemma wsizeOn_nonneg (s : Fin n → ℝ) (D : Finset (Fin n → Fin 2)) : 0 ≤ P.wsizeOn s D := by
  unfold wsizeOn
  exact Real.iSup_nonneg fun x => P.wsize_nonneg s x

end SpanProgram

theorem wsizeAttained_claim : WsizeAttained := by
  intro n ι I _ _ _ _ P s x _
  exact ⟨P.isLeast_one s, P.isLeast_zero s⟩

end

end QCertBench.SPANALG
