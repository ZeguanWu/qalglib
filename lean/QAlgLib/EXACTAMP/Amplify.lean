import QAlgLib.EXACTAMP.Statement
import QAlgLib.QSVT.Theorem17
import QAlgLib.QSVT.Exists

/-!
# EXACTAMP: the sequence (72) and the error analysis of Lemma V.2

YZZ26 pp. 7–8, in the order of the printed proof.

* **The sequence (72).** `ampWord Φ` is alternating, with `Q` calls and `Q` rotations, and its
  operator is GSLW's phased alternating sequence for `Π̃ = Π = JJ†` (`ampOp_eq_Uphi`).
* **(80)–(81), (84).** The singular value decomposition `A = ∑ σ_i|u_i⟩⟨v_i|` of `A = J†𝒲J`, and
  `J†𝒜J = ∑ P(σ_i)|u_i⟩⟨v_i|` by GSLW Theorem 17 (`exists_decomp`). The source's `Ω` is
  `∑ |u_i⟩⟨v_i|`.
* **(82), (86), (88)–(89)**: `norm_amp_sub_le`, from the bound (87) on `P` as a hypothesis.
* **(90)–(94)**: `norm_comp_sub_le`.
-/

namespace QAlgLib.EXACTAMP

open Polynomial QAlgLib.QSVT
open QAlgLib.QSPREAL (Achieves)
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

universe u

/-! ### The sequence (72) -/

section Word

variable {A : Type*} [Monoid A]

theorem seqOp_append [Star A] (W : A) (rot : ℝ → A) (w₁ w₂ : List Letter) :
    seqOp W rot (w₁ ++ w₂) = seqOp W rot w₁ * seqOp W rot w₂ := by
  rw [seqOp, List.map_append, List.prod_append, seqOp, seqOp]

theorem seqOp_cons [Star A] (W : A) (rot : ℝ → A) (x : Letter) (w : List Letter) :
    seqOp W rot (x :: w) = x.val W rot * seqOp W rot w := by
  rw [seqOp, List.map_cons, List.prod_cons, seqOp]

theorem seqOp_nil [Star A] (W : A) (rot : ℝ → A) : seqOp W rot [] = 1 := rfl

/-- The factors of the product in (72). -/
theorem seqOp_blocks [Star A] (W : A) (rot : ℝ → A) (a b : ℕ → ℝ) (l : List ℕ) :
    seqOp W rot (l.flatMap fun i => [.rot (a i), .Wdag, .rot (b i), .W]) =
      (l.map fun i => rot (a i) * star W * rot (b i) * W).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, seqOp_append, ih, List.map_cons, List.prod_cons, seqOp_cons, seqOp_cons,
      seqOp_cons, seqOp_cons, seqOp_nil, mul_one]
    simp only [Letter.val, mul_assoc]

/-- A sequence of unitaries is unitary. -/
theorem seqOp_mem_unitary [StarMul A] {W : A} {rot : ℝ → A} (hW : W ∈ unitary A)
    (hr : ∀ φ, rot φ ∈ unitary A) (w : List Letter) : seqOp W rot w ∈ unitary A := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  cases l with
  | W => exact hW
  | Wdag => exact Unitary.star_mem hW
  | rot φ => exact hr φ

theorem isChain_blocks (a b : ℕ → ℝ) (l : List ℕ) :
    (Letter.W :: l.flatMap fun i => [.rot (a i), .Wdag, .rot (b i), .W]).IsChain
      fun x y => x.isCall ≠ y.isCall := by
  induction l with
  | nil => exact List.isChain_singleton _
  | cons i l ih =>
    rw [List.flatMap_cons]
    exact List.isChain_cons_cons.2 ⟨Bool.false_ne_true.symm, List.isChain_cons_cons.2
      ⟨Bool.false_ne_true, List.isChain_cons_cons.2 ⟨Bool.false_ne_true.symm,
        List.isChain_cons_cons.2 ⟨Bool.false_ne_true, ih⟩⟩⟩⟩

theorem calls_blocks (a b : ℕ → ℝ) (l : List ℕ) :
    calls (l.flatMap fun i => [.rot (a i), .Wdag, .rot (b i), .W]) =
      l.flatMap fun _ => [.Wdag, .W] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    rfl

theorem angles_blocks (a b : ℕ → ℝ) (l : List ℕ) :
    angles (l.flatMap fun i => [.rot (a i), .Wdag, .rot (b i), .W]) =
      l.flatMap fun i => [a i, b i] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    rfl

theorem isChain_calls (l : List ℕ) :
    (Letter.W :: l.flatMap fun _ => [.Wdag, .W]).IsChain (· ≠ ·) := by
  induction l with
  | nil => exact List.isChain_singleton _
  | cons i l ih =>
    rw [List.flatMap_cons]
    exact List.isChain_cons_cons.2 ⟨by simp, List.isChain_cons_cons.2 ⟨by simp, ih⟩⟩

theorem length_pairs {α : Type*} (f g : ℕ → α) (l : List ℕ) :
    (l.flatMap fun i => [f i, g i]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil]
    ring

variable {Q : ℕ} (Φ : Fin Q → ℝ)

/-- The sequence (72) is alternating. -/
theorem isAlternating_ampWord : IsAlternating (ampWord Φ) := by
  constructor
  · exact List.isChain_cons_cons.2 ⟨Bool.false_ne_true, isChain_blocks _ _ _⟩
  · have h : calls (ampWord Φ) =
        .W :: (List.range ((Q - 1) / 2)).flatMap fun _ => [.Wdag, .W] := by
      rw [← calls_blocks (fun i => phaseAt Φ (2 * (i + 1))) fun i => phaseAt Φ (2 * (i + 1) + 1)]
      rfl
    rw [h]
    exact isChain_calls _

/-- The sequence (72) has `Q` calls. -/
theorem length_calls_ampWord (hQ : Odd Q) : (calls (ampWord Φ)).length = Q := by
  have h : calls (ampWord Φ) =
      .W :: (List.range ((Q - 1) / 2)).flatMap fun _ => [.Wdag, .W] := by
    rw [← calls_blocks (fun i => phaseAt Φ (2 * (i + 1))) fun i => phaseAt Φ (2 * (i + 1) + 1)]
    rfl
  rw [h, List.length_cons, length_pairs (fun _ => Letter.Wdag) (fun _ => Letter.W),
    List.length_range]
  obtain ⟨m, rfl⟩ := hQ
  omega

/-- The sequence (72) has `Q` signal rotations. -/
theorem length_angles_ampWord (hQ : Odd Q) : (angles (ampWord Φ)).length = Q := by
  have h : angles (ampWord Φ) = phaseAt Φ 1 :: (List.range ((Q - 1) / 2)).flatMap fun i =>
      [phaseAt Φ (2 * (i + 1)), phaseAt Φ (2 * (i + 1) + 1)] := by
    rw [← angles_blocks (fun i => phaseAt Φ (2 * (i + 1))) fun i => phaseAt Φ (2 * (i + 1) + 1)]
    rfl
  rw [h, List.length_cons, length_pairs, List.length_range]
  obtain ⟨m, rfl⟩ := hQ
  omega

end Word

/-! ### Isometries and the projector `Π = JJ†` -/

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

section Isometry

variable {J : H →L[ℂ] K}

theorem adjoint_J_J (hJ : adjoint J ∘L J = 1) (x : H) : adjoint J (J x) = x :=
  congrArg (fun T : H →L[ℂ] H => T x) hJ

theorem isStarProjection_JJ (hJ : adjoint J ∘L J = 1) : IsStarProjection (J ∘L adjoint J) := by
  refine ⟨?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    show J (adjoint J (J (adjoint J x))) = J (adjoint J x)
    rw [adjoint_J_J hJ]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]

theorem norm_isometry_le (hJ : adjoint J ∘L J = 1) : ‖J‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [(J.norm_map_iff_adjoint_comp_self).2 hJ x, one_mul]

theorem norm_unitary_le {V : H →L[ℂ] H} (hV : V ∈ unitary (H →L[ℂ] H)) : ‖V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_U hV, one_mul]

/-- The signal rotations are unitary. -/
theorem phaseOp_mem_unitary {P : K →L[ℂ] K} (hP : IsStarProjection P) (φ : ℝ) :
    phaseOp P φ ∈ unitary (K →L[ℂ] K) := by
  let _ : NormedAlgebra ℚ (K →L[ℂ] K) := NormedAlgebra.restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  refine IsSelfAdjoint.smul_mem_skewAdjoint ?_ ?_
  · rw [skewAdjoint.mem_iff]
    simp
  · rw [JORDANROT.refl, IsSelfAdjoint, star_sub, star_smul, hP.isSelfAdjoint.star_eq, star_one]
    simp

/-- The operator of (72) is GSLW's `U_Φ` (Definition 15) with `Π̃ = Π = JJ†`. -/
theorem ampOp_eq_Uphi {Q : ℕ} (hQ : Odd Q) (Φ : Fin Q → ℝ) (W : K →L[ℂ] K) (J : H →L[ℂ] K) :
    ampOp W J Φ = Uphi W (J ∘L adjoint J) (J ∘L adjoint J) Φ := by
  rw [ampOp, ampWord, seqOp_append, seqOp_blocks, Uphi, ite_eq_right (Nat.not_even_iff_odd.2 hQ),
    seqOp_cons, seqOp_cons, seqOp_nil, mul_one]
  rfl

theorem ampOp_mem_unitary {Q : ℕ} (Φ : Fin Q → ℝ) {W : K →L[ℂ] K} (hW : W ∈ unitary (K →L[ℂ] K))
    (hJ : adjoint J ∘L J = 1) : ampOp W J Φ ∈ unitary (K →L[ℂ] K) :=
  seqOp_mem_unitary hW (phaseOp_mem_unitary (isStarProjection_JJ hJ)) _

end Isometry

/-! ### Sums of rank-one operators -/

section Sums

variable {d : ℕ} {u v : ℕ → H}

/-- `∑_{i < d} l_i |u_i⟩⟨v_i|`. -/
def sumOp (d : ℕ) (u v : ℕ → H) (l : ℕ → ℂ) : H →L[ℂ] H :=
  ∑ i ∈ Finset.range d, l i • InnerProductSpace.rankOne ℂ (u i) (v i)

omit [FiniteDimensional ℂ H] in
theorem sumOp_apply (d : ℕ) (u v : ℕ → H) (l : ℕ → ℂ) (x : H) :
    sumOp d u v l x = ∑ i ∈ Finset.range d, (l i * ⟪v i, x⟫_ℂ) • u i := by
  rw [sumOp, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [InnerProductSpace.rankOne_apply, smul_smul]

omit [FiniteDimensional ℂ H] in
theorem sumOp_sub (d : ℕ) (u v : ℕ → H) (l l' : ℕ → ℂ) :
    sumOp d u v l - sumOp d u v l' = sumOp d u v fun i => l i - l' i := by
  rw [sumOp, sumOp, sumOp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm

omit [FiniteDimensional ℂ H] in
theorem smul_sumOp (d : ℕ) (u v : ℕ → H) (a : ℂ) (l : ℕ → ℂ) :
    a • sumOp d u v l = sumOp d u v fun i => a * l i := by
  rw [sumOp, sumOp, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _

omit [FiniteDimensional ℂ H] in
theorem sumOp_v (hv : Orthonormal ℂ fun i : Fin d => v i) (l : ℕ → ℂ) {i : ℕ} (hi : i < d) :
    sumOp d u v l (v i) = l i • u i := by
  have hin : ∀ j < d, ⟪v j, v i⟫_ℂ = if j = i then 1 else 0 := fun j hj => by
    simpa [Fin.ext_iff] using (orthonormal_iff_ite.1 hv) ⟨j, hj⟩ ⟨i, hi⟩
  rw [sumOp_apply, Finset.sum_eq_single i]
  · rw [hin i hi, ite_eq_left rfl, mul_one]
  · intro j hj hji
    rw [hin j (Finset.mem_range.1 hj), ite_eq_right hji, mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

omit [FiniteDimensional ℂ H] in
/-- `‖∑ l_i|u_i⟩⟨v_i|‖ ≤ max |l_i|` for orthonormal `u_i` and orthonormal `v_i`. -/
theorem norm_sumOp_le (hu : Orthonormal ℂ fun i : Fin d => u i)
    (hv : Orthonormal ℂ fun i : Fin d => v i) {B : ℝ} (hB : 0 ≤ B) {l : ℕ → ℂ}
    (hl : ∀ i < d, ‖l i‖ ≤ B) : ‖sumOp d u v l‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  have h1 : ‖sumOp d u v l x‖ ^ 2 = ∑ i : Fin d, ‖l i * ⟪v i, x⟫_ℂ‖ ^ 2 := by
    rw [sumOp_apply, Finset.sum_range]
    have h := congrArg RCLike.re (hu.inner_sum (fun i : Fin d => l i * ⟪v i, x⟫_ℂ)
      (fun i : Fin d => l i * ⟪v i, x⟫_ℂ) Finset.univ)
    rw [inner_self_eq_norm_sq, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have h2 : ∑ i : Fin d, ‖l i * ⟪v i, x⟫_ℂ‖ ^ 2 ≤ B ^ 2 * ∑ i : Fin d, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hl i i.2) 2) (sq_nonneg _)
  have h3 := hv.sum_inner_products_le x (s := Finset.univ)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).1 ?_
  rw [h1, mul_pow]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg B))

end Sums

/-! ### The proof of Lemma V.2 -/

/-- **YZZ26 (80)–(81), (84).** The singular value decomposition of `A = J†𝒲J`, with singular values
in `[0, 1]`, and `J†𝒜J` from it by GSLW Theorem 17. The decomposition is GSLW's for `Π𝒲Π` on `K`,
pulled back along `J`. -/
theorem exists_decomp {W : K →L[ℂ] K} (hW : W ∈ unitary (K →L[ℂ] K)) {J : H →L[ℂ] K}
    (hJ : adjoint J ∘L J = 1) {Q : ℕ} (hQ : Odd Q) {Φ : Fin Q → ℝ} {P : ℂ[X]}
    (hA : Achieves Φ P) :
    ∃ (d : ℕ) (σ : ℕ → ℝ) (u v : ℕ → H), Orthonormal ℂ (fun i : Fin d => u i) ∧
      Orthonormal ℂ (fun i : Fin d => v i) ∧ (∀ i, σ i ∈ Set.Icc (0 : ℝ) 1) ∧
      adjoint J ∘L W ∘L J = sumOp d u v (fun i => (σ i : ℂ)) ∧
      adjoint J ∘L ampOp W J Φ ∘L J = sumOp d u v fun i => P.eval (σ i : ℂ) := by
  have hP := isStarProjection_JJ hJ
  obtain ⟨d, dt, σ, ψ, ψt, h⟩ := definition11 (E := K) W _ _ hW hP hP
  -- the two orthonormal bases of `img Π` have the same size
  have hd : d = dt := by
    have h1 := finrank_span_eq_card h.orth.linearIndependent
    have h2 := finrank_span_eq_card h.orthT.linearIndependent
    rw [h.2.1] at h1
    rw [h.2.2.2.1] at h2
    simpa using h1.symm.trans h2
  subst hd
  have hpull : ∀ (T : K →L[ℂ] K) (l : ℕ → ℂ), (J ∘L adjoint J) * T * (J ∘L adjoint J) =
        ∑ i ∈ Finset.range d, l i • InnerProductSpace.rankOne ℂ (ψt i) (ψ i) →
      adjoint J ∘L T ∘L J =
        sumOp d (fun i => adjoint J (ψt i)) (fun i => adjoint J (ψ i)) l := by
    intro T l hT
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 : adjoint J (T (J x)) =
        adjoint J (((J ∘L adjoint J) * T * (J ∘L adjoint J)) (J x)) := by
      show _ = adjoint J (J (adjoint J (T (J (adjoint J (J x))))))
      rw [adjoint_J_J hJ, adjoint_J_J hJ]
    show adjoint J (T (J x)) = _
    rw [h1, hT, sumOp_apply, _root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [InnerProductSpace.rankOne_apply, smul_smul]
  have horth : ∀ {ξ : ℕ → K}, Orthonormal ℂ (fun i : Fin d => ξ i) →
      (∀ i < d, (J ∘L adjoint J) (ξ i) = ξ i) →
      Orthonormal ℂ (fun i : Fin d => adjoint J (ξ i)) := by
    intro ξ hξ hfix
    rw [orthonormal_iff_ite] at hξ ⊢
    intro i j
    have h1 : J (adjoint J (ξ i)) = ξ i := hfix i i.2
    rw [ContinuousLinearMap.adjoint_inner_right, h1]
    exact hξ i j
  refine ⟨d, σ, _, _, horth h.orthT fun i hi => h.fixT hP hi, horth h.orth fun i hi => h.fix hP hi,
    fun i => ⟨h.nonneg i, sv_le_one hW hP hP h i⟩, hpull W _ ?_, hpull _ _ ?_⟩
  · have h1 := h.A_eq
    rwa [min_self] at h1
  · rw [ampOp_eq_Uphi hQ, ← theorem17_odd hW hP hP h hA hQ, svOdd, min_self]
    rfl

/-- **YZZ26 (82), (85)–(86), (88)–(89)**: `‖J†𝒜J − V‖ ≤ 3Q²δ`, from the bound (87) on `P`. -/
theorem norm_amp_sub_le {W : K →L[ℂ] K} (hW : W ∈ unitary (K →L[ℂ] K)) {J : H →L[ℂ] K}
    (hJ : adjoint J ∘L J = 1) {V : H →L[ℂ] H} (hV : V ∈ unitary (H →L[ℂ] H)) {Q : ℕ} (hQ : Odd Q)
    {Φ : Fin Q → ℝ} {P : ℂ[X]} (hA : Achieves Φ P) {c δ : ℝ} (h0 : 0 < c) (hQc : 1 / c ≤ (Q : ℝ))
    (h87 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖P.eval (s : ℂ) - 1‖ ≤ (Q : ℝ) ^ 2 * |s - c|)
    (hδ : ‖adjoint J ∘L W ∘L J - (c : ℂ) • V‖ ≤ δ) :
    ‖adjoint J ∘L ampOp W J Φ ∘L J - V‖ ≤ 3 * (Q : ℝ) ^ 2 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  obtain ⟨d, σ, u, v, hu, hv, hσ, hAeq, hamp⟩ := exists_decomp hW hJ hQ hA
  rw [hAeq] at hδ
  rw [hamp]
  -- (82): `σ_i = ‖Av_i‖` and `c = ‖cVv_i‖`
  have h82 : ∀ i < d, |σ i - c| ≤ δ := by
    intro i hi
    have hvi : ‖v i‖ = 1 := hv.1 ⟨i, hi⟩
    have hui : ‖u i‖ = 1 := hu.1 ⟨i, hi⟩
    have h1 : ‖sumOp d u v (fun i => (σ i : ℂ)) (v i)‖ = σ i := by
      rw [sumOp_v hv _ hi, norm_smul, hui, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hσ i).1]
    have h2 : ‖((c : ℂ) • V) (v i)‖ = c := by
      rw [_root_.smul_apply, norm_smul, norm_U hV, hvi, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h0.le]
    have h3 := abs_norm_sub_norm_le (sumOp d u v (fun i => (σ i : ℂ)) (v i)) (((c : ℂ) • V) (v i))
    rw [h1, h2, ← _root_.sub_apply] at h3
    refine h3.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [hvi, mul_one]
    exact hδ
  -- (85)–(86), with `Ω = ∑ |u_i⟩⟨v_i|`: `c(Ω − V) = (cΩ − A) + (A − cV)`
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = sumOp d u v fun _ => 1 := ⟨_, rfl⟩
  have h86 : ‖Ω - V‖ ≤ 2 * δ / c := by
    have h1 : (c : ℂ) • (Ω - V) = sumOp d u v (fun i => (c : ℂ) - σ i) +
        (sumOp d u v (fun i => (σ i : ℂ)) - (c : ℂ) • V) := by
      rw [← sumOp_sub, hΩ, smul_sub, smul_sumOp]
      simp only [mul_one]
      abel
    have h2 : ‖sumOp d u v fun i => (c : ℂ) - σ i‖ ≤ δ :=
      norm_sumOp_le hu hv hδ0 fun i hi => by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact h82 i hi
    have h3 := norm_smul (c : ℂ) (Ω - V)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg h0.le] at h3
    rw [le_div_iff₀ h0, mul_comm, ← h3]
    exact (norm_add_le _ _).trans (by linarith)
  -- (87)–(88)
  have h88 : ‖sumOp d u v (fun i => P.eval (σ i : ℂ)) - Ω‖ ≤ (Q : ℝ) ^ 2 * δ := by
    rw [hΩ, sumOp_sub]
    exact norm_sumOp_le hu hv (by positivity) fun i hi =>
      (h87 _ (hσ i)).trans (mul_le_mul_of_nonneg_left (h82 i hi) (by positivity))
  -- (89)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ.pos
  have h89 : 2 * δ / c ≤ 2 * (Q : ℝ) ^ 2 * δ := by
    have h1 : 1 / c ≤ (Q : ℝ) ^ 2 := hQc.trans (by nlinarith)
    have h2 : 2 * δ / c = 2 * δ * (1 / c) := by ring
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ0]
  have h4 : sumOp d u v (fun i => P.eval (σ i : ℂ)) - V =
      (sumOp d u v (fun i => P.eval (σ i : ℂ)) - Ω) + (Ω - V) := by abel
  rw [h4]
  exact (norm_add_le _ _).trans (by linarith)

/-- **YZZ26 (90)–(94)**: with `e = ‖J†𝒜J − V‖`, `‖𝒜J − JV‖ ≤ e + √(2e)` for unitary `𝒜`, `V` and an
isometry `J`. -/
theorem norm_comp_sub_le {T : K →L[ℂ] K} (hT : T ∈ unitary (K →L[ℂ] K)) {J : H →L[ℂ] K}
    (hJ : adjoint J ∘L J = 1) {V : H →L[ℂ] H} (hV : V ∈ unitary (H →L[ℂ] H)) :
    ‖T ∘L J - J ∘L V‖ ≤
      ‖adjoint J ∘L T ∘L J - V‖ + √(2 * ‖adjoint J ∘L T ∘L J - V‖) := by
  obtain ⟨B, hB⟩ : ∃ B, B = adjoint J ∘L T ∘L J := ⟨_, rfl⟩
  rw [← hB]
  have hJ1 := norm_isometry_le hJ
  -- `E = (I − JJ†)𝒜J` (90)
  obtain ⟨E, hE⟩ : ∃ E, E = T ∘L J - J ∘L B := ⟨_, rfl⟩
  have hBx : ∀ x, adjoint J (T (J x)) = B x := fun x => by rw [hB]; rfl
  have hBs : ∀ x, adjoint J (star T (J x)) = star B x := fun x => by
    rw [hB, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
    rfl
  -- `E†E = I − B†B` (91)–(92)
  have hEE : adjoint E ∘L E = 1 - star B * B := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 : ∀ y, adjoint E y = adjoint J (star T y) - star B (adjoint J y) := fun y => by
      rw [hE, map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
      rfl
    have h2 : E x = T (J x) - J (B x) := by rw [hE]; rfl
    show adjoint E (E x) = x - star B (B x)
    rw [h1, h2, map_sub, map_sub, map_sub, star_U_U hT, adjoint_J_J hJ, adjoint_J_J hJ, hBs, hBx,
      sub_self, map_zero, sub_zero]
  -- (93)
  have hBn : ‖B‖ ≤ 1 := by
    rw [hB]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖T ∘L J‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_unitary_le hT) hJ1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_mul hJ1 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h93 : ‖E‖ * ‖E‖ ≤ 2 * ‖B - V‖ := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self, hEE]
    have h1 : 1 - star B * B = star V * (V - B) + star (V - B) * B := by
      rw [← Unitary.star_mul_self_of_mem hV, star_sub]
      noncomm_ring
    have h2 : ‖star V‖ ≤ 1 := norm_unitary_le (Unitary.star_mem hV)
    have h3 : ‖star (V - B)‖ = ‖V - B‖ := by
      rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    rw [h1, norm_sub_rev B V]
    calc ‖star V * (V - B) + star (V - B) * B‖
        ≤ ‖star V‖ * ‖V - B‖ + ‖star (V - B)‖ * ‖B‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * ‖V - B‖ + ‖V - B‖ * 1 := by
          rw [h3]
          gcongr
      _ = 2 * ‖V - B‖ := by ring
  -- (94)
  have h94 : T ∘L J - J ∘L V = J ∘L (B - V) + E := by
    rw [hE, ContinuousLinearMap.comp_sub]
    abel
  rw [h94]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right hJ1 (norm_nonneg _)).trans_eq (one_mul _)
  · exact Real.le_sqrt_of_sq_le (by rw [sq]; exact h93)

end

end QAlgLib.EXACTAMP
