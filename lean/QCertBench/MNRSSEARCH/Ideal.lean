import QCertBench.MNRSSEARCH.Basic

/-!
# MNRSSEARCH: the ideal iterations rotate `|π⟩` (MNRS p. 8, p. 10)

With `|μ⟩ = Π_M|π⟩` (the marked part) and `|ν⟩ = |π⟩ − |μ⟩`, `‖μ‖² = p_M`, `‖ν‖² = 1 − p_M`,
`μ ⊥ ν`. One ideal iteration maps `x|μ⟩ + y|ν⟩` to `x'|μ⟩ + y'|ν⟩` with
`x' = x(1 − 2p) + 2y(1 − p)`, `y' = y(1 − 2p) − 2xp`; with `sin θ = √p`, `x sin θ = sin φ` and
`y cos θ = cos φ` become the same with `φ + 2θ` (`ideal_repr`). So the marked weight after `T`
iterations is `sin²((2T + 1)θ)` (`idealRotation`), and every `|φ_T⟩` is a unit vector of `A`.
-/

namespace QCertBench.MNRSSEARCH

open QCertBench.CIRCUIT Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB spanOf)
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The marked part `Π_M v`. -/
def markedPart (M : Finset X) (v : EuclideanSpace ℂ (X × X)) : EuclideanSpace ℂ (X × X) :=
  WithLp.toLp 2 fun p => if p.1 ∈ M then v p else 0

omit [Fintype X] in
lemma markedPart_apply (M : Finset X) (v : EuclideanSpace ℂ (X × X)) (p : X × X) :
    markedPart M v p = if p.1 ∈ M then v p else 0 := rfl

omit [Fintype X] in
lemma markFlip_apply (M : Finset X) (v : EuclideanSpace ℂ (X × X)) (p : X × X) :
    markFlip M v p = if p.1 ∈ M then -v p else v p := rfl

lemma walkA_apply (P : Matrix X X ℝ) (x : X) (p : X × X) :
    walkA P x p = if p.1 = x then ((Real.sqrt (P x p.2) : ℝ) : ℂ) else 0 := by
  rw [SZEGEDYSPEC.walkA]
  simp only [sum_apply', PiLp.smul_apply, single_apply', smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rcases p with ⟨a, b⟩
  by_cases h : a = x
  · subst h
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  · simp [h]

lemma statState_apply (P : Matrix X X ℝ) (π : X → ℝ) (p : X × X) :
    APPROXREFL.statState P π p =
      ((Real.sqrt (π p.1) : ℝ) : ℂ) * ((Real.sqrt (P p.1 p.2) : ℝ) : ℂ) := by
  rw [APPROXREFL.statState]
  simp only [sum_apply', PiLp.smul_apply, walkA_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single p.1 (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

/-- `|μ⟩ = Π_M|π⟩`. -/
abbrev muVec (P : Matrix X X ℝ) (π : X → ℝ) (M : Finset X) : EuclideanSpace ℂ (X × X) :=
  markedPart M (APPROXREFL.statState P π)

/-- `|ν⟩ = |π⟩ − |μ⟩`. -/
abbrev nuVec (P : Matrix X X ℝ) (π : X → ℝ) (M : Finset X) : EuclideanSpace ℂ (X × X) :=
  APPROXREFL.statState P π - muVec P π M

/-- `p_M = ∑_{x ∈ M} π_x`. -/
abbrev pM (π : X → ℝ) (M : Finset X) : ℝ := ∑ x ∈ M, π x

section Chain

variable {P : Matrix X X ℝ} {π : X → ℝ} {M : Finset X}

lemma nuVec_apply (p : X × X) :
    nuVec P π M p = if p.1 ∈ M then 0 else APPROXREFL.statState P π p := by
  simp only [PiLp.sub_apply, markedPart_apply]
  split_ifs <;> simp

lemma normSq_statState (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 ≤ π x) (p : X × X) :
    ‖APPROXREFL.statState P π p‖ ^ 2 = π p.1 * P p.1 p.2 := by
  rw [statState_apply, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hπ _), Real.sq_sqrt ((mem_rowStochastic.1 hP).1 _ _)]

lemma sum_row (hP : P ∈ rowStochastic ℝ X) (x : X) : ∑ y, P x y = 1 := by
  have := congrFun (mem_rowStochastic.1 hP).2 x
  simpa [Matrix.mulVec, dotProduct] using this

omit [DecidableEq X] in
/-- The inner product of two states as a sum of coordinates. -/
lemma inner_eq_sum (u v : EuclideanSpace ℂ (X × X)) :
    ⟪u, v⟫_ℂ = ∑ p : X × X, conj (u p) * v p := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [RCLike.inner_apply, mul_comm]

lemma conj_mul_self' (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A weighted sum over the marked rows. -/
lemma sum_marked (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 ≤ π x) :
    (∑ p : X × X, if p.1 ∈ M then ‖APPROXREFL.statState P π p‖ ^ 2 else 0) = pM π M := by
  rw [Fintype.sum_prod_type]
  simp only [normSq_statState hP hπ]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ M) (fun x hx => by
    simp [(Finset.mem_filter.1 hx).2])]
  rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [hx, ite_true]
  rw [← Finset.mul_sum, sum_row hP, mul_one]

lemma sum_unmarked (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 ≤ π x) :
    (∑ p : X × X, if p.1 ∈ M then 0 else ‖APPROXREFL.statState P π p‖ ^ 2) =
      (∑ x, π x) - pM π M := by
  have h1 : (∑ p : X × X, ‖APPROXREFL.statState P π p‖ ^ 2) = ∑ x, π x := by
    rw [Fintype.sum_prod_type]
    simp only [normSq_statState hP hπ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, sum_row hP, mul_one]
  rw [← h1, ← sum_marked (M := M) hP hπ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

lemma inner_mu_mu (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 ≤ π x) :
    ⟪muVec P π M, muVec P π M⟫_ℂ = (pM π M : ℂ) := by
  rw [inner_eq_sum, ← sum_marked (M := M) hP hπ, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [markedPart_apply]
  split_ifs
  · rw [conj_mul_self']
  · simp

lemma inner_nu_nu (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 ≤ π x) (hs : ∑ x, π x = 1) :
    ⟪nuVec P π M, nuVec P π M⟫_ℂ = ((1 - pM π M : ℝ) : ℂ) := by
  rw [inner_eq_sum, ← hs, ← sum_unmarked (M := M) hP hπ, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [nuVec_apply]
  split_ifs
  · simp
  · rw [conj_mul_self']

lemma inner_mu_nu : ⟪muVec P π M, nuVec P π M⟫_ℂ = 0 := by
  rw [inner_eq_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [markedPart_apply, nuVec_apply]
  split_ifs <;> simp

lemma inner_nu_mu : ⟪nuVec P π M, muVec P π M⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_mu_nu, map_zero]

lemma statState_eq : APPROXREFL.statState P π = muVec P π M + nuVec P π M := by
  rw [nuVec, add_sub_cancel]

lemma markFlip_comb (x y : ℂ) :
    markFlip M (x • muVec P π M + y • nuVec P π M) = (-x) • muVec P π M + y • nuVec P π M := by
  ext p
  rw [markFlip_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, markedPart_apply, nuVec_apply, smul_eq_mul]
  split_ifs <;> ring

lemma markedWeight_comb (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 ≤ π x) (x y : ℝ) :
    markedWeight M ((x : ℂ) • muVec P π M + (y : ℂ) • nuVec P π M) = x ^ 2 * pM π M := by
  rw [markedWeight, ← sum_marked (M := M) hP hπ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, markedPart_apply, nuVec_apply, smul_eq_mul]
  split_ifs
  · rw [mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  · ring

lemma norm_comb_sq (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 ≤ π x) (hs : ∑ x, π x = 1)
    (x y : ℝ) :
    ‖(x : ℂ) • muVec P π M + (y : ℂ) • nuVec P π M‖ ^ 2 = x ^ 2 * pM π M + y ^ 2 * (1 - pM π M) := by
  have hm := sum_marked (M := M) hP hπ
  have hu := sum_unmarked (M := M) hP hπ
  rw [hs] at hu
  rw [EuclideanSpace.norm_sq_eq, ← hu, ← hm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, markedPart_apply, nuVec_apply, smul_eq_mul]
  split_ifs
  · rw [mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  · rw [mul_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring

/-- **One ideal iteration in the plane of `|μ⟩` and `|ν⟩`.** -/
lemma groverStep_comb (hP : P ∈ rowStochastic ℝ X) (hπ : ∀ x, 0 ≤ π x) (hs : ∑ x, π x = 1)
    (x y : ℝ) :
    groverStep P π M ((x : ℂ) • muVec P π M + (y : ℂ) • nuVec P π M) =
      ((x * (1 - 2 * pM π M) + 2 * y * (1 - pM π M) : ℝ) : ℂ) • muVec P π M +
        ((y * (1 - 2 * pM π M) - 2 * x * pM π M : ℝ) : ℂ) • nuVec P π M := by
  have h1 := inner_mu_mu (M := M) hP hπ
  have h2 := inner_nu_nu (M := M) hP hπ hs
  have h3 := inner_mu_nu (P := P) (π := π) (M := M)
  have h4 := inner_nu_mu (P := P) (π := π) (M := M)
  have hπeq := statState_eq (P := P) (π := π) (M := M)
  rw [groverStep, markFlip_comb, reflAbout]
  generalize muVec P π M = μ at *
  generalize nuVec P π M = ν at *
  rw [hπeq]
  have hin : ⟪μ + ν, (-(x : ℂ)) • μ + (y : ℂ) • ν⟫_ℂ =
      ((-x * pM π M + y * (1 - pM π M) : ℝ) : ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_right, h1, h2, h3, h4]
    push_cast
    ring
  rw [hin]
  ext p
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The ideal states** (MNRS p. 8, "a rotation by an angle of `2φ`"): with `sin θ = √p_M`,
`|φ_T⟩ = x|μ⟩ + y|ν⟩` with `x sin θ = sin((2T + 1)θ)` and `y cos θ = cos((2T + 1)θ)`. -/
theorem ideal_repr (hP : P ∈ rowStochastic ℝ X) (hπ : MARKOV.IsStationary π P) (T : ℕ) :
    ∃ x y : ℝ, idealState P π M T = (x : ℂ) • muVec P π M + (y : ℂ) • nuVec P π M ∧
      x * Real.sqrt (pM π M) = Real.sin ((2 * T + 1) * Real.arcsin (Real.sqrt (pM π M))) ∧
      y * Real.sqrt (1 - pM π M) = Real.cos ((2 * T + 1) * Real.arcsin (Real.sqrt (pM π M))) := by
  set θ := Real.arcsin (Real.sqrt (pM π M)) with hθ
  have hp0 : 0 ≤ pM π M := Finset.sum_nonneg fun x _ => hπ.nonneg x
  have hp1 : pM π M ≤ 1 := by
    rw [← hπ.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg hπ.nonneg
  have hsin : Real.sin θ = Real.sqrt (pM π M) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (pM π M)]) (Real.sqrt_le_one.2 hp1)
  have hcos : Real.cos θ = Real.sqrt (1 - pM π M) := by
    rw [hθ, Real.cos_arcsin, Real.sq_sqrt hp0]
  have hs2 : Real.sqrt (pM π M) ^ 2 = pM π M := Real.sq_sqrt hp0
  have hc2 : Real.sqrt (1 - pM π M) ^ 2 = 1 - pM π M := Real.sq_sqrt (by linarith)
  induction T with
  | zero =>
    refine ⟨1, 1, ?_, ?_, ?_⟩
    · simp only [idealState, Function.iterate_zero, id_eq, Complex.ofReal_one, one_smul]
      exact statState_eq
    · simp [hsin]
    · simp [hcos]
  | succ T ih =>
    obtain ⟨x, y, hxy, hx, hy⟩ := ih
    have e1 : ((2 * ((T + 1 : ℕ) : ℝ) + 1) * θ) = (2 * T + 1) * θ + 2 * θ := by
      push_cast; ring
    refine ⟨x * (1 - 2 * pM π M) + 2 * y * (1 - pM π M), y * (1 - 2 * pM π M) - 2 * x * pM π M,
      ?_, ?_, ?_⟩
    · rw [idealState, Function.iterate_succ_apply', ← idealState, hxy,
        groverStep_comb hP hπ.nonneg hπ.sum_eq_one]
    · rw [e1, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, ← hx, ← hy, hsin, hcos]
      linear_combination (-(2 * x * Real.sqrt (pM π M) + 2 * y * Real.sqrt (pM π M))) * hc2
    · rw [e1, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul, ← hx, ← hy, hsin, hcos]
      linear_combination (-2 * y * Real.sqrt (1 - pM π M)) * hc2 +
        (2 * x * Real.sqrt (1 - pM π M)) * hs2

/-- The marked weight of `|φ_T⟩`. -/
theorem markedWeight_ideal (hP : P ∈ rowStochastic ℝ X) (hπ : MARKOV.IsStationary π P) (T : ℕ) :
    markedWeight M (idealState P π M T) =
      Real.sin ((2 * T + 1) * Real.arcsin (Real.sqrt (pM π M))) ^ 2 := by
  obtain ⟨x, y, hxy, hx, -⟩ := ideal_repr (M := M) hP hπ T
  have hp0 : 0 ≤ pM π M := Finset.sum_nonneg fun x _ => hπ.nonneg x
  rw [hxy, markedWeight_comb hP hπ.nonneg, ← hx, mul_pow, Real.sq_sqrt hp0]

/-- `|φ_T⟩` is a unit vector. -/
theorem norm_ideal (hP : P ∈ rowStochastic ℝ X) (hπ : MARKOV.IsStationary π P) (T : ℕ) :
    ‖idealState P π M T‖ = 1 := by
  obtain ⟨x, y, hxy, hx, hy⟩ := ideal_repr (M := M) hP hπ T
  have hp0 : 0 ≤ pM π M := Finset.sum_nonneg fun x _ => hπ.nonneg x
  have hp1 : pM π M ≤ 1 := by
    rw [← hπ.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg hπ.nonneg
  have h := norm_comb_sq (M := M) hP hπ.nonneg hπ.sum_eq_one x y
  rw [← hxy] at h
  have h1 : x ^ 2 * pM π M + y ^ 2 * (1 - pM π M) = 1 := by
    have e1 : x ^ 2 * pM π M = (x * Real.sqrt (pM π M)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp0]
    have e2 : y ^ 2 * (1 - pM π M) = (y * Real.sqrt (1 - pM π M)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [e1, e2, hx, hy, Real.sin_sq_add_cos_sq]
  rw [h1] at h
  have := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [h])
  exact this

lemma muVec_mem : muVec P π M ∈ spanOf (walkA P) := by
  have : muVec P π M = ∑ x ∈ M, ((Real.sqrt (π x) : ℝ) : ℂ) • walkA P x := by
    ext p
    rw [markedPart_apply, statState_apply, sum_apply']
    simp only [PiLp.smul_apply, walkA_apply, smul_eq_mul, mul_ite, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single p.1 (fun c _ hc => by simp [Ne.symm hc]) (by simp [h])]
      simp
    · refine (Finset.sum_eq_zero fun c hc => ?_).symm
      rw [ite_eq_right]
      rintro rfl
      exact h hc
  rw [this]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

lemma statState_mem : APPROXREFL.statState P π ∈ spanOf (walkA P) := by
  rw [APPROXREFL.statState]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

lemma nuVec_mem : nuVec P π M ∈ spanOf (walkA P) :=
  Submodule.sub_mem _ statState_mem muVec_mem

/-- `|φ_T⟩ ∈ A`, and so is `−ref(M)|φ_T⟩`. -/
theorem ideal_mem (hP : P ∈ rowStochastic ℝ X) (hπ : MARKOV.IsStationary π P) (T : ℕ) :
    idealState P π M T ∈ spanOf (walkA P) ∧
      markFlip M (idealState P π M T) ∈ spanOf (walkA P) := by
  obtain ⟨x, y, hxy, -, -⟩ := ideal_repr (M := M) hP hπ T
  rw [hxy, markFlip_comb]
  exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ muVec_mem) (Submodule.smul_mem _ _ nuVec_mem),
    Submodule.add_mem _ (Submodule.smul_mem _ _ muVec_mem) (Submodule.smul_mem _ _ nuVec_mem)⟩

/-- `−ref(M)` keeps the norm of `|φ_T⟩`. -/
theorem norm_markFlip_ideal (hP : P ∈ rowStochastic ℝ X) (hπ : MARKOV.IsStationary π P) (T : ℕ) :
    ‖markFlip M (idealState P π M T)‖ = 1 := by
  obtain ⟨x, y, hxy, hx, hy⟩ := ideal_repr (M := M) hP hπ T
  have h0 := norm_ideal (M := M) hP hπ T
  rw [hxy] at h0 ⊢
  rw [markFlip_comb]
  have h1 := norm_comb_sq (M := M) hP hπ.nonneg hπ.sum_eq_one x y
  have h2 := norm_comb_sq (M := M) hP hπ.nonneg hπ.sum_eq_one (-x) y
  push_cast at h2
  rw [h0] at h1
  have h3 : ‖(-(x : ℂ)) • muVec P π M + (y : ℂ) • nuVec P π M‖ ^ 2 = 1 := by
    rw [h2, neg_sq, ← h1, one_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

end Chain

/-- **The claim `IdealRotation`.** -/
theorem idealRotation : IdealRotation := by
  intro X _ _ P π M hP hπ T
  exact markedWeight_ideal hP hπ T

end

end QCertBench.MNRSSEARCH
