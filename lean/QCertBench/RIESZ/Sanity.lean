import QCertBench.RIESZ.Resolvent

/-!
# RIESZ: sanity checks that use the proof

`SanityDefs.lean` has the checks written before the freeze. Here:
* `encircles_empty_eq_zero`, `encircles_univ_eq_one`: `P = 0` on an empty part, `P = 1` on the whole
  spectrum;
* `riesz_diag01`: the loop around part of the spectrum of `diag(0, 1)` gives `diag(1, 0)`, which is
  neither `0` nor `1`;
* `one_sub_riesz`: `Q = 1 - P` is the orthogonal projection onto the spectral subspace of the rest;
* `offDiagonal_hasDerivAt`, `offDiagonal_operators`, `offDiagonal_matrices`: Eq. (5) in the forms
  and the algebras `R6` names;
* `offDiagonal_rotating`: on the family of `SanityDefs`, whose derivative is not zero;
* `offDiagonal_not_trivial`: the identity fails without idempotents, so that hypothesis is used.
-/

namespace QCertBench.RIESZ

open QCertBench.CAUCHY Set Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- `P = 0` when the loop circles an empty part, for instance a part of no eigenvalue. -/
theorem encircles_empty_eq_zero {hH : H.IsHermitian} {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℝ}
    (h : Encircles hH γ a b S) (hS : ∀ j, hH.eigenvalues j ∉ S) : rieszIntegral H γ a b = 0 := by
  rw [rieszIntegral_eq_hermFun h, hermFun_congr hH (g' := fun _ => 0)
    fun j => ind_ofReal_of_notMem (hS j), hermFun_const, zero_smul]

/-- `P = 1` when the loop circles the whole spectrum. -/
theorem encircles_univ_eq_one {hH : H.IsHermitian} {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℝ}
    (h : Encircles hH γ a b S) (hS : ∀ j, hH.eigenvalues j ∈ S) : rieszIntegral H γ a b = 1 := by
  rw [rieszIntegral_eq_hermFun h, hermFun_congr hH (g' := fun _ => 1)
    fun j => ind_ofReal_of_mem (hS j), hermFun_one]

/-- The empty case happens for every Hermitian `H`, and its projection is the one onto `⊥`. -/
theorem riesz_empty_exists (hH : H.IsHermitian) :
    ∃ c R, 0 < R ∧ rieszIntegral H (circleMap c R) 0 (2 * Real.pi) = 0 := by
  obtain ⟨c, R, hR, h⟩ := encircles_empty hH
  exact ⟨c, R, hR, encircles_empty_eq_zero h fun _ => notMem_empty _⟩

/-- The loop around the eigenvalue `0` of `diag(0, 1)`, leaving out the eigenvalue `1`, gives
`diag(1, 0)`: a projection that is neither `0` nor `1`. -/
theorem riesz_diag01 :
    rieszIntegral diag01 (circleMap 0 (1 / 2)) 0 (2 * Real.pi) = Matrix.diagonal ![1, 0] := by
  have h := encircles_part
  have h0 : rieszIntegral diag01 (circleMap 0 (1 / 2)) 0 (2 * Real.pi) *ᵥ ![1, 0] = ![1, 0] :=
    h.mulVec_of_mem (μ := 0) rfl (by
      ext i
      fin_cases i <;> simp [diag01, Matrix.mulVec_diagonal])
  have h1 : rieszIntegral diag01 (circleMap 0 (1 / 2)) 0 (2 * Real.pi) *ᵥ ![0, 1] = 0 :=
    h.mulVec_of_notMem (μ := 1) (by simp) (by
      ext i
      fin_cases i <;> simp [diag01, Matrix.mulVec_diagonal])
  ext i j
  have e0 := fun k => congrFun h0 k
  have e1 := fun k => congrFun h1 k
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e0 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e1 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e0 1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e1 1

/-- `Q = 1 - P` is the orthogonal projection onto the spectral subspace of the rest of the
spectrum. -/
theorem one_sub_riesz {hH : H.IsHermitian} {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℝ}
    (h : Encircles hH γ a b S) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - rieszIntegral H γ a b) =
      (spectralSubspace H Sᶜ).starProjection := by
  have e : 1 - rieszIntegral H γ a b = hermFun hH (ind Sᶜ) := by
    rw [rieszIntegral_eq_hermFun h, ← hermFun_one hH, ← hermFun_sub]
    refine hermFun_congr hH fun j => ?_
    by_cases hj : hH.eigenvalues j ∈ S
    · rw [ind_ofReal_of_mem hj, ind_ofReal_of_notMem (notMem_compl_iff.2 hj), sub_self]
    · rw [ind_ofReal_of_notMem hj, ind_ofReal_of_mem (mem_compl hj), sub_zero]
  rw [e, toEuclideanCLM_hermFun_ind]

/-- Eq. (5) with `HasDerivAt`, for a family that is idempotent near `s`. -/
theorem offDiagonal_hasDerivAt {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {P : ℝ → A} {P' : A}
    {s : ℝ} (hd : HasDerivAt P P' s) (hid : ∀ᶠ t in nhds s, P t * P t = P t) :
    P' = P s * P' * (1 - P s) + (1 - P s) * P' * P s :=
  offDiagonal A {t | P t * P t = P t} P P' s hid.self_of_nhds (uniqueDiffWithinAt_of_mem_nhds hid)
    (fun _ ht => ht) hd.hasDerivWithinAt

/-- Eq. (5) at an endpoint of an interval. -/
theorem offDiagonal_Icc {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {P : ℝ → A} {P' : A}
    {a b : ℝ} (hab : a < b) (hd : HasDerivWithinAt P P' (Icc a b) a)
    (hid : ∀ t ∈ Icc a b, P t * P t = P t) :
    P' = P a * P' * (1 - P a) + (1 - P a) * P' * P a :=
  offDiagonal A (Icc a b) P P' a (left_mem_Icc.2 hab.le)
    (uniqueDiffOn_Icc hab a (left_mem_Icc.2 hab.le)) hid hd

/-- `OffDiagonal` covers the bounded operators on a complex Hilbert space, of any dimension. -/
theorem offDiagonal_operators (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : OffDiagonal (E →L[ℂ] E) :=
  offDiagonal _

open scoped Matrix.Norms.L2Operator in
/-- `OffDiagonal` covers matrices for the `L²` operator norm, the norm of DUHAMEL and TORDERED. -/
theorem offDiagonal_matrices : OffDiagonal (Matrix ι ι ℂ) :=
  offDiagonal _

open scoped Matrix.Norms.L2Operator in
/-- Eq. (5) holds on a family of orthogonal projections with a nonzero derivative. -/
theorem offDiagonal_rotating :
    ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (P' : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ t, (P t).IsHermitian) ∧ HasDerivAt P P' 0 ∧ P' ≠ 0 ∧
        P' = P 0 * P' * (1 - P 0) + (1 - P 0) * P' * P 0 := by
  obtain ⟨P, P', hid, hH, hd, hne⟩ := offDiagonal_hypotheses
  exact ⟨P, P', hH, hd, hne, offDiagonal_hasDerivAt hd (Filter.Eventually.of_forall hid)⟩

/-- The identity is not automatic: `P(t) = t` in `ℝ` at `t = 1`, where `P` is idempotent at the point
but not nearby, has `Ṗ = 1`, while the right side is `0`. -/
theorem offDiagonal_not_trivial :
    HasDerivAt (fun t : ℝ => t) 1 1 ∧ ¬ ((1 : ℝ) = 1 * 1 * (1 - 1) + (1 - 1) * 1 * 1) :=
  ⟨hasDerivAt_id 1, by norm_num⟩

end QCertBench.RIESZ
