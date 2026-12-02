import QCertBench.WALKCHEB.Statement

/-!
# WALKCHEB: sanity checks

The hypotheses of the statement can hold together, and the definitions compute what CKS §4.1 says
on a small example. Nothing here uses the proofs of the claims.

* `hypotheses_hold`: for every finite `ι`, every `0 < d ≤ N` and every `d`-sparse Hamiltonian `A`
  with `‖A‖_max ≤ 1` whose diagonal is nonnegative, there are positions `ν` and consistent square
  roots `r` with `IsInput d A ν r`. A negative diagonal entry admits no consistent roots
  (`Statement.NegativeDiagonal`, issue WALKCHEB-1), so this is the whole range on which CKS's
  condition can hold.
* The example `d = 1`, `A = [[0, −1/2], [−1/2, 0]]` (a negative real entry, the case where the
  principal square root is not consistent): `ex_input`, and `T†T = 𝟙` (`ex_isometry`) and
  `T†ST = A/d` (`ex_swap`) by direct computation.
* `value_only_fails`: a square root chosen from the value alone cannot be consistent at a negative
  real entry `z`, since `c · c̄ ≥ 0`.
* Lemma 16 at `n = 0, 1, 2` by direct computation (`lemma16_zero`, `lemma16_one`, `lemma16_two`);
  `n = 0` uses Mathlib's `𝒰_{−1} = 0`.
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (mv rotBlock)
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## The hypotheses hold on the whole range -/

/-- Some `d` positions containing the nonzero entries of row `j`, in a fixed order. -/
def padPositions {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι ι ℂ)
    (hs : Sparse.IsRowSparse d A) (hdN : d ≤ Fintype.card ι) (j : ι) : Fin d → ι :=
  let h := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) (hs j)
    (by rwa [Finset.card_univ])
  fun ℓ => ((Classical.choose h).equivFin.symm (Fin.cast (Classical.choose_spec h).2.2.symm ℓ) : ι)

lemma padPositions_spec {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι ι ℂ)
    (hs : Sparse.IsRowSparse d A) (hdN : d ≤ Fintype.card ι) :
    IsPositionList A (padPositions d A hs hdN) := by
  refine ⟨fun j => ?_, fun j k hk => ?_⟩
  · intro ℓ ℓ' h
    simp only [padPositions] at h
    exact Fin.cast_injective _ ((Equiv.injective _) (Subtype.val_injective h))
  · set h := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) (hs j)
      (by rwa [Finset.card_univ])
    have hk' : k ∈ Classical.choose h :=
      (Classical.choose_spec h).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)
    refine ⟨Fin.cast (Classical.choose_spec h).2.2 ((Classical.choose h).equivFin ⟨k, hk'⟩), ?_⟩
    simp [padPositions]

/-- Consistent square roots: for `j` before `k` (in the order of `Fintype.equivFin`) any root of
`A*_{jk}`, for `j` after `k` the conjugate of the root used for `(k, j)`, and on the diagonal the
real square root. -/
def pairRoot {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (j k : ι) : ℂ :=
  if Fintype.equivFin ι j < Fintype.equivFin ι k then conj (A j k) ^ (((2 : ℕ) : ℂ)⁻¹)
  else if Fintype.equivFin ι k < Fintype.equivFin ι j then
    conj (conj (A k j) ^ (((2 : ℕ) : ℂ)⁻¹))
  else ((Real.sqrt (A j j).re : ℝ) : ℂ)

lemma sqrt_sq_cpow (z : ℂ) : (z ^ (((2 : ℕ) : ℂ)⁻¹)) ^ 2 = z :=
  Complex.cpow_nat_inv_pow z two_ne_zero

lemma pairRoot_spec {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hdiag : ∀ j, 0 ≤ (A j j).re) : IsConsistentRoot A (pairRoot A) := by
  have herm : ∀ j k, A k j = conj (A j k) := fun j k => by
    rw [starRingEnd_apply, hA.apply k j]
  have hre : ∀ j, A j j = ((A j j).re : ℂ) := fun j => by
    have h := herm j j
    apply Complex.ext <;> simp
    have := congrArg Complex.im h
    simp at this
    linarith
  intro j k
  rcases lt_trichotomy (Fintype.equivFin ι j) (Fintype.equivFin ι k) with h | h | h
  · have h' : ¬ Fintype.equivFin ι k < Fintype.equivFin ι j := fun h'' => lt_asymm h h''
    simp only [pairRoot, h, h', ite_true, ite_false]
    refine ⟨sqrt_sq_cpow _, ?_⟩
    rw [Complex.conj_conj, ← pow_two, sqrt_sq_cpow]
  · have hjk : j = k := (Fintype.equivFin ι).injective h
    subst hjk
    simp only [pairRoot, lt_irrefl, ite_false]
    have hsq : (((Real.sqrt (A j j).re : ℝ) : ℂ)) ^ 2 = ((A j j).re : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hdiag j)]
    refine ⟨?_, ?_⟩
    · rw [hsq, ← herm j j, ← hre]
    · rw [Complex.conj_ofReal, ← pow_two, hsq, ← herm j j, ← hre]
  · have h' : ¬ Fintype.equivFin ι j < Fintype.equivFin ι k := fun h'' => lt_asymm h h''
    simp only [pairRoot, h, h', ite_true, ite_false]
    refine ⟨?_, ?_⟩
    · rw [← map_pow, sqrt_sq_cpow, Complex.conj_conj, herm j k]
    · rw [← map_mul, ← pow_two, sqrt_sq_cpow, Complex.conj_conj, herm j k]

/-- **The hypotheses hold together** for every finite `ι`, every `0 < d ≤ N`, and every `d`-sparse
Hamiltonian `A` with `‖A‖_max ≤ 1` and a nonnegative diagonal. -/
theorem hypotheses_hold (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (hd : 0 < d)
    (hdN : d ≤ Fintype.card ι) (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hmax : ∀ j k, ‖A j k‖ ≤ 1) (hs : Sparse.IsRowSparse d A) (hdiag : ∀ j, 0 ≤ (A j j).re) :
    ∃ ν r, IsInput d A ν r :=
  ⟨padPositions d A hs hdN, pairRoot A,
    hd, hA, hmax, padPositions_spec d A hs hdN, pairRoot_spec A hA hdiag⟩

/-- A square root chosen from the value alone, `c = √z` used for both `(j, k)` and `(k, j)`, is
never consistent at a real `z < 0`: `c · c̄ = |c|² ≥ 0`. -/
theorem value_only_fails (z : ℝ) (hz : z < 0) (c : ℂ) : c * conj c ≠ (z : ℂ) := by
  intro h
  rw [Complex.mul_conj] at h
  have := congrArg Complex.re h
  simp only [Complex.ofReal_re] at this
  linarith [Complex.normSq_nonneg c]

/-! ## The example `d = 1`, `A = [[0, −1/2], [−1/2, 0]]` -/

/-- `s = √(1/2)`. -/
def s2 : ℝ := Real.sqrt (1 / 2)

lemma s2_sq : s2 * s2 = 1 / 2 := Real.mul_self_sqrt (by norm_num)

lemma s2c_sq : (s2 : ℂ) * (s2 : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, s2_sq]; push_cast; ring

/-- `c = i√(1/2)`, a square root of `−1/2`. -/
def exc : ℂ := Complex.I * (s2 : ℂ)

lemma exc_mul_self : exc * exc = -(1 / 2) := by
  have h : exc * exc = (Complex.I * Complex.I) * ((s2 : ℂ) * (s2 : ℂ)) := by rw [exc]; ring
  rw [h, Complex.I_mul_I, s2c_sq]; ring

lemma exc_sq : exc ^ 2 = -(1 / 2) := by rw [pow_two, exc_mul_self]

lemma conj_exc : conj exc = -exc := by
  rw [exc, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- `A = [[0, −1/2], [−1/2, 0]]`. -/
def exA : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(1 / 2); -(1 / 2), 0]

/-- Row `0` has its entry at `1`, row `1` at `0`. -/
def exNu : Fin 2 → Fin 1 → Fin 2 :=
  fun j _ => ![1, 0] j

/-- Consistent roots: `r₀₁ = i√(1/2)`, `r₁₀ = −i√(1/2)`, `0` on the diagonal. -/
def exR : Fin 2 → Fin 2 → ℂ :=
  fun j k => (!![0, exc; -exc, 0] : Matrix (Fin 2) (Fin 2) ℂ) j k

theorem ex_input : IsInput 1 exA exNu exR := by
  refine ⟨Nat.one_pos, ?_, ?_, ⟨fun j => ?_, fun j k hk => ?_⟩, fun j k => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exA]
  · intro j k
    fin_cases j <;> fin_cases k <;> norm_num [exA]
  · intro ℓ ℓ' _
    exact Subsingleton.elim ℓ ℓ'
  · refine ⟨0, ?_⟩
    fin_cases j <;> fin_cases k <;> simp_all [exA, exNu]
  · fin_cases j <;> fin_cases k <;> simp [exR, exA, exc_sq, conj_exc, exc_mul_self, map_ofNat]

/-- `|ψ_j⟩ = |j⟩ ⊗ (r_{jk}|k⟩ + √(1/2)|k + N⟩)` with `k = ν(j, 0)`. -/
lemma ex_psi (j : Fin 2) :
    psi 1 exA exNu exR j =
      exR j (exNu j 0) • ketJK (Sum.inl j) (Sum.inl (exNu j 0)) +
        (s2 : ℂ) • ketJK (Sum.inl j) (Sum.inr (exNu j 0)) := by
  have hn : ∀ j : Fin 2, ‖exA j (exNu j 0)‖ = 1 / 2 := by
    intro j; fin_cases j <;> norm_num [exA, exNu]
  simp only [psi, Fin.sum_univ_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one,
    one_smul, hn]
  norm_num [s2]

/-- The entries of `T` on the example. -/
lemma ex_T (x : WalkIdx (Fin 2)) (j : Fin 2) :
    isoT 1 exA exNu exR x j =
      (if x = (Sum.inl j, Sum.inl (exNu j 0)) then exR j (exNu j 0) else 0) +
        (if x = (Sum.inl j, Sum.inr (exNu j 0)) then (s2 : ℂ) else 0) := by
  rw [isoT, of_apply, ex_psi]
  simp [ketJK, PiLp.single_apply]

/-- `T†T = 𝟙` on the example, by direct computation. -/
theorem ex_isometry : (isoT 1 exA exNu exR)ᴴ * isoT 1 exA exNu exR = 1 := by
  ext j k
  simp only [mul_apply, conjTranspose_apply, ex_T, one_apply]
  fin_cases j <;> fin_cases k <;>
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, exNu, exR,
      conj_exc] <;>
    linear_combination (-1 : ℂ) * exc_mul_self + s2c_sq

/-- `T†ST = A/d` on the example, by direct computation. -/
theorem ex_swap :
    (isoT 1 exA exNu exR)ᴴ * swapOp (Fin 2) * isoT 1 exA exNu exR = hamH 1 exA := by
  have hS : ∀ (M : Matrix (Fin 2) (WalkIdx (Fin 2)) ℂ) (j : Fin 2) (y : WalkIdx (Fin 2)),
      (M * swapOp (Fin 2)) j y = M j y.swap := by
    intro M j y
    simp [mul_apply, swapOp]
  ext j k
  rw [mul_apply]
  simp only [hS, conjTranspose_apply, ex_T, hamH, Nat.cast_one, inv_one, one_smul]
  fin_cases j <;> fin_cases k <;>
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, exNu, exR, exA,
      conj_exc] <;>
    linear_combination exc_mul_self

/-! ## Lemma 16 at `n = 0, 1, 2` -/

/-- `n = 0`: `W⁰ = 𝟙`, and `𝒯_0 = 1`, `𝒰_{−1} = 0` (Mathlib's `U_neg_one`). -/
theorem lemma16_zero (l : ℝ) : rotBlock l ^ 0 = powBlock l 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powBlock, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.U_neg_one]

/-- `n = 1`: `𝒯_1(λ) = λ`, `𝒰_0(λ) = 1`. -/
theorem lemma16_one (l : ℝ) : rotBlock l ^ 1 = powBlock l 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powBlock, rotBlock, Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_zero]

/-- `n = 2`: `𝒯_2(λ) = 2λ² − 1`, `𝒰_1(λ) = 2λ`, using `√(1 − λ²)² = 1 − λ²` on `[−1, 1]`. -/
theorem lemma16_two (l : ℝ) (h1 : -1 ≤ l) (h2 : l ≤ 1) : rotBlock l ^ 2 = powBlock l 2 := by
  have hs : ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) =
      1 - (l : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]; push_cast; ring
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powBlock, rotBlock, mul_apply, Fin.sum_univ_two,
      Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.U_one] <;>
    first | ring1 | linear_combination (-1 : ℂ) * hs

end

end QCertBench.WALKCHEB
