import QCertBench.PDEFDM.Spectrum

/-!
# PDEFDM: the `d`-dimensional Laplacian `L′` (CLO20 Lemma 3)

`L′ = ∑_i T_i`, where `T_i` applies `L` to index `i` and the identity to the others:
`(T_i v)(a) = ∑_c L_{a_i, c} v(a[i ↦ c])` (`lapTerm_mulVec`).
* On product Fourier vectors `V(a) = ∏_i ω^{l_i a_i}`, `T_i V = λ_{l_i} V`, so `L′V = (∑_i λ_{l_i})V`
  (`kronEigen`); with `l = 0`, `L′𝟙 = 0`.
* `‖T_i‖ ≤ ‖L‖`: splitting an index `a` into `(a_i, rest)` (`Equiv.funSplitAt`), `‖T_i x‖² = ∑_rest ‖L y_rest‖²
  ≤ ‖L‖² ∑_rest ‖y_rest‖² = ‖L‖²‖x‖²`; so `‖L′‖ ≤ d‖L‖` by the triangle inequality, as CLO20 p. 9 says.
-/

namespace QCertBench.PDEFDM

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ}

/-- Term `i` of `L′`: `L` on index `i`, the identity on the others. -/
noncomputable def lapTerm (d n k : ℕ) (i : Fin d) :
    Matrix (Fin d → Fin (2 * n)) (Fin d → Fin (2 * n)) ℂ :=
  Matrix.of fun a b => if ∀ i' ≠ i, a i' = b i' then lap n k (a i) (b i) else 0

theorem lapD_eq (d n k : ℕ) : lapD d n k = ∑ i, lapTerm d n k i := rfl

theorem cond_iff (a b : Fin d → Fin (2 * n)) (i : Fin d) :
    (∀ i' ≠ i, a i' = b i') ↔ b = Function.update a i (b i) := by
  constructor
  · intro h
    funext i'
    by_cases hi : i' = i
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact (h i' hi).symm
  · intro h i' hi
    rw [h, Function.update_of_ne hi]

theorem sum_fiber (a : Fin d → Fin (2 * n)) (i : Fin d) (F : Fin (2 * n) → ℂ)
    (g : (Fin d → Fin (2 * n)) → ℂ) :
    ∑ b, (if ∀ i' ≠ i, a i' = b i' then F (b i) else 0) * g b =
      ∑ c, F c * g (Function.update a i c) := by
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have himg : (univ.filter fun b : Fin d → Fin (2 * n) => ∀ i' ≠ i, a i' = b i') =
      univ.image fun c => Function.update a i c := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rw [cond_iff]
    constructor
    · intro h; exact ⟨b i, h.symm⟩
    · rintro ⟨c, rfl⟩; simp
  rw [himg, Finset.sum_image fun c _ c' _ h => by simpa using congrFun h i]
  simp

theorem lapTerm_mulVec (k : ℕ) (i : Fin d) (v : (Fin d → Fin (2 * n)) → ℂ)
    (a : Fin d → Fin (2 * n)) :
    (lapTerm d n k i *ᵥ v) a = ∑ c, lap n k (a i) c * v (Function.update a i c) := by
  simp only [mulVec, dotProduct, lapTerm, of_apply]
  exact sum_fiber a i (fun c => lap n k (a i) c) v

theorem fourierVecD_split (l : Fin d → ℕ) (a : Fin d → Fin (2 * n)) (i : Fin d) (c : Fin (2 * n)) :
    fourierVecD n l (Function.update a i c) =
      fourierVec n (l i) c * ∏ i' ∈ univ.erase i, fourierVec n (l i') (a i') := by
  rw [fourierVecD, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl fun i' hi' => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hi')]

theorem eigval_zero (n k : ℕ) : eigval n k 0 = 0 := by
  simp only [eigval, coeff0, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
  rw [← mul_sum]; ring

/-- **The eigenpairs of `L′`.** -/
theorem kronEigen : KronEigen := by
  intro d n k hn l
  funext a
  rw [lapD_eq, sum_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [lapTerm_mulVec]
  simp_rw [fourierVecD_split]
  have hV : fourierVecD n l a =
      fourierVec n (l i) (a i) * ∏ i' ∈ univ.erase i, fourierVec n (l i') (a i') := by
    rw [← fourierVecD_split, Function.update_eq_self]
  have he := congrFun (eigenpairs n k (l i) hn).1 (a i)
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at he
  rw [hV, ← mul_assoc, ← he, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  ring

theorem fourierVecD_zero : fourierVecD n (fun _ : Fin d => 0) = fun _ => 1 := by
  funext a; simp [fourierVecD, fourierVec]

/-- `L′𝟙 = 0`. -/
theorem lapD_ones (k : ℕ) (hn : 1 ≤ n) : (lapD d n k).mulVec (fun _ => 1) = 0 := by
  have h := kronEigen d n k hn (fun _ => 0)
  rw [fourierVecD_zero] at h
  rw [h]
  simp [eigval_zero]

/-- The L2 operator norm is at most `C` if every `‖Ax‖ ≤ C‖x‖`. -/
theorem norm_le_of_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ ι, ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

theorem norm_sq_euclid {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖(EuclideanSpace.equiv ι ℂ).symm v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  rfl

theorem funSplit_symm_self (i : Fin d) (c : Fin (2 * n)) (r : {j // j ≠ i} → Fin (2 * n)) :
    (Equiv.funSplitAt i (Fin (2 * n))).symm (c, r) i = c := by
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

theorem funSplit_symm_update (i : Fin d) (c c' : Fin (2 * n)) (r : {j // j ≠ i} → Fin (2 * n)) :
    Function.update ((Equiv.funSplitAt i (Fin (2 * n))).symm (c', r)) i c =
      (Equiv.funSplitAt i (Fin (2 * n))).symm (c, r) := by
  funext j
  by_cases h : j = i
  · subst h; rw [Function.update_self, funSplit_symm_self]
  · rw [Function.update_of_ne h]
    simp [Equiv.funSplitAt, Equiv.piSplitAt, h]

/-- `‖T_i‖ ≤ ‖L‖`. -/
theorem norm_lapTerm_le (k : ℕ) (i : Fin d) : ‖lapTerm d n k i‖ ≤ ‖lap n k‖ := by
  refine norm_le_of_mulVec_le _ (norm_nonneg _) fun x => ?_
  set X : (Fin d → Fin (2 * n)) → ℂ := x.ofLp with hX
  set e := Equiv.funSplitAt i (Fin (2 * n)) with he
  set y : ({j // j ≠ i} → Fin (2 * n)) → EuclideanSpace ℂ (Fin (2 * n)) :=
    fun r => (EuclideanSpace.equiv (Fin (2 * n)) ℂ).symm fun c => X (e.symm (c, r)) with hy
  have hsplit : ∀ G : (Fin d → Fin (2 * n)) → ℝ,
      ∑ a, G a = ∑ r, ∑ c, G (e.symm (c, r)) := by
    intro G
    rw [← Equiv.sum_comp e.symm G, Fintype.sum_prod_type, Finset.sum_comm]
  have hTx : ∀ (c' : Fin (2 * n)) (r : {j // j ≠ i} → Fin (2 * n)),
      (lapTerm d n k i *ᵥ X) (e.symm (c', r)) = (lap n k *ᵥ (y r).ofLp) c' := by
    intro c' r
    rw [lapTerm_mulVec, funSplit_symm_self]
    simp only [mulVec, dotProduct]
    refine sum_congr rfl fun c _ => ?_
    rw [funSplit_symm_update]
    rfl
  have hmain : ∑ a, ‖(lapTerm d n k i *ᵥ X) a‖ ^ 2 ≤ ‖lap n k‖ ^ 2 * ∑ a, ‖X a‖ ^ 2 := by
    rw [hsplit, hsplit (fun a => ‖X a‖ ^ 2), mul_sum]
    refine sum_le_sum fun r _ => ?_
    simp_rw [hTx]
    have h1 := l2_opNorm_mulVec (lap n k) (y r)
    have h2 : ∑ c, ‖(lap n k *ᵥ (y r).ofLp) c‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin (2 * n)) ℂ).symm (lap n k *ᵥ (y r).ofLp)‖ ^ 2 :=
      (norm_sq_euclid _).symm
    have h3 : ‖y r‖ ^ 2 = ∑ c, ‖X (e.symm (c, r))‖ ^ 2 := norm_sq_euclid _
    rw [h2, ← h3, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hx : ‖x‖ ^ 2 = ∑ a, ‖X a‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  have hlhs : ‖(EuclideanSpace.equiv (Fin d → Fin (2 * n)) ℂ).symm (lapTerm d n k i *ᵥ X)‖ ^ 2 ≤
      (‖lap n k‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_euclid, mul_pow, hx]; exact hmain
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hlhs

/-- **CLO20 Lemma 3's proof**: `‖L′‖ ≤ d‖L‖`, and `L′𝟙 = 0`. -/
theorem kronNorm : KronNorm := by
  intro d n k hn
  refine ⟨?_, lapD_ones k hn⟩
  rw [lapD_eq]
  calc ‖∑ i, lapTerm d n k i‖ ≤ ∑ i : Fin d, ‖lapTerm d n k i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖lap n k‖ := sum_le_sum fun i _ => norm_lapTerm_le k i
    _ = d * ‖lap n k‖ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end QCertBench.PDEFDM
