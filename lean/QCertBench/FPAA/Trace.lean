import QCertBench.FPAA.Statement

/-!
# FPAA: a cyclic trace with root-of-unity phases

The key step of this item's proof of YLC Eq. (1) (`items/FPAA/ITEM.md`, reading 2): for square
matrices `P₊`, `P₋`, `A` and `ζ` with `ζ^L = −1` and `ζ²` a primitive `L`-th root of unity,

`tr((ζ^{L−1}P₊ + ζ^{−(L−1)}P₋)A ⋯ (ζP₊ + ζ^{−1}P₋)A (P₊ + P₋)A)`
`= tr(∏ ζ^{−k}P₋A) + tr(∏ ζ^k P₊A)`.

Proof: with `u` in front of every `P₊`, the trace is a polynomial `G(u)` of degree at most `L`, and
`G(ζ²u) = G(u)`, because `u ↦ ζ²u` shifts the index `k` by one (a cyclic rotation of the product,
with `ζ^L = −1`). So only the coefficients of `u⁰` and `u^L` are not zero.
-/

namespace QCertBench.FPAA

open Matrix Polynomial

noncomputable section

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `F (n − 1) ⋯ F 1 F 0`: the factor `F 0` acts first. -/
def prodBelow {R : Type*} [Semiring R] (F : ℕ → Matrix m m R) : ℕ → Matrix m m R
  | 0 => 1
  | n + 1 => F n * prodBelow F n

/-- The factor `(u ζ^k P₊ + ζ^{−k} P₋) A`. -/
def tfac (ζ u : ℂ) (Pp Pm A : Matrix m m ℂ) (k : ℕ) : Matrix m m ℂ :=
  (u * ζ ^ k) • (Pp * A) + (ζ ^ k)⁻¹ • (Pm * A)

/-- The same factor with `u` a polynomial variable. -/
def tfacX (ζ : ℂ) (Pp Pm A : Matrix m m ℂ) (k : ℕ) : Matrix m m ℂ[X] :=
  Matrix.of fun i j => X * C (ζ ^ k * (Pp * A) i j) + C ((ζ ^ k)⁻¹ * (Pm * A) i j)

section General

variable {R : Type*} [Semiring R]

lemma prodBelow_succ' (F : ℕ → Matrix m m R) :
    ∀ n, prodBelow F (n + 1) = prodBelow (fun k => F (k + 1)) n * F 0
  | 0 => by simp [prodBelow]
  | n + 1 => by
    rw [prodBelow, prodBelow_succ' F n, prodBelow, Matrix.mul_assoc]

end General

lemma prodBelow_smul (c : ℕ → ℂ) (F : ℕ → Matrix m m ℂ) :
    ∀ n, prodBelow (fun k => c k • F k) n = (∏ k ∈ Finset.range n, c k) • prodBelow F n
  | 0 => by simp [prodBelow]
  | n + 1 => by
    simp only [prodBelow]
    rw [prodBelow_smul c F n, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Finset.prod_range_succ, mul_comm (c n)]

lemma prodBelow_const_smul (c : ℕ → ℂ) (M : Matrix m m ℂ) :
    ∀ n, prodBelow (fun k => c k • M) n = (∏ k ∈ Finset.range n, c k) • M ^ n
  | 0 => by simp [prodBelow]
  | n + 1 => by
    simp only [prodBelow]
    rw [prodBelow_const_smul c M n, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Finset.prod_range_succ, mul_comm (c n), pow_succ']

lemma map_prodBelow (f : ℂ[X] →+* ℂ) (F : ℕ → Matrix m m ℂ[X]) :
    ∀ n, (prodBelow F n).map f = prodBelow (fun k => (F k).map f) n
  | 0 => by simp [prodBelow, Matrix.map_one]
  | n + 1 => by rw [prodBelow, prodBelow, Matrix.map_mul, map_prodBelow f F n]

variable (ζ : ℂ) (Pp Pm A : Matrix m m ℂ)

omit [DecidableEq m] in
lemma map_tfacX (u : ℂ) (k : ℕ) :
    (tfacX ζ Pp Pm A k).map (Polynomial.evalRingHom u) = tfac ζ u Pp Pm A k := by
  ext i j
  simp only [tfacX, tfac, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, eval_add, eval_mul,
    eval_X, eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq m] in
lemma eval_trace (M : Matrix m m ℂ[X]) (u : ℂ) :
    (trace M).eval u = trace (M.map (Polynomial.evalRingHom u)) := by
  simp [Matrix.trace, Polynomial.eval_finsetSum]

/-- The trace polynomial. -/
def traceX (L : ℕ) : ℂ[X] :=
  trace (prodBelow (tfacX ζ Pp Pm A) L)

lemma eval_traceX (L : ℕ) (u : ℂ) :
    (traceX ζ Pp Pm A L).eval u = trace (prodBelow (tfac ζ u Pp Pm A) L) := by
  rw [traceX, eval_trace, map_prodBelow]
  simp only [map_tfacX]

/-- Every entry of the product of `n` factors has degree at most `n`. -/
lemma natDegree_prodBelow_le : ∀ (n : ℕ) (i j : m),
    (prodBelow (tfacX ζ Pp Pm A) n i j).natDegree ≤ n
  | 0, i, j => by
    simp only [prodBelow, Matrix.one_apply]
    split_ifs <;> simp
  | n + 1, i, j => by
    rw [prodBelow, Matrix.mul_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    refine natDegree_mul_le.trans ?_
    have h1 : (tfacX ζ Pp Pm A n i l).natDegree ≤ 1 := by
      simp only [tfacX, Matrix.of_apply]
      refine natDegree_add_le_of_degree_le (natDegree_mul_le.trans ?_) ?_
      · rw [natDegree_X, natDegree_C]
      · rw [natDegree_C]
        exact zero_le_one
    have h2 := natDegree_prodBelow_le n l j
    omega

/-- The top coefficient of every entry: that of `∏ ζ^k P₊ A`. -/
lemma coeff_prodBelow_top : ∀ (n : ℕ) (i j : m),
    (prodBelow (tfacX ζ Pp Pm A) n i j).coeff n =
      prodBelow (fun k => ζ ^ k • (Pp * A)) n i j
  | 0, i, j => by
    simp only [prodBelow, Matrix.one_apply]
    split_ifs <;> simp
  | n + 1, i, j => by
    rw [prodBelow, prodBelow, Matrix.mul_apply, Matrix.mul_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [tfacX, Matrix.of_apply, add_mul, coeff_add, mul_assoc, coeff_X_mul, coeff_C_mul,
      Matrix.smul_apply, smul_eq_mul]
    rw [coeff_prodBelow_top n l j,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_prodBelow_le ζ Pp Pm A n l j)
        (Nat.lt_succ_self n))]
    simp only [mul_zero, add_zero]

lemma natDegree_traceX_le (L : ℕ) : (traceX ζ Pp Pm A L).natDegree ≤ L := by
  rw [traceX, Matrix.trace]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_prodBelow_le ζ Pp Pm A L i i

lemma coeff_traceX_top (L : ℕ) :
    (traceX ζ Pp Pm A L).coeff L = trace (prodBelow (fun k => ζ ^ k • (Pp * A)) L) := by
  rw [traceX, Matrix.trace, finsetSum_coeff, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => coeff_prodBelow_top ζ Pp Pm A L i i

variable {ζ}

omit [DecidableEq m] in
/-- Replacing `u` by `ζ²u` shifts the index by one. -/
lemma tfac_shift (hζ : ζ ≠ 0) (u : ℂ) (k : ℕ) :
    tfac ζ (ζ ^ 2 * u) Pp Pm A k = ζ • tfac ζ u Pp Pm A (k + 1) := by
  simp only [tfac, smul_add, smul_smul, pow_succ]
  congr 2
  · ring
  · field_simp

omit [DecidableEq m] in
lemma tfac_period {L : ℕ} (hζL : ζ ^ L = -1) (u : ℂ) :
    tfac ζ u Pp Pm A L = -tfac ζ u Pp Pm A 0 := by
  simp only [tfac, hζL, pow_zero, mul_one, inv_one, one_smul, mul_neg, neg_smul, inv_neg,
    neg_add]

/-- **The trace is invariant under `u ↦ ζ²u`.** -/
lemma trace_shift {L : ℕ} (hL : 0 < L) (hζL : ζ ^ L = -1) (u : ℂ) :
    trace (prodBelow (tfac ζ (ζ ^ 2 * u) Pp Pm A) L) = trace (prodBelow (tfac ζ u Pp Pm A) L) := by
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hL.ne'] at hζL
    norm_num at hζL
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
  have hfun : tfac ζ (ζ ^ 2 * u) Pp Pm A = fun k => ζ • tfac ζ u Pp Pm A (k + 1) :=
    funext (tfac_shift Pp Pm A hζ u)
  have h2 : prodBelow (fun k => tfac ζ u Pp Pm A (k + 1)) (L' + 1) =
      -(tfac ζ u Pp Pm A 0 * prodBelow (fun k => tfac ζ u Pp Pm A (k + 1)) L') := by
    simp only [prodBelow]
    rw [tfac_period Pp Pm A hζL u, Matrix.neg_mul]
  rw [hfun, prodBelow_smul, Finset.prod_const, Finset.card_range, trace_smul, h2, trace_neg,
    Matrix.trace_mul_comm, ← prodBelow_succ' (tfac ζ u Pp Pm A) L', hζL, smul_eq_mul, neg_one_mul,
    neg_neg]

/-- **The cyclic trace.** If `ζ^L = −1` and `ζ²` is a primitive `L`-th root of unity, the trace of
`∏_{k < L} (ζ^k P₊ + ζ^{−k} P₋) A` is that of `∏ ζ^{−k} P₋ A` plus that of `∏ ζ^k P₊ A`. -/
theorem trace_prodBelow {L : ℕ} (hL : 0 < L) (hζL : ζ ^ L = -1)
    (hprim : IsPrimitiveRoot (ζ ^ 2) L) :
    trace (prodBelow (tfac ζ 1 Pp Pm A) L) =
      trace (prodBelow (fun k => (ζ ^ k)⁻¹ • (Pm * A)) L) +
        trace (prodBelow (fun k => ζ ^ k • (Pp * A)) L) := by
  set G := traceX ζ Pp Pm A L with hG
  -- `G` is invariant under `u ↦ ζ²u`.
  have hcomp : G.comp (C (ζ ^ 2) * X) = G := by
    refine Polynomial.funext fun u => ?_
    rw [eval_comp, eval_mul, eval_C, eval_X, hG, eval_traceX, eval_traceX,
      trace_shift Pp Pm A hL hζL u]
  -- So its coefficients between `0` and `L` vanish.
  have hcoeff : ∀ j, 0 < j → j < L → G.coeff j = 0 := by
    intro j hj0 hjL
    have h := congrArg (fun p => p.coeff j) hcomp
    simp only [comp_C_mul_X_coeff] at h
    have hne : (ζ ^ 2) ^ j ≠ 1 := by
      rw [Ne, hprim.pow_eq_one_iff_dvd]
      exact fun hd => absurd (Nat.le_of_dvd hj0 hd) (not_le.2 hjL)
    have h' : G.coeff j * ((ζ ^ 2) ^ j - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    exact (mul_eq_zero.1 h').resolve_right (sub_ne_zero.2 hne)
  have hsum : G.eval 1 = G.coeff 0 + G.coeff L := by
    conv_lhs => rw [as_sum_range' G (L + 1) (Nat.lt_succ_of_le (natDegree_traceX_le ζ Pp Pm A L))]
    rw [eval_finsetSum]
    simp only [eval_monomial, one_pow, mul_one]
    refine Finset.sum_eq_add 0 L (Nat.pos_iff_ne_zero.1 hL).symm (fun j hj hne => ?_)
      (by simp) (by simp)
    exact hcoeff j (Nat.pos_of_ne_zero hne.1)
      (lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hne.2)
  have h0 : G.coeff 0 = trace (prodBelow (fun k => (ζ ^ k)⁻¹ • (Pm * A)) L) := by
    rw [coeff_zero_eq_eval_zero, hG, eval_traceX]
    congr 2
    funext k
    simp [tfac]
  rw [← eval_traceX, ← hG, hsum, h0, hG, coeff_traceX_top]

end

end QCertBench.FPAA
