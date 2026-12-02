import QCertBench.PDESPECTRAL.Entries

/-!
# PDESPECTRAL: the algebra behind Lemma 8's lower bound (Appendix B, (B.7)–(B.17))

For a vector `x` with `n + 1` entries (extended by zero to `ℕ`), `dop n x` is `D_n x` (4.48):
`(D_n x)_k = (1/σ_k) ∑_{s ≤ n, s > k, k + s odd} 2s x_s`.
* `dop_telescope`: `σ_{l} (D z)_{l} − (D z)_{l+2} = 2(l+1) z_{l+1}` for `l + 1 ≤ n`. This is (B.11) and
  (B.15): consecutive coefficients of `D z` differ by one term.
* `dbarCheb_rows`: with `x = v`, `y = D_n x`, `b′ = D_n y`, the rows of `b = D̄^{(2)}_n v` are
  `b_k = b′_k` for `k ≤ n − 2` (B.8), `b_{n−1} = ∑_r (−1)^r x_r` and `b_n = ∑_r x_r` (the boundary rows);
  `y_k = 0` for `k ≥ n`, and `b′_{n−1} = b′_n = 0`.
-/

namespace QCertBench.PDESPECTRAL

open Matrix Finset

noncomputable section

/-- A vector on `Fin (n + 1)` extended by zero to `ℕ`. -/
def extZ (n : ℕ) (v : Fin (n + 1) → ℂ) (r : ℕ) : ℂ :=
  if h : r < n + 1 then v ⟨r, h⟩ else 0

/-- `(D_n z)_k = (1/σ_k) ∑_{s ≤ n, k < s, k + s odd} 2s z_s`, the Chebyshev differentiation
matrix (4.48) applied to a sequence. -/
def dop (n : ℕ) (z : ℕ → ℂ) (k : ℕ) : ℂ :=
  ((sigmaC k : ℝ) : ℂ)⁻¹ *
    ∑ s ∈ range (n + 1), if k < s ∧ (k + s) % 2 = 1 then 2 * (s : ℂ) * z s else 0

lemma sigmaC_pos (k : ℕ) : 0 < sigmaC k := by
  unfold sigmaC; split_ifs <;> norm_num

lemma sigmaC_succ (k : ℕ) : sigmaC (k + 1) = 1 := by
  simp [sigmaC]

lemma sigmaC_le_two (k : ℕ) : sigmaC k ≤ 2 := by
  unfold sigmaC; split_ifs <;> norm_num

/-- `D_n z` vanishes at `k` when `z` vanishes on `(k, n]`. -/
lemma dop_eq_zero_of (n : ℕ) (z : ℕ → ℂ) (k : ℕ) (h : ∀ s, k < s → s ≤ n → z s = 0) :
    dop n z k = 0 := by
  rw [dop]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s hs => ?_)
  rw [Finset.mem_range] at hs
  split_ifs with h'
  · rw [h s h'.1 (by omega), mul_zero]
  · rfl

lemma dop_eq_zero_of_ge (n : ℕ) (z : ℕ → ℂ) {k : ℕ} (hk : n ≤ k) : dop n z k = 0 :=
  dop_eq_zero_of n z k fun s h1 h2 => absurd h2 (by omega)

/-- `σ_k (D_n z)_k = ∑_{s ≤ n, k < s, k + s odd} 2s z_s`. -/
lemma sigma_mul_dop (n : ℕ) (z : ℕ → ℂ) (k : ℕ) :
    ((sigmaC k : ℝ) : ℂ) * dop n z k =
      ∑ s ∈ range (n + 1), if k < s ∧ (k + s) % 2 = 1 then 2 * (s : ℂ) * z s else 0 := by
  rw [dop, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (sigmaC_pos k).ne'), one_mul]

/-- **The telescoping identity** (B.11), (B.15): `σ_l (D z)_l − (D z)_{l+2} = 2(l+1) z_{l+1}` for
`l + 1 ≤ n`. -/
lemma dop_telescope (n : ℕ) (z : ℕ → ℂ) (l : ℕ) (hl : l + 1 ≤ n) :
    ((sigmaC l : ℝ) : ℂ) * dop n z l - dop n z (l + 2) = 2 * ((l + 1 : ℕ) : ℂ) * z (l + 1) := by
  have h2 : dop n z (l + 2) = ((sigmaC (l + 2) : ℝ) : ℂ) * dop n z (l + 2) := by
    rw [show l + 2 = (l + 1) + 1 by ring, sigmaC_succ]; simp
  rw [h2, sigma_mul_dop, sigma_mul_dop, ← Finset.sum_sub_distrib]
  have hterm : ∀ s ∈ range (n + 1),
      ((if l < s ∧ (l + s) % 2 = 1 then 2 * (s : ℂ) * z s else 0) -
        (if l + 2 < s ∧ (l + 2 + s) % 2 = 1 then 2 * (s : ℂ) * z s else 0)) =
      if s = l + 1 then 2 * (s : ℂ) * z s else 0 := by
    intro s _
    by_cases hs : s = l + 1
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left hs, sub_zero]
    · rw [ite_eq_right hs]
      by_cases hA : l < s ∧ (l + s) % 2 = 1
      · rw [ite_eq_left hA, ite_eq_left ⟨by omega, by omega⟩, sub_self]
      · rw [ite_eq_right hA, ite_eq_right (by omega), sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]

/-- `D_n` as a matrix, applied to a vector, is `dop` on the zero extension. -/
lemma chebD_mulVec_eq (n : ℕ) (v : Fin (n + 1) → ℂ) :
    extZ n (chebD n *ᵥ v) = dop n (extZ n v) := by
  funext k
  by_cases hk : k < n + 1
  · rw [extZ, dite_eq_left hk]
    simp only [mulVec, dotProduct, chebD, of_apply, Nat.odd_iff]
    rw [dop, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun s => ((sigmaC k : ℝ) : ℂ)⁻¹ *
      if k < s ∧ (k + s) % 2 = 1 then 2 * (s : ℂ) * extZ n v s else 0) (n + 1)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hv : v s = extZ n v s := by rw [extZ, dite_eq_left s.isLt]
    split_ifs with h
    · rw [hv]
      push_cast
      field_simp
    · simp
  · rw [extZ, dite_eq_right hk, dop_eq_zero_of_ge n _ (by omega)]

/-- The rows of `D̄^{(2)}_n v` (4.60), (B.7)–(B.8): with `x = v`, `y = D_n x` and `b′ = D_n y`,
`b_k = b′_k + [k = n] ∑ x + [k = n − 1] ∑ (−1)^r x`. -/
lemma dbarCheb_mulVec_ext (n : ℕ) (v : Fin (n + 1) → ℂ) (k : ℕ) (hk : k < n + 1) :
    extZ n (dbarCheb n *ᵥ v) k =
      dop n (dop n (extZ n v)) k +
        (if k = n then ∑ r ∈ range (n + 1), extZ n v r
         else if k + 1 = n then ∑ r ∈ range (n + 1), (-1) ^ r * extZ n v r else 0) := by
  have h1 : dop n (dop n (extZ n v)) k = (chebD n *ᵥ (chebD n *ᵥ v)) ⟨k, hk⟩ := by
    rw [← chebD_mulVec_eq, ← chebD_mulVec_eq, extZ, dite_eq_left hk]
  rw [h1, extZ, dite_eq_left hk, dbarCheb, add_mulVec, sq, ← mulVec_mulVec, Pi.add_apply]
  congr 1
  simp only [mulVec, dotProduct, chebG, of_apply]
  have hsum : ∀ f : ℕ → ℂ, ∑ r : Fin (n + 1), f r = ∑ r ∈ range (n + 1), f r :=
    fun f => Fin.sum_univ_eq_sum_range f (n + 1)
  have hx : ∀ r : Fin (n + 1), v r = extZ n v r := fun r => by rw [extZ, dite_eq_left r.isLt]
  split_ifs with ha hb
  · simp_rw [one_mul, hx]
    exact hsum (extZ n v)
  · simp_rw [hx]
    exact hsum (fun r => (-1) ^ r * extZ n v r)
  · simp

end

end QCertBench.PDESPECTRAL
