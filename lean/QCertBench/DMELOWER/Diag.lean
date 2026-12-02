import QCertBench.DMELOWER.Sanity
import QCertBench.HELSTROM.Discrimination
import QCertBench.DIAMOND.TraceNorm

/-!
# DMELOWER: the diagonal states `ρ(x)^{⊗n}` and the total-variation step

KLLR17 (arXiv:1608.00281v1), proof of Lemma 4 (p. 7): "`ρ(x)` and `ρ(x + ε)` commute, so the
trace distance in Eq. (28) becomes the total variation distance between the eigenvalues of the two
states. Since `ρ(x)` is a rank-2 state, this variation distance is the same as the variation distance
between two binomial distributions".

* `tensorPower_rhoX`: `ρ(x)^{⊗n}` is diagonal with the entries `seqProb x w`.
* `traceNorm_diagonal_real`: `‖diag(d)‖₁ = ∑|dᵢ|` for real `d` (`≤` from DIAMOND's
  `traceNorm_le_sum_norm`; `≥` from HELSTROM's `norm_hsInner_le` with the diagonal sign unitary).
* `sum_seqProb_abs`: the sum over sequences, grouped by the number of `0`s, is the binomial sum.
-/

namespace QCertBench.DMELOWER

open Matrix Complex QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.DIAMOND
open scoped Matrix.Norms.L2Operator

noncomputable section

lemma rhoX_apply (x : ℝ) (b c : Fin 2) :
    rhoX x b c = if b = c then ((![x, 1 - x] b : ℝ) : ℂ) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [rhoX, diagonal_apply]

/-- **`ρ(x)^{⊗n}` is diagonal**, with the probabilities of the sequences on the diagonal. -/
theorem tensorPower_rhoX (x : ℝ) (n : ℕ) (w w' : Fin n → Fin 2) :
    tensorPower (rhoX x) n w w' = if w = w' then ((seqProb x w : ℝ) : ℂ) else 0 := by
  rw [tensorPower_apply]
  split_ifs with h
  · subst h
    simp only [rhoX_apply, if_true, seqProb, Complex.ofReal_prod]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ w' i := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [rhoX_apply, if_neg hi])

theorem tensorPower_rhoX_eq (x : ℝ) (n : ℕ) :
    tensorPower (rhoX x) n = diagonal fun w => ((seqProb x w : ℝ) : ℂ) := by
  ext w w'
  rw [tensorPower_rhoX, diagonal_apply]

/-- **The trace norm of a real diagonal matrix** is the sum of the absolute values. -/
theorem traceNorm_diagonal_real {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) :
    traceNorm (diagonal fun i => (d i : ℂ)) = ∑ i, |d i| := by
  refine le_antisymm ((traceNorm_le_sum_norm _).trans_eq ?_) ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ (Ne.symm hj), norm_zero])
      (by simp), diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs]
  · let s : m → ℂ := fun i => if d i < 0 then -1 else 1
    have hs : (diagonal s)ᴴ * diagonal s = 1 := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      simp only [s, Pi.star_apply]
      split_ifs <;> simp
    have h1 := norm_hsInner_le (diagonal s) (diagonal fun i => (d i : ℂ))
    have h2 : hsInner (diagonal s) (diagonal fun i => (d i : ℂ)) = ((∑ i, |d i| : ℝ) : ℂ) := by
      rw [hsInner, diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [s, Pi.star_apply]
      split_ifs with h
      · rw [abs_of_neg h]
        simp
      · rw [abs_of_nonneg (not_lt.1 h)]
        simp
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
      at h1
    exact h1.trans (mul_le_of_le_one_left (traceNorm_nonneg _) (norm_le_one_of_isometry hs))

/-- **The trace distance of `ρ(x)^{⊗n}` and `ρ(y)^{⊗n}`** is the total variation distance of their
eigenvalues. -/
theorem traceDist_tensorPower_rhoX (x y : ℝ) (n : ℕ) :
    traceDist (tensorPower (rhoX x) n) (tensorPower (rhoX y) n) =
      (∑ w : Fin n → Fin 2, |seqProb x w - seqProb y w|) / 2 := by
  rw [traceDist, tensorPower_rhoX_eq, tensorPower_rhoX_eq, diagonal_sub]
  simp_rw [← Complex.ofReal_sub]
  rw [traceNorm_diagonal_real]

/-! ## Grouping the sequences by their number of `0`s -/

/-- Sequences in `{0, 1}ⁿ` are the subsets of `Fin n` where they are `0`. -/
def zerosEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun w := Finset.univ.filter fun i => w i = 0
  invFun s i := if i ∈ s then 0 else 1
  left_inv w := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · revert h
      generalize w i = b
      fin_cases b <;> simp
  right_inv s := by
    ext i
    simp

lemma vec_two_apply (x : ℝ) (b : Fin 2) : ![x, 1 - x] b = if b = 0 then x else 1 - x := by
  fin_cases b <;> simp

/-- The probability of a sequence with `k` zeros is `xᵏ(1 − x)ⁿ⁻ᵏ`. -/
theorem seqProb_eq (x : ℝ) {n : ℕ} (w : Fin n → Fin 2) :
    seqProb x w = x ^ (zerosEquiv n w).card * (1 - x) ^ (n - (zerosEquiv n w).card) := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => w i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [seqProb]
  simp only [vec_two_apply]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  show _ = n - (Finset.univ.filter fun i => w i = 0).card
  omega

/-- **The binomial step**: `∑_w |seqProb x w − seqProb y w| = ∑_k |binom n k x − binom n k y|`. -/
theorem sum_seqProb_abs (x y : ℝ) (n : ℕ) :
    ∑ w : Fin n → Fin 2, |seqProb x w - seqProb y w| =
      ∑ k ∈ Finset.range (n + 1), |binom n k x - binom n k y| := by
  rw [Fintype.sum_equiv (zerosEquiv n) _
    (fun s => |x ^ s.card * (1 - x) ^ (n - s.card) - y ^ s.card * (1 - y) ^ (n - s.card)|)
    (fun w => by rw [seqProb_eq, seqProb_eq]),
    ← Finset.powerset_univ, Finset.sum_powerset_apply_card
      (fun k => |x ^ k * (1 - x) ^ (n - k) - y ^ k * (1 - y) ^ (n - k)|)]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, show binom n k x - binom n k y =
      (n.choose k : ℝ) * (x ^ k * (1 - x) ^ (n - k) - y ^ k * (1 - y) ^ (n - k)) by
        unfold binom; ring, abs_mul, Nat.abs_cast]

/-- **The claim `TotalVariation`.** -/
theorem totalVariation : TotalVariation := fun x y n =>
  ⟨tensorPower_rhoX x n, traceDist_tensorPower_rhoX x y n, by rw [sum_seqProb_abs, tvBinom]⟩

end

end QCertBench.DMELOWER
