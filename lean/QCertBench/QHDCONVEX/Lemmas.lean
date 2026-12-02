import QCertBench.QHDCONVEX.Statement

/-!
# QHDCONVEX: Lemmas 1 and 2 (LHLW23 (B.9)–(B.14))

* `lemma1`: the Heisenberg-picture derivative (B.10)–(B.13): the product rule for the inner product
  and the symmetry of `Ĥ(t)`.
* `lemma2`, `lemma2Dim`: the commutators (B.14a)–(B.14b) from `[x̂, p̂] = i`, with the bracket rules
  `[ab, c] = a[b, c] + [a, c]b`; in `ℝ^d` the diagonal terms give `−2id` (issue QHDCONVEX-1).
* `lemma2c`: (B.14c) from the product rule `∂_j(fφ) = (∂_jf)φ + f∂_jφ`.
-/

namespace QCertBench.QHDCONVEX

open Complex
open scoped InnerProductSpace ComplexConjugate

/-! ## Lemma 1 -/

/-- **LHLW23 Lemma 1** (B.9)–(B.13). -/
theorem lemma1 : Lemma1 := by
  intro V _ _ H O O' Ψ t hH hΨ hO
  have h := hΨ.inner ℂ hO
  convert h using 1
  rw [inner_add_right, map_smul, inner_smul_right, inner_smul_left, hH,
    inner_smul_right, inner_sub_right, map_neg, Complex.conj_I, neg_neg]
  ring

/-! ## Lemma 2 -/

section Ring

variable {R : Type} [Ring R]

/-- `p²x = xp² − 2cp` when `px = xp − c` with `c` central. -/
lemma sq_mul_of_comm {c p x : R} (hc : ∀ r : R, c * r = r * c) (hpx : p * x = x * p - c) :
    p ^ 2 * x = x * p ^ 2 - 2 * (c * p) := by
  calc p ^ 2 * x = p * (p * x) := by rw [pow_two, mul_assoc]
    _ = p * (x * p - c) := by rw [hpx]
    _ = (p * x) * p - p * c := by noncomm_ring
    _ = (x * p - c) * p - c * p := by rw [hpx, hc]
    _ = x * p ^ 2 - 2 * (c * p) := by noncomm_ring

/-- `p²x² = x²p² − 4c(xp) + 2c²`. -/
lemma sq_mul_sq_of_comm {c p x : R} (hc : ∀ r : R, c * r = r * c) (hpx : p * x = x * p - c) :
    p ^ 2 * x ^ 2 = x ^ 2 * p ^ 2 - 4 * (c * (x * p)) + 2 * (c * c) := by
  have hxc : x * (c * p) = c * (x * p) := by rw [← mul_assoc, ← hc x, mul_assoc]
  calc p ^ 2 * x ^ 2 = (p ^ 2 * x) * x := by rw [pow_two x, mul_assoc]
    _ = (x * p ^ 2 - 2 * (c * p)) * x := by rw [sq_mul_of_comm hc hpx]
    _ = x * (p ^ 2 * x) - 2 * (c * (p * x)) := by noncomm_ring
    _ = x * (x * p ^ 2 - 2 * (c * p)) - 2 * (c * (x * p - c)) := by
        rw [sq_mul_of_comm hc hpx, hpx]
    _ = x ^ 2 * p ^ 2 - 2 * (x * (c * p)) - 2 * (c * (x * p)) + 2 * (c * c) := by noncomm_ring
    _ = x ^ 2 * p ^ 2 - 4 * (c * (x * p)) + 2 * (c * c) := by rw [hxc]; noncomm_ring

/-- `p²(xp) = (xp)p² − 2cp²`. -/
lemma sq_mul_xp_of_comm {c p x : R} (hc : ∀ r : R, c * r = r * c) (hpx : p * x = x * p - c) :
    p ^ 2 * (x * p) = x * p * p ^ 2 - 2 * (c * p ^ 2) := by
  calc p ^ 2 * (x * p) = (p ^ 2 * x) * p := by rw [mul_assoc]
    _ = (x * p ^ 2 - 2 * (c * p)) * p := by rw [sq_mul_of_comm hc hpx]
    _ = x * p * p ^ 2 - 2 * (c * p ^ 2) := by noncomm_ring

variable [Algebra ℂ R]

lemma central_I (r : R) : algebraMap ℂ R I * r = r * algebraMap ℂ R I := Algebra.commutes I r

lemma I_mul_I_R : algebraMap ℂ R I * algebraMap ℂ R I = -1 := by
  rw [← map_mul, I_mul_I, map_neg, map_one]

/-- (B.14a) for one pair. -/
lemma b14a {x p : R} (hpx : p * x = x * p - algebraMap ℂ R I) :
    algebraMap ℂ R I * (p ^ 2 * x ^ 2 - x ^ 2 * p ^ 2) =
      4 * (x * p) - 2 * algebraMap ℂ R I := by
  rw [sq_mul_sq_of_comm central_I hpx]
  set c := algebraMap ℂ R I
  have hcc : c * c = -1 := I_mul_I_R
  calc c * (x ^ 2 * p ^ 2 - 4 * (c * (x * p)) + 2 * (c * c) - x ^ 2 * p ^ 2)
      = -4 * ((c * c) * (x * p)) + 2 * ((c * c) * c) := by noncomm_ring
    _ = 4 * (x * p) - 2 * c := by rw [hcc]; noncomm_ring

/-- (B.14b) for one pair. -/
lemma b14b {x p : R} (hpx : p * x = x * p - algebraMap ℂ R I) :
    algebraMap ℂ R I * (p ^ 2 * (x * p) - x * p * p ^ 2) = 2 * p ^ 2 := by
  rw [sq_mul_xp_of_comm central_I hpx]
  set c := algebraMap ℂ R I
  have hcc : c * c = -1 := I_mul_I_R
  calc c * (x * p * p ^ 2 - 2 * (c * p ^ 2) - x * p * p ^ 2) = -2 * ((c * c) * p ^ 2) := by
        noncomm_ring
    _ = 2 * p ^ 2 := by rw [hcc]; noncomm_ring

end Ring

/-- **LHLW23 Lemma 2 (B.14a)–(B.14b)**, as printed. -/
theorem lemma2 : Lemma2 := by
  intro R _ _ x p h
  have hpx : p * x = x * p - algebraMap ℂ R I := by rw [← h]; abel
  refine ⟨?_, b14b hpx⟩
  rw [b14a hpx, map_mul, map_ofNat]

/-- **Lemma 2 in `ℝ^d`** (issue QHDCONVEX-1). -/
theorem lemma2Dim : Lemma2Dim := by
  intro R _ _ d x p hxp hxx hpp
  have hpx : ∀ j, p j * x j = x j * p j - algebraMap ℂ R I := fun j => by
    have := hxp j j
    rw [ite_eq_left rfl] at this
    rw [← this]; abel
  have hoff : ∀ j k, j ≠ k → Commute (p k) (x j) := fun j k hjk => by
    have := hxp j k
    rw [ite_eq_right hjk, sub_eq_zero] at this
    exact this.symm
  -- the commutator of sums is the sum of commutators
  have hsum : ∀ a b : Fin d → R,
      (∑ k, a k) * (∑ j, b j) - (∑ j, b j) * (∑ k, a k) = ∑ k, ∑ j, (a k * b j - b j * a k) := by
    intro a b
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j k => b j * a k),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (Finset.sum_sub_distrib ..).symm
  constructor
  · rw [hsum, Finset.mul_sum]
    have hdiag : ∀ k, ∑ j, (p k ^ 2 * x j ^ 2 - x j ^ 2 * p k ^ 2) =
        p k ^ 2 * x k ^ 2 - x k ^ 2 * p k ^ 2 := fun k => by
      refine Finset.sum_eq_single k (fun j _ hjk => ?_) (by simp)
      rw [((hoff j k hjk).pow_pow 2 2).eq, sub_self]
    have hterm : ∀ k, algebraMap ℂ R I * ∑ j, (p k ^ 2 * x j ^ 2 - x j ^ 2 * p k ^ 2) =
        4 * (x k * p k) - 2 * algebraMap ℂ R I := fun k => by rw [hdiag, b14a (hpx k)]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_comm, map_mul,
      map_mul, map_ofNat, map_natCast]
  · rw [hsum, Finset.mul_sum]
    have hdiag : ∀ k, ∑ j, (p k ^ 2 * (x j * p j) - x j * p j * p k ^ 2) =
        p k ^ 2 * (x k * p k) - x k * p k * p k ^ 2 := fun k => by
      refine Finset.sum_eq_single k (fun j _ hjk => ?_) (by simp)
      have hc : Commute (p k ^ 2) (x j * p j) :=
        ((hoff j k hjk).mul_right (hpp k j)).pow_left 2
      rw [hc.eq, sub_self]
    simp only [hdiag, b14b (hpx _), ← Finset.mul_sum]

/-- **LHLW23 (B.14c)**. -/
theorem lemma2c : Lemma2c := by
  intro d f φ x hf hφ
  have hfc : HasFDerivAt (fun y => (f y : ℂ)) (ofRealCLM.comp (fderiv ℝ f x)) x :=
    ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hmul : HasFDerivAt (fun y => (f y : ℂ) * φ y) _ x := hfc.mul hφ.hasFDerivAt
  have hpd : ∀ j, pd (fun y => (f y : ℂ) * φ y) x j =
      (pdR f x j : ℂ) * φ x + (f x : ℂ) * pd φ x j := fun j => by
    rw [pd, hmul.fderiv, pd, pdR]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply]
    ring
  simp only [hpd]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, neg_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((x j : ℂ) * (pdR f x j : ℂ) * φ x) * I_sq

end QCertBench.QHDCONVEX
