import QCertBench.DFT.Defs

/-!
# DFT: roots of unity and the orthogonality of the columns of `F_N`

The computation of de Wolf §4.1 (arXiv:1907.09415v6, p. 29): the inner product of columns `k`
and `k'` of `F_N` is `(1/N) ∑_j ω_N^{j(k'-k)}`, a geometric sum (de Wolf Appendix B.1, Mathlib's
`geom_sum_eq`) that is `1` if `k = k'` and `0` otherwise. To stay in natural exponents, the
conjugate `(ω_N^{jk})^*` is written `ω_N^{j(N-k)}`, so the sum is `∑_j z^j` with
`z = ω_N^{N-k+k'}`.
-/

namespace QCertBench.DFT

open Matrix Finset

noncomputable section

/-- The factor `1/√N` of `F_N`. -/
abbrev scale (N : ℕ) : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹

lemma dft_apply (N : ℕ) (j k : Fin N) :
    dft N j k = scale N * root N ^ ((j : ℕ) * (k : ℕ)) := rfl

lemma root_zero : root 0 = 1 := by
  simp [root]

lemma isPrimitiveRoot_root {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N hN

lemma root_pow_self (N : ℕ) : root N ^ N = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (isPrimitiveRoot_root hN.ne').pow_eq_one

lemma root_ne_zero (N : ℕ) : root N ≠ 0 :=
  Complex.exp_ne_zero _

lemma norm_root (N : ℕ) : ‖root N‖ = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [root_zero]
  · exact (isPrimitiveRoot_root hN.ne').norm'_eq_one hN.ne'

lemma star_root (N : ℕ) : star (root N) = (root N)⁻¹ := by
  rw [Complex.star_def, root, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_natCast]
  ring

lemma star_scale (N : ℕ) : star (scale N) = scale N := by
  simp [scale, Complex.conj_ofReal]

lemma scale_mul_scale (N : ℕ) : scale N * scale N = (N : ℂ)⁻¹ := by
  rw [scale, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
    Complex.ofReal_natCast]

lemma norm_scale (N : ℕ) : ‖scale N‖ = (Real.sqrt N)⁻¹ := by
  rw [scale, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `(ω_N^m)^* = ω_N^{-m}`. -/
lemma star_root_pow (N m : ℕ) : star (root N ^ m) = root N ^ (-(m : ℤ)) := by
  rw [star_pow, star_root, _root_.zpow_neg, zpow_natCast, inv_pow]

/-- For `k < N`, `(ω_N^{jk})^* = ω_N^{j(N-k)}`. -/
lemma star_root_pow_mul (N j k : ℕ) (hk : k ≤ N) :
    star (root N ^ (j * k)) = root N ^ (j * (N - k)) := by
  rw [star_root_pow, _root_.zpow_neg, inv_eq_of_mul_eq_one_right]
  rw [zpow_natCast, ← pow_add, ← mul_add, Nat.add_sub_cancel' hk, pow_mul', root_pow_self,
    one_pow]

/-- **Orthogonality of the roots of unity** (de Wolf §4.1 and Appendix B.1): for labels `k, k'`,
`∑_j (ω_N^{jk})^* ω_N^{jk'}` is `N` if `k = k'` and `0` otherwise. -/
lemma sum_star_root_pow_mul_root_pow (N : ℕ) (k k' : Fin N) :
    ∑ j : Fin N, star (root N ^ ((j : ℕ) * (k : ℕ))) * root N ^ ((j : ℕ) * (k' : ℕ)) =
      if k = k' then (N : ℂ) else 0 := by
  have hN : 0 < N := Fin.pos k
  have key : ∀ j : ℕ, star (root N ^ (j * (k : ℕ))) * root N ^ (j * (k' : ℕ)) =
      (root N ^ (N - (k : ℕ) + (k' : ℕ))) ^ j := by
    intro j
    rw [star_root_pow_mul N j k k.isLt.le, ← pow_add, ← mul_add, ← pow_mul, mul_comm]
  simp_rw [key]
  rw [Fin.sum_univ_eq_sum_range (fun j => (root N ^ (N - (k : ℕ) + (k' : ℕ))) ^ j) N]
  split_ifs with h
  · subst h
    rw [Nat.sub_add_cancel k.isLt.le, root_pow_self]
    simp
  · have hne : root N ^ (N - (k : ℕ) + (k' : ℕ)) ≠ 1 := by
      rw [Ne, (isPrimitiveRoot_root hN.ne').pow_eq_one_iff_dvd]
      rintro ⟨c, hc⟩
      have hk := k.isLt
      have hk' := k'.isLt
      have hkk : (k : ℕ) ≠ (k' : ℕ) := fun e => h (Fin.ext e)
      rcases c with _ | _ | c
      · omega
      · omega
      · have : N * 2 ≤ N * (c + 1 + 1) := Nat.mul_le_mul_left N (by omega)
        omega
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, root_pow_self, one_pow, sub_self,
      zero_div]

/-- de Wolf §4.1: the columns of `F_N` are orthonormal. -/
lemma sum_star_dft_mul_dft (N : ℕ) (k k' : Fin N) :
    ∑ j : Fin N, star (dft N j k) * dft N j k' = if k = k' then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
  simp_rw [dft_apply, star_mul', star_scale]
  have : ∀ j : Fin N, scale N * star (root N ^ ((j : ℕ) * (k : ℕ))) *
      (scale N * root N ^ ((j : ℕ) * (k' : ℕ))) =
      (scale N * scale N) * (star (root N ^ ((j : ℕ) * (k : ℕ))) *
        root N ^ ((j : ℕ) * (k' : ℕ))) := fun j => by ring
  simp_rw [this, ← Finset.mul_sum, sum_star_root_pow_mul_root_pow, scale_mul_scale]
  split_ifs
  · exact inv_mul_cancel₀ hN
  · exact mul_zero _

lemma conjTranspose_dft_mul_dft (N : ℕ) : (dft N)ᴴ * dft N = 1 := by
  ext k k'
  rw [mul_apply, one_apply]
  simp_rw [conjTranspose_apply]
  exact sum_star_dft_mul_dft N k k'

lemma dft_mem_unitaryGroup (N : ℕ) : dft N ∈ unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact conjTranspose_dft_mul_dft N

lemma transpose_dft (N : ℕ) : (dft N)ᵀ = dft N := by
  ext j k
  simp only [transpose_apply, dft_apply, mul_comm (k : ℕ)]

lemma conjTranspose_dft_apply (N : ℕ) (j k : Fin N) :
    (dft N)ᴴ j k = scale N * root N ^ (-(((j : ℕ) : ℤ) * ((k : ℕ) : ℤ))) := by
  rw [conjTranspose_apply, dft_apply, star_mul', star_scale, star_root_pow, mul_comm (k : ℕ)]
  push_cast
  rfl

lemma inv_dft (N : ℕ) : (dft N)⁻¹ = (dft N)ᴴ :=
  inv_eq_left_inv (conjTranspose_dft_mul_dft N)

lemma norm_dft_apply (N : ℕ) (j k : Fin N) : ‖dft N j k‖ = (Real.sqrt N)⁻¹ := by
  rw [dft_apply, norm_mul, norm_pow, norm_root, one_pow, mul_one, norm_scale]

end

end QCertBench.DFT
