import QCertBench.JACOBIANGER.Bessel

/-!
# JACOBIANGER: the Jacobi–Anger expansion

`jacobiAnger : JacobiAnger` (GSLW, proof of Lemma 57, [AS74, 9.1.44–45]; LL (7.131)) and
`lc16 : LC16` (LC (16)), from the generating function `besselJ_genfun`:
* `hasSum_exp_cos`: `e^{it cos θ} = J₀(t) + ∑_{m ≥ 0} 2 J_{m+1}(t) cos((m+1)θ) i^{m+1}`
  (`w = t/2`, `c = i e^{iθ}`, `d = −i e^{−iθ}`);
* `hasSum_exp_sin`: `e^{iτ sin θ} = J₀(τ) + ∑_{m ≥ 0} J_{m+1}(τ) (e^{i(m+1)θ} + (−1)^{m+1} e^{−i(m+1)θ})`
  (`w = τ/2`, `c = e^{iθ}`, `d = e^{−iθ}`);
* real and imaginary parts, split by the parity of the order; `T_n(cos θ) = cos(nθ)` with
  `θ = arccos x`.
-/

namespace QCertBench.JACOBIANGER

open scoped Nat

open Complex in
theorem exp_mul_I_add_exp_neg (x : ℂ) : exp (x * I) + exp (-x * I) = 2 * cos x := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

open Complex in
theorem exp_mul_I_sub_exp_neg (x : ℂ) : exp (x * I) - exp (-x * I) = 2 * I * sin x := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

/-- `J_m(t)` as a complex number is Mathlib's `Complex.besselJ m t`. -/
theorem besselJ_ofReal (m : ℕ) (t : ℝ) : Complex.besselJ (m : ℕ) (t : ℂ) = (J m t : ℂ) :=
  (besselReal m t).symm

/-- `e^{it cos θ} = J₀(t) + ∑_{m ≥ 0} 2 J_{m+1}(t) cos((m+1)θ) i^{m+1}`. -/
theorem hasSum_exp_cos (t θ : ℝ) :
    HasSum (fun m : ℕ => ((2 * J (m + 1) t * Real.cos ((m + 1 : ℕ) * θ) : ℝ) : ℂ) * Complex.I ^ (m + 1))
      (Complex.exp (((t * Real.cos θ : ℝ) : ℂ) * Complex.I) - (J 0 t : ℂ)) := by
  have hcd : (Complex.I * Complex.exp (θ * Complex.I)) * (-Complex.I * Complex.exp (-θ * Complex.I)) = 1 := by
    rw [show (Complex.I * Complex.exp (θ * Complex.I)) * (-Complex.I * Complex.exp (-θ * Complex.I)) =
      -(Complex.I * Complex.I) * (Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I)) by ring,
      ← Complex.exp_add, Complex.I_mul_I]
    simp
  have h := besselJ_genfun (t / 2) _ _ hcd
  rw [show 2 * ((t : ℂ) / 2) = t by ring] at h
  convert h using 1
  · funext m
    rw [besselJ_ofReal, neg_mul, neg_neg, mul_pow, mul_pow, ← mul_add, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, show ((m + 1 : ℕ) : ℂ) * (θ * Complex.I) = ((m + 1 : ℕ) * θ : ℂ) * Complex.I by ring,
      show ((m + 1 : ℕ) : ℂ) * (-θ * Complex.I) = -((m + 1 : ℕ) * θ : ℂ) * Complex.I by ring,
      exp_mul_I_add_exp_neg]
    push_cast
    ring
  · rw [← besselJ_ofReal]
    congr 1
    rw [show (t : ℂ) / 2 * (Complex.I * Complex.exp (θ * Complex.I) - -Complex.I * Complex.exp (-θ * Complex.I)) =
      (t : ℂ) / 2 * Complex.I * (Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I)) by ring,
      exp_mul_I_add_exp_neg]
    push_cast
    ring_nf

/-- `e^{iτ sin θ} = J₀(τ) + ∑_{m ≥ 0} J_{m+1}(τ) (e^{i(m+1)θ} + (−1)^{m+1} e^{−i(m+1)θ})`. -/
theorem hasSum_exp_sin (τ θ : ℝ) :
    HasSum (fun m : ℕ => (J (m + 1) τ : ℂ) * (Complex.exp (((m + 1 : ℕ) * θ : ℝ) * Complex.I) +
        (-1) ^ (m + 1) * Complex.exp (-(((m + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I)))
      (Complex.exp (((τ * Real.sin θ : ℝ) : ℂ) * Complex.I) - (J 0 τ : ℂ)) := by
  have hcd : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have h := besselJ_genfun (τ / 2) _ _ hcd
  rw [show 2 * ((τ : ℂ) / 2) = τ by ring] at h
  convert h using 1
  · funext m
    rw [← besselJ_ofReal, ← Complex.exp_nat_mul, neg_pow (Complex.exp (-θ * Complex.I)), ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · rw [← besselJ_ofReal]
    congr 1
    rw [exp_mul_I_sub_exp_neg]
    push_cast
    ring_nf

theorem hasSum_odd_of_even_zero {a : ℕ → ℝ} {s : ℝ} (h : HasSum a s) (h0 : ∀ j, a (2 * j) = 0) :
    HasSum (fun j => a (2 * j + 1)) s := by
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := fun i j hij => by
    simp only at hij; omega
  refine (hinj.hasSum_iff ?_).mpr h
  intro x hx
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact h0 j
  · exact absurd ⟨j, rfl⟩ hx

theorem hasSum_even_of_odd_zero {a : ℕ → ℝ} {s : ℝ} (h : HasSum a s)
    (h0 : ∀ j, a (2 * j + 1) = 0) : HasSum (fun j => a (2 * j)) s := by
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun i j hij => by
    simp only at hij; omega
  refine (hinj.hasSum_iff ?_).mpr h
  intro x hx
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact absurd ⟨j, rfl⟩ hx
  · exact h0 j

theorem I_pow_even (j : ℕ) : Complex.I ^ (2 * j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
  rw [pow_mul, Complex.I_sq]; push_cast; rfl

theorem I_pow_odd (j : ℕ) : Complex.I ^ (2 * j + 1) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * Complex.I := by
  rw [pow_succ, I_pow_even]

theorem jacobiAnger : JacobiAnger := by
  intro t x hx
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  have h := hasSum_exp_cos t (Real.arccos x)
  rw [hcos] at h
  have hT : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x = Real.cos (n * Real.arccos x) := by
    intro n; rw [← hcos, Polynomial.Chebyshev.T_real_cos, hcos]; push_cast; rfl
  constructor
  · have hre := hasSum_odd_of_even_zero (Complex.reCLM.hasSum h) fun j => by
      simp only [Complex.reCLM_apply]
      rw [I_pow_odd, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; simp
    simp only [Complex.reCLM_apply, Complex.sub_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re] at hre
    convert hre using 1
    funext k
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, I_pow_even, ← Complex.ofReal_mul, Complex.ofReal_re,
      hT]
    push_cast; ring
  · have him := hasSum_even_of_odd_zero (Complex.imCLM.hasSum h) fun j => by
      simp only [Complex.imCLM_apply]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, I_pow_even, ← Complex.ofReal_mul,
        Complex.ofReal_im]
    simp only [Complex.imCLM_apply, Complex.sub_im, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im, sub_zero] at him
    convert him using 1
    funext k
    rw [I_pow_odd, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, hT]
    push_cast; ring

theorem lc16 : LC16 := by
  intro τ θ
  have h := hasSum_exp_sin τ θ
  have hc : ∀ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
    intro x; rw [exp_mul_I_add_exp_neg]; push_cast; rfl
  have hs : ∀ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) =
      ((2 * Real.sin x : ℝ) : ℂ) * Complex.I := by
    intro x; rw [exp_mul_I_sub_exp_neg]; push_cast; ring
  constructor
  · have hre := hasSum_odd_of_even_zero (Complex.reCLM.hasSum h) fun j => by
      simp only [Complex.reCLM_apply]
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, ← sub_eq_add_neg, hs,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; simp
    simp only [Complex.reCLM_apply, Complex.sub_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re] at hre
    convert hre using 1
    funext k
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow, one_mul, hc,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · have him := hasSum_even_of_odd_zero (Complex.imCLM.hasSum h) fun j => by
      simp only [Complex.imCLM_apply]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul, neg_one_sq, one_pow, one_mul, hc,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    simp only [Complex.imCLM_apply, Complex.sub_im, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im, sub_zero] at him
    convert him using 1
    funext k
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, ← sub_eq_add_neg, hs,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.I_im]
    push_cast; ring

end QCertBench.JACOBIANGER

