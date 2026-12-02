import QCertBench.JACOBIANGER.Statement

/-!
# JACOBIANGER: Bessel functions of the first kind

Lemmas on Mathlib's `Complex.besselJ` of natural order, for this item and for later items
(`qubsim`, `approxerf`, `approxtaylor`):
* `besselJ_hasSum`: the series `J_n(z) = ∑_k (−1)^k (z/2)^{n+2k} / (k! (n+k)!)`, for complex `z`;
* `J_hasSum`, `besselReal`, `continuous_J`: the same series for the real-valued `J` of the
  statement; `J_n(t)` is real for real `t`; `J_n` is continuous;
* `besselJ_genfun`: the generating function `e^{w(c − d)} = J₀(2w) + ∑_{m ≥ 1} J_m(2w) (c^m + (−d)^m)`
  for `c d = 1`, by regrouping the product of two exponential series.
-/

namespace QCertBench.JACOBIANGER

open scoped Nat

/-- The series of Mathlib's Bessel function of natural order:
`J_n(z) = ∑_k (−1)^k (z/2)^{n+2k} / (k! (n+k)!)`. -/
theorem besselJ_hasSum (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * (z / 2) ^ (n + 2 * k) / ((k ! : ℂ) * ((n + k) ! : ℂ)))
      (Complex.besselJ n z) := by
  have hser := (Complex.regularizedHGFunSeries 0 {(n : ℂ) + 1}).hasSum
    (x := -(z / 2) ^ 2) (by simp)
  have h2 := hser.mul_left ((z / 2) ^ n)
  rw [Complex.besselJ_def]
  simp only [Complex.cpow_natCast]
  convert h2 using 1
  swap; · rfl
  funext k
  rw [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    Complex.regularizedHGFunCoeff, show (-(z / 2) ^ 2 : ℂ) ^ k = (-1) ^ k * (z / 2) ^ (2 * k) by
      rw [neg_pow, pow_mul]]
  have hg : Complex.Gamma ((n : ℂ) + 1 + k) = ((n + k) ! : ℂ) := by
    rw [← Complex.Gamma_nat_eq_factorial]; push_cast; ring_nf
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton,
    hg, smul_eq_mul]
  ring

/-- The series of `J_n(t)` for real `t`. -/
theorem J_hasSum (n : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ => (-1) ^ k * (t / 2) ^ (n + 2 * k) / ((k ! : ℝ) * ((n + k) ! : ℝ))) (J n t) := by
  have h := Complex.reCLM.hasSum (besselJ_hasSum n t)
  convert h using 1
  swap; · rfl
  funext k
  simp only [Complex.reCLM_apply]
  rw [← Complex.ofReal_re ((-1) ^ k * (t / 2) ^ (n + 2 * k) / ((k ! : ℝ) * ((n + k) ! : ℝ)))]
  push_cast; rfl

/-- `BesselReal`: `J_m(t)` is real for real `t`. -/
theorem besselReal : BesselReal := by
  intro m t
  have h := Complex.imCLM.hasSum (besselJ_hasSum m t)
  have h0 : HasSum (fun k : ℕ => Complex.imCLM ((-1) ^ k * ((t : ℂ) / 2) ^ (m + 2 * k) /
      ((k ! : ℂ) * ((m + k) ! : ℂ)))) 0 := by
    convert hasSum_zero using 1
    funext k
    simp only [Complex.imCLM_apply]
    rw [show ((-1) ^ k * ((t : ℂ) / 2) ^ (m + 2 * k) / ((k ! : ℂ) * ((m + k) ! : ℂ))) =
      (((-1) ^ k * (t / 2) ^ (m + 2 * k) / ((k ! : ℝ) * ((m + k) ! : ℝ)) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_im _
  have him := h.unique h0
  apply Complex.ext
  · simp [J]
  · simpa using him.symm

/-- `J_m` is continuous (Mathlib: `Complex.besselJ` of integer order is entire). -/
theorem continuous_J (m : ℕ) : Continuous (J m) := by
  have h : Continuous (Complex.besselJ ((m : ℤ) : ℂ)) :=
    continuousOn_univ.mp (Complex.analyticOnNhd_besselJ_int m).continuousOn
  simp only [Int.cast_natCast] at h
  exact Complex.continuous_re.comp (h.comp Complex.continuous_ofReal)

/-- `ℕ × ℕ` split by the sign of `b − a`: the diagonal `(k, k)`, the pairs `(k, k + m + 1)` and
the pairs `(k + m + 1, k)`; the outer index `m` comes first. -/
def splitEquiv : ℕ ⊕ (ℕ × ℕ ⊕ ℕ × ℕ) ≃ ℕ × ℕ where
  toFun
    | .inl k => (k, k)
    | .inr (.inl p) => (p.2, p.2 + p.1 + 1)
    | .inr (.inr p) => (p.2 + p.1 + 1, p.2)
  invFun p :=
    if p.1 = p.2 then .inl p.1
    else if p.1 < p.2 then .inr (.inl (p.2 - p.1 - 1, p.1))
    else .inr (.inr (p.1 - p.2 - 1, p.2))
  left_inv := by
    rintro (k | ⟨m, k⟩ | ⟨m, k⟩)
    · simp
    · simp only [show k ≠ k + m + 1 by omega, ite_false, show k < k + m + 1 by omega, ite_true]
      congr 2; ext <;> simp; omega
    · simp only [show k + m + 1 ≠ k by omega, ite_false, show ¬ k + m + 1 < k by omega]
      congr 2; ext <;> simp; omega
  right_inv := by
    rintro ⟨a, b⟩
    by_cases h : a = b
    · subst h; simp
    · by_cases h' : a < b
      · simp only [h, h', ite_false, ite_true]
        ext <;> simp; omega
      · simp only [h, h', ite_false]
        ext <;> simp; omega

theorem summable_norm_pow_div_factorial (A : ℂ) :
    Summable fun n : ℕ => ‖A ^ n / (n ! : ℂ)‖ := by
  refine (Real.summable_pow_div_factorial ‖A‖).congr fun n => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]

theorem tsum_pow_div_factorial (A : ℂ) : ∑' n : ℕ, A ^ n / (n ! : ℂ) = Complex.exp A := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp A).tsum_eq

/-- The terms of the product of the exponential series of `A` and `B`. -/
noncomputable def expProdTerm (A B : ℂ) (p : ℕ × ℕ) : ℂ :=
  A ^ p.1 / (p.1 ! : ℂ) * (B ^ p.2 / (p.2 ! : ℂ))

theorem hasSum_expProdTerm (A B : ℂ) : HasSum (expProdTerm A B) (Complex.exp (A + B)) := by
  unfold expProdTerm
  have hs := summable_mul_of_summable_norm (f := fun n : ℕ => A ^ n / (n ! : ℂ))
    (g := fun n : ℕ => B ^ n / (n ! : ℂ)) (summable_norm_pow_div_factorial A)
    (summable_norm_pow_div_factorial B)
  have he := tsum_mul_tsum_of_summable_norm (summable_norm_pow_div_factorial A)
    (summable_norm_pow_div_factorial B)
  rw [tsum_pow_div_factorial, tsum_pow_div_factorial, ← Complex.exp_add] at he
  rw [he]
  exact hs.hasSum

/-- The generating function of the Bessel functions: for `c d = 1`,
`e^{w(c − d)} = J₀(2w) + ∑_{m ≥ 0} J_{m+1}(2w) (c^{m+1} + (−d)^{m+1})`. -/
theorem besselJ_genfun (w c d : ℂ) (hcd : c * d = 1) :
    HasSum (fun m : ℕ => Complex.besselJ (m + 1 : ℕ) (2 * w) * (c ^ (m + 1) + (-d) ^ (m + 1)))
      (Complex.exp (w * (c - d)) - Complex.besselJ (0 : ℕ) (2 * w)) := by
  have hAB : -(w * d) * (w * c) = -w ^ 2 := by linear_combination (-w ^ 2) * hcd
  have hsum : HasSum (expProdTerm (-(w * d)) (w * c) ∘ splitEquiv) (Complex.exp (w * (c - d))) := by
    rw [splitEquiv.hasSum_iff]
    convert hasSum_expProdTerm (-(w * d)) (w * c) using 2
    ring
  have hgs := hsum.summable
  -- the diagonal
  have hdiag : HasSum (expProdTerm (-(w * d)) (w * c) ∘ splitEquiv ∘ Sum.inl)
      (Complex.besselJ (0 : ℕ) (2 * w)) := by
    convert besselJ_hasSum 0 (2 * w) using 1
    funext k
    simp only [Function.comp, splitEquiv, Equiv.coe_fn_mk, expProdTerm]
    rw [div_mul_div_comm, ← mul_pow, hAB]
    ring_nf
  -- above the diagonal
  have hup_s : Summable (expProdTerm (-(w * d)) (w * c) ∘ splitEquiv ∘ Sum.inr ∘ Sum.inl) :=
    hgs.comp_injective (Sum.inr_injective.comp Sum.inl_injective)
  have hup : HasSum (fun m : ℕ => Complex.besselJ (m + 1 : ℕ) (2 * w) * c ^ (m + 1))
      (∑' p, (expProdTerm (-(w * d)) (w * c) ∘ splitEquiv ∘ Sum.inr ∘ Sum.inl) p) := by
    refine hup_s.hasSum.prod_fiberwise fun m => ?_
    have := (besselJ_hasSum (m + 1) (2 * w)).mul_right (c ^ (m + 1))
    convert this using 1
    funext k
    simp only [Function.comp, splitEquiv, Equiv.coe_fn_mk, expProdTerm]
    rw [show k + m + 1 = k + (m + 1) by ring, show m + 1 + k = k + (m + 1) by ring, pow_add (w * c),
      show (-(w * d)) ^ k / (k ! : ℂ) * ((w * c) ^ k * (w * c) ^ (m + 1) / ((k + (m + 1)) ! : ℂ)) =
        (-(w * d) * (w * c)) ^ k * (w * c) ^ (m + 1) / ((k ! : ℂ) * ((k + (m + 1)) ! : ℂ)) by ring,
      hAB, show (2 * w / 2 : ℂ) = w by ring, neg_pow (w ^ 2), ← pow_mul, pow_add w (m + 1) (2 * k),
      mul_pow]
    ring
  -- below the diagonal
  have hlo_s : Summable (expProdTerm (-(w * d)) (w * c) ∘ splitEquiv ∘ Sum.inr ∘ Sum.inr) :=
    hgs.comp_injective (Sum.inr_injective.comp Sum.inr_injective)
  have hlo : HasSum (fun m : ℕ => Complex.besselJ (m + 1 : ℕ) (2 * w) * (-d) ^ (m + 1))
      (∑' p, (expProdTerm (-(w * d)) (w * c) ∘ splitEquiv ∘ Sum.inr ∘ Sum.inr) p) := by
    refine hlo_s.hasSum.prod_fiberwise fun m => ?_
    have := (besselJ_hasSum (m + 1) (2 * w)).mul_right ((-d) ^ (m + 1))
    convert this using 1
    funext k
    simp only [Function.comp, splitEquiv, Equiv.coe_fn_mk, expProdTerm]
    rw [show k + m + 1 = k + (m + 1) by ring, show m + 1 + k = k + (m + 1) by ring,
      pow_add (-(w * d)),
      show (-(w * d)) ^ k * (-(w * d)) ^ (m + 1) / ((k + (m + 1)) ! : ℂ) * ((w * c) ^ k / (k ! : ℂ)) =
        (-(w * d) * (w * c)) ^ k * (-(w * d)) ^ (m + 1) / ((k ! : ℂ) * ((k + (m + 1)) ! : ℂ)) by ring,
      hAB, show (2 * w / 2 : ℂ) = w by ring, neg_pow (w ^ 2), ← pow_mul, pow_add w (m + 1) (2 * k),
      show (-(w * d)) ^ (m + 1) = w ^ (m + 1) * (-d) ^ (m + 1) by rw [← mul_pow]; ring]
    ring
  have h1 := HasSum.sum (f := expProdTerm (-(w * d)) (w * c) ∘ splitEquiv ∘ Sum.inr)
    hup_s.hasSum hlo_s.hasSum
  have htot := HasSum.sum (f := expProdTerm (-(w * d)) (w * c) ∘ splitEquiv) hdiag h1
  have heq := hsum.unique htot
  rw [heq, add_sub_cancel_left]
  convert hup.add hlo using 1
  funext m; ring

end QCertBench.JACOBIANGER
