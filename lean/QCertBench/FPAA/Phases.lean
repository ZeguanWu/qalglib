import QCertBench.FPAA.Kmat
import QCertBench.PHASEREFL.Main

/-!
# FPAA: the phases of Eq. (11) as ratios `z̄_k/z_k`

With `L = 2l + 1`, `g = √(1 − γ²)` and `z_k = cos(kπ/L) + i g sin(kπ/L)`, YLC's phases satisfy
`−e^{iα_j} z_{2j} = z̄_{2j}` and `−e^{iβ_j} z_{2j−1} = z̄_{2j−1}` (`alpha_rel`, `beta_rel`). This is
YLC's Eq. (13) in the form this item uses (`items/FPAA/ITEM.md`, "Proof route", step 3).
-/

namespace QCertBench.FPAA

open QCertBench.PHASEREFL Complex

noncomputable section

/-- `cos(kπ/L) ≠ 0` for odd `L`. -/
lemma cos_ne_zero_odd (l k : ℕ) : Real.cos (k * Real.pi / ((2 * l + 1 : ℕ) : ℝ)) ≠ 0 := by
  rw [Ne, Real.cos_eq_zero_iff]
  rintro ⟨m, hm⟩
  have hL : ((2 * l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have e1 : (k : ℝ) / ((2 * l + 1 : ℕ) : ℝ) * Real.pi = (2 * m + 1) / 2 * Real.pi := by
    rw [div_mul_eq_mul_div, hm]; ring
  have e2 := mul_right_cancel₀ Real.pi_ne_zero e1
  rw [div_eq_div_iff hL two_ne_zero] at e2
  have e3 : (2 * k : ℤ) = (2 * m + 1) * (2 * l + 1) := by
    have : ((2 * k : ℤ) : ℝ) = (((2 * m + 1) * (2 * l + 1) : ℤ) : ℝ) := by
      push_cast at e2 ⊢; linarith
    exact_mod_cast this
  have hodd : Odd ((2 * m + 1) * (2 * l + 1) : ℤ) :=
    Int.odd_mul.2 ⟨odd_two_mul_add_one m, odd_two_mul_add_one (l : ℤ)⟩
  rw [← e3] at hodd
  exact (Int.not_odd_iff_even.2 (even_two_mul (k : ℤ))) hodd

lemma zk_ne_zero (l : ℕ) (g : ℝ) (k : ℕ) : zk (2 * l + 1) g k ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [zk, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
  exact cos_ne_zero_odd l k this

lemma zk_reflect {L : ℕ} (hL : L ≠ 0) (g : ℝ) {k : ℕ} (hk : k ≤ L) :
    zk L g (L - k) = -zbk L g k := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have harg : ((L - k : ℕ) : ℝ) * Real.pi / L = Real.pi - k * Real.pi / L := by
    rw [Nat.cast_sub hk]; field_simp
  simp only [zk, zbk, harg, Real.cos_pi_sub, Real.sin_pi_sub]
  push_cast
  ring

lemma zbk_reflect {L : ℕ} (hL : L ≠ 0) (g : ℝ) {k : ℕ} (hk : k ≤ L) :
    zbk L g (L - k) = -zk L g k := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have harg : ((L - k : ℕ) : ℝ) * Real.pi / L = Real.pi - k * Real.pi / L := by
    rw [Nat.cast_sub hk]; field_simp
  simp only [zk, zbk, harg, Real.cos_pi_sub, Real.sin_pi_sub]
  push_cast
  ring

lemma expI_eq (x : ℝ) : expI x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
  rw [expI, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- **The phase identity**: for `cos a ≠ 0`,
`−e^{2i cot⁻¹(g tan a)} (cos a + i g sin a) = cos a − i g sin a`. -/
lemma neg_expI_arccot_mul (a g : ℝ) (ha : Real.cos a ≠ 0) :
    -expI (2 * arccot (Real.tan a * g)) * ((Real.cos a : ℂ) + ((g * Real.sin a : ℝ) : ℂ) * I) =
      (Real.cos a : ℂ) - ((g * Real.sin a : ℝ) : ℂ) * I := by
  set y := Real.tan a * g with hy_def
  have hy : g * Real.sin a = Real.cos a * y := by
    rw [hy_def, Real.tan_eq_sin_div_cos]; field_simp
  have hpos : 0 < 1 + y ^ 2 := by positivity
  have hc2 : Real.cos (2 * Real.arctan y) = (1 - y ^ 2) / (1 + y ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  have hs2 : Real.sin (2 * Real.arctan y) = 2 * y / (1 + y ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm, mul_one,
      Real.mul_self_sqrt hpos.le]
    ring
  have he : expI (2 * arccot y) =
      -(Real.cos (2 * Real.arctan y) : ℂ) + (Real.sin (2 * Real.arctan y) : ℂ) * I := by
    rw [expI_eq, arccot, show 2 * (Real.pi / 2 - Real.arctan y) = Real.pi - 2 * Real.arctan y by ring,
      Real.cos_pi_sub, Real.sin_pi_sub]
    push_cast
    ring
  rw [he, hc2, hs2, hy]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;>
    field_simp <;> ring

variable (l : ℕ) (δ : ℝ)

/-- `g = √(1 − γ²)` for `L = 2l + 1`. -/
abbrev gL : ℝ :=
  Real.sqrt (1 - gam (2 * l + 1) δ ^ 2)

/-- **`−e^{iα_j} z_{2j} = z̄_{2j}`.** -/
lemma alpha_rel (j : ℕ) :
    -expI (alpha l δ j) * zk (2 * l + 1) (gL l δ) (2 * j) = zbk (2 * l + 1) (gL l δ) (2 * j) := by
  have harg : ((2 * j : ℕ) : ℝ) * Real.pi / ((2 * l + 1 : ℕ) : ℝ) =
      2 * Real.pi * j / ((2 * l + 1 : ℕ) : ℝ) := by push_cast; ring
  have h := neg_expI_arccot_mul (2 * Real.pi * j / ((2 * l + 1 : ℕ) : ℝ)) (gL l δ)
    (by rw [← harg]; exact cos_ne_zero_odd l (2 * j))
  simp only [zk, zbk, harg]
  exact h

/-- **`−e^{iβ_j} z_{2j−1} = z̄_{2j−1}`** for `1 ≤ j ≤ l`. -/
lemma beta_rel {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    -expI (beta l δ j) * zk (2 * l + 1) (gL l δ) (2 * j - 1) =
      zbk (2 * l + 1) (gL l δ) (2 * j - 1) := by
  have hL : 2 * l + 1 ≠ 0 := by omega
  have hk : 2 * j - 1 ≤ 2 * l + 1 := by omega
  have h := alpha_rel l δ (l - j + 1)
  have e : 2 * (l - j + 1) = 2 * l + 1 - (2 * j - 1) := by omega
  rw [e, zk_reflect hL _ hk, zbk_reflect hL _ hk] at h
  -- `h : −e^{iα'} (−z̄) = −z`, so `z̄ = −e^{−iα'} z`.
  rw [beta]
  have hexp := expI_mul_expI_neg (alpha l δ (l - j + 1))
  linear_combination (-expI (-alpha l δ (l - j + 1))) * h +
    zbk (2 * l + 1) (gL l δ) (2 * j - 1) * hexp

end

end QCertBench.FPAA
