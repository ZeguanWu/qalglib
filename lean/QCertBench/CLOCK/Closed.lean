import QCertBench.CLOCK.Basic

/-!
# CLOCK: the closed form (A24)–(A31)

HHL's route, with the geometric sums (A26)–(A28) in one step:
* `sin_split` (A24)–(A25): `e^{iτδ/T} sin(π(τ + ½)/T) =
  (i/2)(e^{−iπ/2T} e^{iτ(δ−π)/T} − e^{iπ/2T} e^{iτ(δ+π)/T})`;
* `dirichlet` (A26)–(A28): `∑_{τ<T} e^{iτa} = e^{i(T−1)a/2} sin(Ta/2)/sin(a/2)` when `sin(a/2) ≠ 0`
  (Mathlib's `geom_sum_eq` with `z = e^{ia/2}`);
* (A29)–(A31): `sin((δ ± π)/2) = ±cos(δ/2)`, the phases `e^{∓iπ/2} = ∓i`, and
  `sin((δ+π)/2T) − sin((δ−π)/2T) = 2cos(δ/2T) sin(π/2T)`.
-/

namespace QCertBench.CLOCK

open Matrix

noncomputable section

/-- **(A26)–(A28)**: the geometric sum `∑_{τ<T} e^{iτa} = e^{i(T−1)a/2} sin(Ta/2)/sin(a/2)`. -/
lemma dirichlet (T : ℕ) (a : ℝ) (ha : Real.sin (a / 2) ≠ 0) :
    ∑ τ ∈ Finset.range T, Complex.exp (Complex.I * (((τ : ℝ) * a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((((T : ℝ) - 1) * a / 2 : ℝ) : ℂ)) *
        ((Real.sin (T * a / 2) / Real.sin (a / 2) : ℝ) : ℂ) := by
  set z := Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ)) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hpow : ∀ n : ℕ, z ^ n = Complex.exp (Complex.I * (((n : ℝ) * a / 2 : ℝ) : ℂ)) := by
    intro n
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsin : ∀ n : ℕ,
      ((Real.sin ((n : ℝ) * a / 2) : ℝ) : ℂ) = ((z ^ n)⁻¹ - z ^ n) * Complex.I / 2 := by
    intro n
    rw [Complex.ofReal_sin, Complex.sin, hpow, ← Complex.exp_neg]
    ring_nf
  have hsin1 : ((Real.sin (a / 2) : ℝ) : ℂ) = (z⁻¹ - z) * Complex.I / 2 := by
    have := hsin 1
    rwa [Nat.cast_one, one_mul, pow_one] at this
  have hz2 : z ^ 2 ≠ 1 := by
    intro h
    apply ha
    have hinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rw [← sq, h])
    rw [hinv, sub_self, zero_mul, zero_div] at hsin1
    exact_mod_cast hsin1
  have hterm : ∀ τ : ℕ, Complex.exp (Complex.I * (((τ : ℝ) * a : ℝ) : ℂ)) = (z ^ 2) ^ τ := by
    intro τ
    rw [← pow_mul, hpow]
    congr 1
    push_cast
    ring
  have hE : Complex.exp (Complex.I * ((((T : ℝ) - 1) * a / 2 : ℝ) : ℂ)) = z ^ T * z⁻¹ := by
    rw [hpow, hz, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hs0 : z⁻¹ - z ≠ 0 := by
    intro h
    apply ha
    rw [h, zero_mul, zero_div] at hsin1
    exact_mod_cast hsin1
  have hz21 : z ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hz2
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, geom_sum_eq hz2, hE, Complex.ofReal_div, hsin T,
    hsin1, ← pow_mul, mul_comm 2 T, pow_mul]
  have hzT : z ^ T ≠ 0 := pow_ne_zero T hz0
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hr : ((z ^ T)⁻¹ - z ^ T) * Complex.I / 2 / ((z⁻¹ - z) * Complex.I / 2) =
      ((z ^ T)⁻¹ - z ^ T) / (z⁻¹ - z) := by
    field_simp
  have h1 : z⁻¹ - z = (1 - z ^ 2) / z := by
    field_simp
  have h2 : (z ^ T)⁻¹ - z ^ T = (1 - (z ^ T) ^ 2) / z ^ T := by
    field_simp
  have h3 : 1 - z ^ 2 ≠ 0 := fun h => hz2 (by linear_combination -h)
  rw [hr, h1, h2]
  field_simp
  ring

/-- **(A24)–(A25)**: `sin` as exponentials, multiplied by the phase `e^{iτδ/T}`. -/
lemma sin_split (T : ℕ) (δ : ℝ) (τ : ℕ) :
    Complex.exp (Complex.I * (((τ : ℝ) * δ / T : ℝ) : ℂ)) *
        ((Real.sin (Real.pi * ((τ : ℝ) + 1 / 2) / T) : ℝ) : ℂ) =
      Complex.I / 2 *
        (Complex.exp (-(Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (((τ : ℝ) * ((δ - Real.pi) / T) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((τ : ℝ) * ((δ + Real.pi) / T) : ℝ) : ℂ))) := by
  rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_add, ← Complex.exp_add]
  have e1 : -(Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) +
      Complex.I * (((τ : ℝ) * ((δ - Real.pi) / T) : ℝ) : ℂ) =
      Complex.I * (((τ : ℝ) * δ / T : ℝ) : ℂ) +
        -((Real.pi * ((τ : ℝ) + 1 / 2) / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ) +
      Complex.I * (((τ : ℝ) * ((δ + Real.pi) / T) : ℝ) : ℂ) =
      Complex.I * (((τ : ℝ) * δ / T : ℝ) : ℂ) +
        ((Real.pi * ((τ : ℝ) + 1 / 2) / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e1, e2, Complex.exp_add, Complex.exp_add]
  ring

/-- The last step of (A31): with `I·P₋Q₋ = E` and `I·P₊Q₊ = −E`,
`c · (i/2)(P₋Q₋ m − P₊Q₊ p) = −E · (−(c/2)(m + p))`. -/
lemma combine (c m p : ℝ) (E Pm Qm Pp Qp : ℂ) (hm : Complex.I * (Pm * Qm) = E)
    (hp : Complex.I * (Pp * Qp) = -E) :
    (c : ℂ) * (Complex.I / 2 * (Pm * (Qm * (m : ℂ)) - Pp * (Qp * (p : ℂ)))) =
      -(E * ((-(c / 2 * (m + p)) : ℝ) : ℂ)) := by
  push_cast
  linear_combination ((c : ℂ) / 2 * m) * hm - ((c : ℂ) / 2 * p) * hp

/-- **(A24)–(A31)**, as the derivation gives them. -/
theorem closedForm : ClosedForm := by
  intro T θ k hp hm
  have hT : 0 < T := k.pos
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  set δ := delta θ k with hδ
  set E := Complex.exp (Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ)) with hE
  have hm' : Real.sin ((δ - Real.pi) / T / 2) ≠ 0 := by
    rwa [show (δ - Real.pi) / T / 2 = (δ - Real.pi) / (2 * T) by ring]
  have hp' : Real.sin ((δ + Real.pi) / T / 2) ≠ 0 := by
    rwa [show (δ + Real.pi) / T / 2 = (δ + Real.pi) / (2 * T) by ring]
  -- (A23), then (A24)–(A28)
  rw [amp_eq, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
      Complex.exp (Complex.I * (((n : ℝ) * delta θ k / T : ℝ) : ℂ)) *
        ((Real.sin (Real.pi * ((n : ℝ) + 1 / 2) / T) : ℝ) : ℂ)) T,
    Finset.sum_congr rfl fun τ _ => sin_split T δ τ, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, dirichlet T _ hm', dirichlet T _ hp']
  -- the phases
  have hPm : Complex.I * (Complex.exp (-(Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((((T : ℝ) - 1) * ((δ - Real.pi) / T) / 2 : ℝ) : ℂ))) = E := by
    rw [← Complex.exp_add]
    have : -(Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) +
        Complex.I * ((((T : ℝ) - 1) * ((δ - Real.pi) / T) / 2 : ℝ) : ℂ) =
        Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ) + -(Real.pi : ℂ) / 2 * Complex.I := by
      push_cast
      field_simp
      ring
    rw [this, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, ← hE]
    linear_combination (-E) * Complex.I_mul_I
  have hPp : Complex.I * (Complex.exp (Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((((T : ℝ) - 1) * ((δ + Real.pi) / T) / 2 : ℝ) : ℂ))) = -E := by
    rw [← Complex.exp_add]
    have : Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ) +
        Complex.I * ((((T : ℝ) - 1) * ((δ + Real.pi) / T) / 2 : ℝ) : ℂ) =
        Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ) + (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast
      field_simp
      ring
    rw [this, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← hE]
    linear_combination E * Complex.I_mul_I
  -- the real factors (A29)–(A31)
  have hRm : Real.sin (T * ((δ - Real.pi) / T) / 2) = -Real.cos (δ / 2) := by
    rw [show (T : ℝ) * ((δ - Real.pi) / T) / 2 = δ / 2 - Real.pi / 2 by field_simp,
      Real.sin_sub_pi_div_two]
  have hRp : Real.sin (T * ((δ + Real.pi) / T) / 2) = Real.cos (δ / 2) := by
    rw [show (T : ℝ) * ((δ + Real.pi) / T) / 2 = δ / 2 + Real.pi / 2 by field_simp,
      Real.sin_add_pi_div_two]
  have hdiff : Real.sin ((δ + Real.pi) / (2 * T)) - Real.sin ((δ - Real.pi) / (2 * T)) =
      2 * Real.cos (δ / (2 * T)) * Real.sin (Real.pi / (2 * T)) := by
    rw [show (δ + Real.pi) / (2 * T) = δ / (2 * T) + Real.pi / (2 * T) by ring,
      show (δ - Real.pi) / (2 * T) = δ / (2 * T) - Real.pi / (2 * T) by ring, Real.sin_add,
      Real.sin_sub]
    ring
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hc : 1 / (Real.sqrt 2 * T) = Real.sqrt 2 / T / 2 := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hs0 hTr.ne') (mul_ne_zero hTr.ne' two_ne_zero)]
    linear_combination (-(T : ℝ)) * hs2
  have hX : Real.cos (δ / 2) / (Real.sqrt 2 * T) *
        (2 * Real.cos (δ / (2 * T)) * Real.sin (Real.pi / (2 * T))) /
        (Real.sin ((δ + Real.pi) / (2 * T)) * Real.sin ((δ - Real.pi) / (2 * T))) =
      -(Real.sqrt 2 / T / 2 *
        (Real.sin (T * ((δ - Real.pi) / T) / 2) / Real.sin ((δ - Real.pi) / T / 2) +
          Real.sin (T * ((δ + Real.pi) / T) / 2) / Real.sin ((δ + Real.pi) / T / 2))) := by
    rw [hRm, hRp, show (δ - Real.pi) / T / 2 = (δ - Real.pi) / (2 * T) by ring,
      show (δ + Real.pi) / T / 2 = (δ + Real.pi) / (2 * T) by ring, ← hdiff,
      show Real.cos (δ / 2) / (Real.sqrt 2 * T) = Real.cos (δ / 2) * (1 / (Real.sqrt 2 * T)) by ring,
      hc]
    field_simp
    ring
  rw [hX]
  exact combine _ _ _ E _ _ _ _ hPm hPp

end

end QCertBench.CLOCK
