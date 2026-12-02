import QCertBench.LKSPREP.PrepRun
import QCertBench.GR.Rounding

/-!
# LKSPREP: the error of the prepared state

`prep_error`: `‖prepState b a - |ψ⟩‖ ≤ (n + 2)π/2^b`. The tree amplitudes are within `nπ/2^b` of
`√p` (GR's `norm_tree_sub_le` with `abs_rounded_sub_le`), and each rounded phase is within `2π/2^b` of
`arg a_x`. `precision_choice` proves `PrecisionChoice`.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.GR QCertBench.FIXEDPOINT

noncomputable section

variable {n : ℕ}

/-! ## Norms of sums of basis states -/

lemma sum_smul_ket_apply' (c : Qubits n → ℂ) (y : Qubits n) : (∑ x, c x • ket x : State n) y = c y := by
  simp [ket_apply]

lemma norm_sum_ket (c : Qubits n → ℂ) : ‖(∑ x, c x • ket x : State n)‖ = Real.sqrt (∑ x, ‖c x‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [sum_smul_ket_apply']

lemma norm_sum_ket_le {c d : Qubits n → ℂ} (h : ∀ x, ‖c x‖ ≤ ‖d x‖) :
    ‖(∑ x, c x • ket x : State n)‖ ≤ ‖(∑ x, d x • ket x : State n)‖ := by
  rw [norm_sum_ket, norm_sum_ket]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h x) 2)

lemma norm_exp_sub_le (s t : ℝ) :
    ‖Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)‖ ≤ |s - t| := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : (Real.cos s : ℂ) + Real.sin s * Complex.I - (Real.cos t + Real.sin t * Complex.I) =
      ((Real.cos s - Real.cos t : ℝ) : ℂ) + ((Real.sin s - Real.sin t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_add_mul_I, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (trig_chord s t)

/-! ## The target in polar form -/

lemma probs_isDist {a : Qubits n → ℂ} (ha : a ≠ 0) : IsDist (probs a) := by
  have hS : 0 < ∑ y, ‖a y‖ ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
    have hx' : a x ≠ 0 := by simpa using hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hx') 2)
      (Finset.single_le_sum (f := fun y => ‖a y‖ ^ 2) (fun y _ => by positivity) (Finset.mem_univ x))
  refine ⟨fun x => div_nonneg (by positivity) hS.le, ?_⟩
  simp only [probs]
  rw [← Finset.sum_div, div_self hS.ne']

lemma targetState_eq {a : Qubits n → ℂ} (ha : a ≠ 0) :
    targetState a = ∑ x, (((Real.sqrt (probs a x) : ℝ) : ℂ) *
      Complex.exp ((Complex.arg (a x) : ℂ) * Complex.I)) • ket x := by
  have hS : 0 < ∑ y, ‖a y‖ ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
    have hx' : a x ≠ 0 := by simpa using hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hx') 2)
      (Finset.single_le_sum (f := fun y => ‖a y‖ ^ 2) (fun y _ => by positivity) (Finset.mem_univ x))
  have hn : ‖ampState a‖ = Real.sqrt (∑ y, ‖a y‖ ^ 2) := norm_sum_ket a
  rw [targetState, hn, ampState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul]
  congr 1
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (a x)]
  rw [show probs a x = ‖a x‖ ^ 2 / ∑ y, ‖a y‖ ^ 2 from rfl, Real.sqrt_div (by positivity),
    Real.sqrt_sq (norm_nonneg _)]
  push_cast
  field_simp

/-! ## The bound -/

/-- **Eq. (10)'s "bits of precision" term**, with the constant of this construction. -/
theorem prep_error (b : ℕ) {a : Qubits n → ℂ} (ha : a ≠ 0) :
    ‖prepState b a - targetState a‖ ≤ ((n : ℝ) + 2) * Real.pi / 2 ^ b := by
  have hp := probs_isDist ha
  set θ := regAngle (roundedBits b (probs a)) with hθ
  set E : Qubits n → ℂ := fun x =>
    Complex.exp (2 * Real.pi * (fracVal (phaseWord a b (toNat x)) : ℂ) * Complex.I) with hE
  set F : Qubits n → ℂ := fun x => Complex.exp ((Complex.arg (a x) : ℂ) * Complex.I) with hF
  have hpi : 0 ≤ Real.pi / 2 ^ b := by positivity
  -- the tree amplitudes
  have h1 : ‖treeState θ n - grState (probs a)‖ ≤ n * (Real.pi / 2 ^ b) := by
    have := norm_tree_sub_le hp hpi (fun m _ i _ => abs_rounded_sub_le (p := probs a) b i) n le_rfl
    rwa [psi_top] at this
  -- the phases
  have hph : ∀ x, ‖E x - F x‖ ≤ 2 * Real.pi / 2 ^ b := by
    intro x
    set v := Int.fract (Complex.arg (a x) / (2 * Real.pi)) with hv
    have hv0 : 0 ≤ v := Int.fract_nonneg _
    have hv1 : v < 1 := Int.fract_lt_one _
    have hle := fracVal_trunc_le (n := b) hv0 hv1
    have hlt := lt_fracVal_trunc_add (n := b) hv0 hv1
    have hFv : F x = Complex.exp (((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) := by
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      have key : Complex.arg (a x) / (2 * Real.pi) = v + ⌊Complex.arg (a x) / (2 * Real.pi)⌋ := by
        rw [hv]
        exact (Int.fract_add_floor _).symm
      rw [div_eq_iff h2pi] at key
      have harg : Complex.arg (a x) = 2 * Real.pi * v +
          (⌊Complex.arg (a x) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        linarith
      simp only [hF]
      rw [harg]
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc ((⌊_⌋ : ℤ) : ℂ), Complex.exp_int_mul_two_pi_mul_I,
        mul_one]
    have hEx : E x = Complex.exp (((2 * Real.pi * fracVal (phaseWord a b (toNat x)) : ℝ) : ℂ) *
        Complex.I) := by
      simp only [hE]
      push_cast
      ring_nf
    rw [hEx, hFv]
    refine (norm_exp_sub_le _ _).trans ?_
    have hw : phaseWord a b (toNat x) = trunc b v := by
      rw [phaseWord, LKSPREP.ofNatQ_toNat]
    rw [hw, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm,
      abs_of_nonneg (by linarith)]
    rw [show 2 * Real.pi / 2 ^ b = 2 * Real.pi * (1 / 2 ^ b) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- split the difference
  have hsplit : prepState b a - targetState a =
      (∑ x, (((treeAmp θ n x - Real.sqrt (probs a x) : ℝ) : ℂ) * E x) • ket x : State n) +
        ∑ x, (((Real.sqrt (probs a x) : ℝ) : ℂ) * (E x - F x)) • ket x := by
    rw [targetState_eq ha, prepState, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_smul, ← add_smul]
    congr 1
    push_cast
    ring
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => by
    simp only [hE]
    rw [show (2 * (Real.pi : ℂ) * (fracVal (phaseWord a b (toNat x)) : ℂ) * Complex.I) =
      ((2 * Real.pi * fracVal (phaseWord a b (toNat x)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hA : ‖(∑ x, (((treeAmp θ n x - Real.sqrt (probs a x) : ℝ) : ℂ) * E x) • ket x : State n)‖ ≤
      n * (Real.pi / 2 ^ b) := by
    refine le_trans (le_of_eq ?_) h1
    have hdiff : treeState θ n - grState (probs a) =
        ∑ x, (((treeAmp θ n x - Real.sqrt (probs a x) : ℝ) : ℂ)) • ket x := by
      rw [treeState, grState, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sub_smul]
      push_cast
      rfl
    rw [hdiff, norm_sum_ket, norm_sum_ket]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, hEn x, mul_one]
  have hB : ‖(∑ x, (((Real.sqrt (probs a x) : ℝ) : ℂ) * (E x - F x)) • ket x : State n)‖ ≤
      2 * Real.pi / 2 ^ b := by
    have hle : ‖(∑ x, (((Real.sqrt (probs a x) : ℝ) : ℂ) * (E x - F x)) • ket x : State n)‖ ≤
        ‖(∑ x, ((2 * Real.pi / 2 ^ b * Real.sqrt (probs a x) : ℝ) : ℂ) • ket x : State n)‖ := by
      refine norm_sum_ket_le fun x => ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hph x) (Real.sqrt_nonneg _)
    refine hle.trans (le_of_eq ?_)
    rw [norm_sum_ket]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (hp.1 _), ← Finset.mul_sum, hp.2, mul_one]
    rw [Real.sqrt_sq (by positivity)]
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ n * (Real.pi / 2 ^ b) + 2 * Real.pi / 2 ^ b := add_le_add hA hB
    _ = ((n : ℝ) + 2) * Real.pi / 2 ^ b := by ring

/-! ## `PrecisionChoice` -/

/-- **`PrecisionChoice`**: `b = ⌈log₂⌈4(n + 2)/ε⌉⌉` makes `(n + 2)π/2^b ≤ ε`, and
`b < log₂(4(n + 2)/ε) + 2`. -/
theorem precision_choice : PrecisionChoice := by
  intro n ε hε hε1
  set x : ℝ := 4 * ((n : ℝ) + 2) / ε with hx
  have hx8 : 8 ≤ x := by
    rw [hx, le_div_iff₀ hε]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  set m := ⌈x⌉₊ with hm
  have hxm : x ≤ m := Nat.le_ceil x
  have hmx : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpow : (m : ℝ) ≤ 2 ^ bitsFor n ε := by
    have := Nat.le_pow_clog one_lt_two m
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · have h2 : 0 < (2 : ℝ) ^ bitsFor n ε := by positivity
    rw [div_le_iff₀ h2]
    have hx' : x * ε = 4 * ((n : ℝ) + 2) := by rw [hx]; field_simp
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.pi_le_four, Real.pi_pos]
  · have hBm : bitsFor n ε = Nat.clog 2 m := rfl
    have hlog : Real.logb 2 x + 2 = Real.logb 2 (4 * x) := by
      rw [Real.logb_mul (by norm_num) (by linarith),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      ring
    rw [hlog, Real.lt_logb_iff_rpow_lt one_lt_two (by linarith), Real.rpow_natCast]
    rw [hBm]
    by_cases hm1 : 1 < m
    · have h := Nat.pow_pred_clog_lt_self one_lt_two hm1
      have h' : (2 : ℝ) ^ (Nat.clog 2 m).pred < m := by exact_mod_cast h
      have hpos : 0 < Nat.clog 2 m := Nat.clog_pos one_lt_two hm1
      rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ]
      linarith
    · rw [Nat.clog_of_right_le_one (by omega), pow_zero]
      linarith

end

end QCertBench.LKSPREP
