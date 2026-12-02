import QCertBench.JORDANGRAD.Basic

/-!
# JORDANGRAD: product states of the registers

GAW17 Lemma 20's proof, first displays:
* `act_onRegisters_regProd`: an operator on each register acts factor by factor;
* `sum_norm_regProd`: the marginal of register `i` in a product state of unit vectors;
* `uniformPhase_ideal`: the ideal state is a product (up to a phase);
* `act_qftG_regIdeal`, `norm_act_qftG_regIdeal`: `QFT^{-1}` on one factor gives QPE's amplitudes.
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix

noncomputable section

variable {d n : ℕ}

lemma regProd_apply (v : Fin d → State n) (a : Qubits (d * n)) :
    regProd v a = ∏ i, v i (regOf a i) :=
  rfl

/-! ## A gate on one register -/

lemma regOf_fill_self (i : Fin d) (u : Qubits n) (a : Qubits (d * n)) :
    regOf (fill (regWire d n i) u a) i = u :=
  fill_comp _ _ _

lemma regOf_fill_ne {i j : Fin d} (h : j ≠ i) (u : Qubits n) (a : Qubits (d * n)) :
    regOf (fill (regWire d n i) u a) j = regOf a j := by
  funext ℓ
  exact (agree_fill (regWire d n i) u a (regWire d n j ℓ)
    fun k => regWire_ne (Ne.symm h) k ℓ).symm

lemma act_embed_regProd (i : Fin d) (M : Op n) (v : Fin d → State n) :
    act (embed (regWire d n i) M) (regProd v) =
      regProd (Function.update v i (act M (v i))) := by
  ext a
  rw [act_apply, sum_agree (regWire d n i) a _ fun z hz => by
    rw [embed_apply, ite_eq_right hz, zero_mul]]
  rw [regProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self, act_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [embed_apply, if_pos (agree_fill _ _ _), fill_comp, regProd_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), regOf_fill_self]
  have hrest : ∏ j ∈ Finset.univ.erase i, v j (regOf (fill (regWire d n i) u a) j) =
      ∏ j ∈ Finset.univ.erase i, Function.update v i (act M (v i)) j (regOf a j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji := Finset.ne_of_mem_erase hj
    rw [regOf_fill_ne hji, Function.update_of_ne hji]
  rw [hrest]
  have hself : a ∘ regWire d n i = regOf a i := rfl
  rw [hself]
  ring

lemma act_regProd_list (M : Op n) (l : List (Fin d)) (hl : l.Nodup) (v : Fin d → State n) :
    act ((l.map fun i => embed (regWire d n i) M).reverse.prod) (regProd v) =
      regProd fun i => if i ∈ l then act M (v i) else v i := by
  induction l generalizing v with
  | nil => simp [act_one]
  | cons t l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      QFT.act_mul_apply, act_embed_regProd, ih hl.2]
    congr 1
    funext i
    by_cases hi : i = t
    · subst hi
      simp [hl.1]
    · simp [hi, Function.update_of_ne hi]

/-- **Lemma 20's proof**: an operator on each register acts factor by factor. -/
theorem act_onRegisters_regProd (M : Op n) (v : Fin d → State n) :
    act (onRegisters d M) (regProd v) = regProd fun i => act M (v i) := by
  rw [onRegisters, act_regProd_list M _ (List.nodup_finRange d)]
  simp

lemma onRegisters_mem_unitaryGroup {M : Op n} (hM : M ∈ unitaryGroup (Qubits n) ℂ) :
    onRegisters d M ∈ unitaryGroup (Qubits (d * n)) ℂ := by
  rw [onRegisters]
  refine Submonoid.list_prod_mem _ fun y hy => ?_
  rw [List.mem_reverse, List.mem_map] at hy
  obtain ⟨i, -, rfl⟩ := hy
  exact embed_mem_unitaryGroup _ hM

/-! ## The marginal of one register -/

/-- In a product of unit vectors, the probability that register `i` has its label in `B` is the
one of the factor `w i`. -/
theorem sum_norm_regProd (w : Fin d → State n) (hw : ∀ j, ‖w j‖ = 1) (i : Fin d)
    (B : Qubits n → Prop) [DecidablePred B] :
    ∑ a ∈ Finset.univ.filter (fun a : Qubits (d * n) => B (regOf a i)), ‖regProd w a‖ ^ 2 =
      ∑ b ∈ Finset.univ.filter B, ‖w i b‖ ^ 2 := by
  classical
  set F : Fin d → Qubits n → ℝ := fun j u =>
    (if j = i ∧ ¬ B u then 0 else 1) * ‖w j u‖ ^ 2 with hF
  have hL : ∑ a ∈ Finset.univ.filter (fun a : Qubits (d * n) => B (regOf a i)), ‖regProd w a‖ ^ 2 =
      ∑ p : Fin d → Qubits n, ∏ j, F j (p j) := by
    rw [Finset.sum_filter, ← (regEquiv d n).sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [regEquiv_apply, regProd_apply, norm_prod, ← Finset.prod_pow]
    by_cases hB : B (regOf a i)
    · rw [if_pos hB]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        simp [hF, hB]
      · simp [hF, hj]
    · rw [if_neg hB]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hF, hB]
  rw [hL, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum,
    Finset.prod_eq_single i]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hB : B u <;> simp [hF, hB]
  · intro j _ hj
    have : ∀ u, F j u = ‖w j u‖ ^ 2 := fun u => by simp [hF, hj]
    simp_rw [this]
    rw [← EuclideanSpace.norm_sq_eq, hw j, one_pow]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-! ## Phase states -/

/-- `2^{-m/2} ∑_a e^{2πiθ(a)}|a⟩` at a label. -/
lemma phaseState_apply {m : ℕ} (θ : Qubits m → ℝ) (x : Qubits m) :
    (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
      ∑ a, Complex.exp (2 * Real.pi * Complex.I * (θ a : ℂ)) • ket a) x =
      ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (θ x : ℂ)) := by
  rw [PiLp.smul_apply, smul_eq_mul, QPE.sum_smul_ket_apply]

lemma norm_sq_phaseState_apply {m : ℕ} (θ : Qubits m → ℝ) (x : Qubits m) :
    ‖((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (θ x : ℂ))‖ ^ 2 =
      (2 ^ m)⁻¹ := by
  rw [norm_mul, norm_exp_two_pi, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]

lemma norm_phaseState {m : ℕ} (θ : Qubits m → ℝ) :
    ‖((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
      ∑ a, Complex.exp (2 * Real.pi * Complex.I * (θ a : ℂ)) • ket a‖ = 1 := by
  have h : ‖((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
      ∑ a, Complex.exp (2 * Real.pi * Complex.I * (θ a : ℂ)) • ket a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [phaseState_apply, norm_sq_phaseState_apply]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  have hn := norm_nonneg (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
      ∑ a, Complex.exp (2 * Real.pi * Complex.I * (θ a : ℂ)) • ket a)
  nlinarith

lemma norm_uniformPhase (θ : Qubits (d * n) → ℝ) : ‖uniformPhase θ‖ = 1 :=
  norm_phaseState θ

lemma uniformPhase_apply (θ : Qubits (d * n) → ℝ) (a : Qubits (d * n)) :
    uniformPhase θ a = ((Real.sqrt (2 ^ (d * n)) : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (θ a : ℂ)) :=
  phaseState_apply θ a

lemma regIdeal_apply (γ : ℝ) (x : Qubits n) :
    regIdeal n γ x = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * γ * gridPt x : ℝ) : ℂ)) :=
  phaseState_apply (fun x : Qubits n => (2 : ℝ) ^ n * γ * gridPt x) x

lemma norm_regIdeal (γ : ℝ) : ‖regIdeal n γ‖ = 1 :=
  norm_phaseState (fun x : Qubits n => (2 : ℝ) ^ n * γ * gridPt x)

/-- `√(N^d) = (√N)^d`. -/
lemma sqrt_two_pow_mul (d n : ℕ) :
    Real.sqrt (2 ^ (d * n)) = Real.sqrt (2 ^ n) ^ d := by
  rw [mul_comm, pow_mul, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  rw [← mul_pow, Real.mul_self_sqrt (by positivity)]

/-- **Lemma 20's proof**: the ideal state is a product, up to the phase `e^{2πiNc}`. -/
theorem uniformPhase_ideal (c : ℝ) (g : Fin d → ℝ) :
    uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c)) =
      Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * c : ℝ) : ℂ)) •
        regProd fun i => regIdeal n (g i) := by
  ext a
  rw [uniformPhase_apply, PiLp.smul_apply, smul_eq_mul, regProd_apply]
  simp_rw [regIdeal_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, sqrt_two_pow_mul]
  push_cast
  rw [inv_pow, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2
  have hs : ∑ x, 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ n * (g x : ℂ) * (gridPt (regOf a x) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ) ^ n * ∑ x, (g x : ℂ) * (gridPt (regOf a x) : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hd : ((g ⬝ᵥ gridVec a : ℝ) : ℂ) = ∑ x, (g x : ℂ) * (gridPt (regOf a x) : ℂ) := by
    simp [dotProduct, gridVec]
  rw [hs, hd]
  ring

/-- `1/√N · 1/√N = 1/N`. -/
lemma inv_sqrt_mul_inv_sqrt (n : ℕ) :
    ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ = ((2 : ℂ) ^ n)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- **Lemma 20's proof**: `QFT^{-1}` on one factor. -/
theorem act_qftG_regIdeal (n : ℕ) (γ : ℝ) :
    act (qftG n)ᴴ (regIdeal n γ) = ∑ k : Qubits n,
      (((2 : ℂ) ^ n)⁻¹ * ∑ x : Qubits n, Complex.exp
        (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt x * (γ - gridPt k) : ℝ) : ℂ))) • ket k := by
  ext k
  rw [act_apply, QPE.sum_smul_ket_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_qftG_apply, regIdeal_apply, ← inv_sqrt_mul_inv_sqrt]
  have e : ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt k * gridPt x : ℝ) : ℂ))) *
      (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * γ * gridPt x : ℝ) : ℂ))) =
      ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
        (Complex.exp (-(2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt k * gridPt x : ℝ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * γ * gridPt x : ℝ) : ℂ))) := by
    ring
  rw [e, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The amplitude of `QFT^{-1}` on one factor has the size of QPE's amplitude at the phase
`φ = γ + a`. -/
theorem norm_act_qftG_regIdeal (γ : ℝ) (k : Qubits n) :
    ‖act (qftG n)ᴴ (regIdeal n γ) k‖ = ‖QPE.amp n (γ + gridOffset n) (toNat k)‖ := by
  rw [act_qftG_regIdeal, QPE.sum_smul_ket_apply]
  set v : ℝ := γ - gridPt k with hv
  have hsum : ∑ x : Qubits n, Complex.exp
      (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt x * v : ℝ) : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridOffset n * v : ℝ) : ℂ))) *
        ∑ y ∈ Finset.range (2 ^ n), Complex.exp
          (2 * Real.pi * Complex.I * (((γ + gridOffset n - (toNat k : ℝ) / 2 ^ n) * y : ℝ) : ℂ)) := by
    rw [← QPE.sum_qubits_toNat (m := n) (fun t => Complex.exp
      (2 * Real.pi * Complex.I * (((γ + gridOffset n - (toNat k : ℝ) / 2 ^ n) * t : ℝ) : ℂ))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.exp_add]
    congr 1
    have e : γ + gridOffset n - (toNat k : ℝ) / 2 ^ n = v := by
      rw [hv, gridPt_eq]
      ring
    rw [e, two_pow_mul_gridPt]
    push_cast
    ring
  have hn : ‖Complex.exp (-(2 * Real.pi * Complex.I *
      (((2 : ℝ) ^ n * gridOffset n * v : ℝ) : ℂ)))‖ = 1 := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (((2 : ℝ) ^ n * gridOffset n * v : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((-((2 : ℝ) ^ n * gridOffset n * v) : ℝ) : ℂ) by
        push_cast; ring]
    exact norm_exp_two_pi _
  rw [hsum, mul_left_comm, norm_mul, hn, one_mul, QPE.amp]

end

end QCertBench.JORDANGRAD
