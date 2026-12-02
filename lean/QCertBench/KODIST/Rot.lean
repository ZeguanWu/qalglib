import QCertBench.KODIST.Statement
import QCertBench.AA.Basic

/-!
# KODIST: the rotation identity (17) and Proposition 3.15

* `rotIdentity`: `e^{−2i arctan t}(1 + it) = 1 − it` (KO (17)), from `cos(arctan t) =
  1/√(1+t²)` and `sin(arctan t) = t/√(1+t²)`.
* `inner_tensor`, `inner_zvec`: Fact 3.10, `⟨w|z⟩ = 𝐄_p[w̄ z]` for unit garbage vectors.
* `act_rot_zvec`: `ROT_y|z⟩ = |e^{iα(y)} z⟩` (Definition 3.2).
* `act_refl`: `REFL_p = 2|1⟩⟨1| − 𝟙` for unitary `𝒫` ((26)).
* `prop315`: KO Proposition 3.15, from (17) and (27).
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT QCertBench.CODEACCESS Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## (17) -/

/-- `e^{iα} = cos α + i sin α` with `α = −2 arctan t`: `cos α = (1 − t²)/(1 + t²)`,
`sin α = −2t/(1 + t²)`. -/
lemma exp_angle (t : ℝ) :
    Complex.exp ((angle t : ℂ) * Complex.I) =
      (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) + (((-2 * t) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1.le
  have hc : Real.cos (angle t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    unfold angle
    rw [neg_mul, Real.cos_neg, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hs]
    field_simp
    ring
  have hsn : Real.sin (angle t) = (-2 * t) / (1 + t ^ 2) := by
    unfold angle
    rw [neg_mul, Real.sin_neg, Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan, mul_assoc,
      div_mul_div_comm, mul_one, ← sq, hs]
    ring
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsn]

/-- **KO (17)**: `e^{iα}(1 + it) = 1 − it` for `α = −2 arctan t`. -/
theorem rotIdentity : RotIdentity := by
  intro t
  rw [exp_angle]
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have e1 : (1 - t ^ 2) / (1 + t ^ 2) - (-2 * t) / (1 + t ^ 2) * t = 1 := by
    field_simp
    ring
  have e2 : (1 - t ^ 2) / (1 + t ^ 2) * t + (-2 * t) / (1 + t ^ 2) = -t := by
    field_simp
    ring
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e1' : ((((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ)) - ((((-2 * t) / (1 + t ^ 2) : ℝ) : ℂ)) * t = 1 := by
    exact_mod_cast e1
  have e2' : ((((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ)) * t + ((((-2 * t) / (1 + t ^ 2) : ℝ) : ℂ)) =
      -t := by
    exact_mod_cast e2
  linear_combination e1' + Complex.I * e2' +
    ((((-2 * t) / (1 + t ^ 2) : ℝ) : ℂ) * t) * hI

/-! ## Fact 3.10 -/

variable {a g : ℕ}

lemma act_mul_apply {n : ℕ} (U V : Op n) (v : State n) : act (U * V) v = act U (act V v) := by
  rw [act_mul]
  rfl

lemma act_sub_apply {n : ℕ} (U V : Op n) (v : State n) : act (U - V) v = act U v - act V v := by
  unfold act
  rw [map_sub]
  rfl

lemma act_smul_apply {n : ℕ} (c : ℂ) (U : Op n) (v : State n) : act (c • U) v = c • act U v := by
  rw [act_smul]
  rfl

lemma act_one_apply {n : ℕ} (v : State n) : act (1 : Op n) v = v := by
  rw [act_one]
  rfl

lemma inner_tensor {m n : ℕ} (u u' : State m) (v v' : State n) :
    ⟪tensor u v, tensor u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m n).symm _ _ fun z => ?_
  rw [tensor_apply, tensor_apply, Fin.appendEquiv_symm_apply]
  simp only [RCLike.inner_apply, map_mul]
  ring

lemma inner_ket_ket {n : ℕ} (x y : Qubits n) : ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [AA.inner_ket_left, ket_apply]

/-- **Fact 3.10**: `⟨w|z⟩ = ∑_ℓ p(ℓ) w̄_ℓ z_ℓ` for unit garbage vectors and `p ≥ 0`. -/
lemma inner_zvec (p : Qubits a → ℝ) (garb : Qubits a → State g) (hp : ∀ ℓ, 0 ≤ p ℓ)
    (hg : ∀ ℓ, ‖garb ℓ‖ = 1) (w z : Qubits a → ℂ) :
    ⟪zvec p garb w, zvec p garb z⟫_ℂ = ∑ ℓ, (p ℓ : ℂ) * (conj (w ℓ) * z ℓ) := by
  unfold zvec
  rw [sum_inner]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [inner_sum, Finset.sum_eq_single ℓ]
  · have hsq : ((Real.sqrt (p ℓ) : ℂ)) * (Real.sqrt (p ℓ) : ℂ) = (p ℓ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp ℓ)]
    have hn : ⟪garb ℓ, garb ℓ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hg ℓ]
      simp
    rw [inner_smul_left, inner_smul_right, inner_tensor, inner_ket_ket, hn]
    simp only [ite_true, mul_one, map_mul, Complex.conj_ofReal]
    linear_combination (conj (w ℓ) * z ℓ) * hsq
  · intro ℓ' _ hne
    rw [inner_smul_right, inner_smul_left, inner_tensor, inner_ket_ket]
    simp [Ne.symm hne]
  · simp

/-! ## `ROT_y` and `REFL_p` -/

/-- `ROT_y|ℓ⟩|w⟩ = e^{iα(y_ℓ)}|ℓ⟩|w⟩` for every garbage vector `w`. -/
lemma act_rot_tensor (y : Qubits a → ℝ) (ℓ : Qubits a) (w : State g) :
    act (rot y) (tensor (ket ℓ) w) =
      Complex.exp ((angle (y ℓ) : ℂ) * Complex.I) • tensor (ket ℓ) w := by
  ext x
  rw [act_apply, PiLp.smul_apply, rot, Finset.sum_eq_single x]
  · rw [Matrix.diagonal_apply_eq, tensor_apply, ket_apply, smul_eq_mul]
    by_cases h : (fun i => x (Fin.castAdd g i)) = ℓ
    · have ho : outcome x = ℓ := h
      rw [ho, ite_eq_left h]
    · rw [ite_eq_right h]
      simp
  · intro x' _ hne
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hne), zero_mul]
  · simp

/-- `ROT_y|z⟩ = |e^{iα(y)} z⟩`. -/
lemma act_rot_zvec (p : Qubits a → ℝ) (garb : Qubits a → State g) (y : Qubits a → ℝ)
    (z : Qubits a → ℂ) :
    act (rot y) (zvec p garb z) =
      zvec p garb fun ℓ => Complex.exp ((angle (y ℓ) : ℂ) * Complex.I) * z ℓ := by
  unfold zvec
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_smul, act_rot_tensor, smul_smul]
  ring_nf

/-- `(𝒫† v)(0) = ⟨𝒫|0⟩, v⟩`. -/
lemma act_adjoint_apply_zero (P : Op (a + g)) (v : State (a + g)) :
    act Pᴴ v 0 = ⟪act P (ket 0), v⟫_ℂ := by
  rw [← AA.inner_ket_left, ← star_act, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- **(26)**: `REFL_p v = 2⟨1|v⟩|1⟩ − v` with `|1⟩ = 𝒫|0⟩`, for unitary `𝒫`. -/
lemma act_refl (P : Op (a + g)) (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ)
    (v : State (a + g)) :
    act (refl P) v = (2 * ⟪act P (ket 0), v⟫_ℂ) • act P (ket 0) - v := by
  have hPP : P * Pᴴ = 1 := (mem_unitaryGroup_iff).1 hP
  have hproj : ∀ u : State (a + g), act (proj 0) u = u 0 • ket 0 := by
    intro u
    ext x
    rw [act_apply, PiLp.smul_apply, ket_apply, proj, smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · by_cases hx : x = 0
      · subst hx
        simp
      · simp [hx, Ne.symm hx]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  unfold refl
  rw [act_mul_apply, act_mul_apply, act_sub_apply, act_smul_apply, act_one_apply, hproj,
    act_adjoint_apply_zero, map_sub, map_smul, map_smul, ← act_mul_apply, hPP, act_one_apply,
    smul_smul]

/-- `|1⟩ = 𝒫|0⃗⟩` ((24)). -/
lemma zvec_one (P : Op (a + g)) (p : Qubits a → ℝ) (garb : Qubits a → State g)
    (h : SynthWith a g P p garb) : zvec p garb 1 = act P (ket 0) := by
  rw [h.2.2.2.2]
  unfold zvec
  simp

lemma zvec_sub (p : Qubits a → ℝ) (garb : Qubits a → State g) (w z : Qubits a → ℂ) :
    zvec p garb w - zvec p garb z = zvec p garb (w - z) := by
  unfold zvec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← sub_smul, Pi.sub_apply, sub_mul]

lemma zvec_smul (p : Qubits a → ℝ) (garb : Qubits a → State g) (c : ℂ) (z : Qubits a → ℂ) :
    c • zvec p garb z = zvec p garb (c • z) := by
  unfold zvec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- `⟨1|z⟩ = 𝐄_p[z]`. -/
lemma inner_one_zvec (p : Qubits a → ℝ) (garb : Qubits a → State g) (hp : ∀ ℓ, 0 ≤ p ℓ)
    (hg : ∀ ℓ, ‖garb ℓ‖ = 1) (z : Qubits a → ℂ) :
    ⟪zvec p garb 1, zvec p garb z⟫_ℂ = ∑ ℓ, (p ℓ : ℂ) * z ℓ := by
  rw [inner_zvec p garb hp hg]
  simp

/-- **KO Proposition 3.15**: `((𝟙 − 𝒰)/2)|1 + iy⟩ = iμ|1⟩`. -/
theorem prop315 : Prop315 := by
  intro a g P p garb y h
  have h1 := zvec_one P p garb h
  obtain ⟨hP, hp, hsum, hg, -⟩ := h
  -- `ROT_y|1 + iy⟩ = |1 − iy⟩`
  have hrot : act (rot y) (zvec p garb fun ℓ => 1 + (y ℓ : ℂ) * Complex.I) =
      zvec p garb fun ℓ => 1 - (y ℓ : ℂ) * Complex.I := by
    rw [act_rot_zvec]
    congr 1
    funext ℓ
    exact rotIdentity (y ℓ)
  -- `⟨1|1 − iy⟩ = 1 − iμ`
  have hin : ⟪act P (ket 0), zvec p garb fun ℓ => 1 - (y ℓ : ℂ) * Complex.I⟫_ℂ =
      1 - (mean p y : ℂ) * Complex.I := by
    rw [← h1, inner_one_zvec p garb hp hg, mean]
    have hs : ∑ ℓ, (p ℓ : ℂ) = 1 := by exact_mod_cast hsum
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  unfold koU
  rw [act_mul_apply, hrot, act_refl P hP, hin, ← h1]
  rw [zvec_smul, zvec_sub, zvec_smul, zvec_sub, zvec_smul]
  congr 1
  funext ℓ
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.one_apply]
  ring

end

end QCertBench.KODIST
