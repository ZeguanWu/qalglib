import QCertBench.QSVTGIBBS.Statement
import QCertBench.DENSITY.Main

/-!
# QSVTGIBBS: registers, the maximally entangled state and `|0⟩ ⊗ χ`

Elementary facts about `bell`, `lift`, `anc` and `sysRef`, and the action of `X ⊗ I` on the maximally
entangled state: `((X ⊗ I)Φ)(x, y) = n^{−1/2} X_{xy}`, so `Tr_B |(X ⊗ I)Φ⟩⟨(X ⊗ I)Φ| = X X*/n` and
`‖(X ⊗ I)Φ‖ ≤ ‖X‖`.
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ## Operators acting on states -/

section Act

variable {N : ℕ}

lemma act_mul' (M M' : Op N) (x : State N) : act (M * M') x = act M (act M' x) := by
  rw [act_mul]; rfl

lemma act_one' (x : State N) : act (1 : Op N) x = x := by
  rw [act_one]; rfl

lemma act_add' (M M' : Op N) (x : State N) : act (M + M') x = act M x + act M' x := by
  rw [act_add]; rfl

lemma act_smul' (c : ℂ) (M : Op N) (x : State N) : act (c • M) x = c • act M x := by
  rw [act_smul]; rfl

lemma act_sub' (M M' : Op N) (x : State N) : act (M - M') x = act M x - act M' x := by
  ext z
  rw [PiLp.sub_apply, act_apply, act_apply, act_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.sub_apply, sub_mul]

lemma act_map_sub (M : Op N) (x y : State N) : act M (x - y) = act M x - act M y :=
  map_sub (act M) x y

/-- `‖Mv‖ ≤ ‖M‖ ‖v‖`. -/
lemma norm_act_le' (M : Op N) (v : State N) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.cstar_norm_def]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits N) M).le_opNorm v

end Act

/-! ## The registers -/

section Regs

variable {m s : ℕ}

lemma anc_append (a : Qubits m) (x r : Qubits s) :
    anc m s (Fin.append (Fin.append a x) r) = a := by
  funext i
  simp only [anc, Fin.append_left]

lemma sysRef_append (a : Qubits m) (x r : Qubits s) :
    sysRef m s (Fin.append (Fin.append a x) r) = Fin.append x r := by
  simp only [sysRef, Fin.append_left, Fin.append_right]

lemma lift_apply (χ : State (s + s)) (z : Qubits (m + s + s)) :
    lift m s χ z = if anc m s z = 0 then χ (sysRef m s z) else 0 := rfl

lemma lift_append (χ : State (s + s)) (a : Qubits m) (x r : Qubits s) :
    lift m s χ (Fin.append (Fin.append a x) r) = if a = 0 then χ (Fin.append x r) else 0 := by
  rw [lift_apply, anc_append, sysRef_append]

/-- A sum over the whole register as a triple sum over ancillas, system and second register. -/
lemma sum_three {M : Type*} [AddCommMonoid M] (f : Qubits (m + s + s) → M) :
    ∑ z, f z = ∑ a : Qubits m, ∑ x : Qubits s, ∑ r : Qubits s, f (Fin.append (Fin.append a x) r) := by
  rw [sum_qubits_add]
  exact sum_qubits_add (fun u : Qubits (m + s) => ∑ r : Qubits s, f (Fin.append u r))

lemma norm_lift (χ : State (s + s)) : ‖lift m s χ‖ = ‖χ‖ := by
  have h : ‖lift m s χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_three, sum_qubits_add]
    simp only [lift_append]
    rw [Fintype.sum_eq_single (0 : Qubits m)]
    · simp
    · intro a ha
      simp [ha]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma lift_add (χ χ' : State (s + s)) : lift m s (χ + χ') = lift m s χ + lift m s χ' := by
  ext z
  rw [PiLp.add_apply, lift_apply, lift_apply, lift_apply]
  split_ifs <;> simp

lemma lift_smul (c : ℂ) (χ : State (s + s)) : lift m s (c • χ) = c • lift m s χ := by
  ext z
  rw [PiLp.smul_apply, lift_apply, lift_apply]
  split_ifs <;> simp

lemma lift_mem (χ : State (s + s)) : lift m s χ ∈ goodSub m s := by
  intro z hz
  rw [lift_apply, if_neg hz]

end Regs

/-! ## The maximally entangled state -/

section Bell

variable {s : ℕ}

/-- `n^{−1/2}`. -/
abbrev cn (s : ℕ) : ℂ := ((Real.sqrt (2 ^ s : ℝ))⁻¹ : ℂ)

lemma bell_apply (z : Qubits (s + s)) :
    bell s z = cn s * ∑ x : Qubits s, tensor (ket x) (ket x) z := by
  simp only [bell, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

lemma bell_append (x y : Qubits s) :
    bell s (Fin.append x y) = if x = y then cn s else 0 := by
  rw [bell_apply]
  simp only [tensor_apply, Fin.append_left, Fin.append_right, ket_apply]
  rw [Fintype.sum_eq_single x]
  · by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro x' hx'
    simp [Ne.symm hx']

lemma norm_cn_sq : ‖cn s‖ ^ 2 = ((2 : ℝ) ^ s)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity)]

lemma cn_mul_star : cn s * star (cn s) = (((2 : ℝ) ^ s)⁻¹ : ℝ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cn_sq]

/-- `((X ⊗ I)Φ)(x, y) = n^{−1/2} X_{xy}`. -/
lemma kron_bell_append (X : Op s) (x y : Qubits s) :
    act (kron X 1) (bell s) (Fin.append x y) = cn s * X x y := by
  rw [act_apply, sum_qubits_add]
  simp only [kron_apply, bell_append, Matrix.one_apply]
  rw [Fintype.sum_eq_single y]
  · rw [Fintype.sum_eq_single y]
    · simp [mul_comm]
    · intro y' hy'
      simp [Ne.symm hy']
  · intro x' hx'
    rw [Finset.sum_eq_zero]
    intro y' _
    by_cases h : y = y'
    · subst h; simp [hx']
    · simp [h]

lemma norm_sq_kron_bell (X : Op s) :
    ‖act (kron X 1) (bell s)‖ ^ 2 = ((2 : ℝ) ^ s)⁻¹ * ∑ x : Qubits s, ∑ y : Qubits s, ‖X x y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_qubits_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kron_bell_append, norm_mul, mul_pow, norm_cn_sq]

/-- `‖(X ⊗ I)Φ‖ ≤ ‖X‖`. -/
lemma norm_kron_bell_le (X : Op s) : ‖act (kron X 1) (bell s)‖ ≤ ‖X‖ := by
  have hcol : ∀ y : Qubits s, ∑ x : Qubits s, ‖X x y‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    intro y
    have h := norm_act_le' X (ket y)
    rw [norm_ket, mul_one] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [act_ket, EuclideanSpace.norm_sq_eq] at h2
    simpa using h2
  have h : ‖act (kron X 1) (bell s)‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_kron_bell, Finset.sum_comm]
    have hs : ∑ y : Qubits s, ∑ x : Qubits s, ‖X x y‖ ^ 2 ≤ ∑ _y : Qubits s, ‖X‖ ^ 2 :=
      Finset.sum_le_sum fun y _ => hcol y
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hcard : ((Fintype.card (Qubits s) : ℕ) : ℝ) = 2 ^ s := by simp [Fintype.card_fun]
    rw [hcard] at hs
    have h2 : (0 : ℝ) < 2 ^ s := by positivity
    calc ((2 : ℝ) ^ s)⁻¹ * ∑ y : Qubits s, ∑ x : Qubits s, ‖X x y‖ ^ 2
        ≤ ((2 : ℝ) ^ s)⁻¹ * (2 ^ s * ‖X‖ ^ 2) := by gcongr
      _ = ‖X‖ ^ 2 := by field_simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `Tr_B |(X ⊗ I)Φ⟩⟨(X ⊗ I)Φ| = X X*/n`. -/
lemma trB_kron_bell (X : Op s) :
    trB (ketbra (act (kron X 1) (bell s))) = ((((2 : ℝ) ^ s)⁻¹ : ℝ) : ℂ) • (X * Xᴴ) := by
  ext x x'
  rw [trB, of_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ketbra_apply, kron_bell_append, kron_bell_append, conjTranspose_apply, star_mul', ← cn_mul_star]
  ring

lemma norm_bell : ‖bell s‖ = 1 := by
  have h := norm_sq_kron_bell (1 : Op s)
  rw [kron_one_one, act_one'] at h
  have e : ∀ x : Qubits s, ∑ y : Qubits s, ‖(1 : Op s) x y‖ ^ 2 = 1 := by
    intro x
    rw [Fintype.sum_eq_single x]
    · simp
    · intro y hy; simp [Matrix.one_apply, Ne.symm hy]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  have hcard : ((Fintype.card (Qubits s) : ℕ) : ℝ) = 2 ^ s := by simp [Fintype.card_fun]
  rw [hcard, inv_mul_cancel₀ (by positivity)] at h
  have h0 := norm_nonneg (bell s)
  nlinarith

end Bell

end

end QCertBench.QSVTGIBBS
