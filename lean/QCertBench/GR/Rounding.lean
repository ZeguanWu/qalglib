import QCertBench.GR.Run

/-!
# GR: the rounding error (not a claim of the source)

Proof of `RoundingError`, this item's own local derivation (`ITEM.md`, R9). Grover–Rudolph states no
error. One level adds at most `δ`: the amplitude of `x` with last bit `b` splits as
`(A_i - B_i) r_b(θ̃_i) + B_i (r_b(θ̃_i) - r_b(θ_i))`, where `A` and `B` are the amplitudes of the
previous level; the first part has the norm of `A - B`, because `cos² + sin² = 1`, and the second
has norm at most `δ`, because `(cos s - cos t)² + (sin s - sin t)² ≤ (s - t)²` and `∑ B_i² = 1`.
Branches with no mass have `B_i = 0`, so their angles do not matter.
-/

namespace QCertBench.GR

open QCertBench.CIRCUIT QCertBench.FIXEDPOINT QCertBench.Query Matrix

noncomputable section

variable {n m : ℕ}

/-- The state with real amplitudes `a`. -/
def ampVec (a : Qubits m → ℝ) : State m :=
  ∑ x, (a x : ℂ) • ket x

lemma ampVec_apply (a : Qubits m → ℝ) (x : Qubits m) : ampVec a x = (a x : ℂ) := by
  rw [ampVec]
  show (∑ y, (a y : ℂ) • ket y : State m) x = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

lemma norm_sq_ampVec (a : Qubits m → ℝ) : ‖ampVec a‖ ^ 2 = ∑ x, a x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ampVec_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma ampVec_sub (a b : Qubits m → ℝ) : ampVec a - ampVec b = ampVec (a - b) := by
  ext x
  simp [ampVec_apply]

lemma ampVec_add (a b : Qubits m → ℝ) : ampVec (a + b) = ampVec a + ampVec b := by
  ext x
  simp [ampVec_apply]

lemma trig_chord (s t : ℝ) :
    (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 ≤ (s - t) ^ 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := s - t)
  rw [Real.cos_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]

/-- One level adds at most `δ`, in norm. -/
lemma norm_tree_sub_le {p : Qubits n → ℝ} (hp : IsDist p) {θ : ∀ m, Qubits m → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hθ : ∀ m, m < n → ∀ i : Qubits m, mass p i ≠ 0 → |θ m i - grAngle p i| ≤ δ) :
    ∀ m, m ≤ n → ‖treeState θ m - psi p m‖ ≤ m * δ
  | 0, _ => by
    have : treeState θ 0 - psi p 0 = 0 := by
      rw [psi_zero hp, treeState, Fintype.sum_unique, treeAmp]
      simp only [Complex.ofReal_one, one_smul, sub_eq_zero]
      congr 1
      exact Subsingleton.elim _ _
    rw [this]
    simp
  | m + 1, hm => by
    have hlt : m < n := Nat.lt_of_succ_le hm
    have ih := norm_tree_sub_le hp hδ hθ m (Nat.le_of_succ_le hm)
    set A := treeAmp θ m with hA
    set B : Qubits m → ℝ := fun i => Real.sqrt (mass p i) with hB
    have hprev : treeState θ m - psi p m = ampVec (A - B) := ampVec_sub _ _
    let D : Qubits (m + 1) → ℝ := fun x =>
      (A (addr x) - B (addr x)) * rotAmp (θ m (addr x)) (target x)
    let E : Qubits (m + 1) → ℝ := fun x =>
      B (addr x) * (rotAmp (θ m (addr x)) (target x) - rotAmp (grAngle p (addr x)) (target x))
    have hsplit : treeState θ (m + 1) - psi p (m + 1) = ampVec D + ampVec E := by
      have hG : IsGRAngle p fun _ i => grAngle p i := fun _ _ _ _ => rfl
      rw [← ampVec_add]
      have h1 : treeState θ (m + 1) - psi p (m + 1) =
          ampVec (treeAmp θ (m + 1) - fun x => Real.sqrt (mass p x)) := ampVec_sub _ _
      rw [h1]
      congr 1
      funext x
      have h2 := sqrt_split hp hG hlt (addr x) (target x)
      rw [push_addr_target] at h2
      simp only [Pi.sub_apply, Pi.add_apply, treeAmp, D, E, hB, hA]
      rw [← h2]
      ring
    have hD : ‖ampVec D‖ = ‖ampVec (A - B)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_ampVec, norm_sq_ampVec, sum_succ]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [D, addr_push, target_push, rotAmp_zero, rotAmp_one, Pi.sub_apply]
      nlinarith [Real.sin_sq_add_cos_sq (θ m i)]
    have hE : ‖ampVec E‖ ≤ δ := by
      refine (sq_le_sq₀ (norm_nonneg _) hδ).1 ?_
      rw [norm_sq_ampVec, sum_succ]
      calc _ ≤ ∑ i : Qubits m, mass p i * δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [E, addr_push, target_push, rotAmp_zero, rotAmp_one, hB]
            have hmass := mass_nonneg hp.1 i
            rw [mul_pow, mul_pow, Real.sq_sqrt hmass, ← mul_add]
            by_cases h : mass p i = 0
            · simp [h]
            · refine mul_le_mul_of_nonneg_left ?_ hmass
              exact (trig_chord _ _).trans ((sq_le_sq₀ (abs_nonneg _) hδ).2 (hθ m hlt i h) |> fun h' => by
                rwa [sq_abs] at h')
        _ = δ ^ 2 := by
            rw [← Finset.sum_mul, sum_mass hp.2 m hlt.le, one_mul]
    rw [hsplit]
    calc _ ≤ ‖ampVec D‖ + ‖ampVec E‖ := norm_add_le _ _
      _ ≤ m * δ + δ := by
          rw [hD, ← hprev]
          exact add_le_add ih hE
      _ = ((m + 1 : ℕ) : ℝ) * δ := by
          push_cast
          ring

/-- The rounded angle is within `π/2^{d'}` of `θ_i`. -/
lemma abs_rounded_sub_le {p : Qubits n → ℝ} (d' : ℕ) (i : Qubits m) :
    |regAngle (roundedBits d' p) m i - grAngle p i| ≤ Real.pi / 2 ^ d' := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ grAngle p i := Real.arccos_nonneg _
  have h1 : grAngle p i ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)
  have ha0 : 0 ≤ grAngle p i / Real.pi := div_nonneg h0 hpi.le
  have ha1 : grAngle p i / Real.pi < 1 := by
    rw [div_lt_one hpi]
    linarith
  have hle := fracVal_trunc_le (n := d') ha0 ha1
  have hlt := lt_fracVal_trunc_add (n := d') ha0 ha1
  have hθ : grAngle p i = Real.pi * (grAngle p i / Real.pi) := by field_simp
  have hdiff : Real.pi * fracVal (trunc d' (grAngle p i / Real.pi)) - grAngle p i =
      -(Real.pi * (grAngle p i / Real.pi - fracVal (trunc d' (grAngle p i / Real.pi)))) := by
    rw [mul_sub, ← hθ]
    ring
  show |Real.pi * fracVal (trunc d' (grAngle p i / Real.pi)) - grAngle p i| ≤ _
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hpi.le (by linarith)),
    show Real.pi / 2 ^ d' = Real.pi * (1 / 2 ^ d') by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hpi.le

lemma tensor_sub_left {k : ℕ} (u v : State m) (t : State k) :
    tensor u t - tensor v t = tensor (u - v) t := by
  ext z
  simp [tensor_apply, sub_mul]

/-- **`RoundingError`: not a claim of the source; this item's own local derivation.** -/
theorem rounding_error : RoundingError := by
  intro n p hp
  have hgen : ∀ (θ : ∀ m, Qubits m → ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ m, m < n → ∀ i : Qubits m, mass p i ≠ 0 → |θ m i - grAngle p i| ≤ δ) →
      ‖treeState θ n - grState p‖ ≤ n * δ := by
    intro θ δ hδ hθ
    rw [← psi_top]
    exact norm_tree_sub_le hp hδ hθ n le_rfl
  refine ⟨hgen, fun d' w U hU => ?_⟩
  rw [run_grProgram hU, tensor_sub_left, norm_tensor, norm_ket, mul_one]
  exact hgen _ _ (by positivity) fun m _ i _ => abs_rounded_sub_le d' i

end

end QCertBench.GR
