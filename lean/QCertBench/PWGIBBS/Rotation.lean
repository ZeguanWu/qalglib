import QCertBench.PWGIBBS.States

/-!
# PWGIBBS: the conditioned rotation, Eqs. (4), (5) and (7)

`rotOp` maps `|x⟩|0⟩|w⟩` to `|x⟩|θ(E(x), β)⟩|w⟩` (`act_rotOp`), and `Π₀` keeps the `|0⟩` amplitude
`sin θ(E, Δ) = e^{−ΔE/2}` (`act_piZero`, `sin_theta`). On `|β⟩|0⟩` with `Δ = β' − β`,
`√(e^{−βE_a}/Z(β)) e^{−ΔE_a/2} = √(Z(β')/Z(β)) √(e^{−β'E_a}/Z(β'))` (`coef_eq`), which is Eq. (7)
and, at `β = 0`, Eq. (5).
-/

namespace QCertBench.PWGIBBS

open QCertBench.CIRCUIT Matrix ComplexConjugate
open scoped InnerProductSpace

noncomputable section

section Ops

variable {m n : ℕ}

lemma rotState_eq_thetaKet (θ : ℝ) : CROT.rotState (Real.pi / 2 - θ) = thetaKet θ := by
  simp only [CROT.rotState, thetaKet, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

lemma act_rotOp (en : Qubits m → ℝ) (β : ℝ) (x : Qubits m) (w : State n) :
    act (rotOp m n en β) (tensor (ket x) (tensor (ket ![0]) w)) =
      tensor (ket x) (tensor (thetaKet (theta (en x) β)) w) := by
  rw [rotOp, KICKBACK.act_condOp_tensor, act_kron_tensor, CROT.act_ryMat_ket_zero, act_one_apply,
    rotState_eq_thetaKet]

lemma thetaKet_zero (θ : ℝ) : thetaKet θ ![0] = Real.sin θ := by
  have h : (![0] : Qubits 1) ≠ ![1] := by decide
  simp [thetaKet, ket_apply, h]

lemma act_piZero (x : Qubits m) (v : State 1) (w : State n) :
    act (piZero m n) (tensor (ket x) (tensor v w)) =
      v ![0] • tensor (ket x) (tensor (ket ![0]) w) := by
  rw [piZero, act_kron_tensor, act_kron_tensor, act_one_apply, act_one_apply, act_proj_state,
    tensor_smul_left, tensor_smul_right]

lemma sin_theta {e Δ : ℝ} (he : 0 ≤ e) (hΔ : 0 ≤ Δ) :
    Real.sin (theta e Δ) = Real.exp (-(Δ * e) / 2) := by
  rw [theta, Real.sin_arcsin]
  · linarith [Real.exp_pos (-(Δ * e) / 2)]
  · rw [Real.exp_le_one_iff]
    have : 0 ≤ Δ * e := mul_nonneg hΔ he
    linarith

lemma act_sum_smul_state {N : ℕ} {ι : Type*} (s : Finset ι) (M : Op N) (c : ι → ℂ)
    (v : ι → State N) : act M (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • act M (v i) := by
  rw [map_sum]
  simp only [map_smul]

end Ops

section Rot

variable {q s m : ℕ} {H : Op q} {u : OrthonormalBasis (Qubits q) ℂ (State q)} {E : Qubits q → ℝ}
  {φ : Qubits q → State s} {r : Qubits q → Qubits m}

/-- The orthonormal vectors `|r_a⟩|0⟩|a⟩|φ_a⟩`. -/
def avec (u : OrthonormalBasis (Qubits q) ℂ (State q)) (φ : Qubits q → State s)
    (r : Qubits q → Qubits m) (a : Qubits q) : State (m + (1 + (q + s))) :=
  tensor (ket (r a)) (tensor (ket ![0]) (tensor (u a) (φ a)))

lemma inner_avec (hφ : Orthonormal ℂ φ) (a b : Qubits q) :
    ⟪avec u φ r a, avec u φ r b⟫_ℂ = if a = b then 1 else 0 := by
  rw [avec, avec, inner_tensor, inner_tensor, inner_tensor, inner_u, orthonormal_iff_ite.1 hφ,
    inner_ket_ket ![0] ![0], ite_eq_left rfl]
  split_ifs with h
  · subst h; rw [inner_ket_ket, ite_eq_left rfl]; ring
  · ring

lemma addAnc_marked (β : ℝ) :
    addAnc m (q + s) (marked m H u E φ r β) = ∑ a, mcoef H E β a • avec u φ r a := by
  rw [marked_eq, addAnc_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mvec, addAnc_tensor, avec]

lemma norm_addAnc_marked (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (hφ : Orthonormal ℂ φ)
    (β : ℝ) : ‖addAnc m (q + s) (marked m H u E φ r β)‖ = 1 := by
  have h : ‖addAnc m (q + s) (marked m H u E φ r β)‖ ^ 2 = 1 := by
    rw [addAnc_marked, norm_sq_sum_orth _ _ (fun a _ b _ => inner_avec hφ a b),
      sum_norm_mcoef_sq hE]
  have h0 := norm_nonneg (addAnc m (q + s) (marked m H u E φ r β))
  nlinarith

lemma rot_marked (en : Qubits m → ℝ) (hr : ∀ a, en (r a) = E a) (b Δ : ℝ) :
    act (rotOp m (q + s) en Δ) (addAnc m (q + s) (marked m H u E φ r b)) =
      ∑ a, mcoef H E b a •
        tensor (ket (r a)) (tensor (thetaKet (theta (E a) Δ)) (tensor (u a) (φ a))) := by
  rw [addAnc_marked, act_sum_smul_state]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [avec, act_rotOp, hr]

lemma sqrt_exp_half (x : ℝ) : Real.exp (x / 2) = Real.sqrt (Real.exp x) := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
    ← Real.exp_add]
  ring_nf

lemma coef_eq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) {b b' : ℝ} (a : Qubits q) :
    Real.sqrt (Real.exp (-(b * E a)) / partZ H b) * Real.exp (-((b' - b) * E a) / 2) =
      Real.sqrt (partZ H b' / partZ H b) * Real.sqrt (Real.exp (-(b' * E a)) / partZ H b') := by
  have hZ := partZ_pos hE b
  have hZ' := partZ_pos hE b'
  rw [sqrt_exp_half, ← Real.sqrt_mul (div_nonneg (Real.exp_pos _).le hZ.le),
    ← Real.sqrt_mul (div_nonneg hZ'.le hZ.le)]
  congr 1
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  field_simp
  ring_nf

theorem rotation : Rotation := by
  intro q s m H u E Emax φ r en b b' hS hφ hr hb hbb'
  obtain ⟨hE, hEs⟩ := hS
  have hΔ : 0 ≤ b' - b := sub_nonneg.2 hbb'
  have hpi : act (piZero m (q + s))
      (act (rotOp m (q + s) en (b' - b)) (addAnc m (q + s) (marked m H u E φ r b))) =
      ((Real.sqrt (partZ H b' / partZ H b) : ℝ) : ℂ) •
        addAnc m (q + s) (marked m H u E φ r b') := by
    rw [rot_marked en hr, act_sum_smul_state, addAnc_marked, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [act_piZero, thetaKet_zero, sin_theta (hEs a).1.le hΔ, smul_smul, smul_smul, avec]
    congr 1
    rw [mcoef, mcoef, ← Complex.ofReal_mul, ← Complex.ofReal_mul, coef_eq hE a]
  refine ⟨rot_marked en hr b (b' - b), hpi, ?_⟩
  rw [hpi, norm_smul, norm_addAnc_marked hE hφ, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (div_nonneg (partZ_pos hE b').le (partZ_pos hE b).le)]

end Rot

end

end QCertBench.PWGIBBS
