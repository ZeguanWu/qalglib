import QCertBench.MBU.Basic

/-!
# MBU: the top circuit of Figure 3

The trace of the printed circuit on basis states. `lab W z p q r` is the label `z` with the bits
`p`, `q`, `r` on the wires `x`, `y`, `a`. The first nine parts of the circuit (`midC`) keep the
bits on `x`, `y`, add them to `a`, and give a phase (`act_mid`). Then `H`, `S` act on `a`. Each of
the four values of `x`, `y` is then one scalar identity in `ω = e^{iπ/4}` (`amp_table`).
-/

namespace QCertBench.MBU

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH Matrix

noncomputable section

variable {n : ℕ}

/-! ## Labels -/

/-- The label `z` with the bits `p`, `q`, `r` on the wires `x`, `y`, `a`. -/
def lab (W : AndWires n) (z : Qubits n) (p q r : Fin 2) : Qubits n :=
  Function.update (Function.update (Function.update z W.x p) W.y q) W.a r

variable (W : AndWires n) (z : Qubits n) (p q r v : Fin 2)

lemma lab_x : lab W z p q r W.x = p := by
  rw [lab, Function.update_of_ne W.hxa, Function.update_of_ne W.hxy, Function.update_self]

lemma lab_y : lab W z p q r W.y = q := by
  rw [lab, Function.update_of_ne W.hya, Function.update_self]

lemma lab_a : lab W z p q r W.a = r := by
  rw [lab, Function.update_self]

lemma update_lab_a : Function.update (lab W z p q r) W.a v = lab W z p q v := by
  rw [lab, Function.update_idem, lab]

lemma update_lab_y : Function.update (lab W z p q r) W.y v = lab W z p v r := by
  rw [lab, lab, Function.update_comm W.hya.symm, Function.update_idem]

lemma update_lab_x : Function.update (lab W z p q r) W.x v = lab W z v q r := by
  rw [lab, lab, Function.update_comm W.hxa.symm, Function.update_comm W.hxy.symm,
    Function.update_idem, Function.update_comm W.hxy]

lemma lab_self : lab W z (z W.x) (z W.y) (z W.a) = z := by
  rw [lab, Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]

/-! ## The steps of the circuit -/

lemma cnot_xa : act (gateOp (cnotC W.x W.a)) (ket (lab W z p q r)) = ket (lab W z p q (r + p)) := by
  rw [act_cnotC W.hxa, lab_a, lab_x, update_lab_a]

lemma cnot_ya : act (gateOp (cnotC W.y W.a)) (ket (lab W z p q r)) = ket (lab W z p q (r + q)) := by
  rw [act_cnotC W.hya, lab_a, lab_y, update_lab_a]

lemma cnot_ax : act (gateOp (cnotC W.a W.x)) (ket (lab W z p q r)) = ket (lab W z (p + r) q r) := by
  rw [act_cnotC W.hxa.symm, lab_a, lab_x, update_lab_x]

lemma cnot_ay : act (gateOp (cnotC W.a W.y)) (ket (lab W z p q r)) = ket (lab W z p (q + r) r) := by
  rw [act_cnotC W.hya.symm, lab_a, lab_y, update_lab_y]

lemma tdg_x :
    act (gateOp (oneC Tdg W.x)) (ket (lab W z p q r)) =
      pv (-(Real.pi / 4)) p • ket (lab W z p q r) := by
  rw [act_Tdg_wire, lab_x]

lemma tdg_y :
    act (gateOp (oneC Tdg W.y)) (ket (lab W z p q r)) =
      pv (-(Real.pi / 4)) q • ket (lab W z p q r) := by
  rw [act_Tdg_wire, lab_y]

lemma t_a :
    act (gateOp (oneC T W.a)) (ket (lab W z p q r)) = pv (Real.pi / 4) r • ket (lab W z p q r) := by
  rw [act_T_wire, lab_a]

lemma s_a :
    act (gateOp (oneC S W.a)) (ket (lab W z p q r)) = pv (Real.pi / 2) r • ket (lab W z p q r) := by
  rw [act_S_wire, lab_a]

lemma h_a :
    act (gateOp (oneC Gate.H W.a)) (ket (lab W z p q r)) =
      κ • (ket (lab W z p q 0) + sgn r • ket (lab W z p q 1)) := by
  rw [act_H_wire, lab_a, update_lab_a, update_lab_a]

/-- The circuit up to the last `CNOT`s. -/
def midC : Circuit Gate n :=
  cnotC W.x W.a ++ cnotC W.y W.a ++
  cnotC W.a W.x ++ cnotC W.a W.y ++
  oneC Tdg W.x ++ oneC Tdg W.y ++ oneC T W.a ++
  cnotC W.a W.x ++ cnotC W.a W.y

lemma andBody_eq : andBody W = midC W ++ oneC Gate.H W.a ++ oneC S W.a :=
  rfl

/-- The phase of `midC`. -/
def mph (p q r : Fin 2) : ℂ :=
  pv (-(Real.pi / 4)) (p + (r + p + q)) * pv (-(Real.pi / 4)) (q + (r + p + q)) *
    pv (Real.pi / 4) (r + p + q)

lemma act_mid :
    act (gateOp (midC W)) (ket (lab W z p q r)) =
      mph p q r • ket (lab W z p q (r + p + q)) := by
  simp only [midC, act_app, cnot_xa, cnot_ya, cnot_ax, cnot_ay, tdg_x, tdg_y, t_a, map_smul,
    smul_smul, add_add_self']
  congr 1

/-- `H`, then `S`, on the wire `a`. -/
lemma act_HS :
    act (gateOp (oneC S W.a)) (act (gateOp (oneC Gate.H W.a)) (ket (lab W z p q r))) =
      κ • (ket (lab W z p q 0) + (sgn r * Complex.I) • ket (lab W z p q 1)) := by
  have h0 : pv (Real.pi / 2) 0 = 1 := rfl
  have h1 : pv (Real.pi / 2) 1 = Complex.I := by
    rw [pv, ite_eq_left rfl, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [h_a]
  simp only [map_smul, map_add, s_a, h0, h1, one_smul, smul_smul]

/-- `H`, `T` on `|0⟩`: the `|T⟩` input. -/
lemma act_tPrep :
    act (gateOp (tPrep W.a)) (ket (lab W z p q 0)) =
      κ • (ket (lab W z p q 0) + pv (Real.pi / 4) 1 • ket (lab W z p q 1)) := by
  have h0 : ∀ θ, pv θ 0 = 1 := fun _ => rfl
  rw [tPrep, act_app, h_a]
  simp only [map_smul, map_add, t_a, h0, one_smul, sgn]
  simp

/-! ## The scalars -/

/-- `ω = e^{iπ/4}` and its conjugate. -/
lemma exp_pi4_mul_neg : pv (Real.pi / 4) 1 * pv (-(Real.pi / 4)) 1 = 1 := by
  rw [pv, pv, ite_eq_left rfl, ite_eq_left rfl, ← Complex.exp_add]
  have : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [this, Complex.exp_zero]

lemma exp_pi4_sq : pv (Real.pi / 4) 1 * pv (Real.pi / 4) 1 = Complex.I := by
  rw [pv, ite_eq_left rfl, ← Complex.exp_add]
  have : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma exp_neg_pi4_sq : pv (-(Real.pi / 4)) 1 * pv (-(Real.pi / 4)) 1 = -Complex.I := by
  rw [pv, ite_eq_left rfl, ← Complex.exp_add]
  have : ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I + ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The phases of `midC` when the ancilla starts at `0`, and at `1` with the `ω` of `|T⟩`. -/
lemma mph_table :
    mph 0 0 0 = 1 ∧ pv (Real.pi / 4) 1 * mph 0 0 1 = 1 ∧
    mph 0 1 0 = 1 ∧ pv (Real.pi / 4) 1 * mph 0 1 1 = 1 ∧
    mph 1 0 0 = 1 ∧ pv (Real.pi / 4) 1 * mph 1 0 1 = 1 ∧
    mph 1 1 0 = -Complex.I ∧ pv (Real.pi / 4) 1 * mph 1 1 1 = Complex.I := by
  have h1 := exp_pi4_mul_neg
  have h2 := exp_pi4_sq
  have h3 := exp_neg_pi4_sq
  have e000 : mph 0 0 0 = 1 * 1 * 1 := rfl
  have e001 : mph 0 0 1 = pv (-(Real.pi / 4)) 1 * pv (-(Real.pi / 4)) 1 * pv (Real.pi / 4) 1 := rfl
  have e010 : mph 0 1 0 = pv (-(Real.pi / 4)) 1 * 1 * pv (Real.pi / 4) 1 := rfl
  have e011 : mph 0 1 1 = 1 * pv (-(Real.pi / 4)) 1 * 1 := rfl
  have e100 : mph 1 0 0 = 1 * pv (-(Real.pi / 4)) 1 * pv (Real.pi / 4) 1 := rfl
  have e101 : mph 1 0 1 = pv (-(Real.pi / 4)) 1 * 1 * 1 := rfl
  have e110 : mph 1 1 0 = pv (-(Real.pi / 4)) 1 * pv (-(Real.pi / 4)) 1 * 1 := rfl
  have e111 : mph 1 1 1 = 1 * 1 * pv (Real.pi / 4) 1 := rfl
  rw [e000, e001, e010, e011, e100, e101, e110, e111]
  generalize pv (Real.pi / 4) 1 = w at h1 h2 ⊢
  generalize pv (-(Real.pi / 4)) 1 = d at h1 h3 ⊢
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (w * d + 1) * h1
  · linear_combination h1
  · linear_combination h1
  · linear_combination h1
  · linear_combination h1
  · linear_combination h3
  · linear_combination h2

/-- The two amplitudes after the whole computation, for each value of the controls. -/
lemma amp_table : ∀ p q : Fin 2,
    κ * κ * (mph p q 0 + pv (Real.pi / 4) 1 * mph p q 1) = (if p * q = 0 then 1 else 0) ∧
    κ * κ * (mph p q 0 * (sgn (0 + p + q) * Complex.I) +
        pv (Real.pi / 4) 1 * mph p q 1 * (sgn (1 + p + q) * Complex.I)) =
      (if p * q = 1 then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := mph_table
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have s0 : sgn 0 = 1 := rfl
  have s1 : sgn 1 = -1 := rfl
  have a1 : (0 + 0 + 0 : Fin 2) = 0 := rfl
  have a2 : (1 + 0 + 0 : Fin 2) = 1 := rfl
  have a3 : (0 + 0 + 1 : Fin 2) = 1 := rfl
  have a4 : (1 + 0 + 1 : Fin 2) = 0 := rfl
  have a5 : (0 + 1 + 0 : Fin 2) = 1 := rfl
  have a6 : (1 + 1 + 0 : Fin 2) = 0 := rfl
  have a7 : (0 + 1 + 1 : Fin 2) = 0 := rfl
  have a8 : (1 + 1 + 1 : Fin 2) = 1 := rfl
  simp only [Fin.forall_fin_two]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rw [h1, h2, κ_mul_κ, ite_eq_left (by decide)]
    norm_num
  · rw [h1, h2, a1, a2, s0, s1, κ_mul_κ, ite_eq_right (by decide)]
    ring
  · rw [h3, h4, κ_mul_κ, ite_eq_left (by decide)]
    norm_num
  · rw [h3, h4, a3, a4, s0, s1, κ_mul_κ, ite_eq_right (by decide)]
    ring
  · rw [h5, h6, κ_mul_κ, ite_eq_left (by decide)]
    norm_num
  · rw [h5, h6, a5, a6, s0, s1, κ_mul_κ, ite_eq_right (by decide)]
    ring
  · rw [h7, h8, κ_mul_κ, ite_eq_right (by decide)]
    ring
  · rw [h7, h8, a7, a8, s0, s1, κ_mul_κ, ite_eq_left (by decide)]
    linear_combination (-1 : ℂ) * hI

/-- The whole computation on a basis state with the ancilla in `|0⟩`. -/
lemma act_compute_lab :
    act (gateOp (andCompute W)) (ket (lab W z p q 0)) = ket (lab W z p q (p * q)) := by
  have hAll :
      act (gateOp (andCompute W)) (ket (lab W z p q 0)) =
        (κ * κ * (mph p q 0 + pv (Real.pi / 4) 1 * mph p q 1)) • ket (lab W z p q 0) +
        (κ * κ * (mph p q 0 * (sgn (0 + p + q) * Complex.I) +
          pv (Real.pi / 4) 1 * mph p q 1 * (sgn (1 + p + q) * Complex.I))) •
            ket (lab W z p q 1) := by
    rw [andCompute, andBody_eq, act_app, act_app, act_app, act_tPrep]
    simp only [map_smul, map_add, act_mid, act_HS, smul_add, smul_smul]
    module
  obtain ⟨h0, h1⟩ := amp_table p q
  rw [hAll, h0, h1]
  have hb := bit_eq_zero_or_one (p * q)
  rcases hb with hb | hb
  · rw [hb]
    simp
  · rw [hb]
    simp

/-- The computation on a basis state, with the ideal AND's label. -/
lemma act_compute_ket {y : Qubits n} (hy : y W.a = 0) :
    act (gateOp (andCompute W)) (ket y) = ket (sig W y) := by
  have hl : y = lab W y (y W.x) (y W.y) 0 := by
    rw [← hy]
    exact (lab_self W y).symm
  have hs : sig W y = lab W y (y W.x) (y W.y) (y W.x * y W.y) := by
    have h := update_lab_a W y (y W.x) (y W.y) (y W.a) (y W.x * y W.y)
    rw [lab_self] at h
    rw [sig, hy, zero_add, h]
  rw [hs]
  conv_lhs => rw [hl]
  rw [act_compute_lab]

end

end QCertBench.MBU
