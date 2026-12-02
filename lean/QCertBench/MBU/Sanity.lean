import QCertBench.MBU.Main

/-!
# MBU: the hypotheses can hold together

For every `n ≥ 3` the wires exist, and the hypotheses `AncillaZero` and `AndHolds` hold of a unit
vector with a real superposition entangled with an environment wire (written before the freeze).
For every `n` and every `W : AndWires n`, the all-zero basis vector satisfies them
(`zero_hypotheses`, added after the review, note N2).

After the proof, a concrete AND on that entangled state:

* compute gives `ψ4`, and both outcomes give the stated states with probability `1/2`;
* dropping the `CZ` gives a wrong state, on an outcome of probability `1/2`, so the correction is
  not vacuous (`no_correction_wrong`);
* the hypothesis `AndHolds` is needed (`andHolds_needed`);
* `isClifford` rejects `T`, so a T-count of zero with all gates Clifford says something.
-/

namespace QCertBench.MBU

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH

noncomputable section

/-- Wires exist for every `n ≥ 3`, the only range where three distinct wires exist. -/
def wires3 (m : ℕ) : AndWires (m + 3) where
  x := ⟨0, by omega⟩
  y := ⟨1, by omega⟩
  a := ⟨2, by omega⟩
  hxy := by simp
  hxa := by simp
  hya := by simp

/-- For every `n` and all wires, the all-zero basis vector is a unit vector with both hypotheses:
the state witness for the whole parameter range (Figure 3 allows `x = y = 0`). -/
lemma zero_hypotheses {n : ℕ} (W : AndWires n) :
    ‖(ket (fun _ => 0) : State n)‖ = 1 ∧ AncillaZero W.a (ket (fun _ => 0) : State n) ∧
      AndHolds W (ket (fun _ => 0) : State n) := by
  refine ⟨norm_ket _, fun z hz => ?_, fun z hz => ?_⟩
  · have h : z ≠ fun _ => 0 := by
      rintro rfl
      exact hz rfl
    simp [ket_apply, h]
  · have h : z ≠ fun _ => 0 := by
      rintro rfl
      exact hz (by simp)
    simp [ket_apply, h]

/-- Four wires: `x`, `y`, the ancilla `a`, and an environment wire. -/
def W4 : AndWires 4 := wires3 1

/-- `|0, 0, 0, 0⟩`. -/
def z0 : Qubits 4 := ![0, 0, 0, 0]

/-- `|1, 1, 0, 1⟩`. -/
def z1 : Qubits 4 := ![1, 1, 0, 1]

/-- `|1, 1, 1, 1⟩`. -/
def z2 : Qubits 4 := ![1, 1, 1, 1]

/-- `(|0,0,0,0⟩ + |1,1,0,1⟩)/√2`: the controls in a superposition, entangled with the environment
wire, the ancilla in `|0⟩`. -/
def φ4 : State 4 := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket z0 + ket z1)

/-- `(|0,0,0,0⟩ + |1,1,1,1⟩)/√2`: the same with the ancilla holding `xy`. -/
def ψ4 : State 4 := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket z0 + ket z2)

lemma norm_superposition {u v : Qubits 4} (huv : u ≠ v) :
    ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket u + ket v : State 4)‖ = 1 := by
  have horth : inner ℂ (ket u : State 4) (ket v) = 0 := by
    rw [show (ket u : State 4) = EuclideanSpace.single u 1 from rfl,
      EuclideanSpace.inner_single_left, ket_apply, ite_eq_right huv]
    simp
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [norm_ket, norm_ket] at h
  have h2 : ‖(ket u + ket v : State 4)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_mul_self (norm_nonneg (ket u + ket v : State 4)), h]
    norm_num
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [norm_smul, h2, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ hs]

lemma φ4_norm : ‖φ4‖ = 1 :=
  norm_superposition (by decide)

lemma ψ4_norm : ‖ψ4‖ = 1 :=
  norm_superposition (by decide)

/-- The hypothesis of the compute and round-trip claims holds of `φ4`. -/
lemma φ4_ancillaZero : AncillaZero W4.a φ4 := by
  intro z hz
  have h1 : z ≠ z0 := by
    rintro rfl
    exact hz rfl
  have h2 : z ≠ z1 := by
    rintro rfl
    exact hz rfl
  simp [φ4, ket_apply, h1, h2]

/-- The hypothesis of the uncompute claim holds of `ψ4`. -/
lemma ψ4_andHolds : AndHolds W4 ψ4 := by
  intro z hz
  have h1 : z ≠ z0 := by
    rintro rfl
    exact hz (by decide)
  have h2 : z ≠ z2 := by
    rintro rfl
    exact hz (by decide)
  simp [ψ4, ket_apply, h1, h2]

/-! ## A concrete AND -/

lemma sig_z0 : sig W4 z0 = z0 := by decide
lemma sig_z1 : sig W4 z1 = z2 := by decide
lemma sig_z2 : sig W4 z2 = z1 := by decide

/-- `|0, 0, 1, 0⟩`: `z0` with the measured wire reading `1`. -/
def z3 : Qubits 4 := ![0, 0, 1, 0]

/-- The ideal AND takes `φ4` to `ψ4`. -/
lemma andOp_φ4 : act (andOp W4) φ4 = ψ4 := by
  rw [φ4, map_smul, map_add, act_andOp_ket, act_andOp_ket, sig_z0, sig_z1]
  rfl

/-- The ideal AND takes `ψ4` back to `φ4`. -/
lemma andOp_ψ4 : act (andOp W4) ψ4 = φ4 := by
  rw [← andOp_φ4, act_andOp_andOp]

/-- The printed computation takes the entangled `φ4` to `ψ4`, with the wire `a` holding `xy`. -/
example : act (gateOp (andCompute W4)) φ4 = ψ4 := by
  rw [act_andCompute W4 φ4_ancillaZero, andOp_φ4]

/-- Outcome `0` of the concrete uncomputation returns `φ4`. -/
example : (andUncompute W4).outcomeProb ψ4 0 = 1 / 2 ∧ (andUncompute W4).output ψ4 0 = φ4 := by
  obtain ⟨h0, -, h2, -⟩ := and_uncompute_correct 4 W4 ψ4 ψ4_norm ψ4_andHolds
  rw [andOp_ψ4] at h2
  exact ⟨h0, h2⟩

/-- `X` on the ancilla of `φ4`. -/
lemma xOp_φ4 : act (xOp W4.a) φ4 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket z3 + ket z2 : State 4) := by
  rw [φ4, map_smul, map_add, xOp, act_X_wire, act_X_wire]
  congr 3 <;> decide

/-- Outcome `1` of the concrete uncomputation, with the correction. -/
lemma output_one_ψ4 :
    (andUncompute W4).outcomeProb ψ4 1 = 1 / 2 ∧
    (andUncompute W4).output ψ4 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket z3 + ket z2 : State 4) := by
  obtain ⟨-, h1, -, h3⟩ := and_uncompute_correct 4 W4 ψ4 ψ4_norm ψ4_andHolds
  rw [andOp_ψ4, xOp_φ4] at h3
  exact ⟨h1, h3⟩

/-- **The correction is not vacuous.** Without the `CZ`, outcome `1`, which has probability `1/2`,
leaves `(|0,0,1,0⟩ - |1,1,1,1⟩)/√2`: not the corrected state, and not a global phase of it either
(a global phase would keep the relative sign). -/
theorem no_correction_wrong :
    prob (measProj (wire W4.a)) (act (gateOp (oneC Gate.H W4.a)) ψ4) ![1] = 1 / 2 ∧
    post (measProj (wire W4.a)) (act (gateOp (oneC Gate.H W4.a)) ψ4) ![1] =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket z3 - ket z2 : State 4) ∧
    ∀ c : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket z3 - ket z2 : State 4) ≠
      c • (andUncompute W4).output ψ4 1 := by
  have hk := kraus_one W4 ψ4_andHolds
  have hv : ‖act (gateOp (czC W4.x W4.y)) (act (xOp W4.a) (act (andOp W4) ψ4))‖ = 1 := by
    rw [norm_act_unitary (gateOp_mem _), norm_act_unitary (xOp_mem _),
      norm_act_unitary (andOp_mem W4), ψ4_norm]
  have hD : act (gateOp (czC W4.x W4.y)) (act (xOp W4.a) (act (andOp W4) ψ4)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket z3 - ket z2 : State 4) := by
    rw [andOp_ψ4, xOp_φ4, map_smul, map_add, act_czC W4.hxy, act_czC W4.hxy]
    have s3 : sgn (z3 W4.x * z3 W4.y) = 1 := rfl
    have s2 : sgn (z2 W4.x * z2 W4.y) = -1 := rfl
    rw [s3, s2, one_smul, neg_one_smul, sub_eq_add_neg]
  refine ⟨prob_of_kraus hk hv, ?_, fun c hc => ?_⟩
  · rw [post_of_kraus hk hv, hD]
  · rw [output_one_ψ4.2] at hc
    have hne : (z2 : Qubits 4) ≠ z3 := by decide
    have at2 := congrFun (congrArg WithLp.ofLp hc) z2
    have at3 := congrFun (congrArg WithLp.ofLp hc) z3
    have hκ : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := κ_ne
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at at2 at3
    rw [ket_apply, ket_apply, ite_eq_right hne, ite_eq_left rfl] at at2
    rw [ket_apply, ket_apply, ite_eq_left rfl, ite_eq_right hne.symm] at at3
    have h1 : c = 1 := by
      apply mul_right_cancel₀ hκ
      linear_combination -at3
    have h2 : c = -1 := by
      apply mul_right_cancel₀ hκ
      linear_combination -at2
    rw [h1] at h2
    norm_num at h2

/-- **`AndHolds` is needed.** On `|1,1,0,1⟩`, whose ancilla does not hold `xy`, outcome `0` leaves the
input, not `andOp` of it, so the conclusion of `AndUncomputeCorrect` fails there. -/
theorem andHolds_needed :
    (andUncompute W4).output (ket z1) 0 ≠ act (andOp W4) (ket z1) := by
  have hP : measProj (wire W4.a) ![0] (act (gateOp (oneC Gate.H W4.a)) (ket z1)) =
      κ • ket z1 := by
    rw [meas_H_zero]
    congr 2
    decide
  have hout : (andUncompute W4).output (ket z1) 0 = ket z1 := by
    show act (gateOp (if (0 : Fin 2) = 1 then czC W4.x W4.y else []))
      (post (measProj (wire W4.a)) (act (gateOp (oneC Gate.H W4.a)) (ket z1)) ![0]) = _
    rw [ite_eq_right (by decide), post_of_kraus hP (norm_ket _)]
    show act (1 : Op 4) _ = _
    rw [act_one]
    rfl
  rw [hout, act_andOp_ket, sig_z1]
  intro h
  have at1 := congrFun (congrArg WithLp.ofLp h) z1
  have hne : (z1 : Qubits 4) ≠ z2 := by decide
  rw [ket_apply, ket_apply, ite_eq_left rfl, ite_eq_right hne] at at1
  exact one_ne_zero at1

/-- `isClifford` does not accept `T`. -/
example : isClifford T = false := by
  have h := Real.pi_pos
  have h1 : Real.pi / 4 ≠ Real.pi / 2 := by linarith
  have h2 : Real.pi / 4 ≠ -(Real.pi / 2) := by linarith
  have h3 : Real.pi / 4 ≠ Real.pi := by linarith
  simp [isClifford, T, h1, h2, h3]

end

end QCertBench.MBU
