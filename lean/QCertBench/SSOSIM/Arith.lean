import QCertBench.SSOORACLE.Statement
import QCertBench.MCGATE.Main

/-!
# SSOSIM: the arithmetic hypothesis `IsArith` of SSOORACLE has a witness for every `s ∈ [0, 1]`

SSOORACLE's `ControlledSelect` assumes arithmetic circuits `M_x`, `M_y` (`IsArith`). Its Sanity gives a
witness at `s = 1` only. This file gives one for every `s ∈ [0, 1]`, with the one-qubit value code
`bitCode` (label `z` has value `z 0 ∈ {0, 1}`, every label valid):

* for each of the 8 labels `c = |β⟩|τ⟩|z⟩` the gates of a one-qubit unitary `R_c`, each controlled on
  `|c⟩` by MCGATE's `mcCircOn 3 c g` (three controls, the target, two clean work wires), concatenated
  (`ctrlCirc3`); by MCGATE's claim (2) and `cleanImpl_append` the circuit implements the product of the
  `mctrlOn c g` (`clean_ctrlCirc3`), which acts on `|c⟩|u⟩` as `|c⟩ R_c|u⟩` (`act_ctrlOp`);
* `R_c = R_y(θ_A)` for `β = τ = 0`, `X R_φ R_y(θ_B)` for `β = τ = 1` (`φ = −π/2` for `M_x`, `+π/2`
  for `M_y`), `R_y(π)` for `β ≠ τ`, `z = 0`, and `R_y(θ_B)` for `β ≠ τ`, `z = 1`, with
  `cos(θ_A/2) = √(1 − s)`, `sin(θ_A/2) = √s`, `cos(θ_B/2) = √s`, `sin(θ_B/2) = √(1 − s)`;
* at most `12 · 71 ≤ 1000` gates, all on at most two qubits.

Main results: `isArith_X`, `isArith_Y`.
-/

namespace QCertBench.SSOSIM.Arith

open Matrix QCertBench.CIRCUIT
open QCertBench.SSOORACLE (IsArith entryS mIn gY)
open QCertBench.SSOLCU (csqrt gX)
open scoped Kronecker

noncomputable section

/-! ## The value code -/

/-- The one-qubit value code: label `z` has value `(z 0 : ℂ)` (0 or 1), every label valid, `zero = 0`. -/
def bitCode : Sparse.ValueCode 1 where
  dec := fun z => ((z 0 : ℕ) : ℂ)
  Valid := fun _ => True
  zero := 0
  valid_zero := trivial
  dec_zero := by simp
  inj := fun c c' _ _ h => by
    have h' : ((c 0 : ℕ) : ℂ) = ((c' 0 : ℕ) : ℂ) := h
    rw [qubits1_eq c, qubits1_eq c', Fin.ext (Nat.cast_inj.mp h')]
  conj_closed := fun c _ => ⟨c, trivial, by simp⟩

lemma dec_vec0 : bitCode.dec ![0] = 0 := by
  simp [bitCode]

lemma dec_vec1 : bitCode.dec ![1] = 1 := by
  simp [bitCode]

/-! ## Multi-controlled gates acting on `|c⟩ ⊗ φ` -/

/-- `U` controlled on `|b⟩` acting on `|p⟩ ⊗ φ`. -/
lemma act_mctrlOn_tensor {k m : ℕ} (b p : Qubits k) (U : Op m) (φ : State m) :
    act (MCGATE.mctrlOn b U) (tensor (ket p) φ) = tensor (ket p) (if p = b then act U φ else φ) := by
  have hsplit : MCGATE.mctrlOn b U =
      reindex (Fin.appendEquiv k m) (Fin.appendEquiv k m) ((1 - proj b) ⊗ₖ (1 : Op m)) +
        reindex (Fin.appendEquiv k m) (Fin.appendEquiv k m) (proj b ⊗ₖ U) := by
    ext i j
    rfl
  rw [hsplit, act_add, _root_.add_apply, act_reindex_kronecker,
    act_reindex_kronecker, MCGATE.act_sub', _root_.sub_apply, act_proj_ket]
  simp only [act_one, one_apply_eq_self]
  split_ifs with h
  · rw [sub_self, tensor_zero_left, zero_add]
  · rw [sub_zero, tensor_zero_left, add_zero]

/-- The circuit of a list of one-qubit gates, each controlled on a label of three qubits by MCGATE's
`mcCircOn 3` (controls on wires `0, 1, 2`, target wire `3`, clean work wires `4, 5`), in order. -/
def ctrlCirc3 : List (Qubits 3 × Gate 1) → Circuit Gate ((3 + 1) + (3 - 1))
  | [] => []
  | q :: L => MCGATE.mcCircOn 3 q.1 q.2 ++ ctrlCirc3 L

/-- The operator implemented by `ctrlCirc3`: the product of the controlled gates, the first one acting first. -/
def ctrlOp : List (Qubits 3 × Gate 1) → Op (3 + 1)
  | [] => 1
  | q :: L => ctrlOp L * MCGATE.mctrlOn q.1 q.2.mat

/-- The product of the gates of the list controlled on the label `c` (first one acting first). -/
def locOp (c : Qubits 3) : List (Qubits 3 × Gate 1) → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | q :: L => locOp c L * (if c = q.1 then MCGATE.m2 q.2 else 1)

lemma clean_ctrlCirc3 : ∀ L, MCGATE.CleanImpl MCGATE.gateI (ctrlCirc3 L) (ctrlOp L)
  | [] => MCGATE.cleanImpl_nil' MCGATE.gateI
  | q :: L => by
    rw [ctrlCirc3, ctrlOp]
    exact MCGATE.cleanImpl_append MCGATE.gateI
      ((MCGATE.multiControlled_claim 3 q.2).2.2.2 q.1).1 (clean_ctrlCirc3 L)

lemma twoQubit_ctrlCirc3 : ∀ L, MCGATE.TwoQubit (ctrlCirc3 L)
  | [] => MCGATE.twoQubit_nil
  | q :: L => by
    rw [ctrlCirc3]
    exact MCGATE.twoQubit_append.2
      ⟨((MCGATE.multiControlled_claim 3 q.2).2.2.2 q.1).2.2, twoQubit_ctrlCirc3 L⟩

lemma size_ctrlCirc3 : ∀ L, Circuit.size (ctrlCirc3 L) ≤ 71 * L.length
  | [] => by simp [ctrlCirc3, Circuit.size]
  | q :: L => by
    rw [ctrlCirc3, MCGATE.size_append, List.length_cons]
    have h1 := ((MCGATE.multiControlled_claim 3 q.2).2.2.2 q.1).2.1
    have h2 := size_ctrlCirc3 L
    omega

lemma act_ctrlOp (c : Qubits 3) (L : List (Qubits 3 × Gate 1)) (φ : State 1) :
    act (ctrlOp L) (tensor (ket c) φ) = tensor (ket c) (act (op1 (locOp c L)) φ) := by
  induction L generalizing φ with
  | nil =>
    rw [ctrlOp, locOp, op1_one]
    simp only [act_one, one_apply_eq_self]
  | cons q L ih =>
    rw [ctrlOp, locOp, AA.act_mul_apply, act_mctrlOn_tensor, ih, op1_mul, AA.act_mul_apply]
    split_ifs with h
    · rw [MCGATE.op1_m2]
    · rw [op1_one]
      simp only [act_one, one_apply_eq_self]

/-- On `|c⟩|u⟩|0 0⟩` the circuit acts as `|c⟩ R_c|u⟩|0 0⟩`. -/
lemma act_circ (L : List (Qubits 3 × Gate 1)) (c : Qubits 3) (u : Fin 2) :
    act (Circuit.eval MCGATE.gateI (ctrlCirc3 L))
        (tensor (tensor (ket c) (ket ![u])) (ket (0 : Qubits (3 - 1)))) =
      tensor (tensor (ket c) (act (op1 (locOp c L)) (ket ![u]))) (ket 0) := by
  rw [clean_ctrlCirc3 L (tensor (ket c) (ket ![u])), act_ctrlOp]

/-! ## Unitarity -/

lemma m2_mem (g : Gate 1) : MCGATE.m2 g ∈ unitaryGroup (Fin 2) ℂ := by
  have h := (gate_mat_mem_unitaryGroup_and_adjoint g).1
  rw [← MCGATE.op1_m2 g, mem_unitaryGroup_iff, star_eq_conjTranspose, ← op1_conjTranspose,
    ← op1_mul, ← op1_one] at h
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext a b
  exact congrFun (congrFun h ![a]) ![b]

lemma locOp_mem (c : Qubits 3) : ∀ L, locOp c L ∈ unitaryGroup (Fin 2) ℂ
  | [] => one_mem _
  | q :: L => by
    rw [locOp]
    refine mul_mem (locOp_mem c L) ?_
    split_ifs
    · exact m2_mem _
    · exact one_mem _

/-! ## The gates -/

/-- `θ_A = 2 arccos √(1 − s)`. -/
def thA (s : ℝ) : ℝ := 2 * Real.arccos (Real.sqrt (1 - s))

/-- `θ_B = 2 arccos √s`. -/
def thB (s : ℝ) : ℝ := 2 * Real.arccos (Real.sqrt s)

/-- The control label `|β⟩|τ⟩|v⟩`. -/
def lab (β τ v : Fin 2) : Qubits 3 := mIn β τ ![v]

lemma lab_apply0 (β τ v : Fin 2) : lab β τ v 0 = β := rfl

lemma lab_apply1 (β τ v : Fin 2) : lab β τ v 1 = τ := rfl

lemma lab_apply2 (β τ v : Fin 2) : lab β τ v 2 = v := rfl

lemma lab_eq (β τ v β' τ' v' : Fin 2) :
    lab β τ v = lab β' τ' v' ↔ β = β' ∧ τ = τ' ∧ v = v' := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    rw [lab_apply0, lab_apply0] at h0
    rw [lab_apply1, lab_apply1] at h1
    rw [lab_apply2, lab_apply2] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The controlled gates: `R_y(θ_A)` on `|00z⟩`; `R_y(θ_B)`, `R_φ`, `X` on `|11z⟩`; `R_y(π)` on `|010⟩`,
`|100⟩`; `R_y(θ_B)` on `|011⟩`, `|101⟩`. -/
def gateList (φ s : ℝ) : List (Qubits 3 × Gate 1) :=
  [(lab 0 0 0, Gate.Ry (thA s)), (lab 0 0 1, Gate.Ry (thA s)),
    (lab 1 1 0, Gate.Ry (thB s)), (lab 1 1 0, Gate.phase φ), (lab 1 1 0, Gate.X),
    (lab 1 1 1, Gate.Ry (thB s)), (lab 1 1 1, Gate.phase φ), (lab 1 1 1, Gate.X),
    (lab 0 1 0, Gate.Ry Real.pi), (lab 1 0 0, Gate.Ry Real.pi),
    (lab 0 1 1, Gate.Ry (thB s)), (lab 1 0 1, Gate.Ry (thB s))]

lemma length_gateList (φ s : ℝ) : (gateList φ s).length = 12 := rfl

lemma m2_Ry (θ : ℝ) : MCGATE.m2 (Gate.Ry θ) = ryMat θ := by
  ext a b
  rfl

lemma m2_phase (φ : ℝ) : MCGATE.m2 (Gate.phase φ) = phaseMat φ := by
  ext a b
  rfl

lemma m2_X : MCGATE.m2 Gate.X = pauliXMat := by
  ext a b
  rfl

lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma locOp_00 (φ s : ℝ) (v : Fin 2) : locOp (lab 0 0 v) (gateList φ s) = ryMat (thA s) := by
  rcases fin2_cases v with rfl | rfl <;> simp [locOp, gateList, lab_eq, m2_Ry]

lemma locOp_11 (φ s : ℝ) (v : Fin 2) :
    locOp (lab 1 1 v) (gateList φ s) = pauliXMat * phaseMat φ * ryMat (thB s) := by
  rcases fin2_cases v with rfl | rfl <;> simp [locOp, gateList, lab_eq, m2_Ry, m2_phase, m2_X]

lemma locOp_010 (φ s : ℝ) : locOp (lab 0 1 0) (gateList φ s) = ryMat Real.pi := by
  simp [locOp, gateList, lab_eq, m2_Ry]

lemma locOp_100 (φ s : ℝ) : locOp (lab 1 0 0) (gateList φ s) = ryMat Real.pi := by
  simp [locOp, gateList, lab_eq, m2_Ry]

lemma locOp_011 (φ s : ℝ) : locOp (lab 0 1 1) (gateList φ s) = ryMat (thB s) := by
  simp [locOp, gateList, lab_eq, m2_Ry]

lemma locOp_101 (φ s : ℝ) : locOp (lab 1 0 1) (gateList φ s) = ryMat (thB s) := by
  simp [locOp, gateList, lab_eq, m2_Ry]

/-! ## Matrix entries and angles -/

lemma ry00 (θ : ℝ) : ryMat θ 0 0 = (Real.cos (θ / 2) : ℂ) := by
  simp [ryMat]

lemma ry10 (θ : ℝ) : ryMat θ 1 0 = (Real.sin (θ / 2) : ℂ) := by
  simp [ryMat]

lemma xpr00 (φ θ : ℝ) :
    (pauliXMat * phaseMat φ * ryMat θ) 0 0 = Complex.exp (φ * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, pauliXMat, phaseMat, ryMat]

lemma xpr10 (φ θ : ℝ) : (pauliXMat * phaseMat φ * ryMat θ) 1 0 = (Real.cos (θ / 2) : ℂ) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, pauliXMat, phaseMat, ryMat]

lemma cos_thA {s : ℝ} (h0 : 0 ≤ s) : Real.cos (thA s / 2) = Real.sqrt (1 - s) := by
  rw [show thA s / 2 = Real.arccos (Real.sqrt (1 - s)) by unfold thA; ring,
    Real.cos_arccos (by linarith [Real.sqrt_nonneg (1 - s)]) (Real.sqrt_le_one.mpr (by linarith))]

lemma sin_thA {s : ℝ} (h1 : s ≤ 1) : Real.sin (thA s / 2) = Real.sqrt s := by
  rw [show thA s / 2 = Real.arccos (Real.sqrt (1 - s)) by unfold thA; ring, Real.sin_arccos,
    Real.sq_sqrt (by linarith), show (1 : ℝ) - (1 - s) = s by ring]

lemma cos_thB {s : ℝ} (h1 : s ≤ 1) : Real.cos (thB s / 2) = Real.sqrt s := by
  rw [show thB s / 2 = Real.arccos (Real.sqrt s) by unfold thB; ring,
    Real.cos_arccos (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr h1)]

lemma sin_thB {s : ℝ} (h0 : 0 ≤ s) : Real.sin (thB s / 2) = Real.sqrt (1 - s) := by
  rw [show thB s / 2 = Real.arccos (Real.sqrt s) by unfold thB; ring, Real.sin_arccos,
    Real.sq_sqrt h0]

/-! ## The stored values `entryS` -/

lemma entryS_00 (s : ℝ) (x : ℂ) : entryS s 0 0 x = ((1 - s : ℝ) : ℂ) := by
  rw [entryS, ite_eq_left rfl]
  show (-1 : ℂ) ^ (0 : ℕ) * _ = _
  rw [pow_zero, one_mul]

lemma entryS_11 (s : ℝ) (x : ℂ) : entryS s 1 1 x = -((1 - s : ℝ) : ℂ) := by
  rw [entryS, ite_eq_left rfl]
  show (-1 : ℂ) ^ (1 : ℕ) * _ = _
  rw [pow_one, neg_one_mul]

lemma entryS_01 (s : ℝ) (x : ℂ) : entryS s 0 1 x = (s : ℂ) * x := by
  rw [entryS, ite_eq_right (by decide)]

lemma entryS_10 (s : ℝ) (x : ℂ) : entryS s 1 0 x = (s : ℂ) * x := by
  rw [entryS, ite_eq_right (by decide)]

/-! ## The principal root on the real line -/

lemma cpow_half_ofReal {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  norm_num

lemma csqrt_ofReal {r : ℝ} (hr : 0 ≤ r) : csqrt (r : ℂ) = (Real.sqrt r : ℂ) :=
  cpow_half_ofReal hr

/-- `√(−r) = i√r` for `r ≥ 0` (the principal root). -/
lemma csqrt_neg_ofReal {r : ℝ} (hr : 0 ≤ r) : csqrt (-(r : ℂ)) = Complex.I * (Real.sqrt r : ℂ) := by
  have h := Complex.ofReal_cpow_of_nonpos (x := -r) (by linarith) (1 / 2 : ℂ)
  rw [Complex.ofReal_neg, neg_neg, cpow_half_ofReal hr,
    show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I] at h
  rw [csqrt, h, mul_comm]

lemma csqrt_zero' : csqrt 0 = 0 := by
  unfold csqrt
  exact Complex.zero_cpow (by norm_num)

lemma gX_ofReal {r : ℝ} (hr : 0 ≤ r) : gX (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [gX, csqrt_ofReal hr, Complex.star_def, Complex.conj_ofReal]

lemma gX_neg_ofReal {r : ℝ} (hr : 0 ≤ r) : gX (-(r : ℂ)) = -Complex.I * (Real.sqrt r : ℂ) := by
  rw [gX, csqrt_neg_ofReal hr, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]

lemma gY_ofReal {r : ℝ} (hr : 0 ≤ r) : gY (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [gY, Complex.star_def, Complex.conj_ofReal, csqrt_ofReal hr]

lemma gY_neg_ofReal {r : ℝ} (hr : 0 ≤ r) : gY (-(r : ℂ)) = Complex.I * (Real.sqrt r : ℂ) := by
  rw [gY, Complex.star_def, map_neg, Complex.conj_ofReal, csqrt_neg_ofReal hr]

/-! ## The witness, for any amplitude map with the right values -/

/-- A gate bound valid for both circuits (`12 · 71 = 852` gates). -/
def arithCM : ℕ := 1000

/-- The number of work wires of the witness circuits. -/
def arithW : ℕ := 2

lemma norm_one_sub {s : ℝ} (h1 : s ≤ 1) : ‖((1 - s : ℝ) : ℂ)‖ = 1 - s := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

lemma norm_ofReal' {s : ℝ} (h0 : 0 ≤ s) : ‖(s : ℂ)‖ = s := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]

/-- **The witness** for an amplitude map `g` with `g(1 − s) = √(1 − s)`, `g(−(1 − s)) = e^{iφ}√(1 − s)`,
`g(0) = 0`, `g(s) = √s`. -/
theorem isArith_gen (φ s : ℝ) (g : ℂ → ℂ) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hg1 : g ((1 - s : ℝ) : ℂ) = (Real.sqrt (1 - s) : ℂ))
    (hg2 : g (-((1 - s : ℝ) : ℂ)) = Complex.exp (φ * Complex.I) * (Real.sqrt (1 - s) : ℂ))
    (hg3 : g 0 = 0) (hg4 : g (s : ℂ) = (Real.sqrt s : ℂ)) :
    IsArith bitCode s g arithCM (ctrlCirc3 (gateList φ s)) := by
  refine ⟨twoQubit_ctrlCirc3 _, le_trans (size_ctrlCirc3 _) ?_, fun β τ z _ => ?_⟩
  · rw [length_gateList]
    unfold arithCM
    norm_num
  obtain ⟨v, rfl⟩ : ∃ v, z = ![v] := ⟨z 0, qubits1_eq z⟩
  refine ⟨locOp (lab β τ v) (gateList φ s), locOp_mem _ _, ?_, ?_, fun u => act_circ _ (lab β τ v) u⟩
  · rcases fin2_cases β with rfl | rfl <;> rcases fin2_cases τ with rfl | rfl
    · rw [locOp_00, entryS_00, hg1, ry00, cos_thA h0]
    · rw [entryS_01]
      rcases fin2_cases v with rfl | rfl
      · rw [locOp_010, dec_vec0, mul_zero, hg3, ry00, Real.cos_pi_div_two, Complex.ofReal_zero]
      · rw [locOp_011, dec_vec1, mul_one, hg4, ry00, cos_thB h1]
    · rw [entryS_10]
      rcases fin2_cases v with rfl | rfl
      · rw [locOp_100, dec_vec0, mul_zero, hg3, ry00, Real.cos_pi_div_two, Complex.ofReal_zero]
      · rw [locOp_101, dec_vec1, mul_one, hg4, ry00, cos_thB h1]
    · rw [locOp_11, entryS_11, hg2, xpr00, sin_thB h0]
  · rcases fin2_cases β with rfl | rfl <;> rcases fin2_cases τ with rfl | rfl
    · rw [locOp_00, entryS_00, ry10, sin_thA h1, norm_one_sub h1,
        show (1 : ℝ) - (1 - s) = s by ring]
    · rw [entryS_01]
      rcases fin2_cases v with rfl | rfl
      · rw [locOp_010, dec_vec0, mul_zero, ry10, Real.sin_pi_div_two, norm_zero, sub_zero,
          Real.sqrt_one]
      · rw [locOp_011, dec_vec1, mul_one, ry10, sin_thB h0, norm_ofReal' h0]
    · rw [entryS_10]
      rcases fin2_cases v with rfl | rfl
      · rw [locOp_100, dec_vec0, mul_zero, ry10, Real.sin_pi_div_two, norm_zero, sub_zero,
          Real.sqrt_one]
      · rw [locOp_101, dec_vec1, mul_one, ry10, sin_thB h0, norm_ofReal' h0]
    · rw [locOp_11, entryS_11, xpr10, cos_thB h1, norm_neg, norm_one_sub h1,
        show (1 : ℝ) - (1 - s) = s by ring]

/-! ## `M_x` and `M_y` -/

/-- `M_x` (`g = gX`): the phase `R_{−π/2}` gives `−i√(1 − s)` on `|11z⟩`. -/
def arithCircX (s : ℝ) : Circuit Gate (((1 + 1 + 1) + 1) + arithW) :=
  ctrlCirc3 (gateList (-(Real.pi / 2)) s)

/-- `M_y` (`g = gY`): the phase `R_{π/2}` gives `i√(1 − s)` on `|11z⟩`. -/
def arithCircY (s : ℝ) : Circuit Gate (((1 + 1 + 1) + 1) + arithW) :=
  ctrlCirc3 (gateList (Real.pi / 2) s)

lemma exp_neg_half_pi : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_neg_pi_div_two_mul_I]

lemma exp_half_pi : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- **`M_x` is a genuine arithmetic step** for every `s ∈ [0, 1]`. -/
theorem isArith_X {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    SSOORACLE.IsArith bitCode s SSOLCU.gX arithCM (arithCircX s) :=
  isArith_gen (-(Real.pi / 2)) s gX h0 h1 (gX_ofReal (by linarith))
    (by rw [gX_neg_ofReal (by linarith), exp_neg_half_pi])
    (by rw [gX, csqrt_zero', star_zero]) (gX_ofReal h0)

/-- **`M_y` is a genuine arithmetic step** for every `s ∈ [0, 1]`. -/
theorem isArith_Y {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    SSOORACLE.IsArith bitCode s SSOORACLE.gY arithCM (arithCircY s) :=
  isArith_gen (Real.pi / 2) s gY h0 h1 (gY_ofReal (by linarith))
    (by rw [gY_neg_ofReal (by linarith), exp_half_pi])
    (by rw [gY, star_zero, csqrt_zero']) (gY_ofReal h0)

end

end QCertBench.SSOSIM.Arith
