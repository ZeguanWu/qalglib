import QCertBench.LKSPREP.PrepLabels

/-!
# LKSPREP: the steps of the state preparation on labels

On `|lab s y c u⟩`: `X` on the control (`act_xctrl_lab`), the ideal lookup of level `w`
(`act_lookOp_lab`), the rotation of target wire `w` (`act_rot_lab`), the phases (`act_phase_lab`).
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix
open QCertBench.GR QCertBench.CROT QCertBench.FIXEDPOINT

noncomputable section

/-! ## Permutation operators -/

/-- The operator that maps `|y⟩` to `|σ y⟩`. -/
def permOp {N : ℕ} (σ : Qubits N → Qubits N) : Op N :=
  Matrix.of fun x y => if x = σ y then 1 else 0

lemma act_permOp_ket {N : ℕ} (σ : Qubits N → Qubits N) (y : Qubits N) :
    act (permOp σ) (ket y) = ket (σ y) := by
  rw [act_ket]
  ext x
  simp [permOp, ket_apply]

section Steps

variable {n b k e : ℕ} (s : Qubits n) (y : Qubits b) (c : Fin 2) (u : Qubits (2 ^ k * b + e))

/-! ## `X` on the control -/

lemma act_xctrl_lab :
    act (gateOp (xC (ctrlW n b k e))) (ket (lab s y c u)) = ket (lab s y (1 - c) u) := by
  rw [act_xC, lab_ctrl]
  congr 1
  refine eq_lab _ _ _ _ (fun i h => ?_) (fun j => ?_) ?_ (fun j h => ?_) (fun t => ?_)
  · rw [Function.update_of_ne (by simp [Fin.ext_iff, tgtW, ctrlW]; omega), lab_tgt]
  · rw [Function.update_of_ne (by have := j.isLt; simp [Fin.ext_iff, angW, ctrlW]; omega), lab_ang]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by simp [Fin.ext_iff, ancW, ctrlW]; omega), lab_anc]
  · rw [Function.update_of_ne (by simp [Fin.ext_iff, dW, ctrlW, cleanSize]; omega), lab_dW]

/-! ## The ideal lookup -/

/-- The label map of the lookup of level `w` with the words `d`. -/
def lookσ (n b k e w : ℕ) (hw : w ≤ n) (d : ℕ → Qubits b) (z : Qubits (allSize n b k e)) :
    Qubits (allSize n b k e) :=
  if z (ctrlW n b k e) = 1 then (lw n b k e w hw).xorOut (d ((lw n b k e w hw).idx z)) z else z

lemma lookσ_invol (w : ℕ) (hw : w ≤ n) (d : ℕ → Qubits b) (z : Qubits (allSize n b k e)) :
    lookσ n b k e w hw d (lookσ n b k e w hw d z) = z := by
  have hc : ∀ v, (lw n b k e w hw).xorOut v z (ctrlW n b k e) = z (ctrlW n b k e) :=
    fun v => (lw n b k e w hw).xorOut_off _ _ fun j => (lw n b k e w hw).out_ctrl j
  by_cases h : z (ctrlW n b k e) = 1
  · simp only [lookσ, h, ite_true, hc]
    rw [show (lw n b k e w hw).idx ((lw n b k e w hw).xorOut (d ((lw n b k e w hw).idx z)) z) =
      (lw n b k e w hw).idx z from (lw n b k e w hw).idx_xorOut _ _]
    exact (lw n b k e w hw).xorOut_self _ _
  · simp only [lookσ, h, ite_false]

lemma xorOut_lab (w : ℕ) (hw : w ≤ n) (v : Qubits b) :
    (lw n b k e w hw).xorOut v (lab s y c u) = lab s (y + v) c u := by
  set W := lw n b k e w hw
  refine eq_lab _ _ _ _ (fun i h => ?_) (fun j => ?_) ?_ (fun j h => ?_) (fun t => ?_)
  · rw [W.xorOut_off _ _ fun l => by simp [W, lw, Fin.ext_iff, tgtW, angW]; omega, lab_tgt]
  · exact (W.xorOut_out v (lab s y c u) j).trans (by rw [show W.out j = angW n b k e j from rfl,
      lab_ang, Pi.add_apply])
  · rw [W.xorOut_off (t := ctrlW n b k e) _ _ (fun l => W.out_ctrl l), lab_ctrl]
  · rw [W.xorOut_off _ _ fun l => by have := l.isLt; simp [W, lw, Fin.ext_iff, ancW, angW]; omega,
      lab_anc]
  · rw [W.xorOut_off _ _ fun l => by simp [W, lw, Fin.ext_iff, dW, angW, cleanSize]; omega, lab_dW]

/-- **The ideal lookup on a label with the control on**: the word of the value of the first `w`
target wires is added to the angle register. -/
lemma act_lookOp_lab (w : ℕ) (hw : w ≤ n) (d : ℕ → Qubits b) :
    act (permOp (lookσ n b k e w hw d)) (ket (lab s y 1 u)) =
      ket (lab s (y + d (toNat fun j : Fin w => s ⟨j, by omega⟩)) 1 u) := by
  rw [act_permOp_ket]
  congr 1
  simp only [lookσ, lab_ctrl, ite_true]
  rw [lw_idx]
  simp only [lab_tgt]
  exact xorOut_lab s y 1 u w hw _

/-! ## The rotation of one target wire -/

lemma val_rotW (w : ℕ) (hw : w < n) (j : Fin (b + 1)) :
    (rotW n b k e w hw j : ℕ) = if (j : ℕ) < b then n + j else w := by
  show ((if h : (j : ℕ) < b then (⟨n + j, _⟩ : Fin (allSize n b k e)) else ⟨w, _⟩ :
    Fin (allSize n b k e)) : ℕ) = _
  split_ifs <;> rfl

lemma rotW_last (w : ℕ) (hw : w < n) : rotW n b k e w hw (Fin.last b) = tgtW n b k e w hw :=
  Fin.ext (by rw [val_rotW]; simp [tgtW])

lemma rotW_castSucc (w : ℕ) (hw : w < n) (j : Fin b) :
    rotW n b k e w hw j.castSucc = angW n b k e j :=
  Fin.ext (by rw [val_rotW]; simp [angW])

lemma lab_comp_rotW (w : ℕ) (hw : w < n) (hs : s ⟨w, hw⟩ = 0) :
    lab s y c u ∘ rotW n b k e w hw = push y 0 := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Function.comp_apply, rotW_last, lab_tgt, hs]
    exact (push_apply_last y 0).symm
  · rw [Function.comp_apply, rotW_castSucc, lab_ang]
    exact (Fin.append_left y ![0] j).symm

lemma fill_rotW_lab (w : ℕ) (hw : w < n) (c' : Fin 2) :
    fill (rotW n b k e w hw) (push y c') (lab s y c u) =
      lab (Function.update s ⟨w, hw⟩ c') y c u := by
  have hoff : ∀ t : Fin (allSize n b k e), (t : ℕ) ≠ w → ¬ (n ≤ (t : ℕ) ∧ (t : ℕ) < n + b) →
      OffS (rotW n b k e w hw) t := by
    intro t h1 h2 j hj
    have := congrArg Fin.val hj
    rw [val_rotW] at this
    split_ifs at this <;> omega
  refine eq_lab _ _ _ _ (fun i h => ?_) (fun j => ?_) ?_ (fun j h => ?_) (fun t => ?_)
  · by_cases hiw : i = w
    · subst hiw
      rw [← rotW_last, fill_on, Function.update_self]
      exact push_apply_last y c'
    · rw [fill_off (hoff _ (by simpa [tgtW] using hiw) (by simp [tgtW]; omega)), lab_tgt,
        Function.update_of_ne (by simpa [Fin.ext_iff] using hiw)]
  · rw [← rotW_castSucc w hw j, fill_on]
    exact Fin.append_left y ![c'] j
  · rw [fill_off (hoff _ (by simp [ctrlW]; omega) (by simp [ctrlW])), lab_ctrl]
  · rw [fill_off (hoff _ (by simp [ancW]; omega) (by simp [ancW]; omega)), lab_anc]
  · rw [fill_off (hoff _ (by simp [dW, cleanSize]; omega) (by simp [dW, cleanSize]; omega)), lab_dW]

/-- **The rotation of target wire `w`** (§3: "`b` single-qubit rotations each controlled by a bit of
`θ_y`"; CROT's `rotCircuit π b`) on a label whose wire `w` is `0`. -/
lemma act_rot_lab (w : ℕ) (hw : w < n) (hs : s ⟨w, hw⟩ = 0) :
    act (gateOp ((rotCircuit Real.pi b).mapWires (rotW n b k e w hw))) (ket (lab s y c u)) =
      (Real.cos (Real.pi * fracVal y) : ℂ) • ket (lab s y c u) +
        (Real.sin (Real.pi * fracVal y) : ℂ) • ket (lab (Function.update s ⟨w, hw⟩ 1) y c u) := by
  have hrot : act (Circuit.eval (fun _ g => g.mat) (rotCircuit Real.pi b))
      (ket (lab s y c u ∘ rotW n b k e w hw)) =
      (Real.cos (Real.pi * fracVal y) : ℂ) • ket (push y 0) +
        (Real.sin (Real.pi * fracVal y) : ℂ) • ket (push y 1) := by
    have h4 := (controlled_rotation Real.pi b).2.2.2.2 y
    rw [tensor_ket] at h4
    rw [lab_comp_rotW s y c u w hw hs]
    exact h4.trans (rotState_eq _ y)
  rw [gateOp, AE.eval_mapWires, GR.act_embed_two _ hrot, fill_rotW_lab, fill_rotW_lab]
  congr 2
  rw [← hs, Function.update_eq_self]

/-! ## The phases -/

lemma act_phaseList (l : List (Fin b)) (z : Qubits (allSize n b k e)) :
    act (gateOp (l.flatMap fun j : Fin b => oneC (Gate.R ((j : ℕ) + 1)) (angW n b k e j))) (ket z) =
      (l.map fun j : Fin b => pv (2 * Real.pi / 2 ^ ((j : ℕ) + 1)) (z (angW n b k e j))).prod •
        ket z := by
  induction l with
  | nil => simp [act_one]
  | cons j l ih =>
    rw [List.flatMap_cons, act_app, show oneC (Gate.R ((j : ℕ) + 1)) (angW n b k e j) =
      oneC (Gate.phase (2 * Real.pi / 2 ^ ((j : ℕ) + 1))) (angW n b k e j) from rfl,
      act_phase_wire, map_smul, ih, smul_smul, List.map_cons, List.prod_cons, mul_comm]

lemma phase_prod (y : Qubits b) :
    ((List.finRange b).map fun j : Fin b => pv (2 * Real.pi / 2 ^ ((j : ℕ) + 1)) (y j)).prod =
      Complex.exp (2 * Real.pi * (fracVal y : ℂ) * Complex.I) := by
  rw [← Fin.prod_univ_def (fun j : Fin b => pv (2 * Real.pi / 2 ^ ((j : ℕ) + 1)) (y j))]
  have hpv : ∀ (θ : ℝ) (c : Fin 2), pv θ c = Complex.exp (((θ * ((c : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro θ c
    rcases bit_cases c with rfl | rfl <;> simp [pv]
  simp only [hpv]
  rw [← Complex.exp_sum, fracVal_eq_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The phases** on a label: `e^{2πi 0.y}`. -/
lemma act_phase_lab :
    act (gateOp (phaseC n b k e)) (ket (lab s y c u)) =
      Complex.exp (2 * Real.pi * (fracVal y : ℂ) * Complex.I) • ket (lab s y c u) := by
  rw [phaseC, act_phaseList]
  simp only [lab_ang]
  rw [phase_prod]

end Steps

end

end QCertBench.LKSPREP
