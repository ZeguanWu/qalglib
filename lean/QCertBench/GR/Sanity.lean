import QCertBench.GR.Main

/-!
# GR: non-vacuity and definition checks

Not part of the proof. Written with the statement, before the freeze: the hypotheses of `Run` and
`ExactRun` can hold together, for every size.
* `exists_angleBoxes`: boxes computing any angle registers exist, for all sizes, as permutation
  matrices (they are hypotheses in the statement, so only their existence matters here).
* `dirac`: a distribution for every `n`, including `n = 0` and `n = 1`, with zero entries: the
  regions off the path of the label `0` have no mass, and the angle on them is free
  (`dirac_isGRAngle`). `d' = 0` is allowed.
* `half`: the uniform distribution on one qubit: `θ = π/4`, which a register of `d' = 2` bits holds
  exactly (`half_isGRAngle`).
* `printed_f_negative`: issue GR-1, the printed `f(i)` is negative where the source's words give
  `1/2`.

Added after the proof, since they use it: the outputs on these examples (`n_zero_output`,
`dirac_output`, `half_output`), no exact state from a finite register
(`rounded_half_one_not_exact`), `∑ p = 1` is needed (`sum_one_needed`), and `density_hypotheses`.
-/

namespace QCertBench.GR

open QCertBench.CIRCUIT QCertBench.FIXEDPOINT QCertBench.Query Matrix

noncomputable section

/-! ## Boxes exist -/

section Boxes

variable {N : ℕ}

/-- The permutation matrix of a map on labels. -/
def permOp (σ : Qubits N → Qubits N) : Op N :=
  Matrix.of fun a b => if a = σ b then 1 else 0

lemma act_permOp_ket (σ : Qubits N → Qubits N) (z : Qubits N) :
    act (permOp σ) (ket z) = ket (σ z) := by
  ext a
  rw [act_ket, ket_apply]
  rfl

lemma permOp_mem_unitaryGroup (σ : Qubits N → Qubits N) (hσ : ∀ z, σ (σ z) = z) :
    permOp σ ∈ unitaryGroup (Qubits N) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
  · by_cases h : a = c
    · subst h
      simp [permOp, hσ]
    · have h' : ¬ c = a := fun e => h e.symm
      simp [permOp, hσ, h, h']
  · intro b _ hb
    have : ¬ a = σ b := fun e => hb (by rw [e, hσ])
    simp [permOp, this]
  · simp

end Boxes

/-- The map `|i⟩|y⟩|v⟩ ↦ |i⟩|y ⊕ F i⟩|v⟩` on labels, by adding `F i` on the angle register. -/
def angleFlip {m d' w : ℕ} (F : Qubits m → Qubits d') (z : Qubits (m + d' + w)) :
    Qubits (m + d' + w) :=
  z + Fin.append (Fin.append (0 : Qubits m)
    (F fun j => z (Fin.castAdd w (Fin.castAdd d' j)))) (0 : Qubits w)

lemma append_add {α : Type*} [Add α] {k l : ℕ} (a a' : Fin k → α) (b b' : Fin l → α) :
    Fin.append a b + Fin.append a' b' = Fin.append (a + a') (b + b') := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

lemma fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma angleFlip_involutive {m d' w : ℕ} (F : Qubits m → Qubits d') (z : Qubits (m + d' + w)) :
    angleFlip F (angleFlip F z) = z := by
  have hprefix : (fun j => angleFlip F z (Fin.castAdd w (Fin.castAdd d' j))) =
      fun j => z (Fin.castAdd w (Fin.castAdd d' j)) := by
    funext j
    simp [angleFlip]
  have hv : ∀ v : Qubits (m + d' + w), z + v + v = z := by
    intro v
    funext j
    show z j + v j + v j = z j
    rw [add_assoc, fin2_add_self, add_zero]
  rw [angleFlip, hprefix, angleFlip]
  exact hv _

lemma angleFlip_zero {m d' w : ℕ} (F : Qubits m → Qubits d') (i : Qubits m) :
    angleFlip F (Fin.append (Fin.append i (0 : Qubits d')) (0 : Qubits w)) =
      Fin.append (Fin.append i (F i)) (0 : Qubits w) := by
  have hprefix : (fun j => (Fin.append (Fin.append i (0 : Qubits d')) (0 : Qubits w) :
      Qubits (m + d' + w)) (Fin.castAdd w (Fin.castAdd d' j))) = i := by
    funext j
    simp
  rw [angleFlip, hprefix, append_add, append_add]
  simp

/-- **Boxes exist**: for all sizes and all angle registers `F`. -/
theorem exists_angleBoxes (n d' w : ℕ) (F : ∀ m, Qubits m → Qubits d') :
    ∃ U : ∀ m : Fin n, Op ((m : ℕ) + d' + w), IsAngleBoxes F U :=
  ⟨fun m => permOp (angleFlip (F m)), fun m =>
    ⟨permOp_mem_unitaryGroup _ (angleFlip_involutive _), fun i => by
      rw [act_permOp_ket, angleFlip_zero]⟩⟩

/-! ## A distribution for every `n`, with zero entries -/

/-- All the mass on the label `0`. -/
def dirac (n : ℕ) : Qubits n → ℝ :=
  fun x => if x = 0 then 1 else 0

lemma dirac_isDist (n : ℕ) : IsDist (dirac n) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold dirac
    split_ifs <;> norm_num
  · simp [dirac]

open Classical in
lemma mass_dirac {n m : ℕ} (i : Qubits m) :
    mass (dirac n) i = if InRegion i (0 : Qubits n) then 1 else 0 := by
  unfold mass
  rw [Finset.sum_eq_single (0 : Qubits n)]
  · simp [dirac]
  · intro x _ hx
    simp [dirac, hx]
  · simp

lemma eq_zero_of_inRegion {n m : ℕ} (hm : m ≤ n) {i : Qubits m}
    (h : InRegion i (0 : Qubits n)) : i = 0 := by
  funext j
  exact (h ⟨j, j.isLt.trans_le hm⟩ j.isLt).symm

lemma push_zero (m : ℕ) : push (0 : Qubits m) 0 = 0 := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [push]
  · simp [push]

lemma inRegion_zero (n m : ℕ) : InRegion (0 : Qubits m) (0 : Qubits n) :=
  fun _ _ => rfl

/-- On every region with mass, the source's angle is `0`, for the distribution `dirac`. -/
lemma grAngle_dirac {n m : ℕ} (hm : m < n) {i : Qubits m} (h : mass (dirac n) i ≠ 0) :
    i = 0 ∧ grAngle (dirac n) i = 0 := by
  classical
  have hi : InRegion i (0 : Qubits n) := by
    by_contra hc
    exact h (by rw [mass_dirac, ite_eq_right hc])
  have h0 := eq_zero_of_inRegion hm.le hi
  subst h0
  refine ⟨rfl, ?_⟩
  rw [grAngle, condProb, push_zero, mass_dirac, mass_dirac, ite_eq_left (inRegion_zero n _),
    ite_eq_left (inRegion_zero n _)]
  simp

/-- **The hypotheses of `ExactRun` hold**, for every `n` (including `0` and `1`) and `d'`
(including `0`): `dirac` has zero entries for `n ≥ 1`, and regions with no mass for `n ≥ 2`. The
angle register must be `0` on the path of the label `0`, and is free on all other regions. -/
theorem dirac_isGRAngle {n d' : ℕ} (F : ∀ m, Qubits m → Qubits d')
    (hF : ∀ m, m < n → F m 0 = 0) : IsGRAngle (dirac n) (regAngle F) := by
  intro m hm i h
  obtain ⟨rfl, h'⟩ := grAngle_dirac hm h
  rw [h', regAngle, hF m hm, fracVal, fixVal]
  simp [CIRCUIT.toNat]

/-- `n = 2`, `dirac`: the region `|1⟩` of level `1` has no mass, so `IsGRAngle` allows every angle
register on it (here `F` is free at the label `![1]`). -/
example {d' : ℕ} (y : Qubits d') :
    IsGRAngle (dirac 2) (regAngle fun m (i : Qubits m) => if i = 0 then (0 : Qubits d') else y) :=
  dirac_isGRAngle _ fun _ _ => ite_eq_left rfl

/-! ## One qubit, uniform: an exact register with `d' = 2` -/

/-- The uniform distribution on one qubit. -/
def half : Qubits 1 → ℝ :=
  fun _ => 1 / 2

lemma half_isDist : IsDist half := by
  refine ⟨fun _ => by norm_num [half], ?_⟩
  rw [sum_qubits_one]
  norm_num [half]

open Classical in
lemma mass_half_empty (i : Qubits 0) : mass half i = 1 := by
  have h : ∀ x : Qubits 1, InRegion i x := fun _ _ hj => (Nat.not_lt_zero _ hj).elim
  simp only [mass, h, ite_true]
  exact half_isDist.2

open Classical in
lemma mass_half_push (i : Qubits 0) : mass half (push i 0) = 1 / 2 := by
  unfold mass
  rw [sum_qubits_one]
  have h0 : InRegion (push i 0) (![0] : Qubits 1) := by
    intro j hj
    have : j = 0 := Subsingleton.elim _ _
    subst this
    show (0 : Fin 2) = Fin.append i ![0] ⟨0, hj⟩
    exact (Fin.append_right i ![(0 : Fin 2)] 0).symm
  have h1 : ¬ InRegion (push i 0) (![1] : Qubits 1) := by
    intro hc
    have e : push i 0 ⟨0, by omega⟩ = 0 := Fin.append_right i ![(0 : Fin 2)] 0
    exact absurd ((hc 0 (by simp)).trans e) (by decide)
  rw [ite_eq_left h0, ite_eq_right h1]
  norm_num [half]

lemma grAngle_half (i : Qubits 0) : grAngle half i = Real.pi / 4 := by
  rw [grAngle, condProb, mass_half_push, mass_half_empty]
  have h : Real.sqrt (1 / 2 / 1) = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, div_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith
  rw [h, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- A register of two bits holds `θ/π = 1/4 = 0.01₂` exactly. -/
def quarter : Qubits 2 :=
  ![0, 1]

lemma fracVal_quarter : fracVal quarter = 1 / 4 := by
  simp [fracVal, fixVal, CIRCUIT.toNat, quarter, Fin.sum_univ_two]
  norm_num

/-- **The hypotheses of `ExactRun` hold for an irreducibly quantum state**, `(|0⟩ + |1⟩)/√2`:
`d' = 2`. -/
theorem half_isGRAngle : IsGRAngle half (regAngle fun _ _ => quarter) := by
  intro m hm i _
  have hm0 : m = 0 := by omega
  subst hm0
  rw [grAngle_half, regAngle, fracVal_quarter]
  ring

/-! ## Issue GR-1: the printed `f(i)` -/

/-- **Issue GR-1.** For the uniform density on `[0, 1]`, region `[1/2, 1]` of level `1`, the printed
numerator of `f(i)` integrates up to `(x_R - x_L)/2 = 1/4`, below the left boundary, and the printed
ratio is `-1/2`: not a probability. The source's sentence after it, "the probability that, given `x`
lies in region `i`, it also lies in the left half", gives `1/2`, with the midpoint `3/4`. -/
theorem printed_f_negative :
    (∫ _t in (1 / 2 : ℝ)..((1 - 1 / 2) / 2), (1 : ℝ)) / (∫ _t in (1 / 2 : ℝ)..1, (1 : ℝ)) = -1 / 2 ∧
    (∫ _t in (1 / 2 : ℝ)..((1 / 2 + 1) / 2), (1 : ℝ)) / (∫ _t in (1 / 2 : ℝ)..1, (1 : ℝ)) = 1 / 2 := by
  constructor <;> (simp only [intervalIntegral.integral_const, smul_eq_mul]; norm_num)

/-! ## Added after the proof: what the claims say on these examples -/

/-- `n = 0`: the only distribution puts mass `1` on the empty label, and the program does nothing. -/
theorem n_zero_output (d' w : ℕ) (F : ∀ m, Qubits m → Qubits d')
    (U : ∀ m : Fin 0, Op ((m : ℕ) + d' + w)) (hU : IsAngleBoxes F U) :
    Program.run U (grProgram 0 d' w) (ket 0) =
      tensor (grState (dirac 0)) (ket (0 : Qubits (d' + w))) :=
  (exact_run 0 d' w (dirac 0) F U (dirac_isDist 0) hU fun _ h => absurd h (Nat.not_lt_zero _)).2.1

/-- `dirac n`: the program leaves `|0…0⟩`, with every angle register allowed off the path of `0`. -/
theorem dirac_output (n d' w : ℕ) (F : ∀ m, Qubits m → Qubits d')
    (hF : ∀ m, m < n → F m 0 = 0) (U : ∀ m : Fin n, Op ((m : ℕ) + d' + w))
    (hU : IsAngleBoxes F U) :
    Program.run U (grProgram n d' w) (ket 0) =
      tensor (grState (dirac n)) (ket (0 : Qubits (d' + w))) :=
  (exact_run n d' w (dirac n) F U (dirac_isDist n) hU (dirac_isGRAngle F hF)).2.1

/-- `half`, `d' = 2`: the program prepares `(|0⟩ + |1⟩)/√2` exactly, for all boxes computing the
register `0.01₂`, and such boxes exist. -/
theorem half_output (w : ℕ) (U : ∀ m : Fin 1, Op ((m : ℕ) + 2 + w))
    (hU : IsAngleBoxes (fun _ _ => quarter) U) :
    Program.run U (grProgram 1 2 w) (ket 0) = tensor (grState half) (ket (0 : Qubits (2 + w))) :=
  (exact_run 1 2 w half _ U half_isDist hU half_isGRAngle).2.1

/-- The rounded register holds the exact angle of `half` at `d' = 2`. -/
theorem rounded_half_two : IsGRAngle half (regAngle (roundedBits 2 half)) := by
  intro m hm i _
  have hm0 : m = 0 := by omega
  subst hm0
  have hq : quarter = trunc 2 (grAngle half i / Real.pi) := by
    rw [grAngle_half, show Real.pi / 4 / Real.pi = 1 / 4 by field_simp]
    refine eq_trunc (by norm_num) (by norm_num) quarter ?_ ?_ <;> rw [fracVal_quarter] <;> norm_num
  show Real.pi * fracVal (trunc 2 (grAngle half i / Real.pi)) = _
  rw [← hq, fracVal_quarter, grAngle_half]
  ring

/-- **No exact state from a finite register** (`ITEM.md`, R8). For `half` at `d' = 1` the rounded
register holds `0` where `θ/π = 1/4`, and the program leaves `|0⟩`, not `(|0⟩ + |1⟩)/√2`. `Run` is the
true output; the hypothesis of `ExactRun` fails. -/
theorem rounded_half_one_not_exact :
    treeState (regAngle (roundedBits 1 half)) 1 ≠ grState half ∧
      ¬ IsGRAngle half (regAngle (roundedBits 1 half)) := by
  have hzero : ∀ i : Qubits 0, roundedBits 1 half 0 i = 0 := by
    intro i
    have hf : fracVal (0 : Qubits 1) = 0 := by simp [fracVal, fixVal, CIRCUIT.toNat]
    have h : (0 : Qubits 1) = trunc 1 (grAngle half i / Real.pi) := by
      rw [grAngle_half, show Real.pi / 4 / Real.pi = 1 / 4 by field_simp]
      refine eq_trunc (by norm_num) (by norm_num) 0 ?_ ?_ <;> rw [hf] <;> norm_num
    exact h.symm
  have hangle : ∀ i : Qubits 0, regAngle (roundedBits 1 half) 0 i = 0 := by
    intro i
    show Real.pi * fracVal (roundedBits 1 half 0 i) = 0
    rw [hzero]
    simp [fracVal, fixVal, CIRCUIT.toNat]
  constructor
  · intro h
    have h1 := congrArg (fun φ : State 1 => φ ![1]) h
    have h2 : treeState (regAngle (roundedBits 1 half)) 1 ![1] =
        ((treeAmp (regAngle (roundedBits 1 half)) 1 ![1] : ℝ) : ℂ) := ampVec_apply _ _
    have h3 : grState half ![1] = ((Real.sqrt (half ![1]) : ℝ) : ℂ) := ampVec_apply _ _
    have h4 : treeAmp (regAngle (roundedBits 1 half)) 1 ![1] = 0 := by
      have e : (![1] : Qubits 1) = push (0 : Qubits 0) 1 :=
        funext fun j => by fin_cases j; exact (Fin.append_right _ _ 0).symm
      rw [e, treeAmp, addr_push, target_push, rotAmp_one, hangle]
      simp
    simp only at h1
    rw [h2, h3, h4] at h1
    have h5 : Real.sqrt (half ![1]) = 0 := by exact_mod_cast h1.symm
    rw [Real.sqrt_eq_zero (by norm_num [half])] at h5
    norm_num [half] at h5
  · intro h
    have h0 : mass half (0 : Qubits 0) ≠ 0 := by rw [mass_half_empty]; norm_num
    have := h 0 (by norm_num) 0 h0
    rw [hangle, grAngle_half] at this
    linarith [Real.pi_pos]

/-- `∑ p = 1` is needed: for `n = 0` and `p = 2`, `|ψ_0⟩` is `√2` times the empty label, not a unit
state, while a program can only leave a unit state. -/
theorem sum_one_needed : ¬ IsDist (fun _ : Qubits 0 => (2 : ℝ)) ∧
    psi (fun _ : Qubits 0 => (2 : ℝ)) 0 ≠ ket 0 := by
  constructor
  · intro h
    have := h.2
    simp at this
  · intro h
    have h1 : ‖psi (fun _ : Qubits 0 => (2 : ℝ)) 0‖ ^ 2 = 2 := by
      have : psi (fun _ : Qubits 0 => (2 : ℝ)) 0 =
          ampVec fun i : Qubits 0 => Real.sqrt (mass (fun _ : Qubits 0 => (2 : ℝ)) i) := rfl
      rw [this, norm_sq_ampVec, Fintype.sum_unique, Real.sq_sqrt (mass_nonneg (by norm_num) _),
        mass_top]
    rw [h, norm_ket] at h1
    norm_num at h1

/-- The hypotheses of `DensityDiscretization` hold: the uniform density on `[0, 1]`. -/
theorem density_hypotheses :
    (0 : ℝ) < 1 ∧ IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ (fun _ : ℝ => (1 : ℝ)) t) ∧
      ∫ t in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) t = 1 :=
  ⟨by norm_num, intervalIntegrable_const, fun _ _ => by norm_num, by simp⟩


end

end QCertBench.GR
