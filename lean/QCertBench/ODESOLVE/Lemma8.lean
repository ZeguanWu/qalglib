import QCertBench.ODESOLVE.Prep

/-!
# ODESOLVE: Lemma 8 (BCOW17 p. 13)

The program of `Prep`: `R_y(θ)` on the wire `r − 1`, `O_x` and `O_b` on that wire and the system register, then
EXACTUNIV's exact circuit for `W` on the first register and the `r − 2` ancillas. It calls each oracle once
(`Program.calls`), and on `|0…0⟩` it gives the normalized vector (106) with the ancillas back at `|0…0⟩`.
-/

namespace QCertBench.ODESOLVE

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.ODETAYLORLS Finset Prep

noncomputable section

namespace Prep

variable {r n w : ℕ}

lemma sum_state_apply {ι : Type*} (s : Finset ι) (f : ι → State r) (x : Qubits r) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, sum_cons, PiLp.add_apply, ih]

/-- **A unitary `W` with `W|0⟩ = |0⟩` and `W|1⟩ = ω`**, for a unit vector `ω ⊥ |0⟩`: extend `{|0⟩, ω}` to an
orthonormal basis and take its vectors as the columns (as LCUEXACT's `exists_prepare`). -/
lemma exists_W (hr : 1 ≤ r) {ω : State r} (hω : ‖ω‖ = 1) (h0 : ω (fun _ => 0) = 0) :
    ∃ W : Op r, W ∈ unitaryGroup (Qubits r) ℂ ∧ act W (ket fun _ => 0) = ket (fun _ => 0) ∧
      act W (ket (lab1 hr)) = ω := by
  have hne : (fun _ => (0 : Fin 2) : Qubits r) ≠ lab1 hr := (lab1_ne_zero hr).symm
  let v : Qubits r → State r := fun x => if x = lab1 hr then ω else ket x
  have hv0 : v (fun _ => 0) = ket (fun _ => 0) := ite_eq_right hne
  have hv1 : v (lab1 hr) = ω := ite_eq_left rfl
  have hv : Orthonormal ℂ (({fun _ => 0, lab1 hr} : Set (Qubits r)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rw [hv0, AA.inner_ket_left, ket_apply, ite_eq_left rfl]
    · rw [hv0, hv1, AA.inner_ket_left, h0, ite_eq_right hne]
    · rw [hv0, hv1, AA.inner_ket_right, h0, map_zero, ite_eq_right hne.symm]
    · rw [hv1, inner_self_eq_norm_sq_to_K, hω, ite_eq_left rfl]
      simp
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have e0 : B (fun _ => 0) = ket (fun _ => 0) := (hB _ (Set.mem_insert _ _)).trans hv0
  have e1 : B (lab1 hr) = ω := (hB _ (Set.mem_insert_of_mem _ rfl)).trans hv1
  refine ⟨(EuclideanSpace.basisFun (Qubits r) ℂ).toBasis.toMatrix B,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, ?_, ?_⟩
  · rw [act_ket]
    conv_rhs => rw [← e0]
    ext x
    simp [Module.Basis.toMatrix_apply]
  · rw [act_ket]
    conv_rhs => rw [← e1]
    ext x
    simp [Module.Basis.toMatrix_apply]

/-- The labels `j(k+1)+1`, `j < m`, of the first register. -/
lemma exists_labels {m k : ℕ} (hd : m * (k + 1) + 1 ≤ 2 ^ r) :
    ∃ lab : Fin m → Qubits r, ∀ i, toNat (lab i) = i * (k + 1) + 1 := by
  have h : ∀ i : Fin m, ∃ x : Qubits r, toNat x = i * (k + 1) + 1 := fun i => by
    have h1 : ((i : ℕ) + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ i.isLt
    have h2 : ((i : ℕ) + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
    obtain ⟨x, -, hx⟩ := (toNat_bijOn (n := r)).surjOn (Set.mem_Iio.2 (show (i : ℕ) * (k + 1) + 1 < 2 ^ r by omega))
    exact ⟨x, hx⟩
  choose lab hlab using h
  exact ⟨lab, hlab⟩

/-- A circuit of EXACTUNIV's gates, as CIRCUIT's gates. -/
lemma eval_toGate {N : ℕ} (C : Circuit EXACTUNIV.UnivGate N) :
    Circuit.eval (fun _ g => g.mat)
        (List.map (fun i => (⟨i.gate.toGate, i.wires⟩ : Instr Gate N)) C) =
      Circuit.eval EXACTUNIV.univMat C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    show Circuit.eval _ (List.map _ C) * _ = Circuit.eval _ C * _
    rw [ih]
    rfl

end Prep

/-- **Lemma 8** (p. 13). -/
theorem lemma8 : Lemma8 := by
  intro n r m k p ax ab h hm hdim hax hab hpos
  have hmk : 1 ≤ m * (k + 1) := Nat.mul_pos hm (Nat.succ_pos k)
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      unfold dim at hdim
      simp only [pow_zero] at hdim
      omega
    · exact h0
  have hlabB : m * (k + 1) + 1 ≤ 2 ^ r := le_trans (by unfold dim; omega) hdim
  obtain ⟨lab, hlab⟩ := exists_labels (r := r) hlabB
  -- `ω = Σ_j |l_j⟩ / σ`
  set Sv : State r := ∑ i, ket (lab i) with hSv
  have hSv_apply : ∀ x, Sv x = ∑ i ∈ range m, if toNat x = i * (k + 1) + 1 then (1 : ℂ) else 0 := by
    intro x
    rw [hSv, sum_state_apply, ← Fin.sum_univ_eq_sum_range
      (fun i => if toNat x = i * (k + 1) + 1 then (1 : ℂ) else 0) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ket_apply]
    refine if_congr ⟨fun hx => by rw [hx, hlab], fun hx => toNat_injective (by rw [hx, hlab])⟩ rfl rfl
  have hSv0 : Sv ≠ 0 := by
    intro h0
    have := hSv_apply (lab ⟨0, hm⟩)
    rw [h0, PiLp.zero_apply, hlab, Finset.sum_eq_single 0] at this
    · simp at this
    · intro i _ hi
      rw [ite_eq_right]
      intro he
      have : i * (k + 1) = 0 := by simpa using he
      rcases Nat.mul_eq_zero.1 this with h1 | h1 <;> omega
    · simp [hm]
  set σ := ‖Sv‖ with hσ
  have hσ0 : 0 < σ := norm_pos_iff.2 hSv0
  set ω : State r := nrm Sv with hωdef
  have hω_apply : ∀ x, ω x = (σ : ℂ)⁻¹ * ∑ i ∈ range m,
      if toNat x = i * (k + 1) + 1 then (1 : ℂ) else 0 := by
    intro x
    rw [hωdef, nrm, PiLp.smul_apply, smul_eq_mul, hSv_apply]
  have hω0 : ω (fun _ => 0) = 0 := by
    rw [hω_apply, toNat_zero', Finset.sum_eq_zero, mul_zero]
    intro i _
    rw [ite_eq_right (by omega)]
  obtain ⟨W, hWu, hW0, hW1⟩ := exists_W hr (norm_nrm' hSv0) hω0
  obtain ⟨Cu, hCu⟩ := EXACTUNIV.universality r hr W hWu
  -- the angle
  have hZ2 : 0 < ax ^ 2 + σ ^ 2 * h ^ 2 * ab ^ 2 := by
    rcases (sq_nonneg ax).lt_or_eq with h1 | h1
    · positivity
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have h2 : 0 < (m : ℝ) * (h ^ 2 * ab ^ 2) := by nlinarith
      have h3 : 0 < h ^ 2 * ab ^ 2 := pos_of_mul_pos_right h2 hmR.le
      have h4 : 0 < σ ^ 2 * (h ^ 2 * ab ^ 2) := by positivity
      nlinarith
  set Z := √(ax ^ 2 + σ ^ 2 * h ^ 2 * ab ^ 2) with hZ
  have hZ0 : 0 < Z := Real.sqrt_pos.2 hZ2
  have hZsq : Z ^ 2 = ax ^ 2 + σ ^ 2 * h ^ 2 * ab ^ 2 := Real.sq_sqrt hZ2.le
  set cR := ax / Z with hcR
  set sR := σ * h * ab / Z with hsR
  have hcs : cR ^ 2 + sR ^ 2 = 1 := by
    rw [hcR, hsR, div_pow, div_pow, ← add_div, hZsq]
    field_simp
  set zc : ℂ := ⟨cR, sR⟩ with hzc
  have hzn : ‖zc‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hzc, hcs, Real.sqrt_one]
  have hz0 : zc ≠ 0 := fun h0 => by rw [h0, norm_zero] at hzn; exact zero_ne_one hzn
  set θ := 2 * Complex.arg zc with hθ
  have hcos : Real.cos (θ / 2) = cR := by
    rw [hθ, mul_div_cancel_left₀ _ two_ne_zero, Complex.cos_arg hz0, hzn, div_one]
  have hsin : Real.sin (θ / 2) = sR := by
    rw [hθ, mul_div_cancel_left₀ _ two_ne_zero, Complex.sin_arg, hzn, div_one]
  -- the program
  refine ⟨r - 2,
    [⟨(Sum.inl (Gate.Ry θ) : QSym (Fin 2) (fun _ => 1 + n) (fun _ => ⟨false, false⟩) 1),
        (Fin.castAddEmb n).trans (eB hr)⟩,
      ⟨(Sum.inr ⟨0, BoxSym.fwd⟩ : QSym (Fin 2) (fun _ => 1 + n) (fun _ => ⟨false, false⟩) (1 + n)),
        eB hr⟩,
      ⟨(Sum.inr ⟨1, BoxSym.fwd⟩ : QSym (Fin 2) (fun _ => 1 + n) (fun _ => ⟨false, false⟩) (1 + n)),
        eB hr⟩] ++
      Program.ofCircuit (Circuit.mapWires (eW (n := n))
        (List.map (fun i => (⟨i.gate.toGate, i.wires⟩ : Instr Gate (r + (r - 2)))) Cu)),
    ?_, ?_, ?_, ?_⟩
  · unfold Program.calls
    rw [AA.count_append, AA.count_ofCircuit _ fun _ _ => rfl]
    rfl
  · unfold Program.calls
    rw [AA.count_append, AA.count_ofCircuit _ fun _ _ => rfl]
    rfl
  · unfold Program.queries
    rw [AA.count_append, AA.count_ofCircuit _ fun _ _ => rfl]
    rfl
  intro Ox Ob xin b hOx hOb hxn hbn
  obtain ⟨hOxU, hOx1, u, hu1, hxu, hOx0⟩ := hOx
  obtain ⟨hObU, hOb0, v, hv1, hbv, hOb1⟩ := hOb
  set U : ∀ i : Fin 2, Op ((fun _ => 1 + n) i) := fun i => ![Ox, Ob] i with hU
  set P : Program (Fin 2) (fun _ => 1 + n) (fun _ => ⟨false, false⟩) ((r + n) + (r - 2)) :=
    [⟨(Sum.inl (Gate.Ry θ) : QSym (Fin 2) (fun _ => 1 + n) (fun _ => ⟨false, false⟩) 1),
        (Fin.castAddEmb n).trans (eB hr)⟩,
      ⟨(Sum.inr ⟨0, BoxSym.fwd⟩ : QSym (Fin 2) (fun _ => 1 + n) (fun _ => ⟨false, false⟩) (1 + n)),
        eB hr⟩,
      ⟨(Sum.inr ⟨1, BoxSym.fwd⟩ : QSym (Fin 2) (fun _ => 1 + n) (fun _ => ⟨false, false⟩) (1 + n)),
        eB hr⟩] ++
      Program.ofCircuit (Circuit.mapWires (eW (n := n))
        (List.map (fun i => (⟨i.gate.toGate, i.wires⟩ : Instr Gate (r + (r - 2)))) Cu)) with hP
  -- the operator of the program
  have hev : Program.eval U P = embed (eW (n := n)) (Circuit.eval EXACTUNIV.univMat Cu) *
      (embed (eB hr) Ob * embed (eB hr) Ox * embed ((Fin.castAddEmb n).trans (eB hr)) (op1 (ryMat θ))) := by
    rw [hP, AA.Program.eval_append, AA.Program.eval_ofCircuit, AE.eval_mapWires, eval_toGate]
    congr 1
    show 1 * embed (eB hr) Ob * embed (eB hr) Ox * embed ((Fin.castAddEmb n).trans (eB hr)) (op1 (ryMat θ)) = _
    rw [one_mul]
  -- the program is unitary
  have hunit : Program.eval U P ∈ unitaryGroup (Qubits ((r + n) + (r - 2))) ℂ := by
    refine Circuit.eval_mem_unitaryGroup (interp U) (fun k g => ?_) P
    rcases g with g | ⟨i, s⟩
    · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
    · cases s with
      | fwd => fin_cases i
               · exact hOxU
               · exact hObU
      | inv h => exact absurd h Bool.false_ne_true
      | ctrl h => exact absurd h Bool.false_ne_true
      | ctrlInv h _ => exact absurd h Bool.false_ne_true
  -- the state
  have hM : ∀ ψ : State r, act (Circuit.eval EXACTUNIV.univMat Cu) (tensor ψ (ket fun _ => 0)) =
      tensor (act W ψ) (ket fun _ => 0) := hCu
  have hrun : Program.run U P (ket fun _ => 0) =
      (cR : ℂ) • (WithLp.toLp 2 fun z =>
          (tensor (ket fun _ => 0) (ket fun _ => 0) : State (r + (r - 2))) (z ∘ eW) * u (sys z)) +
        (sR : ℂ) • (WithLp.toLp 2 fun z =>
          (tensor ω (ket fun _ => 0) : State (r + (r - 2))) (z ∘ eW) * v (sys z)) := by
    rw [AA.Program.run_eq, hev, AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply,
      steps_B hr θ hOx1 hOx0 hOb0 hOb1, hcos, hsin, frame_change, map_add, map_smul, map_smul,
      step_W hM, step_W hM, hW0, hW1]
  -- the run is `(106)/Z ⊗ |0⟩`
  have hxin : xin = (ax : ℂ) • u := by rw [hxu, hxn]
  have hb : b = (ab : ℂ) • v := by rw [hbv, hbn]
  have hfin : Program.run U P (ket fun _ => 0) =
      tensor (((Z : ℂ)⁻¹) • rhsQ r m k h xin b) (ket fun _ => 0) := by
    rw [hrun]
    ext z
    have hsys : sys z = fun j : Fin n => z (Fin.castAdd (r - 2) (Fin.natAdd r j)) := rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tensor_apply,
      Function.comp_apply, eW_castAdd, eW_natAdd, rhsQ, hsys, hxin, hb]
    generalize (fun i : Fin r => z (Fin.castAdd (r - 2) (Fin.castAdd n i))) = I
    generalize (fun j : Fin n => z (Fin.castAdd (r - 2) (Fin.natAdd r j))) = Y
    generalize (fun j : Fin (r - 2) => z (Fin.natAdd (r + n) j)) = A
    rw [hω_apply, ket_apply, ket_apply]
    have hI0 : (if I = (fun _ => 0) then (1 : ℂ) else 0) = if toNat I = 0 then 1 else 0 :=
      if_congr ⟨fun h0 => by rw [h0, toNat_zero'], fun h0 => toNat_injective (by rw [h0, toNat_zero'])⟩
        rfl rfl
    have hsum : ∑ i ∈ range m, (if toNat I = i * (k + 1) + 1 then (ab : ℂ) * v Y else 0) =
        (∑ i ∈ range m, if toNat I = i * (k + 1) + 1 then (1 : ℂ) else 0) * ((ab : ℂ) * v Y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hfirst : (if toNat I = 0 then (ax : ℂ) * u Y else 0) =
        (if toNat I = 0 then (1 : ℂ) else 0) * ((ax : ℂ) * u Y) := by
      split_ifs <;> simp
    rw [hI0, hsum, hfirst]
    generalize (∑ i ∈ range m, if toNat I = i * (k + 1) + 1 then (1 : ℂ) else 0) = Ssum
    generalize (if toNat I = 0 then (1 : ℂ) else 0) = E0
    generalize (if A = (fun _ => 0) then (1 : ℂ) else 0) = K
    rw [hcR, hsR]
    have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
    have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ0.ne'
    push_cast
    field_simp
  -- normalization: `‖(106)‖ = Z`
  have hnorm : ‖rhsQ r m k h xin b‖ = Z := by
    have h1 := AA.norm_act_unitary hunit (ket fun _ => 0)
    rw [← AA.Program.run_eq, hfin, norm_tensor, norm_ket, norm_ket, mul_one, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hZ0.le] at h1
    field_simp at h1
    linarith
  rw [hfin, nrm, hnorm]

end

end QCertBench.ODESOLVE
