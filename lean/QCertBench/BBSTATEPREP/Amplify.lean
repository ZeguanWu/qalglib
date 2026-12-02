import QCertBench.BBSTATEPREP.Reduce

/-!
# BBSTATEPREP: the prepared state, the amplified state and success

* `prepare`: `𝒜|0⟩` is AMPTRANS's `outState` of `d^{−1/2} ∑_ℓ |ℓ⟩|α_ℓ^(n)⟩`, its good part is
  `d^{−1/2} ∑_ℓ α̃_ℓ |ℓ⟩|α_ℓ^(n)⟩|0⟩|0⟩|0⟩`, and `a = ‖α̃‖₂²/d`.
* With `g = good part/sin θ` and `b = bad part/cos θ`, AA's `Rotation` gives `Q^m 𝒜|0⟩`; the reset by
  `amp` sends `g` to `(α̃/‖α̃‖₂) ⊗ |0⟩` and keeps the bad part bad (`amplify`).
* Summing over the outcome vectors gives `sin²((2m+1)θ)`, and AA's Theorem 2 the bound (`success`).
-/

namespace QCertBench.BBSTATEPREP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AMPTRANS Matrix

noncomputable section

variable {k n : ℕ}

/-! ## Values -/

lemma tilde_nonneg (val : Qubits k → Qubits n) (e : Qubits k) : 0 ≤ tilde val e := by
  unfold tilde
  positivity

lemma tilde_lt_one (val : Qubits k → Qubits n) (e : Qubits k) : tilde val e < 1 := by
  unfold tilde
  have h := toNat_lt (val e)
  rw [div_lt_one (by positivity)]
  exact_mod_cast h

lemma norm2_sq (v : Qubits k → ℝ) : norm2 v ^ 2 = ∑ e, v e ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun e _ => sq_nonneg (v e))

lemma norm2_nonneg (v : Qubits k → ℝ) : 0 ≤ norm2 v :=
  Real.sqrt_nonneg _

lemma toNat_zero' (n : ℕ) : toNat (0 : Qubits n) = 0 := by
  simp [CIRCUIT.toNat]

lemma toNat_ne_zero {v : Qubits n} (hv : v ≠ 0) : toNat v ≠ 0 := fun h0 =>
  hv ((toNat_bijOn (n := n)).injOn (Set.mem_univ _) (Set.mem_univ _)
    (h0.trans (toNat_zero' n).symm))

lemma tilde_pos {val : Qubits k → Qubits n} {e : Qubits k} (he : val e ≠ 0) : 0 < tilde val e := by
  unfold tilde
  apply div_pos _ (by positivity)
  exact_mod_cast Nat.pos_of_ne_zero (toNat_ne_zero he)

lemma norm2_tilde_pos {val : Qubits k → Qubits n} (h : ∃ e, val e ≠ 0) : 0 < norm2 (tilde val) := by
  obtain ⟨e, he⟩ := h
  apply Real.sqrt_pos.2
  calc 0 < tilde val e ^ 2 := by have := tilde_pos he; positivity
    _ ≤ ∑ e, tilde val e ^ 2 :=
      Finset.single_le_sum (f := fun e => tilde val e ^ 2) (fun e _ => sq_nonneg _)
        (Finset.mem_univ e)

lemma a_lt_one (val : Qubits k → Qubits n) : norm2 (tilde val) ^ 2 / 2 ^ k < 1 := by
  rw [norm2_sq, div_lt_one (by positivity)]
  have h : ∑ e : Qubits k, tilde val e ^ 2 < ∑ _e : Qubits k, (1 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro e _
    have h0 := tilde_nonneg val e
    have h1 := tilde_lt_one val e
    nlinarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

lemma a_pos {val : Qubits k → Qubits n} (h : ∃ e, val e ≠ 0) : 0 < norm2 (tilde val) ^ 2 / 2 ^ k := by
  have := norm2_tilde_pos h
  positivity

/-! ## Tensors and labels -/

lemma act_embed_castAdd {a b : ℕ} (A : Op a) (u : State a) (v : State b) :
    act (embed (Fin.castAddEmb b) A) (tensor u v) = tensor (act A u) v := by
  have h := (tensor_claim a b A 1).2.2 u v
  rwa [embed_one, mul_one, act_one, ContinuousLinearMap.one_apply] at h

lemma tensor_sum_left {a b : ℕ} {ι : Type} (s : Finset ι) (f : ι → State a) (v : State b) :
    tensor (∑ i ∈ s, f i) v = ∑ i ∈ s, tensor (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_zero_left]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, tensor_add_left, ih]

lemma ket_label (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    ket (label e b x f c) =
      tensor (tensor (tensor (tensor (ket e) (ket b)) (ket x)) (ket ![f])) (ket c) := by
  simp only [label, tensor_ket]

lemma label_zero : label (0 : Qubits k) (0 : Qubits n) 0 0 0 = 0 := by
  funext j
  induction j using Fin.addCases with
  | right i => simp [label]
  | left j1 =>
    induction j1 using Fin.addCases with
    | right i => simp [label]
    | left j11 =>
      induction j11 using Fin.addCases with
      | right i => simp [label]
      | left j111 =>
        induction j111 using Fin.addCases with
        | left i => simp [label]
        | right i => simp [label]

lemma outH_eq_mapWires : outH k n = Circuit.mapWires (outW k n) (QPE.hadamards k) := by
  rw [outH, QPE.hadamards, Circuit.mapWires, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  show (⟨Gate.H, QFT.wire1 (outW k n i)⟩ : Instr Gate _) = ⟨Gate.H, (QFT.wire1 i).trans (outW k n)⟩
  congr 1

/-- Step 1: `W|0⟩ = 2^{−k/2} ∑_ℓ |ℓ⟩|0⟩|0⟩|0⟩|0⟩`. -/
lemma act_outH_zero :
    act (evalG (outH k n)) (ket (0 : Qubits (Size k n))) =
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ • ∑ e : Qubits k, ket (label e 0 0 0 0) := by
  have hw : outW k n = (Fin.castAddEmb n).trans
      ((Fin.castAddEmb n).trans ((Fin.castAddEmb 1).trans (Fin.castAddEmb n))) := rfl
  rw [outH_eq_mapWires, ← label_zero, ket_label]
  unfold evalG
  rw [AE.eval_mapWires, hw, AE.embed_trans, AE.embed_trans, AE.embed_trans, act_embed_castAdd,
    act_embed_castAdd, act_embed_castAdd, act_embed_castAdd, QPE.act_hadamards_zero,
    tensor_smul_left, tensor_smul_left, tensor_smul_left, tensor_smul_left, tensor_sum_left,
    tensor_sum_left, tensor_sum_left, tensor_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ket_label]

/-! ## The measurement of `ref` and `flag` -/

lemma measProj_apply {m p : ℕ} (w : Fin m ↪ Fin p) (a : Qubits m) (ψ : State p) (z : Qubits p) :
    measProj w a ψ z = if z ∘ w = a then ψ z else 0 := by
  have hD : ∀ y : Qubits m, act (proj a) (ket y) = (if y = a then (1 : ℂ) else 0) • ket y := by
    intro y
    rw [act_proj_ket]
    split_ifs <;> simp
  rw [measProj, QFT.eq_sum_ket ψ, map_sum]
  simp only [map_smul, AA.act_embed_ket_of_diag w _ hD]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
    ket_apply]
  rw [Finset.sum_eq_single z]
  · by_cases hz : z ∘ w = a <;> simp [hz]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

lemma measProj_ket {m p : ℕ} (w : Fin m ↪ Fin p) (a : Qubits m) (z : Qubits p) :
    measProj w a (ket z) = if z ∘ w = a then ket z else 0 := by
  have hD : ∀ y : Qubits m, act (proj a) (ket y) = (if y = a then (1 : ℂ) else 0) • ket y := by
    intro y
    rw [act_proj_ket]
    split_ifs <;> simp
  rw [measProj, AA.act_embed_ket_of_diag w _ hD]
  split_ifs <;> simp

lemma goodProb_eq_norm (ψ : State (Size k n)) :
    AA.goodProb (goodχ k n) ψ = ‖measProj (rfW k n) 0 ψ‖ ^ 2 := by
  rw [AA.goodProb_eq_sum, ← prob, (register_measurement _ _ (rfW k n)).2 ψ 0]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact goodχ_eq_one_iff x

lemma measProj_eq_goodMat : measProj (rfW k n) 0 = act (AA.goodMat (goodχ k n)) := by
  ext ψ z
  rw [measProj_apply, AA.act_goodMat_apply]
  by_cases hz : z ∘ rfW k n = 0
  · rw [if_pos hz, if_pos ((goodχ_eq_one_iff z).2 hz)]
  · rw [if_neg hz, if_neg (fun h => hz ((goodχ_eq_one_iff z).1 h))]

lemma measProj_label (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    measProj (rfW k n) 0 (ket (label e b x f c)) =
      if x = 0 ∧ f = 0 then ket (label e b x f c) else 0 := by
  rw [measProj_ket]
  simp only [label_comp_rfW_eq_zero]

lemma measProj_amp_ket {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U)
    (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    act (embed (rfW k n) (proj 0) * embed (edW k n) U) (ket (label e b x f c)) =
      act (embed (edW k n) U * embed (rfW k n) (proj 0)) (ket (label e b x f c)) := by
  rw [QFT.act_mul_apply, QFT.act_mul_apply, act_embed_amp_label h]
  have hP : act (embed (rfW k n) (proj 0)) (ket (label e (b + val e) x f c)) =
      if x = 0 ∧ f = 0 then ket (label e (b + val e) x f c) else 0 :=
    measProj_label (k := k) e (b + val e) x f c
  have hP' : act (embed (rfW k n) (proj 0)) (ket (label e b x f c)) =
      if x = 0 ∧ f = 0 then ket (label e b x f c) else 0 :=
    measProj_label (k := k) e b x f c
  rw [hP, hP']
  split_ifs
  · rw [act_embed_amp_label h]
  · rw [map_zero]

/-- The measurement of `ref` and `flag` commutes with `amp`. -/
lemma measProj_amp {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U)
    (ψ : State (Size k n)) :
    measProj (rfW k n) 0 (act (embed (edW k n) U) ψ) =
      act (embed (edW k n) U) (measProj (rfW k n) 0 ψ) := by
  show act (embed (rfW k n) (proj 0)) (act (embed (edW k n) U) ψ) =
    act (embed (edW k n) U) (act (embed (rfW k n) (proj 0)) ψ)
  have hop : embed (rfW k n) (proj 0) * embed (edW k n) U =
      embed (edW k n) U * embed (rfW k n) (proj 0) := by
    refine AA.op_ext fun z => ?_
    obtain ⟨e, b, x, f, c, rfl⟩ := exists_label z
    exact measProj_amp_ket h e b x f c
  rw [← QFT.act_mul_apply, ← QFT.act_mul_apply, hop]

/-! ## `𝒜|0⟩` -/

variable {val : Qubits k → Qubits n} {U : Op (k + n)}

/-- The uniform superposition written by `amp`: `d^{−1/2} ∑_ℓ |ℓ⟩|α_ℓ^(n)⟩`. -/
abbrev written (val : Qubits k → Qubits n) : State (k + n) :=
  ∑ e, ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ • ket (Fin.append e (val e))

lemma input_written (val : Qubits k → Qubits n) :
    input (written val) =
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ • ∑ e : Qubits k, ket (label e (val e) 0 0 0) := by
  rw [input_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [written, written_apply val (fun _ => ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹), ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma act_prepOp_zero (h : IsAmp val U) :
    act (prepOp U) (ket 0) = outState (written val) := by
  rw [act_prepOp, act_outH_zero, map_smul, map_sum]
  simp_rw [act_embed_amp_label h, zero_add]
  rw [← input_written, (output_claim k n (written val)).2.1]

lemma good_part :
    measProj (rfW k n) 0 (outState (written val)) =
      ∑ e, (((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ * ((toNat (val e) : ℂ) / 2 ^ n)) •
        ket (label e (val e) 0 0 0) := by
  ext z
  obtain ⟨e, b, x, f, c, rfl⟩ := exists_label z
  rw [measProj_apply]
  by_cases hxf : x = 0 ∧ f = 0
  · obtain ⟨rfl, rfl⟩ := hxf
    have hg := good_label val (fun _ => ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹) e b c
    have hw := written_apply val (fun _ => ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹) e b
    simp only at hg hw
    rw [if_pos ((label_comp_rfW_eq_zero e b 0 0 c).2 ⟨rfl, rfl⟩), outState_label, hg, hw,
      ampl_zero_zero]
    by_cases hc : c = 0 <;> by_cases hb : b = val e <;> simp [hc, hb]
  · rw [if_neg (fun h => hxf ((label_comp_rfW_eq_zero e b x f c).1 h))]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
      ket_apply, label_eq_iff]
    symm
    refine Finset.sum_eq_zero fun e' _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨-, -, rfl, rfl, -⟩
    exact hxf ⟨rfl, rfl⟩

lemma good_part' :
    measProj (rfW k n) 0 (outState (written val)) =
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ •
        ∑ e, ((tilde val e : ℝ) : ℂ) • ket (label e (val e) 0 0 0) := by
  rw [good_part, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_smul, tilde]
  push_cast
  rfl

lemma norm_sq_sum_ket {m : ℕ} {ι : Type} [Fintype ι] (ℓ : ι → Qubits m)
    (hℓ : Function.Injective ℓ) (a : ι → ℂ) :
    ‖∑ i, a i • ket (ℓ i)‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ z, ‖(∑ i, a i • ket (ℓ i) : State m) z‖ ^ 2 =
      ∑ i, if z = ℓ i then ‖a i‖ ^ 2 else 0 := by
    intro z
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
      ket_apply, mul_ite, mul_one, mul_zero]
    by_cases hz : ∃ i, z = ℓ i
    · obtain ⟨i, rfl⟩ := hz
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [if_neg fun h => hj (hℓ h).symm]
      · simp
      · intro j _ hj
        rw [if_neg fun h => hj (hℓ h).symm]
      · simp
    · push_neg at hz
      simp [hz]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  simp

/-- **Claim `Prepare`.** -/
theorem prepare : Prepare := by
  intro k n val U h
  refine ⟨fun o => act_prepA o ancZero_ket_zero, act_prepOp_zero h, ?_, ?_⟩
  · rw [act_prepOp_zero h, good_part']
  · rw [goodProb_eq_norm, act_prepOp_zero h, good_part', norm_smul, mul_pow,
      norm_sq_sum_ket (fun e => label e (val e) 0 0 0)
        (fun e e' he => (label_eq_iff.1 he).1), norm2_sq]
    have h2 : ‖((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 ^ k := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by positivity), one_div]
    rw [h2]
    have h3 : ∀ e, ‖((tilde val e : ℝ) : ℂ)‖ ^ 2 = tilde val e ^ 2 := fun e => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [h3]
    ring

/-! ## The plane of `𝒜|0⟩` -/

lemma prepOp_unitary (h : IsAmp val U) : prepOp U ∈ unitaryGroup (Qubits (Size k n)) ℂ :=
  mul_mem (mul_mem (evalG_unitary _) (embed_mem_unitaryGroup _ (amp_unitary h))) (evalG_unitary _)

/-- `amp` sends the good part to the target: `|ℓ⟩|α_ℓ^(n)⟩|0⟩|0⟩|0⟩ ↦ |ℓ⟩|0⟩|0⟩|0⟩|0⟩`. -/
lemma reset_good (h : IsAmp val U) (s : ℂ) :
    act (embed (edW k n) U) (s • ∑ e, ((tilde val e : ℝ) : ℂ) • ket (label e (val e) 0 0 0)) =
      s • ∑ e, ((tilde val e : ℝ) : ℂ) • ket (label e 0 0 0 0) := by
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, act_embed_amp_label h]
  have : val e + val e = 0 := funext fun i => by
    have := bit_restore_b 0 (val e i)
    simpa using this
  rw [this]

lemma placed_normalized (v : Qubits k → ℝ) :
    placed (n := n) (normalized v) =
      ((norm2 v : ℝ) : ℂ)⁻¹ • ∑ e, ((v e : ℝ) : ℂ) • ket (label e 0 0 0 0) := by
  rw [placed, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [normalized, PiLp.smul_apply, QPE.sum_smul_ket_apply, smul_eq_mul, mul_smul]

/-- **The decomposition.** With the hypotheses of `Amplify`: a unit bad state with no good part such
that every run is `2^{−n(2m+1)/2}(sin((2m+1)θ) (α̃/‖α̃‖₂) ⊗ |0⟩ + cos((2m+1)θ)|bad⟩)`, and AA's program
has success probability `sin²((2m+1)θ)`. -/
lemma decomp (h : IsAmp val U) (hne : ∃ e, val e ≠ 0) {θ : ℝ}
    (hθ : Real.sin θ ^ 2 = norm2 (tilde val) ^ 2 / 2 ^ k) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    ∃ bad : State (Size k n), ‖bad‖ = 1 ∧ measProj (rfW k n) 0 bad = 0 ∧
      (∀ (m : ℕ) (o : Fin (2 * m + 1) → Fin n → Fin 2),
        act ((bbRun k n m o).eval U) (ket 0) =
          branchScale n ^ (2 * m + 1) •
            ((Real.sin ((2 * m + 1) * θ) : ℂ) • placed (normalized (tilde val)) +
              (Real.cos ((2 * m + 1) * θ) : ℂ) • bad)) ∧
      ∀ m : ℕ, AA.goodProb (goodχ k n)
        ((AA.aaProgram (Size k n) m).run (AA.boxes (prepOp U) (goodχ k n)) (ket 0)) =
          Real.sin ((2 * m + 1) * θ) ^ 2 := by
  set K := AA.goodSub (goodχ k n)
  set ψ := act (prepOp U) (ket 0) with hψdef
  set a := norm2 (tilde val) ^ 2 / 2 ^ k with hadef
  set S := norm2 (tilde val) with hS
  have hU := prepOp_unitary h
  have hψ1 : ‖ψ‖ = 1 := AA.norm_act_ket_zero hU
  have hga : AA.goodProb (goodχ k n) ψ = a := (prepare k n val U h).2.2.2
  have ha0 : 0 < a := a_pos hne
  have ha1 : a < 1 := a_lt_one val
  have hS0 : 0 < S := norm2_tilde_pos hne
  have hsin : Real.sin θ = Real.sqrt a := by
    rw [← hθ, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]))]
  have hcos : Real.cos θ = Real.sqrt (1 - a) := by
    have h1 : Real.cos θ ^ 2 = 1 - a := by
      have := Real.sin_sq_add_cos_sq θ
      linarith
    rw [← h1, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩)]
  have hsa : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hca : (0 : ℝ) < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hng : ‖ROT2.good K ψ‖ = Real.sqrt a := by
    have h1 : ‖ROT2.good K ψ‖ ^ 2 = a := (AE.norm_good_sq (goodχ k n) ψ).trans hga
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hnb : ‖ROT2.bad K ψ‖ = Real.sqrt (1 - a) := by
    have h1 : ‖ROT2.bad K ψ‖ ^ 2 = 1 - a := by
      rw [AE.norm_bad_sq (goodχ k n) ψ hψ1, hga]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  set g := ((Real.sqrt a : ℝ) : ℂ)⁻¹ • ROT2.good K ψ with hgdef
  set b := ((Real.sqrt (1 - a) : ℝ) : ℂ)⁻¹ • ROT2.bad K ψ with hbdef
  have hgK : g ∈ K := Submodule.smul_mem _ _ (ROT2.good_mem _ _)
  have hbK : b ∈ Kᗮ := Submodule.smul_mem _ _ (ROT2.bad_mem _ _)
  have hg1 : ‖g‖ = 1 := by
    rw [hgdef, norm_smul, hng, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsa,
      inv_mul_cancel₀ hsa.ne']
  have hb1 : ‖b‖ = 1 := by
    rw [hbdef, norm_smul, hnb, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hca,
      inv_mul_cancel₀ hca.ne']
  have hdec : ψ = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b := by
    rw [hsin, hcos, hgdef, hbdef, smul_smul, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hsa.ne'),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hca.ne'), one_smul, one_smul]
    exact (ROT2.good_add_bad _ _).symm
  have hrot := fun m => AA.rotation_proof (Size k n) (prepOp U) (goodχ k n) g b θ hU hgK hbK hg1 hb1
    hdec m
  -- the good part explicitly
  have hgood : ROT2.good K ψ = measProj (rfW k n) 0 ψ := by
    rw [ROT2.good, AA.starProjection_goodSub_apply, measProj_eq_goodMat]
  have hsqrt : ((Real.sqrt a : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ = ((S : ℝ) : ℂ)⁻¹ := by
    have h2k : (0 : ℝ) < Real.sqrt (2 ^ k) := Real.sqrt_pos.2 (by positivity)
    have hsa' : Real.sqrt a = S / Real.sqrt (2 ^ k) := by
      rw [hadef, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hS0.le]
    rw [hsa', ← mul_inv, ← Complex.ofReal_mul, div_mul_cancel₀ _ h2k.ne']
  have hgU : act (embed (edW k n) U) g = placed (normalized (tilde val)) := by
    rw [hgdef, hgood, hψdef, act_prepOp_zero h, good_part', smul_smul, hsqrt, reset_good h,
      placed_normalized]
  -- the bad part after the reset
  set bad := act (embed (edW k n) U) b with hbad
  have hbad1 : ‖bad‖ = 1 := by
    rw [hbad, AA.norm_act_unitary (embed_mem_unitaryGroup _ (amp_unitary h)), hb1]
  have hPb : measProj (rfW k n) 0 b = 0 := by
    ext z
    rw [measProj_apply]
    split_ifs with hz
    · have hzK : ket z ∈ K := Submodule.subset_span ⟨z, (goodχ_eq_one_iff z).2 hz, rfl⟩
      have := Submodule.inner_right_of_mem_orthogonal hzK hbK
      rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul] at this
      exact this
    · rfl
  have hPbad : measProj (rfW k n) 0 bad = 0 := by
    rw [hbad, measProj_amp h, hPb, map_zero]
  refine ⟨bad, hbad1, hPbad, fun m o => ?_, fun m => (hrot m).2⟩
  rw [reduceToAA k n val U h m o, (hrot m).1, map_add,
    map_smul (act (embed (edW k n) U)) ((Real.sin ((2 * m + 1) * θ) : ℝ) : ℂ) g,
    map_smul (act (embed (edW k n) U)) ((Real.cos ((2 * m + 1) * θ) : ℝ) : ℂ) b, hgU]

/-- **Claim `Amplify`.** -/
theorem amplify : Amplify := by
  intro k n val U h hne θ hθ hθ0 hθ1
  obtain ⟨bad, h1, h2, h3, -⟩ := decomp h hne hθ hθ0 hθ1
  exact ⟨bad, h1, h2, h3⟩

/-! ## Success -/

lemma norm_branchScale_sq (n : ℕ) : ‖branchScale n‖ ^ 2 = (1 / 2 : ℝ) ^ n := by
  have h := congrArg (‖·‖) (branchScale_mul_self n)
  simp only [norm_mul, norm_inv, norm_pow, RCLike.norm_ofNat] at h
  rw [sq, h, one_div, inv_pow]

lemma placed_good (h : IsAmp val U) (hne : ∃ e, val e ≠ 0) :
    measProj (rfW k n) 0 (placed (normalized (tilde val))) = placed (normalized (tilde val)) ∧
      ‖placed (n := n) (normalized (tilde val))‖ = 1 := by
  constructor
  · rw [placed, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, measProj_label, if_pos ⟨rfl, rfl⟩]
  · have hS0 := norm2_tilde_pos hne
    have hn : ‖∑ e, ((tilde val e : ℝ) : ℂ) • ket (label e (0 : Qubits n) 0 0 0)‖ =
        norm2 (tilde val) := by
      have h2 := norm_sq_sum_ket (fun e => label e (0 : Qubits n) 0 0 0)
        (fun e e' he => (label_eq_iff.1 he).1) (fun e => ((tilde val e : ℝ) : ℂ))
      have h3 : ∀ e, ‖((tilde val e : ℝ) : ℂ)‖ ^ 2 = tilde val e ^ 2 := fun e => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [h3] at h2
      rw [← norm2_sq] at h2
      exact (sq_eq_sq₀ (norm_nonneg _) (norm2_nonneg _)).1 h2
    rw [placed_normalized, norm_smul, hn, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS0, inv_mul_cancel₀ hS0.ne']

/-- **Claim `Success`.** -/
theorem success : Success := by
  intro k n val U h hne θ hθ hθ0 hθ1
  obtain ⟨bad, -, hPbad, hrun, hgp⟩ := decomp h hne hθ hθ0 hθ1
  obtain ⟨hPpl, hpl1⟩ := placed_good (n := n) h hne
  have hP : ∀ (m : ℕ) (o : Fin (2 * m + 1) → Fin n → Fin 2),
      measProj (rfW k n) 0 (act ((bbRun k n m o).eval U) (ket 0)) =
        (branchScale n ^ (2 * m + 1) * (Real.sin ((2 * m + 1) * θ) : ℂ)) •
          placed (normalized (tilde val)) := by
    intro m o
    rw [hrun m o, map_smul, map_add, map_smul, map_smul, hPpl, hPbad, smul_zero, add_zero,
      smul_smul]
  have hprob : ∀ m : ℕ, succProb k n m U = Real.sin ((2 * m + 1) * θ) ^ 2 := by
    intro m
    have hterm : ∀ o : Fin (2 * m + 1) → Fin n → Fin 2,
        prob (measProj (rfW k n)) (act ((bbRun k n m o).eval U) (ket 0)) 0 =
          (1 / 2 : ℝ) ^ (n * (2 * m + 1)) * Real.sin ((2 * m + 1) * θ) ^ 2 := by
      intro o
      have hb : (‖branchScale n‖ ^ (2 * m + 1)) ^ 2 = (1 / 2 : ℝ) ^ (n * (2 * m + 1)) := by
        rw [← pow_mul, mul_comm (2 * m + 1) 2, pow_mul, norm_branchScale_sq, ← pow_mul]
      rw [prob, hP, norm_smul, hpl1, mul_one, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, hb]
    rw [succProb, Finset.sum_congr rfl fun o _ => hterm o, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
    have : ((2 ^ n) ^ (2 * m + 1) : ℕ) * (1 / 2 : ℝ) ^ (n * (2 * m + 1)) = 1 := by
      push_cast
      rw [← pow_mul, ← mul_pow]
      norm_num
    rw [this, one_mul]
  refine ⟨hprob, ?_, fun m o hs => ?_⟩
  · have hθpos : 0 < θ := by
      rcases hθ0.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have := a_pos hne
        rw [← hθ, ← h', Real.sin_zero] at this
        norm_num at this
    rw [hprob, ← hgp]
    exact AA.theorem2_bound (a_pos hne) hθ hθpos hθ1 (prepOp_unitary h) (goodχ k n)
      ((prepare k n val U h).2.2.2)
  · set z : ℂ := branchScale n ^ (2 * m + 1) * (Real.sin ((2 * m + 1) * θ) : ℂ)
    have hz : z ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.ofReal_ne_zero.2 hs)
      rw [← sqrt_two_pow']
      exact inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
    refine ⟨(‖z‖ : ℂ)⁻¹ * z, ?_, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
    · rw [post, hP m o, norm_smul, hpl1, mul_one, smul_smul]

end

end QCertBench.BBSTATEPREP
