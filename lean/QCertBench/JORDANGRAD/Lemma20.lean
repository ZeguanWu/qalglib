import QCertBench.JORDANGRAD.Readout

/-!
# JORDANGRAD: Algorithm 2 and Lemma 20

* `run`: claim `Run`, the program's state.
* `idealProduct`, `idealReadout`: the claims on the ideal state.
* `closeness`: claim `Closeness`, GAW17's last display of Lemma 20's proof.
* `perturbation`: claim `Perturbation`.
* `lemma20`: GAW17 Lemma 20. `coreLemma8`: AGGW22 Lemma 8.
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix

noncomputable section

variable {d n : ℕ}

/-! ## Circuits on other wires -/

lemma embed_embed {k m N : ℕ} (f : Fin m ↪ Fin N) (w : Fin k ↪ Fin m) (U : Op k) :
    embed f (embed w U) = embed (w.trans f) U := by
  ext x y
  have hR : embed (w.trans f) U x y =
      if Agree (w.trans f) x y then U (x ∘ (w.trans f)) (y ∘ (w.trans f)) else 0 :=
    embed_apply _ _ _ _
  rw [hR, embed_apply f]
  by_cases h : Agree (w.trans f) x y
  · have hf : Agree f x y := fun j hj => h j fun i => hj (w i)
    have hw : Agree w (x ∘ f) (y ∘ f) := fun j hj => h (f j) fun i he => hj i (f.injective he)
    rw [if_pos hf, embed_apply, if_pos hw, if_pos h]
    rfl
  · rw [if_neg h]
    by_cases hf : Agree f x y
    · rw [if_pos hf, embed_apply, if_neg]
      intro hw
      apply h
      intro j hj
      by_cases hex : ∃ j', f j' = j
      · obtain ⟨j', rfl⟩ := hex
        exact hw j' fun i he => hj i (by rw [Function.Embedding.trans_apply, he])
      · exact hf j fun i he => hex ⟨i, he⟩
    · rw [if_neg hf]

lemma eval_mapWires {G : ℕ → Type} (I : ∀ k, G k → Op k) {m N : ℕ} (f : Fin m ↪ Fin N)
    (C : Circuit G m) :
    Circuit.eval I (Circuit.mapWires f C) = embed f (Circuit.eval I C) := by
  induction C with
  | nil =>
    rw [Circuit.mapWires, List.map_nil, Circuit.eval_nil, Circuit.eval_nil, embed_one]
  | cons i C ih =>
    rw [Circuit.mapWires, List.map_cons, Circuit.eval_cons, ← Circuit.mapWires, ih,
      Circuit.eval_cons, embed_mul, Instr.eval, Instr.eval, embed_embed]

lemma eval_flat (W : Op (d * n)) (C : Circuit Gate n) (l : List (Fin d)) :
    Program.eval (fun _ => W) (l.flatMap fun i =>
      (Program.ofCircuit (Circuit.mapWires (regWire d n i) C) : JProgram d n)) =
      (l.map fun i => embed (regWire d n i) (Circuit.eval (fun _ g => g.mat) C)).reverse.prod := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, AA.Program.eval_append, ih, AA.Program.eval_ofCircuit, eval_mapWires,
      List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]

lemma prod_reverse_smul {R : Type*} [Ring R] [Algebra ℂ R] (c : ℂ) (E : Fin d → R)
    (l : List (Fin d)) :
    (l.map fun i => c • E i).reverse.prod = c ^ l.length • (l.map E).reverse.prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, ih, List.map_cons,
      List.reverse_cons, List.prod_append, List.prod_singleton, List.length_cons, smul_mul_smul_comm,
      pow_succ]

lemma eval_iqftLayer (W : Op (d * n)) :
    Program.eval (fun _ => W) (iqftLayer d n) =
      Complex.exp (((d : ℝ) * gridAngle n : ℝ) * Complex.I) • onRegisters d (qftG n)ᴴ := by
  rw [iqftLayer, eval_flat, eval_gridIQFT]
  simp_rw [embed_smul]
  rw [prod_reverse_smul, List.length_finRange, onRegisters, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-! ## The run -/

lemma run_hLayer_oracle {W : Op (d * n)} {θ : Qubits (d * n) → ℝ} (hW : IsPhaseBox W θ) :
    (hLayer d n ++ oracleCall d n).run (fun _ => W) (ket 0) = uniformPhase θ := by
  have hO : Program.eval (fun _ => W) (oracleCall d n) = W := by
    rw [oracleCall, AA.Program.eval_cons, AA.Program.eval_nil, one_mul]
    exact embed_refl W
  rw [Program.run, AA.Program.eval_append, hO, hLayer, AA.Program.eval_ofCircuit, QFT.act_mul_apply,
    QPE.act_hadamards_zero, uniformPhase, map_smul, map_sum]
  simp_rw [hW _]

theorem run : Run := by
  intro d n W θ hW
  have hfin : finalState d n W = Complex.exp (((d : ℝ) * gridAngle n : ℝ) * Complex.I) •
      act (onRegisters d (qftG n)ᴴ) (uniformPhase θ) := by
    have h1 : act (Program.eval (fun _ => W) (hLayer d n ++ oracleCall d n)) (ket 0) =
        uniformPhase θ := run_hLayer_oracle hW
    rw [finalState, jordanProgram, Program.run, AA.Program.eval_append, eval_iqftLayer,
      QFT.act_mul_apply, act_smul, ContinuousLinearMap.smul_apply, h1]
  refine ⟨run_hLayer_oracle hW, hfin, fun a => ?_⟩
  rw [outcomeProb, hfin, measureProb_smul (norm_exp_mul_I _)]

/-! ## The ideal state -/

theorem idealProduct : IdealProduct :=
  ⟨fun _ _ c g => uniformPhase_ideal c g, fun _ _ M v => act_onRegisters_regProd M v,
    act_qftG_regIdeal⟩

lemma norm_act_onRegisters (χ : State (d * n)) : ‖act (onRegisters d (qftG n)ᴴ) χ‖ = ‖χ‖ :=
  AA.norm_act_unitary (onRegisters_mem_unitaryGroup (conjTranspose_qftG_mem_unitaryGroup n)) χ

lemma eventProb_ideal (c : ℝ) (g : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    eventProb (act (onRegisters d (qftG n)ᴴ)
        (uniformPhase fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c)))
      (fun a => δ < |gridVec a i - g i|) =
    ∑ b ∈ Finset.univ.filter (fun b : Qubits n => δ < |gridPt b - g i|),
      ‖QPE.amp n (g i + gridOffset n) (toNat b)‖ ^ 2 := by
  set w : Fin d → State n := fun j => act (qftG n)ᴴ (regIdeal n (g j)) with hw
  have hunit : ∀ j, ‖w j‖ = 1 := fun j => by
    rw [hw]
    exact (AA.norm_act_unitary (conjTranspose_qftG_mem_unitaryGroup n) _).trans (norm_regIdeal _)
  rw [uniformPhase_ideal, map_smul, act_onRegisters_regProd, eventProb]
  simp_rw [measureProb_smul (norm_exp_two_pi _), measureProb_eq]
  have h := sum_norm_regProd w hunit i (fun b => δ < |gridPt b - g i|)
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [hw, norm_act_qftG_regIdeal]

theorem idealReadout : IdealReadout := by
  intro d n c g hg i
  have hγ : |g i| ≤ 1 / 3 := (norm_le_pi_norm g i).trans hg
  obtain ⟨h4, h3⟩ := readout_tail n hγ
  rw [eventProb_ideal, eventProb_ideal]
  exact ⟨h4, h3⟩

/-! ## Closeness (GAW17, the last display of Lemma 20's proof) -/

/-- `|e^{iz} - e^{iy}| ≤ |z - y|`, for `z = 2πθ`, `y = 2πθ'`. -/
lemma norm_exp_sub_exp_le (θ θ' : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (θ' : ℂ))‖ ≤ 2 * Real.pi * |θ - θ'| := by
  have e : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (θ' : ℂ)) = QPE.ex θ' * (QPE.ex (θ - θ') - 1) := by
    rw [mul_sub, mul_one, ← QPE.ex_add, add_sub_cancel]
    rfl
  rw [e, norm_mul, QPE.norm_ex, one_mul, QPE.norm_ex_sub_one]
  have := QPE.abs_sin_pi_mul_le (θ - θ')
  linarith

lemma norm_exp_sub_exp_le_two (θ θ' : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (θ' : ℂ))‖ ≤ 2 := by
  calc _ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ +
        ‖Complex.exp (2 * Real.pi * Complex.I * (θ' : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by
      rw [norm_exp_two_pi, norm_exp_two_pi]
      norm_num

lemma card_bad_le {p : Qubits (d * n) → Prop} (h : AllButFraction p)
    [DecidablePred fun a => ¬ p a] :
    ((Finset.univ.filter fun a => ¬ p a).card : ℝ) ≤ (1 / 1000) * 2 ^ (d * n) := by
  unfold AllButFraction at h
  convert h

theorem closeness_bound (c : ℝ) (g : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (h : AllButFraction (fun a : Qubits (d * n) =>
      |f (gridVec a) - g ⬝ᵥ gridVec a - c| ≤ 1 / (42 * Real.pi * 2 ^ n))) :
    ‖uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * f (gridVec a)) -
      uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c))‖ ^ 2 ≤
        1 / 441 + 1 / 250 := by
  classical
  have hN : (0 : ℝ) < 2 ^ (d * n) := by positivity
  have hπ := Real.pi_pos
  set p : Qubits (d * n) → Prop := fun a =>
    |f (gridVec a) - g ⬝ᵥ gridVec a - c| ≤ 1 / (42 * Real.pi * 2 ^ n) with hp
  have hterm : ∀ a : Qubits (d * n),
      ‖(uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * f (gridVec a)) -
        uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c))) a‖ ^ 2 ≤
      (2 ^ (d * n))⁻¹ * (1 / 441 + if ¬ p a then 4 else 0) := by
    intro a
    rw [PiLp.sub_apply, uniformPhase_apply, uniformPhase_apply, ← mul_sub, norm_mul, mul_pow,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hN.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set E := ‖Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * f (gridVec a) : ℝ) : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I *
        (((2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c) : ℝ) : ℂ))‖ with hE
    by_cases hpa : p a
    · rw [if_neg (not_not.2 hpa), add_zero]
      have h1 := norm_exp_sub_exp_le ((2 : ℝ) ^ n * f (gridVec a))
        ((2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c))
      have h2 : 2 * Real.pi * |(2 : ℝ) ^ n * f (gridVec a) - 2 ^ n * (g ⬝ᵥ gridVec a + c)| ≤
          1 / 21 := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n),
          show f (gridVec a) - (g ⬝ᵥ gridVec a + c) = f (gridVec a) - g ⬝ᵥ gridVec a - c by ring]
        have h3 : |f (gridVec a) - g ⬝ᵥ gridVec a - c| ≤ 1 / (42 * Real.pi * 2 ^ n) := hpa
        calc 2 * Real.pi * ((2 : ℝ) ^ n * |f (gridVec a) - g ⬝ᵥ gridVec a - c|)
            ≤ 2 * Real.pi * ((2 : ℝ) ^ n * (1 / (42 * Real.pi * 2 ^ n))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 1 / 21 := by
              field_simp
              norm_num
      have h4 : E ≤ 1 / 21 := h1.trans h2
      calc E ^ 2 ≤ (1 / 21) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
        _ = 1 / 441 := by norm_num
    · rw [if_pos hpa]
      have h1 : E ≤ 2 := norm_exp_sub_exp_le_two _ _
      have : E ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      norm_num at this ⊢
      linarith
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hb := card_bad_le h
  have hb' : ((Finset.univ.filter fun a => ¬ p a).card : ℝ) ≤ (1 / 1000) * 2 ^ (d * n) := hb
  have hcast : ((2 ^ (d * n) : ℕ) : ℝ) = 2 ^ (d * n) := by norm_cast
  rw [hcast, inv_mul_le_iff₀ hN]
  nlinarith

theorem closeness : Closeness :=
  ⟨by norm_num, fun _ _ c g f h => closeness_bound c g f h⟩

/-! ## Perturbation -/

theorem perturbation : Perturbation := by
  intro d n χ χ' E _ hχ hχ'
  set D : Qubits (d * n) → ℝ := fun a => ‖χ a‖ ^ 2 - ‖χ' a‖ ^ 2 with hD
  have hdiff : eventProb χ E - eventProb χ' E = ∑ a ∈ Finset.univ.filter E, D a := by
    simp only [eventProb, measureProb_eq, hD]
    rw [Finset.sum_sub_distrib]
  have hs1 := sum_measureProb hχ
  have hs2 := sum_measureProb hχ'
  simp_rw [measureProb_eq] at hs1 hs2
  have hzero : ∑ a, D a = 0 := by
    simp only [hD]
    rw [Finset.sum_sub_distrib, hs1, hs2, sub_self]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ E D
  rw [hzero] at hsplit
  set A := ∑ a ∈ Finset.univ.filter E, D a with hA
  set B := ∑ a ∈ Finset.univ.filter (fun a => ¬ E a), D a with hB
  have hAB : |A| = |B| := by
    have : A = -B := by linarith
    rw [this, abs_neg]
  have hsum : |A| + |B| ≤ ∑ a, |D a| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ E fun a => |D a|]
    exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
  set u : Qubits (d * n) → ℝ := fun a => ‖χ a‖ + ‖χ' a‖ with hu
  set e : Qubits (d * n) → ℝ := fun a => ‖(χ - χ') a‖ with he
  have hpt : ∀ a, |D a| ≤ u a * e a := by
    intro a
    have h1 : D a = (‖χ a‖ + ‖χ' a‖) * (‖χ a‖ - ‖χ' a‖) := by
      simp only [hD]
      ring
    rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖χ a‖ + ‖χ' a‖)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show e a = ‖χ a - χ' a‖ by simp [he]]
    exact abs_norm_sub_norm_le _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u e
  have hu2 : ∑ a, u a ^ 2 ≤ 4 := by
    calc ∑ a, u a ^ 2 ≤ ∑ a, (2 * ‖χ a‖ ^ 2 + 2 * ‖χ' a‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          simp only [hu]
          nlinarith [sq_nonneg (‖χ a‖ - ‖χ' a‖)]
      _ = 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2]
          norm_num
  have he2 : ∑ a, e a ^ 2 = ‖χ - χ'‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
  have hX : (∑ a, u a * e a) ^ 2 ≤ (2 * ‖χ - χ'‖) ^ 2 := by
    rw [mul_pow, ← he2]
    have h0 : 0 ≤ ∑ a, e a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    nlinarith
  have hX0 : 0 ≤ ∑ a, u a * e a := Finset.sum_nonneg fun a _ => by positivity
  have hX1 : ∑ a, u a * e a ≤ 2 * ‖χ - χ'‖ :=
    (pow_le_pow_iff_left₀ hX0 (by positivity) (by norm_num)).1 hX
  rw [hdiff]
  have htotal : ∑ a, |D a| ≤ ∑ a, u a * e a := Finset.sum_le_sum fun a _ => hpt a
  linarith

/-! ## Lemma 20 and AGGW22 Lemma 8 -/

lemma eventProb_finalState {W : Op (d * n)} {θ : Qubits (d * n) → ℝ} (hW : IsPhaseBox W θ)
    (E : Qubits (d * n) → Prop) [DecidablePred E] :
    eventProb (finalState d n W) E =
      eventProb (act (onRegisters d (qftG n)ᴴ) (uniformPhase θ)) E := by
  obtain ⟨-, -, h⟩ := run d n W θ hW
  exact Finset.sum_congr rfl fun a _ => h a

theorem lemma20 : Lemma20 := by
  intro d n c g f W hg hclose hW i
  rw [eventProb_finalState hW]
  set φ := uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * f (gridVec a)) with hφ
  set ψ := uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c)) with hψ
  have hdist : ‖φ - ψ‖ ≤ 1 / 12 := by
    have h := closeness_bound c g f hclose
    have h' : ‖φ - ψ‖ ^ 2 ≤ (1 / 12) ^ 2 := h.trans (by norm_num)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h'
  have hact : act (onRegisters d (qftG n)ᴴ) φ - act (onRegisters d (qftG n)ᴴ) ψ =
      act (onRegisters d (qftG n)ᴴ) (φ - ψ) := (map_sub _ _ _).symm
  have hper := perturbation d n (act (onRegisters d (qftG n)ᴴ) φ)
    (act (onRegisters d (qftG n)ᴴ) ψ) (fun a => 4 / 2 ^ n < |gridVec a i - g i|)
    (by rw [norm_act_onRegisters, hφ, norm_uniformPhase])
    (by rw [norm_act_onRegisters, hψ, norm_uniformPhase])
  rw [hact, norm_act_onRegisters] at hper
  have hid := (idealReadout d n c g hg i).1
  rw [← hψ] at hid
  have := (abs_le.1 hper).2
  linarith

theorem coreLemma8 : CoreLemma8 := by
  intro d n g ψ hg hψ hclose i
  have hid := (idealReadout d n 0 g hg i).2
  simp only [add_zero] at hid
  have hper := perturbation d n (act (onRegisters d (qftG n)ᴴ) ψ)
    (act (onRegisters d (qftG n)ᴴ)
      (uniformPhase fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a)))
    (fun a => 3 / 2 ^ n < |gridVec a i - g i|)
    (by rw [norm_act_onRegisters, hψ])
    (by rw [norm_act_onRegisters, norm_uniformPhase])
  have := (abs_le.1 hper).2
  linarith

end

end QCertBench.JORDANGRAD
