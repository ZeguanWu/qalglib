import QCertBench.AE.Theorem12
import QCertBench.QPE.Main

/-!
# AE: `Est_Amp` for `M = 2^m`, as a program

* `eval_ctrlZeroRefl`: controlled-`(−S₀)` from elementary gates.
* `eval_ctrlIter`: a round performs controlled-`Q` when `𝒜` is unitary: on control `0`, `𝒜` and `𝒜⁻¹`
  cancel.
* `eval_powersQ`: step 3 is QPE's step 2 with the devices controlled-`Q^{2^j}`, so it is KICKBACK's
  `∑_x |x⟩⟨x| ⊗ Q^x` (QPE's `eval_powers`).
* `run_estAmpProgram`: the program on `|0⟩` is QPE's on `|0⟩𝒜|0⟩`.
* `programProb_eq`: QPE's `Coherent` state and BHMTPHASE's `RegisterForm` give the probabilities.
* `countsClaim`: the calls, counted from the program.
-/

namespace QCertBench.AE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT QCertBench.QPE QCertBench.KICKBACK Matrix
open scoped InnerProductSpace Kronecker

noncomputable section

variable {n : ℕ}

/-! ## Placing a program on other wires -/

/-- A gate on wires of wires. -/
lemma embed_trans {k l w : ℕ} (e : Fin k ↪ Fin l) (f : Fin l ↪ Fin w) (A : Op k) :
    embed (e.trans f) A = embed f (embed e A) := by
  ext x y
  rw [embed_apply, embed_apply, embed_apply]
  have hiff : Agree (e.trans f) x y ↔ Agree f x y ∧ Agree e (x ∘ f) (y ∘ f) := by
    constructor
    · intro h
      refine ⟨fun j hj => h j fun i hi => hj (e i) hi, fun j hj => ?_⟩
      refine h (f j) fun i hi => hj i ?_
      exact f.injective hi
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjr : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hjr
        exact h2 i fun i' hi' => hj i' (by rw [Function.Embedding.trans_apply, hi'])
      · exact h1 j fun i hi => hjr ⟨i, hi⟩
  by_cases h : Agree (e.trans f) x y
  · obtain ⟨h1, h2⟩ := hiff.1 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : Agree f x y
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hiff.2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

section Wires

variable {G : ℕ → Type} (I : ∀ k, G k → Op k)

lemma eval_mapWires {l w : ℕ} (f : Fin l ↪ Fin w) (C : Circuit G l) :
    Circuit.eval I (Circuit.mapWires f C) = embed f (Circuit.eval I C) := by
  induction C with
  | nil =>
    show (1 : Op w) = embed f 1
    rw [embed_one]
  | cons i C ih =>
    show Circuit.eval I (Circuit.mapWires f C) * embed (i.wires.trans f) (I i.arity i.gate) =
      embed f (Circuit.eval I C * embed i.wires (I i.arity i.gate))
    rw [ih, embed_trans, embed_mul]

lemma count_mapWires (p : ∀ k, G k → Bool) {l w : ℕ} (f : Fin l ↪ Fin w) (C : Circuit G l) :
    Circuit.count p (Circuit.mapWires f C) = Circuit.count p C := by
  unfold Circuit.count Circuit.mapWires
  rw [List.countP_map]
  rfl

end Wires

/-! ## Controlled-`(−S₀)` -/

lemma exists_append_one (z : Qubits (1 + n)) :
    ∃ (b : Fin 2) (u : Qubits n), z = Fin.append ![b] u := by
  refine ⟨z (Fin.castAdd n 0), fun j => z (Fin.natAdd 1 j), ?_⟩
  rw [eq_append_iff]
  refine ⟨funext fun i => ?_, rfl⟩
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- Operators on `1 + n` qubits agree if they agree on the states `|b⟩|u⟩`. -/
lemma op_ext_one {A B : Op (1 + n)}
    (h : ∀ (b : Fin 2) (u : Qubits n), act A (tensor (ket ![b]) (ket u)) =
      act B (tensor (ket ![b]) (ket u))) : A = B := by
  refine QFT.op_ext_ket fun z => ?_
  obtain ⟨b, u, rfl⟩ := exists_append_one z
  rw [← tensor_ket]
  exact h b u

lemma act_embed_natAdd {k l : ℕ} (A : Op l) (v : State k) (u : State l) :
    act (embed (Fin.natAddEmb k) A) (tensor v u) = tensor v (act A u) := by
  rw [embed_natAddEmb, act_reindex_kronecker, act_one]
  rfl

lemma comp_mcz_wires (b : Fin 2) (u : Qubits n) :
    (∀ i, (Fin.append ![b] u ∘ (finCongr (mcz_arity' n)).toEmbedding) i = 1) ↔
      b = 1 ∧ ∀ j, u j = 1 := by
  constructor
  · intro h
    have hall : ∀ z : Fin (1 + n), (Fin.append ![b] u : Qubits (1 + n)) z = 1 := by
      intro z
      have := h ((finCongr (mcz_arity' n)).symm z)
      simpa using this
    refine ⟨?_, fun j => ?_⟩
    · have := hall (Fin.castAdd n 0)
      rwa [Fin.append_left] at this
    · have := hall (Fin.natAdd 1 j)
      rwa [Fin.append_right] at this
  · rintro ⟨rfl, hu⟩ i
    show (Fin.append ![(1 : Fin 2)] u : Qubits (1 + n)) _ = 1
    generalize (finCongr (mcz_arity' n)).toEmbedding i = z
    induction z using Fin.addCases with
    | left z =>
      rw [Fin.append_left, Fin.fin_one_eq_zero z]
      rfl
    | right z => rw [Fin.append_right]; exact hu z

lemma act_phase_wire0 (b : Fin 2) (u : Qubits n) :
    act (embed (AA.wire (Fin.castAdd n 0)) (Gate.phase Real.pi).mat)
        (ket (Fin.append ![b] u) : State (1 + n)) =
      (if b = 1 then (-1 : ℂ) else 1) • ket (Fin.append ![b] u) := by
  rw [AA.act_embed_ket_of_diag _ _ AA.act_phasePi]
  congr 1
  unfold AA.allOnesSign
  have : ((Fin.append ![b] u : Qubits (1 + n)) ∘ AA.wire (Fin.castAdd n 0)) = ![b] := by
    funext i
    show (Fin.append ![b] u : Qubits (1 + n)) (Fin.castAdd n 0) = _
    rw [Fin.append_left, Fin.fin_one_eq_zero i]
  rw [this]
  simp

/-- The `X` layer on the target wires, as an operator. -/
lemma act_layer (v : State 1) (u : Qubits n) :
    act (embed (Fin.natAddEmb 1) (Circuit.eval (fun _ g => g.mat) (AA.xLayer n)))
        (tensor v (ket u)) = tensor v (ket fun j => 1 - u j) := by
  rw [act_embed_natAdd, AA.act_xLayer]

/-- `R_π` with `n` controls on all `1 + n` wires. -/
lemma act_mcz_all (b : Fin 2) (u : Qubits n) :
    act (embed (finCongr (mcz_arity' n)).toEmbedding (AA.mcz n).2.mat)
        (tensor (ket ![b]) (ket u)) =
      (if b = 1 ∧ ∀ j, u j = 1 then (-1 : ℂ) else 1) • tensor (ket ![b]) (ket u) := by
  rw [tensor_ket, AA.act_embed_ket_of_diag _ _ (AA.act_mcz n)]
  congr 1
  unfold AA.allOnesSign
  simp only [comp_mcz_wires]

lemma eval_ctrlZeroRefl_eq (n : ℕ) :
    Circuit.eval (fun _ g => g.mat) (ctrlZeroRefl n) =
      embed (AA.wire (Fin.castAdd n 0)) (Gate.phase Real.pi).mat *
        (embed (Fin.natAddEmb 1) (Circuit.eval (fun _ g => g.mat) (AA.xLayer n)) *
          (embed (finCongr (mcz_arity' n)).toEmbedding (AA.mcz n).2.mat *
            embed (Fin.natAddEmb 1) (Circuit.eval (fun _ g => g.mat) (AA.xLayer n)))) := by
  rw [ctrlZeroRefl, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, eval_mapWires]
  congr 1
  · rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
    rfl
  · congr 1
    rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
    rfl

/-- `ctrlZeroRefl` is controlled-`(2|0⟩⟨0| − I)`. -/
theorem eval_ctrlZeroRefl (n : ℕ) :
    Circuit.eval (fun _ g => g.mat) (ctrlZeroRefl n) = controlled ((2 : ℂ) • proj 0 - 1) := by
  refine op_ext_one fun b u => ?_
  have hflip : (fun j => (1 : Fin 2) - (1 - u j)) = u := funext fun j => sub_sub_cancel 1 (u j)
  have hall : (∀ j, (1 : Fin 2) - u j = 1) ↔ u = 0 := by
    constructor
    · intro h
      funext j
      have := h j
      rwa [sub_eq_self] at this
    · rintro rfl j
      simp
  have hact : act ((2 : ℂ) • proj 0 - 1) (ket u) = (if u = 0 then (1 : ℂ) else -1) • ket u := by
    rw [← AA.eval_zeroRefl, AA.act_zeroRefl_ket]
  rw [eval_ctrlZeroRefl_eq, QFT.act_mul_apply, QFT.act_mul_apply, QFT.act_mul_apply, act_layer,
    act_mcz_all, map_smul, map_smul, act_layer, hflip, tensor_ket, act_phase_wire0, smul_smul,
    ← tensor_ket, act_controlled_tensor]
  simp only [hall]
  have hb : b = 0 ∨ b = 1 := by
    fin_cases b <;> simp
  rcases hb with rfl | rfl
  · simp [act_one]
  · have h1 : (((1 : Fin 2) : ℕ)) = 1 := rfl
    rw [h1, pow_one, hact, tensor_smul_right]
    congr 1
    by_cases hu : u = 0 <;> simp [hu]

/-! ## A round of controlled-`Q` -/

section Round

variable {U : Op n} {χ : Qubits n → Fin 2}

lemma eval_callCtrlChi :
    (callCtrlChi (Function.Embedding.refl _) : Instr _ (1 + n)).eval (interp (AA.boxes U χ)) =
      controlled (phaseOracle χ) :=
  embed_refl _

lemma eval_callAinv_natAdd {k : ℕ} :
    (callAinv (Fin.natAddEmb k) : Instr _ (k + n)).eval (interp (AA.boxes U χ)) =
      embed (Fin.natAddEmb k) Uᴴ :=
  rfl

lemma eval_callA_natAdd {k : ℕ} :
    (callA (Fin.natAddEmb k) : Instr _ (k + n)).eval (interp (AA.boxes U χ)) =
      embed (Fin.natAddEmb k) U :=
  rfl

/-- **A round performs controlled-`Q`.** -/
theorem eval_ctrlIter (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    (ctrlIter n).eval (AA.boxes U χ) = controlled (iterOp U χ) := by
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 hU
  have hQ : iterOp U χ = U * ((2 : ℂ) • proj 0 - 1) * Uᴴ * phaseOracle χ := by
    rw [iterOp, AA.refl0]
    noncomm_ring
  rw [ctrlIter, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_ofCircuit,
    eval_ctrlZeroRefl, AA.Program.eval_cons, AA.Program.eval_nil, one_mul, AA.Program.eval_cons,
    AA.Program.eval_cons, AA.Program.eval_nil, one_mul, eval_callCtrlChi, eval_callAinv_natAdd,
    eval_callA_natAdd]
  refine op_ext_one fun b u => ?_
  rw [QFT.act_mul_apply, QFT.act_mul_apply, QFT.act_mul_apply, act_controlled_tensor,
    act_embed_natAdd, act_controlled_tensor, act_embed_natAdd, act_controlled_tensor]
  congr 1
  rw [← QFT.act_mul_apply, ← QFT.act_mul_apply, ← QFT.act_mul_apply]
  congr 2
  fin_cases b
  · simp [hUU]
  · simp [hQ]

lemma controlled_pow (V : Op n) (k : ℕ) : controlled V ^ k = controlled (V ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, controlled_one]
  | succ k ih => rw [pow_succ, ih, controlled_mul, pow_succ]

/-- The block of `powersQ` for device `j` acts as device `j` with `W j = controlled-Q^{2^j}`. -/
lemma eval_block (hU : U ∈ unitaryGroup (Qubits n) ℂ) (m : ℕ) (j : Fin m) :
    Program.eval (AA.boxes U χ)
        (List.replicate (2 ^ (j : ℕ)) (Circuit.mapWires (QPE.devWires m n j) (ctrlIter n))).flatten =
      embed (QPE.devWires m n j) (controlled (iterOp U χ ^ 2 ^ (j : ℕ))) := by
  rw [AA.Program.eval_flatten_replicate]
  have h : Program.eval (AA.boxes U χ) (Circuit.mapWires (QPE.devWires m n j) (ctrlIter n)) =
      embed (QPE.devWires m n j) (controlled (iterOp U χ)) := by
    rw [← eval_ctrlIter hU]
    exact eval_mapWires _ _ _
  rw [h, ← controlled_pow]
  generalize controlled (iterOp U χ) = C
  generalize 2 ^ (j : ℕ) = k
  induction k with
  | zero => rw [pow_zero, pow_zero, embed_one]
  | succ k ih => rw [pow_succ, ih, pow_succ, embed_mul]

/-- The devices of QPE that step 3 implements. -/
def devices (U : Op n) (χ : Qubits n → Fin 2) (m : ℕ) : Fin m → Op (1 + n) :=
  fun j => controlled (iterOp U χ ^ 2 ^ (j : ℕ))

lemma eval_blocks (hU : U ∈ unitaryGroup (Qubits n) ℂ) (m : ℕ) (l : List (Fin m)) :
    Program.eval (AA.boxes U χ)
        (l.map fun j : Fin m => (List.replicate (2 ^ (j : ℕ))
          (Circuit.mapWires (QPE.devWires m n j) (ctrlIter n))).flatten).flatten =
      Program.eval (devices U χ m) (l.map (QPE.devCall m n)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.flatten_cons, AA.Program.eval_append, ih, eval_block hU, List.map_cons,
      AA.Program.eval_cons]
    rfl

/-- **Step 3 is `Λ_{2^m}(Q)`**, QPE's step 2 with the devices controlled-`Q^{2^j}`. -/
theorem eval_powersQ (hU : U ∈ unitaryGroup (Qubits n) ℂ) (m : ℕ) :
    (powersQ m n).eval (AA.boxes U χ) = Program.eval (devices U χ m) (QPE.powers m n) :=
  eval_blocks hU m _

theorem eval_powersQ_condOp (hU : U ∈ unitaryGroup (Qubits n) ℂ) (m : ℕ) :
    (powersQ m n).eval (AA.boxes U χ) = condOp (fun x : Qubits m => iterOp U χ ^ toNat x) := by
  rw [eval_powersQ hU, QPE.eval_powers (devices U χ m) (iterOp U χ) fun _ => rfl]

/-- **The program is phase estimation of `Q` on `𝒜|0⟩`.** -/
theorem run_estAmpProgram (hU : U ∈ unitaryGroup (Qubits n) ℂ) (m : ℕ) :
    (estAmpProgram m n).run (AA.boxes U χ) (ket 0) =
      (QPE.qpeProgram m n).run (devices U χ m) (tensor (ket 0) (act U (ket 0))) := by
  have h0 : (ket (0 : Qubits (m + n)) : State (m + n)) = tensor (ket 0) (ket 0) := by
    rw [tensor_ket]
    congr 1
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i => rw [Fin.append_right]; rfl
  rw [AA.Program.run_eq, AA.Program.run_eq, estAmpProgram, QPE.qpeProgram, AA.Program.eval_append,
    AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    QFT.act_mul_apply, QFT.act_mul_apply, QFT.act_mul_apply, QFT.act_mul_apply, QFT.act_mul_apply,
    AA.Program.eval_cons, AA.Program.eval_nil, one_mul, eval_callA_natAdd, h0, act_embed_natAdd,
    eval_powersQ hU, AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit, QPE.hLayer, QPE.iqft,
    AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit]

end Round

/-! ## The outcome probabilities -/

section Prob

variable {m : ℕ} {U : Op n} {χ : Qubits n → Fin 2}

lemma controlled_devices_eq (j : Fin m) :
    devices U χ m j = controlled (iterOp U χ ^ 2 ^ (j : ℕ)) :=
  rfl

/-- `‖a_x(ω)‖²` is BHMTPHASE's `Prob(X = x)`. -/
lemma norm_amp_sq (ω : ℝ) (y : Qubits m) :
    ‖QPE.amp m ω (toNat y)‖ ^ 2 = BHMTPHASE.outcomeProb (2 ^ m) ω (QFT.labelEquiv m y) := by
  rw [BHMTPHASE.outcomeProb_eq_geoM, QPE.amp_eq_geo, BHMTPHASE.geo_eq_geoM, QFT.labelEquiv_apply]
  congr 3
  push_cast
  rfl

lemma prob_tensor_two (c₁ c₂ : ℂ) (χ₁ χ₂ : State m) {u₁ u₂ : State n} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
    (h12 : ⟪u₁, u₂⟫_ℂ = 0) (y : Qubits m) :
    prob (measProj (Fin.castAddEmb n)) (c₁ • tensor χ₁ u₁ + c₂ • tensor χ₂ u₂) y =
      ‖c₁‖ ^ 2 * ‖χ₁ y‖ ^ 2 + ‖c₂‖ ^ 2 * ‖χ₂ y‖ ^ 2 := by
  have hstate : measProj (Fin.castAddEmb n) y (c₁ • tensor χ₁ u₁ + c₂ • tensor χ₂ u₂) =
      tensor (ket y) ((c₁ * χ₁ y) • u₁ + (c₂ * χ₂ y) • u₂) := by
    rw [map_add, map_smul, map_smul, QPE.measProj_tensor, QPE.measProj_tensor, tensor_smul_left,
      tensor_smul_left, smul_smul, smul_smul, ← tensor_smul_right, ← tensor_smul_right,
      ← KICKBACK.tensor_add_right]
  rw [prob, hstate, norm_tensor, norm_ket, one_mul, norm_comb_sq h1 h2 h12, norm_mul, norm_mul,
    mul_pow, mul_pow]

lemma sum_ket_apply (c : Qubits m → ℂ) (y : Qubits m) : (∑ x, c x • ket x : State m) y = c y :=
  QPE.sum_smul_ket_apply c y

/-- **The program's outcome `y` has the probability of the outcome `toNat y` of `Est_Amp`.** -/
theorem programProb_eq (hU : U ∈ unitaryGroup (Qubits n) ℂ) (y : Qubits m) :
    programProb m U χ y = estAmpProb (2 ^ m) U χ (QFT.labelEquiv m y) := by
  have hQ := iterOp_mem_unitaryGroup hU χ
  have hψ1 := AA.norm_act_ket_zero hU
  set a := AA.goodProb χ (act U (ket 0)) with ha
  have ha0 : 0 ≤ a := AA.goodProb_nonneg χ _
  have ha1 : a ≤ 1 := goodProb_le_one χ _ hψ1
  have hW : ∀ j : Fin m, devices U χ m j = controlled (iterOp U χ ^ 2 ^ (j : ℕ)) := fun _ => rfl
  obtain ⟨hdeg0, hdeg1⟩ := degenerate n U χ hU
  have hone : ∀ ω : ℝ, 0 ≤ ω → ω < 1 →
      act (iterOp U χ) (act U (ket 0)) = Complex.exp (2 * Real.pi * Complex.I * ω) • act U (ket 0) →
      programProb m U χ y = BHMTPHASE.outcomeProb (2 ^ m) ω (QFT.labelEquiv m y) := by
    intro ω h0 h1 he
    have hS : QPE.Setup m n (iterOp U χ) (devices U χ m) (act U (ket 0)) ω :=
      ⟨hQ, hW, he, h0, h1⟩
    rw [programProb, run_estAmpProgram hU m]
    have := QPE.outcomeProb_eq hS y
    rw [QPE.outcomeProb, hψ1, one_pow, mul_one, norm_amp_sq] at this
    exact this
  rcases eq_or_lt_of_le ha0 with h0 | h0
  · rw [((hdeg0 h0.symm).2 (2 ^ m)).2]
    refine hone 0 le_rfl one_pos ?_
    rw [(hdeg0 h0.symm).1]
    simp
  rcases eq_or_lt_of_le ha1 with h1 | h1
  · rw [((hdeg1 h1).2 (2 ^ m)).2]
    refine hone (1 / 2) (by norm_num) (by norm_num) ?_
    rw [(hdeg1 h1).1]
    have : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
    simp
  · -- `0 < a < 1`
    have hsq : (0 : ℝ) ≤ Real.sqrt a := Real.sqrt_nonneg a
    have hsq1 : Real.sqrt a ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by simpa using ha1⟩
    set θ := Real.arcsin (Real.sqrt a) with hθ
    have hθ0 : 0 ≤ θ := (Real.arcsin_pos.2 (Real.sqrt_pos.2 h0)).le
    have hθ2 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin : Real.sin θ ^ 2 = a := by
      rw [hθ, Real.sin_arcsin (by linarith) hsq1, Real.sq_sqrt ha0]
    obtain ⟨g, b, h⟩ := exists_planeData hU h0 h1 hsin hθ0 hθ2
    rw [(proofDisplays n U χ hU h0 h1 θ hsin hθ0 hθ2 (2 ^ m)).2.2]
    have hp := h.eigen_plus hU
    have hm := h.eigen_minus hU
    rw [exp_plus] at hp
    rw [exp_minus] at hm
    have heq6 := h.eq6
    set ψp := eigenPlus χ (act U (ket 0))
    set ψm := eigenMinus χ (act U (ket 0))
    set c : ℂ := -Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)
    set E : ℂ := Complex.exp (Complex.I * (θ : ℝ)) with hE
    set E' : ℂ := Complex.exp (-Complex.I * (θ : ℝ)) with hE'
    have hform : act U (ket 0) = (c * E) • ψp + (c * -E') • ψm := by
      conv_lhs => rw [heq6]
      module
    have hrun : (QPE.qpeProgram m n).run (devices U χ m) (tensor (ket 0) (act U (ket 0))) =
        (c * E) • tensor (∑ x : Qubits m, QPE.amp m (θ / Real.pi) (toNat x) • ket x) ψp +
          (c * -E') • tensor (∑ x : Qubits m, QPE.amp m (1 - θ / Real.pi) (toNat x) • ket x) ψm := by
      rw [hform, KICKBACK.tensor_add_right, tensor_smul_right, tensor_smul_right, AA.Program.run_eq, map_add,
        map_smul, map_smul, ← AA.Program.run_eq, ← AA.Program.run_eq, QPE.run_qpe hQ hW hp,
        QPE.run_qpe hQ hW hm]
    rw [programProb, run_estAmpProgram hU m, hrun, prob_tensor_two _ _ _ _ h.norm_plus h.norm_minus
      h.inner_plus_minus, norm_coeff_sq, norm_coeff_sq', sum_ket_apply, sum_ket_apply, norm_amp_sq,
      norm_amp_sq]

end Prob

/-! ## The counts -/

section Counts

variable (m n)

lemma count_ctrlIter (p : ∀ k, QSym AA.Box (AA.size n) aeAccess k → Bool)
    (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false) :
    Circuit.count p (ctrlIter n) =
      ((if p _ (callCtrlChi (n := n) (w := 1 + n) (Function.Embedding.refl _)).gate then 1 else 0) +
        (if p _ (callAinv (n := n) (w := 1 + n) (Fin.natAddEmb 1)).gate then 1 else 0)) +
      (if p _ (callA (n := n) (w := 1 + n) (Fin.natAddEmb 1)).gate then 1 else 0) := by
  rw [ctrlIter, AA.count_append, AA.count_append, AA.count_ofCircuit p hp, AA.count_cons,
    AA.count_cons, AA.count_cons]
  have h0 : Circuit.count p ([] : Circuit (QSym AA.Box (AA.size n) aeAccess) (1 + n)) = 0 := rfl
  rw [h0]
  ring

lemma sum_two_pow (m : ℕ) : ((List.finRange m).map fun j : Fin m => 2 ^ (j : ℕ)).sum = 2 ^ m - 1 := by
  rw [← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) m]
  have h := Nat.geomSum_eq (le_refl 2) m
  simpa using h

lemma count_powersQ (p : ∀ k, QSym AA.Box (AA.size n) aeAccess k → Bool) (m : ℕ) :
    Circuit.count p (powersQ m n) = (2 ^ m - 1) * Circuit.count p (ctrlIter n) := by
  have hl : ∀ l : List (Fin m), Circuit.count p ((l.map fun j : Fin m => (List.replicate (2 ^ (j : ℕ))
      (Circuit.mapWires (QPE.devWires m n j) (ctrlIter n))).flatten).flatten) =
      (l.map fun j : Fin m => 2 ^ (j : ℕ)).sum * Circuit.count p (ctrlIter n) := by
    intro l
    induction l with
    | nil => simp [Circuit.count]
    | cons j l ih =>
      rw [List.map_cons, List.flatten_cons, AA.count_append, ih, AA.count_flatten_replicate,
        count_mapWires, List.map_cons, List.sum_cons, add_mul]
  rw [powersQ, hl, sum_two_pow]

lemma count_estAmpProgram (p : ∀ k, QSym AA.Box (AA.size n) aeAccess k → Bool)
    (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false) (m : ℕ) :
    Circuit.count p (estAmpProgram m n) =
      (if p _ (callA (n := n) (w := m + n) (Fin.natAddEmb m)).gate then 1 else 0) +
        (2 ^ m - 1) * Circuit.count p (ctrlIter n) := by
  rw [estAmpProgram, AA.count_append, AA.count_append, AA.count_append, AA.count_ofCircuit p hp,
    AA.count_ofCircuit p hp, count_powersQ, AA.count_cons]
  have h0 : Circuit.count p ([] : Circuit (QSym AA.Box (AA.size n) aeAccess) (m + n)) = 0 := rfl
  rw [h0]
  ring

/-- What the program calls, with `M = 2^m`: `𝒜` `M` times, `𝒜⁻¹` `M − 1` times and controlled-`S_χ`
`M − 1` times. -/
theorem countsClaim (m n : ℕ) :
    (estAmpProgram m n).calls AA.Box.A Call.fwd = 2 ^ m ∧
    (estAmpProgram m n).calls AA.Box.A Call.inv = 2 ^ m - 1 ∧
    (estAmpProgram m n).calls AA.Box.chi Call.ctrl = 2 ^ m - 1 ∧
    (estAmpProgram m n).queries = 2 ^ m + (2 ^ m - 1) + (2 ^ m - 1) := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Program.calls, count_estAmpProgram n _ (fun _ _ => rfl), count_ctrlIter n _ (fun _ _ => rfl)]
    simp [callA, callAinv, callCtrlChi, BoxSym.call]
    omega
  · rw [Program.calls, count_estAmpProgram n _ (fun _ _ => rfl), count_ctrlIter n _ (fun _ _ => rfl)]
    simp [callA, callAinv, callCtrlChi, BoxSym.call]
  · rw [Program.calls, count_estAmpProgram n _ (fun _ _ => rfl), count_ctrlIter n _ (fun _ _ => rfl)]
    simp [callA, callAinv, callCtrlChi, BoxSym.call]
  · rw [Program.queries, count_estAmpProgram n _ (fun _ _ => rfl),
      count_ctrlIter n _ (fun _ _ => rfl)]
    simp [callA, callAinv, callCtrlChi]
    omega

end Counts

theorem registerProgram : RegisterProgram := by
  refine ⟨countsClaim, fun m n U χ hU => ⟨eval_ctrlIter hU, eval_powersQ_condOp hU m,
    run_estAmpProgram hU m, fun y => programProb_eq hU y, ?_⟩⟩
  exact conclusion_transfer (QFT.labelEquiv m) (fun y => (QFT.labelEquiv_apply y).symm)
    (fun y => programProb_eq hU y) (theorem12 n U χ hU (2 ^ m))

end

end QCertBench.AE
