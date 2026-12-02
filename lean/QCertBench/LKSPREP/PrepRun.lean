import QCertBench.LKSPREP.PrepSteps

/-!
# LKSPREP: the run of the state preparation

`Sim P G`: on unit vectors with the ancillas at `|0⟩`, every outcome pattern of `P` has probability
`(1/2)^(measurements)` and leaves `G φ`. The lookups and the gate steps are `Sim` (`sim_lookup`,
`sim_gates`), and so is `prepProg` (`sim_prep`). On labels, the ideal operators prepare GR's tree with
the rounded angles and then the phases (`prepOp_lab`); by linearity in the borrowed register and the
environment, `prep_output` gives `StatePrep`'s first two clauses.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix
open QCertBench.GR QCertBench.CROT QCertBench.FIXEDPOINT

noncomputable section

section Run

variable {n b k e : ℕ}

/-- All ancillas are `|0⟩`, jointly with everything else. -/
def AncZ (φ : State (allSize n b k e)) : Prop :=
  ∀ j (h : j < n - k) z, z (ancW n b k e j h) ≠ 0 → φ z = 0

/-- `P` acts as `G` on unit vectors with the ancillas at `|0⟩`, on every outcome pattern, each with
probability `(1/2)^(measurements)`. -/
def Sim (P : Prog (allSize n b k e)) (G : Op (allSize n b k e)) : Prop :=
  ∀ φ : State (allSize n b k e), ‖φ‖ = 1 → AncZ φ → ∀ bs : List (Fin 2),
    bs.length = P.measCount →
      P.prob bs φ = (1 / 2) ^ P.measCount ∧ P.output bs φ = act G φ ∧ ‖act G φ‖ = 1 ∧
        AncZ (act G φ)

lemma Sim.append {P Q : Prog (allSize n b k e)} {G H : Op (allSize n b k e)} (hP : Sim P G)
    (hQ : Sim Q H) : Sim (P ++ Q) (H * G) := by
  intro φ hn ha bs hbs
  rw [Prog.measCount_append] at hbs
  obtain ⟨b1, b2, rfl, hb1, hb2⟩ := split_pattern bs hbs
  obtain ⟨p1, o1, n1, a1⟩ := hP φ hn ha b1 hb1
  obtain ⟨p2, o2, n2, a2⟩ := hQ _ n1 a1 b2 hb2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Prog.prob_append _ _ _ _ hb1, p1, o1, p2, Prog.measCount_append, pow_add]
  · rw [Prog.output_append _ _ _ _ hb1, o1, o2, AA.act_mul_apply]
  · rw [AA.act_mul_apply]
    exact n2
  · rw [AA.act_mul_apply]
    exact a2

lemma ancZ_embed {k' : ℕ} (s : Fin k' ↪ Fin (allSize n b k e)) (M : Op k')
    (hs : ∀ j h l, s l ≠ ancW n b k e j h) {φ : State (allSize n b k e)} (hφ : AncZ φ) :
    AncZ (act (embed s M) φ) := by
  intro j h z hz
  rw [QROM.act_embed_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [hφ j h _ (by rwa [QROM.fill_off (fun l => hs j h l)]), mul_zero]

lemma ancZ_circuit (C : Circuit Gate (allSize n b k e))
    (hC : ∀ i ∈ C, ∀ j h l, i.wires l ≠ ancW n b k e j h) {φ : State (allSize n b k e)}
    (hφ : AncZ φ) : AncZ (act (gateOp C) φ) := by
  induction C generalizing φ with
  | nil =>
    rw [act_gateOp_nil]
    exact hφ
  | cons i C ih =>
    rw [gateOp, Circuit.eval_cons, AA.act_mul_apply]
    exact ih (fun i' hi' => hC i' (List.mem_cons_of_mem _ hi'))
      (ancZ_embed i.wires _ (hC i (List.mem_cons_self ..)) hφ)

lemma sim_gates (C : Circuit Gate (allSize n b k e))
    (hC : ∀ i ∈ C, ∀ j h l, i.wires l ≠ ancW n b k e j h) : Sim [Step.gates C] (gateOp C) := by
  intro φ hn ha bs hbs
  have : bs = [] := List.length_eq_zero_iff.1 (by simpa [Prog.measCount] using hbs)
  subst this
  refine ⟨by simp [Prog.prob, Prog.measCount], by simp [Prog.output], ?_, ancZ_circuit C hC ha⟩
  rw [AA.norm_act_unitary (gateOp_mem C), hn]

lemma sim_lookup (w : ℕ) (hw : w ≤ n) (d : ℕ → Qubits b) :
    Sim (levelLookup n b k e w hw d) (permOp (lookσ n b k e w hw d)) := by
  intro φ hn ha bs hbs
  set W := lw n b k e w hw with hW
  rw [levelLookup_eq] at hbs ⊢
  have hanc : W.sel.AncillasZero φ := fun j z hz =>
    ha j (by have := lt_of_level k j; unfold kAt at this; omega) z hz
  have hr : W.InRange φ := fun z hz => by
    rw [lw_idx] at hz
    exact absurd hz (not_le.2 (CIRCUIT.toNat_lt _))
  obtain ⟨p, o, -⟩ := dirty_lookup _ _ _ _ W d φ hn hanc hr bs hbs
  have hmc : (W.dirtyProg d).measCount = 2 * (numQ (2 ^ w) (kAt k w) - 1) :=
    (lookup_cost _ _ _ _ W d Nat.one_le_two_pow).2.1
  have hact : ∀ z, act (permOp (lookσ n b k e w hw d)) φ z = φ (lookσ n b k e w hw d z) :=
    QROM.act_perm (lookσ_invol w hw d) (act_permOp_ket _) φ
  have hout : (W.dirtyProg d).output bs φ = act (permOp (lookσ n b k e w hw d)) φ := by
    ext z
    rw [o, hact]
    by_cases hc : z (ctrlW n b k e) = 1
    · rw [if_pos (show z W.sel.ctrl = 1 from hc)]
      simp only [lookσ, hc, ite_true]
      rfl
    · rw [if_neg (show ¬ z W.sel.ctrl = 1 from hc)]
      simp only [lookσ, hc, ite_false]
  refine ⟨by rw [p, hmc], hout, ?_, fun j h z hz => ?_⟩
  · rw [norm_of_perm (lookσ_invol w hw d) hact, hn]
  · rw [hact]
    apply ha j h
    simp only [lookσ]
    split_ifs
    · rwa [W.xorOut_off _ _ fun l => by simp [hW, lw, Fin.ext_iff, ancW, angW]; omega]
    · exact hz

/-! ## The program -/

lemma ancW_val (j : ℕ) (h : j < n - k) : (ancW n b k e j h : ℕ) = n + b + 1 + j := rfl

lemma xC_avoids : ∀ i ∈ xC (ctrlW n b k e), ∀ j h l, i.wires l ≠ ancW n b k e j h := by
  intro i hi j h l
  simp only [xC, List.mem_singleton] at hi
  subst hi
  intro he
  have := congrArg Fin.val he
  simp [AA.wire, ctrlW, ancW] at this
  omega

lemma rot_avoids (w : ℕ) (hw : w < n) :
    ∀ i ∈ (rotCircuit Real.pi b).mapWires (rotW n b k e w hw), ∀ j h l, i.wires l ≠ ancW n b k e j h := by
  intro i hi j h l
  simp only [Circuit.mapWires, List.mem_map] at hi
  obtain ⟨i0, _, rfl⟩ := hi
  intro he
  have := congrArg Fin.val he
  simp only [Function.Embedding.trans_apply, val_rotW, ancW_val] at this
  split_ifs at this <;> omega

lemma phase_avoids : ∀ i ∈ phaseC n b k e, ∀ j h l, i.wires l ≠ ancW n b k e j h := by
  intro i hi j h l
  simp only [phaseC, List.mem_flatMap, oneC, List.mem_singleton] at hi
  obtain ⟨j', _, rfl⟩ := hi
  intro he
  have := congrArg Fin.val he
  simp [AA.wire, angW, ancW] at this
  have := j'.isLt
  omega

variable (n b k e) in
/-- One level of `prepProg`. -/
def blk (a : Qubits n → ℂ) (w : ℕ) (hw : w < n) : Prog (allSize n b k e) :=
  levelLookup n b k e w hw.le (angleWord a b w) ++
    [Step.gates ((rotCircuit Real.pi b).mapWires (rotW n b k e w hw))] ++
    levelLookup n b k e w hw.le (angleWord a b w)

variable (n b k e) in
/-- The ideal operator of one level. -/
def levOp (a : Qubits n → ℂ) (w : ℕ) (hw : w < n) : Op (allSize n b k e) :=
  permOp (lookσ n b k e w hw.le (angleWord a b w)) *
    (gateOp ((rotCircuit Real.pi b).mapWires (rotW n b k e w hw)) *
      permOp (lookσ n b k e w hw.le (angleWord a b w)))

lemma sim_blk (a : Qubits n → ℂ) (w : ℕ) (hw : w < n) : Sim (blk n b k e a w hw) (levOp n b k e a w hw) :=
  ((sim_lookup w hw.le _).append (sim_gates _ (rot_avoids w hw))).append (sim_lookup w hw.le _)

variable (n b k e) in
/-- The first `m` levels. -/
def levProg (a : Qubits n → ℂ) (m : ℕ) (hm : m ≤ n) : Prog (allSize n b k e) :=
  (List.finRange m).flatMap fun w : Fin m => blk n b k e a w (lt_of_lt_of_le w.isLt hm)

variable (n b k e) in
/-- The ideal operator of the first `m` levels. -/
def levOps (a : Qubits n → ℂ) : (m : ℕ) → m ≤ n → Op (allSize n b k e)
  | 0, _ => 1
  | m + 1, h => levOp n b k e a m h * levOps a m (Nat.le_of_succ_le h)

lemma levProg_succ (a : Qubits n → ℂ) (m : ℕ) (h : m + 1 ≤ n) :
    levProg n b k e a (m + 1) h = levProg n b k e a m (Nat.le_of_succ_le h) ++ blk n b k e a m h := by
  simp only [levProg, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

lemma sim_levProg (a : Qubits n → ℂ) : ∀ (m : ℕ) (hm : m ≤ n),
    Sim (levProg n b k e a m hm) (levOps n b k e a m hm)
  | 0, _ => by
    intro φ hn ha bs hbs
    have : bs = [] := List.length_eq_zero_iff.1 (by simpa [levProg, Prog.measCount] using hbs)
    subst this
    simp only [levProg, List.finRange_zero, List.flatMap_nil, levOps]
    exact ⟨by simp [Prog.prob, Prog.measCount], by simp [Prog.output, act_one], by simp [act_one, hn],
      by simpa [act_one] using ha⟩
  | m + 1, h => by
    rw [levProg_succ]
    exact (sim_levProg a m _).append (sim_blk a m h)

lemma prepProg_eq (a : Qubits n → ℂ) : prepProg n b k e a =
    [Step.gates (xC (ctrlW n b k e))] ++ levProg n b k e a n le_rfl ++
      (levelLookup n b k e n le_rfl (phaseWord a b) ++ [Step.gates (phaseC n b k e)] ++
        levelLookup n b k e n le_rfl (phaseWord a b)) ++
      [Step.gates (xC (ctrlW n b k e))] :=
  rfl

variable (n b k e) in
/-- The ideal operator of the phase step. -/
def phOp (a : Qubits n → ℂ) : Op (allSize n b k e) :=
  permOp (lookσ n b k e n le_rfl (phaseWord a b)) *
    (gateOp (phaseC n b k e) * permOp (lookσ n b k e n le_rfl (phaseWord a b)))

variable (n b k e) in
/-- The ideal operator of `prepProg`. -/
def prepOp (a : Qubits n → ℂ) : Op (allSize n b k e) :=
  gateOp (xC (ctrlW n b k e)) *
    (phOp n b k e a * (levOps n b k e a n le_rfl * gateOp (xC (ctrlW n b k e))))

lemma sim_prep (a : Qubits n → ℂ) : Sim (prepProg n b k e a) (prepOp n b k e a) := by
  rw [prepProg_eq]
  exact (((sim_gates _ xC_avoids).append (sim_levProg a n le_rfl)).append
    (((sim_lookup n le_rfl _).append (sim_gates _ phase_avoids)).append (sim_lookup n le_rfl _))).append
    (sim_gates _ xC_avoids)

/-! ## The ideal operators on labels -/

lemma ofNatQ_toNat {m : ℕ} (x : Qubits m) : ofNatQ m (toNat x) = x := by
  rw [ofNatQ, Equiv.symm_apply_eq]
  apply Fin.ext
  rw [QFT.labelEquiv_apply]
  exact Nat.mod_eq_of_lt (CIRCUIT.toNat_lt x)

lemma toNat_padZero_pre {m : ℕ} (hm : m ≤ n) (x : Qubits m) :
    (toNat fun j : Fin m => padZero n x ⟨j, by omega⟩) = toNat x := by
  congr 1
  funext j
  exact padZero_apply_lt x _ j.isLt

lemma toNat_padZero_push_pre {m : ℕ} (hm : m < n) (x : Qubits m) (c : Fin 2) :
    (toNat fun j : Fin m => padZero n (push x c) ⟨j, by omega⟩) = toNat x := by
  congr 1
  funext j
  rw [padZero_apply_lt (n := n) (push x c) ⟨j, by omega⟩ (show (j : ℕ) < m + 1 by omega)]
  exact push_apply_lt x c j j.isLt

lemma padZero_push_zero {m : ℕ} (hm : m < n) (x : Qubits m) : padZero n (push x 0) = padZero n x := by
  funext j
  by_cases h1 : (j : ℕ) < m
  · rw [padZero_apply_lt _ j (by omega), padZero_apply_lt _ j h1]
    exact push_apply_lt x 0 j h1
  · by_cases h2 : (j : ℕ) = m
    · rw [padZero_apply_lt _ j (by omega), padZero_apply_ge _ j (by omega)]
      have : (⟨j, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext h2
      rw [this]
      exact push_apply_last x 0
    · rw [padZero_apply_ge _ j (by omega), padZero_apply_ge _ j (by omega)]

lemma update_padZero {m : ℕ} (hm : m < n) (x : Qubits m) :
    Function.update (padZero n x) ⟨m, hm⟩ 1 = padZero n (push x 1) := by
  funext j
  by_cases h2 : (j : ℕ) = m
  · have hj : j = ⟨m, hm⟩ := Fin.ext h2
    subst hj
    rw [Function.update_self, padZero_push_last]
  · rw [Function.update_of_ne (fun h => h2 (congrArg Fin.val h))]
    by_cases h1 : (j : ℕ) < m
    · rw [padZero_apply_lt _ j h1, padZero_apply_lt _ j (by omega)]
      exact (push_apply_lt x 1 j h1).symm
    · rw [padZero_apply_ge _ j (by omega), padZero_apply_ge _ j (by omega)]

lemma add_self_word (y : Qubits b) : y + y = 0 := by
  funext j
  exact QROM.bit_add_self _

/-- **One level on a label**: the new target wire is rotated by the rounded angle of the first `m`
wires, and the angle register returns to `|0⟩`. -/
lemma levOp_lab (a : Qubits n → ℂ) (m : ℕ) (hm : m < n) (x : Qubits m) (u : Qubits (2 ^ k * b + e)) :
    act (levOp n b k e a m hm) (ket (lab (padZero n x) (0 : Qubits b) 1 u)) =
      (rotAmp (regAngle (roundedBits b (probs a)) m x) 0 : ℂ) • ket (lab (padZero n (push x 0)) 0 1 u) +
        (rotAmp (regAngle (roundedBits b (probs a)) m x) 1 : ℂ) •
          ket (lab (padZero n (push x 1)) 0 1 u) := by
  have hA : angleWord a b m (toNat x) = roundedBits b (probs a) m x := by
    rw [angleWord, ofNatQ_toNat]
  rw [levOp, AA.act_mul_apply, AA.act_mul_apply, act_lookOp_lab, toNat_padZero_pre hm.le, hA,
    zero_add, act_rot_lab _ _ _ _ m hm (padZero_last hm x), update_padZero, map_add, map_smul,
    map_smul, ← padZero_push_zero hm x, act_lookOp_lab, act_lookOp_lab,
    toNat_padZero_push_pre hm, toNat_padZero_push_pre hm, hA, add_self_word]
  rfl

lemma levOps_lab (a : Qubits n → ℂ) (u : Qubits (2 ^ k * b + e)) : ∀ (m : ℕ) (hm : m ≤ n),
    act (levOps n b k e a m hm) (ket (lab (0 : Qubits n) (0 : Qubits b) 1 u)) =
      ∑ x : Qubits m, (treeAmp (regAngle (roundedBits b (probs a))) m x : ℂ) •
        ket (lab (padZero n x) 0 1 u)
  | 0, _ => by
    rw [Fintype.sum_unique, levOps, act_one]
    simp only [treeAmp, Complex.ofReal_one, one_smul, padZero_empty]
    rfl
  | m + 1, h => by
    rw [levOps, AA.act_mul_apply, levOps_lab a u m (Nat.le_of_succ_le h), map_sum, sum_succ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, levOp_lab a m h x u, smul_add, smul_smul, smul_smul]
    simp only [treeAmp, addr_push, target_push, Complex.ofReal_mul]

/-- The phase step on a label. -/
lemma phOp_lab (a : Qubits n → ℂ) (x : Qubits n) (u : Qubits (2 ^ k * b + e)) :
    act (phOp n b k e a) (ket (lab x (0 : Qubits b) 1 u)) =
      Complex.exp (2 * Real.pi * (fracVal (phaseWord a b (toNat x)) : ℂ) * Complex.I) •
        ket (lab x 0 1 u) := by
  have ht : (toNat fun j : Fin n => x ⟨j, by omega⟩) = toNat x := rfl
  rw [phOp, AA.act_mul_apply, AA.act_mul_apply, act_lookOp_lab, ht, zero_add, act_phase_lab,
    map_smul, act_lookOp_lab, ht, add_self_word]

lemma prepOp_lab (a : Qubits n → ℂ) (u : Qubits (2 ^ k * b + e)) :
    act (prepOp n b k e a) (ket (lab (0 : Qubits n) (0 : Qubits b) 0 u)) =
      ∑ x : Qubits n, (((treeAmp (regAngle (roundedBits b (probs a))) n x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * (fracVal (phaseWord a b (toNat x)) : ℂ) * Complex.I)) •
          ket (lab x 0 0 u) := by
  rw [prepOp, AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, act_xctrl_lab,
    show (1 : Fin 2) - 0 = 1 from rfl, levOps_lab, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, padZero_self, phOp_lab, map_smul, act_xctrl_lab, smul_smul,
    show (1 : Fin 2) - 1 = 0 from rfl]

/-! ## Back to tensor products -/

lemma vec_zero_one : (![0] : Qubits 1) = 0 := by
  funext j
  fin_cases j
  rfl

lemma lab_zero (u : Qubits (2 ^ k * b + e)) :
    lab (0 : Qubits n) (0 : Qubits b) 0 u = Fin.append (0 : Qubits (cleanSize n b k)) u := by
  rw [lab, vec_zero_one, append_zero_zero, append_zero_zero, append_zero_zero]

lemma lab_out (x : Qubits n) (u : Qubits (2 ^ k * b + e)) :
    lab x (0 : Qubits b) 0 u = Fin.append (Fin.append x (0 : Qubits (b + (1 + (n - k))))) u := by
  rw [lab, vec_zero_one, append_zero_zero, append_zero_zero]

lemma input_eq (χ : State (2 ^ k * b + e)) :
    tensor (ket (0 : Qubits (cleanSize n b k))) χ = ∑ u, χ u • ket (lab (0 : Qubits n) (0 : Qubits b) 0 u) := by
  conv_lhs => rw [← UNCOMPUTE.sum_smul_ket χ]
  rw [UNCOMPUTE.tensor_sum_right]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tensor_smul_right, tensor_ket, lab_zero]

lemma output_eq (b' : ℕ) (a : Qubits n → ℂ) (χ : State (2 ^ k * b + e)) :
    tensor (tensor (prepState b' a) (ket (0 : Qubits (b + (1 + (n - k)))))) χ =
      ∑ u, χ u • ∑ x : Qubits n, (((treeAmp (regAngle (roundedBits b' (probs a))) n x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * (fracVal (phaseWord a b' (toNat x)) : ℂ) * Complex.I)) •
          ket (lab x (0 : Qubits b) 0 u) := by
  conv_lhs => rw [← UNCOMPUTE.sum_smul_ket χ]
  rw [UNCOMPUTE.tensor_sum_right]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tensor_smul_right, prepState, UNCOMPUTE.tensor_sum_left, UNCOMPUTE.tensor_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensor_smul_left, tensor_smul_left, tensor_ket, tensor_ket, lab_out]

/-- **`StatePrep`'s first two clauses**: every outcome pattern has probability
`(1/2)^(measurements)` and leaves the prepared state, `|0⟩` and `χ`. -/
lemma prep_output (a : Qubits n → ℂ) (χ : State (2 ^ k * b + e)) (hχ : ‖χ‖ = 1)
    (bs : List (Fin 2)) (hbs : bs.length = (prepProg n b k e a).measCount) :
    (prepProg n b k e a).prob bs (tensor (ket 0) χ) = (1 / 2) ^ (prepProg n b k e a).measCount ∧
      (prepProg n b k e a).output bs (tensor (ket 0) χ) =
        tensor (tensor (prepState b a) (ket (0 : Qubits (b + (1 + (n - k)))))) χ := by
  have hn : ‖tensor (ket (0 : Qubits (cleanSize n b k))) χ‖ = 1 := by
    rw [norm_tensor, norm_ket, hχ, one_mul]
  have ha : AncZ (tensor (ket (0 : Qubits (cleanSize n b k))) χ) := by
    intro j h z hz
    rw [input_eq]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg, mul_zero]
    rintro rfl
    exact hz (lab_anc _ _ _ _ j h)
  obtain ⟨p, o, -, -⟩ := sim_prep a _ hn ha bs hbs
  refine ⟨p, ?_⟩
  rw [o, input_eq, output_eq, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, prepOp_lab]

end Run

end

end QCertBench.LKSPREP
