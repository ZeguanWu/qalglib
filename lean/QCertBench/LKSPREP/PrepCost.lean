import QCertBench.LKSPREP.PrepError

/-!
# LKSPREP: the cost of the state preparation

Measurements, T count on every outcome pattern, the kinds of gates and their counts, all read from
`prepProg`. `state_prep_cost` proves `StatePrepCost`, `state_prep` proves `StatePrep`.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix
open QCertBench.GR QCertBench.CROT QCertBench.FIXEDPOINT

noncomputable section

variable {n b k e : ℕ}

/-! ## Programs: instructions and T counts -/

lemma Prog.instrs_append {N : ℕ} (P Q : Prog N) : (P ++ Q).instrs = P.instrs ++ Q.instrs := by
  induction P with
  | nil => rfl
  | cons s P ih => cases s <;> simp [Prog.instrs, ih, List.append_assoc]

/-- Every outcome pattern of `P` has T count `t`. -/
def CostT {N : ℕ} (P : Prog N) (t : ℕ) : Prop :=
  ∀ bs : List (Fin 2), bs.length = P.measCount → P.tCount bs = t

lemma CostT.append {N : ℕ} {P Q : Prog N} {t t' : ℕ} (hP : CostT P t) (hQ : CostT Q t') :
    CostT (P ++ Q) (t + t') := by
  intro bs hbs
  rw [Prog.measCount_append] at hbs
  obtain ⟨b1, b2, rfl, hb1, hb2⟩ := split_pattern bs hbs
  rw [Prog.tCount_append _ _ _ _ hb1, hP b1 hb1, hQ b2 hb2]

lemma costT_gates {N : ℕ} (C : Circuit Gate N) : CostT [Step.gates C] (tCount C) := by
  intro bs hbs
  have : bs = [] := List.length_eq_zero_iff.1 (by simpa [Prog.measCount] using hbs)
  subst this
  simp [Prog.tCount]

/-! ## The lookups -/

/-- Fig. 1d's T count at level `w`. -/
abbrev lookTw (b k w : ℕ) : ℕ :=
  8 * (2 ^ (w - min k w) - 1) + 28 * b * (2 ^ (min k w) - 1)

lemma lookup_facts (w : ℕ) (hw : w ≤ n) (d : ℕ → Qubits b) :
    (levelLookup n b k e w hw d).measCount = 2 * (2 ^ (w - min k w) - 1) ∧
      CostT (levelLookup n b k e w hw d) (lookTw b k w) ∧
      ∀ i ∈ (levelLookup n b k e w hw d).instrs, isT i.gate = true ∨ isClifford i.gate = true := by
  obtain ⟨-, hm, -, hT, -, -, -, hI⟩ := lookup_cost _ _ _ _ (lw n b k e w hw) d Nat.one_le_two_pow
  rw [levelLookup_eq]
  have hq : numQ (2 ^ w) (kAt k w) = 2 ^ (w - min k w) := numQ_level k w
  refine ⟨by rw [hm, hq], fun bs hbs => by rw [hT bs hbs, hq]; rfl, hI⟩

/-! ## Gate kinds -/

lemma ctrlRy_false_true {x : Σ j, Gate j} (h1 : isCtrlRy x = false) (h2 : isCtrlRy x = true) : False := by
  rw [h1] at h2
  exact Bool.false_ne_true h2

lemma ctrlRy_not_tc {j : ℕ} (g : Gate j) (h : isCtrlRy ⟨j, g⟩ = true) :
    isT g = false ∧ isClifford g = false := by
  cases g with
  | ctrl g' =>
    cases g' with
    | Ry θ => exact ⟨rfl, rfl⟩
    | H => exact (ctrlRy_false_true rfl h).elim
    | X => exact (ctrlRy_false_true rfl h).elim
    | phase _ => exact (ctrlRy_false_true rfl h).elim
    | SWAP => exact (ctrlRy_false_true rfl h).elim
    | ctrl _ => exact (ctrlRy_false_true rfl h).elim
  | H => exact (ctrlRy_false_true rfl h).elim
  | X => exact (ctrlRy_false_true rfl h).elim
  | phase _ => exact (ctrlRy_false_true rfl h).elim
  | Ry _ => exact (ctrlRy_false_true rfl h).elim
  | SWAP => exact (ctrlRy_false_true rfl h).elim

lemma tc_not_ctrlRy {j : ℕ} (g : Gate j) (h : isT g = true ∨ isClifford g = true) :
    isCtrlRy ⟨j, g⟩ = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨h1, h2⟩ := ctrlRy_not_tc g hc
  rcases h with h | h
  · rw [h1] at h
    exact Bool.false_ne_true h
  · rw [h2] at h
    exact Bool.false_ne_true h

lemma rot_instrs (w : ℕ) (hw : w < n) :
    ∀ i ∈ (rotCircuit Real.pi b).mapWires (rotW n b k e w hw), isCtrlRy ⟨_, i.gate⟩ = true := by
  intro i hi
  simp only [Circuit.mapWires, List.mem_map] at hi
  obtain ⟨i0, hi0, rfl⟩ := hi
  obtain ⟨φ, j, rfl⟩ := (controlled_rotation Real.pi b).2.1 i0 hi0
  rfl

lemma rot_length (w : ℕ) (hw : w < n) :
    ((rotCircuit Real.pi b).mapWires (rotW n b k e w hw)).length = b := by
  rw [Circuit.mapWires, List.length_map]
  exact (controlled_rotation Real.pi b).1

lemma tCount_rot (w : ℕ) (hw : w < n) :
    tCount ((rotCircuit Real.pi b).mapWires (rotW n b k e w hw)) = 0 := by
  simp only [tCount, Circuit.count]
  rw [List.countP_eq_zero]
  intro i hi
  have := (ctrlRy_not_tc _ (rot_instrs w hw i hi)).1
  simpa using this

lemma isT_R (s : ℕ) : isT (Gate.R s) = if s = 3 then true else false := by
  simp only [Gate.R, isT]
  have hpi := Real.pi_pos
  by_cases h : s = 3
  · subst h
    simp only [ite_true, decide_eq_true_eq]
    left
    norm_num
    ring
  · simp only [h, ite_false, decide_eq_false_iff_not, not_or]
    constructor
    · intro he
      have h2 : (2 : ℝ) ^ s = 8 := by
        field_simp at he
        nlinarith
      have h3 : (2 : ℕ) ^ s = 2 ^ 3 := by
        have h4 : (2 : ℕ) ^ s = 8 := by exact_mod_cast (show ((2 : ℕ) ^ s : ℝ) = 8 by push_cast; exact h2)
        rw [h4]; norm_num
      exact h (Nat.pow_right_injective le_rfl h3)
    · intro he
      have : 0 < 2 * Real.pi / 2 ^ s := by positivity
      linarith

lemma tCount_phaseC : tCount (phaseC n b k e) = if 3 ≤ b then 1 else 0 := by
  rw [phaseC, tCount_flatMap, ← Fin.sum_univ_def (fun j : Fin b =>
    tCount (oneC (Gate.R ((j : ℕ) + 1)) (angW n b k e j)))]
  simp only [tCount_oneC, isT_R]
  rw [Fin.sum_univ_eq_sum_range (fun j => if (if j + 1 = 3 then true else false) = true then 1 else 0) b]
  split_ifs with hb
  · rw [Finset.sum_eq_single 2]
    · simp
    · intro j _ hj
      have : j + 1 ≠ 3 := by omega
      simp [this]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · refine Finset.sum_eq_zero fun j hj => ?_
    have : j + 1 ≠ 3 := by have := Finset.mem_range.1 hj; omega
    simp [this]
lemma phase_instrs : ∀ i ∈ phaseC n b k e, isPhaseR i.gate = true := by
  intro i hi
  simp only [phaseC, List.mem_flatMap, oneC, List.mem_singleton] at hi
  obtain ⟨j, _, rfl⟩ := hi
  simp only [isPhaseR, Gate.R, decide_eq_true_eq]
  exact ⟨_, rfl⟩

lemma phase_length : (phaseC n b k e).length = b := by
  simp [phaseC, oneC]

/-! ## One level, and the first `m` levels -/

lemma ctrlRy_count_zero (C : List (Instr Gate (allSize n b k e)))
    (h : ∀ i ∈ C, isT i.gate = true ∨ isClifford i.gate = true) :
    C.countP (fun i => isCtrlRy ⟨i.arity, i.gate⟩) = 0 :=
  List.countP_eq_zero.2 fun i hi => by simp [tc_not_ctrlRy _ (h i hi)]

lemma nonTC_count_zero (C : List (Instr Gate (allSize n b k e)))
    (h : ∀ i ∈ C, isT i.gate = true ∨ isClifford i.gate = true) :
    C.countP (fun i => !(isT i.gate || isClifford i.gate)) = 0 :=
  List.countP_eq_zero.2 fun i hi => by rcases h i hi with h' | h' <;> simp [h']

/-- The counts of one level. -/
lemma blk_facts (a : Qubits n → ℂ) (w : ℕ) (hw : w < n) :
    (blk n b k e a w hw).measCount = 4 * (2 ^ (w - min k w) - 1) ∧
      CostT (blk n b k e a w hw) (2 * lookTw b k w) ∧
      (∀ i ∈ (blk n b k e a w hw).instrs, isT i.gate = true ∨ isClifford i.gate = true ∨
        isCtrlRy ⟨_, i.gate⟩ = true ∨ isPhaseR i.gate = true) ∧
      (blk n b k e a w hw).instrs.countP (fun i => isCtrlRy ⟨i.arity, i.gate⟩) = b ∧
      (blk n b k e a w hw).instrs.countP (fun i => !(isT i.gate || isClifford i.gate)) = b := by
  obtain ⟨hm, hT, hI⟩ := lookup_facts (n := n) (b := b) (k := k) (e := e) w hw.le (angleWord a b w)
  have hR := rot_instrs (n := n) (b := b) (k := k) (e := e) w hw
  have hRi : Prog.instrs ([Step.gates ((rotCircuit Real.pi b).mapWires (rotW n b k e w hw))] :
      Prog (allSize n b k e)) = (rotCircuit Real.pi b).mapWires (rotW n b k e w hw) := by
    simp [Prog.instrs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [blk, Prog.measCount_append, hm]
    simp [Prog.measCount]
    ring
  · have := (hT.append (costT_gates ((rotCircuit Real.pi b).mapWires (rotW n b k e w hw)))).append hT
    rw [tCount_rot] at this
    simpa [blk, two_mul] using this
  · intro i hi
    simp only [blk, Prog.instrs_append, List.mem_append, hRi] at hi
    rcases hi with (hi | hi) | hi
    · rcases hI i hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (hR i hi)))
    · rcases hI i hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · simp only [blk, Prog.instrs_append, List.countP_append, hRi, ctrlRy_count_zero _ hI, zero_add,
      add_zero]
    rw [List.countP_eq_length.2 fun i hi => hR i hi, rot_length]
  · simp only [blk, Prog.instrs_append, List.countP_append, hRi, nonTC_count_zero _ hI, zero_add,
      add_zero]
    rw [List.countP_eq_length.2 fun i hi => by
      have := ctrlRy_not_tc _ (hR i hi)
      simp [this.1, this.2], rot_length]

lemma levProg_facts (a : Qubits n → ℂ) : ∀ (m : ℕ) (hm : m ≤ n),
    (levProg n b k e a m hm).measCount = ∑ w ∈ Finset.range m, 4 * (2 ^ (w - min k w) - 1) ∧
      CostT (levProg n b k e a m hm) (∑ w ∈ Finset.range m, 2 * lookTw b k w) ∧
      (∀ i ∈ (levProg n b k e a m hm).instrs, isT i.gate = true ∨ isClifford i.gate = true ∨
        isCtrlRy ⟨_, i.gate⟩ = true ∨ isPhaseR i.gate = true) ∧
      (levProg n b k e a m hm).instrs.countP (fun i => isCtrlRy ⟨i.arity, i.gate⟩) = m * b ∧
      (levProg n b k e a m hm).instrs.countP (fun i => !(isT i.gate || isClifford i.gate)) = m * b
  | 0, _ => by
    refine ⟨by simp [levProg, Prog.measCount], fun bs hbs => ?_, by simp [levProg, Prog.instrs],
      by simp [levProg, Prog.instrs], by simp [levProg, Prog.instrs]⟩
    have : bs = [] := List.length_eq_zero_iff.1 (by simpa [levProg, Prog.measCount] using hbs)
    subst this
    simp [levProg, Prog.tCount]
  | m + 1, h => by
    obtain ⟨m1, t1, i1, c1, d1⟩ := levProg_facts a m (Nat.le_of_succ_le h)
    obtain ⟨m2, t2, i2, c2, d2⟩ := blk_facts (n := n) (b := b) (k := k) (e := e) a m h
    rw [levProg_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Prog.measCount_append, m1, m2, Finset.sum_range_succ]
    · rw [Finset.sum_range_succ]
      exact t1.append t2
    · intro i hi
      rw [Prog.instrs_append, List.mem_append] at hi
      rcases hi with hi | hi
      · exact i1 i hi
      · exact i2 i hi
    · rw [Prog.instrs_append, List.countP_append, c1, c2]
      ring
    · rw [Prog.instrs_append, List.countP_append, d1, d2]
      ring

/-! ## The bound on `lookupT` -/

lemma sum_quot_le (k : ℕ) : ∀ n : ℕ,
    ∑ w ∈ Finset.range (n + 1), (2 ^ (w - min k w) - 1) ≤ 2 ^ (n - k + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_quot_le k n
    by_cases hk : n + 1 ≤ k
    · have : n + 1 - min k (n + 1) = 0 := by omega
      rw [this, pow_zero, Nat.sub_self, add_zero]
      calc _ ≤ 2 ^ (n - k + 1) := ih
        _ ≤ 2 ^ (n + 1 - k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · have e1 : n + 1 - min k (n + 1) = n + 1 - k := by omega
      have e2 : n - k + 1 = n + 1 - k := by omega
      rw [e1]
      rw [e2] at ih
      have h3 : 2 ^ (n + 1 - k + 1) = 2 ^ (n + 1 - k) + 2 ^ (n + 1 - k) := by rw [pow_succ]; ring
      omega

lemma lookupT_le (n b k : ℕ) (hk : k ≤ n) :
    lookupT n b k ≤ 32 * 2 ^ (n - k) + 56 * b * 2 ^ k * (n + 1) := by
  have h1 := sum_quot_le k n
  have h2 : ∑ w ∈ Finset.range (n + 1), (2 ^ (min k w) - 1) ≤ (n + 1) * 2 ^ k := by
    calc _ ≤ ∑ _w ∈ Finset.range (n + 1), 2 ^ k :=
          Finset.sum_le_sum fun w _ => le_trans (Nat.sub_le _ _)
            (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _))
      _ = (n + 1) * 2 ^ k := by simp
  have e : lookupT n b k = 16 * ∑ w ∈ Finset.range (n + 1), (2 ^ (w - min k w) - 1) +
      56 * b * ∑ w ∈ Finset.range (n + 1), (2 ^ (min k w) - 1) := by
    simp only [lookupT, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [e]
  have h3 : 2 ^ (n - k + 1) = 2 * 2 ^ (n - k) := by rw [pow_succ]; ring
  have h4 : 56 * b * ∑ w ∈ Finset.range (n + 1), (2 ^ (min k w) - 1) ≤ 56 * b * ((n + 1) * 2 ^ k) :=
    Nat.mul_le_mul_left _ h2
  have h5 : 56 * b * ((n + 1) * 2 ^ k) = 56 * b * 2 ^ k * (n + 1) := by ring
  omega

/-! ## `StatePrepCost` and `StatePrep` -/

/-- **`StatePrepCost`**. -/
theorem state_prep_cost : StatePrepCost := by
  intro n b k e a hk
  obtain ⟨lm, lt, li, lc, ld⟩ := levProg_facts (n := n) (b := b) (k := k) (e := e) a n le_rfl
  obtain ⟨pm, pt, pi⟩ := lookup_facts (n := n) (b := b) (k := k) (e := e) n le_rfl (phaseWord a b)
  have hX : ∀ i ∈ xC (ctrlW n b k e), isT i.gate = false ∧ isClifford i.gate = true := by
    intro i hi
    simp only [xC, List.mem_singleton] at hi
    subst hi
    exact ⟨rfl, rfl⟩
  have tX : tCount (xC (ctrlW n b k e)) = 0 := by simp [xC, tCount, Circuit.count, isT]
  have hXi : Prog.instrs ([Step.gates (xC (ctrlW n b k e))] : Prog (allSize n b k e)) =
      xC (ctrlW n b k e) := by simp [Prog.instrs]
  have hPi : Prog.instrs ([Step.gates (phaseC n b k e)] : Prog (allSize n b k e)) = phaseC n b k e := by
    simp [Prog.instrs]
  rw [prepProg_eq]
  refine ⟨?_, ?_, lookupT_le n b k hk, ?_, ?_, ?_⟩
  · simp only [Prog.measCount_append, lm, pm, prepMeas, Finset.sum_range_succ]
    simp [Prog.measCount]
    ring
  · have := ((((costT_gates (xC (ctrlW n b k e))).append lt).append
      ((pt.append (costT_gates (phaseC n b k e))).append pt)).append (costT_gates (xC (ctrlW n b k e))))
    rw [tX, tCount_phaseC] at this
    intro bs hbs
    rw [this bs hbs, lookupT, Finset.sum_range_succ]
    split_ifs <;> ring
  · intro i hi
    simp only [Prog.instrs_append, List.mem_append, hXi, hPi] at hi
    rcases hi with ((hi | hi) | ((hi | hi) | hi)) | hi
    · exact Or.inr (Or.inl (hX i hi).2)
    · exact li i hi
    · rcases pi i hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (phase_instrs i hi)))
    · rcases pi i hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl (hX i hi).2)
  · have hpc : (phaseC n b k e).countP (fun i => isCtrlRy ⟨i.arity, i.gate⟩) = 0 :=
      List.countP_eq_zero.2 fun i hi => by
        simp only [phaseC, List.mem_flatMap, oneC, List.mem_singleton] at hi
        obtain ⟨j, _, rfl⟩ := hi
        exact fun h => ctrlRy_false_true rfl h
    have hxc : (xC (ctrlW n b k e)).countP (fun i => isCtrlRy ⟨i.arity, i.gate⟩) = 0 :=
      List.countP_eq_zero.2 fun i hi => by
        simp only [xC, List.mem_singleton] at hi
        subst hi
        exact fun h => ctrlRy_false_true rfl h
    simp only [Circuit.count, Prog.instrs_append, List.countP_append, hXi, hPi, lc, hpc, hxc,
      ctrlRy_count_zero _ pi]
    ring
  · have hpc : (phaseC n b k e).countP (fun i => !(isT i.gate || isClifford i.gate)) ≤ b :=
      (List.countP_le_length).trans phase_length.le
    have hxc : (xC (ctrlW n b k e)).countP (fun i => !(isT i.gate || isClifford i.gate)) = 0 :=
      List.countP_eq_zero.2 fun i hi => by simp [(hX i hi).1, (hX i hi).2]
    simp only [Circuit.count, Prog.instrs_append, List.countP_append, hXi, hPi, ld, hxc,
      nonTC_count_zero _ pi]
    nlinarith

/-- **`StatePrep`** (§3, App. D.1). -/
theorem state_prep : StatePrep := by
  intro n b k e a ha χ hχ bs hbs
  obtain ⟨p, o⟩ := prep_output a χ hχ bs hbs
  exact ⟨p, o, prep_error b ha⟩

end

end QCertBench.LKSPREP
