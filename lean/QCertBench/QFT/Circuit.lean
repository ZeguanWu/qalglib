import QCertBench.QFT.Gates
import QCertBench.CIRCUIT.Circuits

/-!
# QFT: the circuit implements `F_{2^n}` (block `qft`)

The argument of CEMM §4 (arXiv:quant-ph/9708016v1, p. 9) and de Wolf §4.5 (arXiv:1907.09415v6,
p. 33), for every `n`: on the input `|k⟩`, wire `t`'s pass turns the basis bit `|k_t⟩` into
`(1/√2)(|0⟩ + e^{2πi 0.k_t k_{t+1} ⋯ k_n}|1⟩)` (with de Wolf's bits counted from `1`, wire `t` holds
`k_{t+1}`): the Hadamard gives the phase `k_t/2` and the controlled-`R_{j+2}` from the later wire
`t + 1 + j`, still in its basis state, adds `k_{t+1+j}/2^{j+2}`. After all passes the factors
are those of `F_N|k⟩` (block `product`) in the reverse order, and the SWAPs reverse the wires.
-/

namespace QCertBench.QFT

open QCertBench.CIRCUIT Matrix

noncomputable section

variable {n : ℕ}

lemma act_mul_apply (A B : Op n) (ψ : State n) : act (A * B) ψ = act A (act B ψ) := by
  rw [act_mul]
  rfl

/-! ## The instructions on product states -/

/-- The control wire `t + 1 + j` of `crInstr t j`. -/
def ctrlWire (t : Fin n) (j : Fin (n - 1 - t)) : Fin n :=
  ⟨(t : ℕ) + 1 + j, by omega⟩

lemma ctrlWire_ne (t : Fin n) (j : Fin (n - 1 - t)) : ctrlWire t j ≠ t := by
  simp [ctrlWire, Fin.ext_iff]
  omega

lemma lt_ctrlWire (t : Fin n) (j : Fin (n - 1 - t)) : t < ctrlWire t j := by
  simp [ctrlWire, Fin.lt_def]
  omega

lemma act_hInstr (t : Fin n) (w : Fin n → Fin 2 → ℂ) :
    act ((hInstr t).eval (fun _ g => Gate.mat g)) (prodState w) =
      prodState (Function.update w t (hadamardMat *ᵥ w t)) := by
  rw [← extend_wire1]
  exact act_embed_prodState (wire1 t) (op1 hadamardMat) w _ (act_op1_prodState _ _)

lemma act_crInstr (t : Fin n) (j : Fin (n - 1 - t)) (w : Fin n → Fin 2 → ℂ) (b : Fin 2)
    (hb : w (ctrlWire t j) = basisVec b) :
    act ((crInstr t j).eval (fun _ g => Gate.mat g)) (prodState w) =
      prodState (Function.update w t
        (if b = 1 then phaseMat (2 * Real.pi / 2 ^ ((j : ℕ) + 2)) *ᵥ w t else w t)) := by
  have h := act_embed_prodState (wire2 (ctrlWire t j) t (ctrlWire_ne t j))
    (controlled (op1 (phaseMat (2 * Real.pi / 2 ^ ((j : ℕ) + 2))))) w _
    (by rw [comp_wire2, hb]; exact act_controlled_op1_prodState _ b (w t))
  rw [extend_wire2, ← hb, Function.update_eq_self] at h
  exact h

lemma act_swapInstr (i : Fin (n / 2)) (w : Fin n → Fin 2 → ℂ) :
    act ((swapInstr i).eval (fun _ g => Gate.mat g)) (prodState w) =
      prodState (w ∘ Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨n - 1 - i, by omega⟩) := by
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨n - 1 - i, by omega⟩ := by
    simp [Fin.ext_iff]
    omega
  have h := act_embed_prodState (wire2 ⟨i, by omega⟩ ⟨n - 1 - i, by omega⟩ hne) swapMat w _
    (by rw [comp_wire2]; exact act_swapMat_prodState _)
  rw [extend_wire2] at h
  refine h.trans (congrArg prodState ?_)
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    rw [Function.update_of_ne hne, Function.update_self]
    rfl
  · subst h2
    simp
  · rw [Function.update_of_ne h2, Function.update_of_ne h1]

/-- A controlled-`R_s` whose control is the basis bit `b` adds `b/2^s` to the phase. -/
lemma qubitPhase_step (b : Fin 2) (s : ℕ) (θ : ℝ) :
    (if b = 1 then phaseMat (2 * Real.pi / 2 ^ s) *ᵥ qubitPhase θ else qubitPhase θ) =
      qubitPhase (θ + ((b : ℕ) : ℝ) / 2 ^ s) := by
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
  · simp
  · rw [ite_eq_left rfl, phaseMat_mulVec_qubitPhase]
    congr 1
    simp

/-! ## One pass -/

/-- The controlled phases of wire `t`'s pass, while their controls are basis bits of `k`. -/
lemma act_controls (t : Fin n) (k : Qubits n) (w : Fin n → Fin 2 → ℂ)
    (hw : ∀ j, w (ctrlWire t j) = basisVec (k (ctrlWire t j))) :
    ∀ (J : List (Fin (n - 1 - t))) (θ : ℝ),
      act (Circuit.eval (fun _ g => Gate.mat g) (J.map (crInstr t))) (prodState (Function.update w t (qubitPhase θ))) =
        prodState (Function.update w t (qubitPhase (θ + (J.map fun j =>
          ((k (ctrlWire t j) : ℕ) : ℝ) / 2 ^ ((j : ℕ) + 2)).sum))) := by
  intro J
  induction J with
  | nil =>
    intro θ
    simp [act_one]
  | cons j J ih =>
    intro θ
    rw [List.map_cons, Circuit.eval_cons, act_mul_apply,
      act_crInstr t j _ (k (ctrlWire t j))
        (by rw [Function.update_of_ne (ctrlWire_ne t j), hw j]),
      Function.update_self, Function.update_idem, qubitPhase_step, ih, List.map_cons,
      List.sum_cons, add_assoc]

/-- de Wolf's binary fraction of the bits from wire `t` on, as the phases of wire `t`'s pass:
`0.k_t k_{t+1} ⋯ = k_t/2 + ∑_j k_{t+1+j}/2^{j+2}`. -/
lemma binFrac_eq_pass (k : Qubits n) (t : Fin n) :
    binFrac k (n - t) = ((k t : ℕ) : ℝ) / 2 +
      ∑ j : Fin (n - 1 - t), ((k (ctrlWire t j) : ℕ) : ℝ) / 2 ^ ((j : ℕ) + 2) := by
  have ht := t.isLt
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : Fin n, g i = ((k i : ℕ) : ℝ) / 2 ^ ((i : ℕ) + 1 - t) :=
    ⟨fun i => if h : i < n then ((k ⟨i, h⟩ : ℕ) : ℝ) / 2 ^ (i + 1 - t) else 0,
      fun i => by simp [i.isLt]⟩
  have hL : binFrac k (n - t) = ∑ i ∈ Finset.Ico (t : ℕ) n, g i := by
    have hnt : n - (n - (t : ℕ)) = t := by omega
    rw [binFrac, hnt, Finset.sum_filter]
    simp_rw [← hg]
    rw [Fin.sum_univ_eq_sum_range (fun i => if (t : ℕ) ≤ i then g i else 0) n,
      ← Finset.sum_range_add_sum_Ico _ ht.le,
      Finset.sum_eq_zero fun i hi => ite_eq_right (by have := Finset.mem_range.1 hi; omega), zero_add]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_Ico.1 hi).1
  rw [hL, Finset.sum_Ico_eq_sum_range, show n - (t : ℕ) = n - 1 - t + 1 by omega,
    Finset.sum_range_succ', add_comm, add_zero]
  congr 1
  · rw [hg t]
    simp
  · rw [← Fin.sum_univ_eq_sum_range (fun j => g (t + (j + 1)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (t : ℕ) + ((j : ℕ) + 1) = (ctrlWire t j : ℕ) := by
      simp only [ctrlWire]
      omega
    rw [h1, hg]
    congr 2
    simp only [ctrlWire]
    omega

/-- Wire `t`'s pass on a product state whose wires `t, t + 1, …` hold the basis bits of `k`:
wire `t` ends in `(1/√2)(|0⟩ + e^{2πi 0.k_t k_{t+1} ⋯}|1⟩)` (CEMM §4, (4.6)). -/
lemma act_pass (t : Fin n) (k : Qubits n) (w : Fin n → Fin 2 → ℂ)
    (hw : ∀ c : Fin n, t ≤ c → w c = basisVec (k c)) :
    act (Circuit.eval (fun _ g => Gate.mat g) (pass t)) (prodState w) =
      prodState (Function.update w t (qubitPhase (binFrac k (n - t)))) := by
  rw [pass, Circuit.eval_cons, act_mul_apply, act_hInstr, hw t le_rfl,
    hadamardMat_mulVec_basisVec,
    act_controls t k w (fun j => hw _ (lt_ctrlWire t j).le), binFrac_eq_pass,
    ← Fin.sum_univ_def]

/-! ## The passes and the reversal -/

lemma act_passes_list (k : Qubits n) :
    ∀ T : List (Fin n), T.Pairwise (· < ·) → ∀ w : Fin n → Fin 2 → ℂ,
      (∀ i, (∃ t ∈ T, t ≤ i) → w i = basisVec (k i)) →
      act (Circuit.eval (fun _ g => Gate.mat g) (T.flatMap pass)) (prodState w) =
        prodState (fun i => if i ∈ T then qubitPhase (binFrac k (n - i)) else w i) := by
  intro T
  induction T with
  | nil =>
    intro _ w _
    simp [act_one]
  | cons t T ih =>
    intro hT w hw
    rw [List.pairwise_cons] at hT
    rw [List.flatMap_cons, Circuit.eval_append, act_mul_apply,
      act_pass t k w fun c hc => hw c ⟨t, List.mem_cons_self, hc⟩]
    rw [ih hT.2 _ fun i ⟨t', ht', hi⟩ => by
      rw [Function.update_of_ne (fun h => by subst h; exact absurd (hT.1 t' ht') (not_lt.2 hi))]
      exact hw i ⟨t', List.mem_cons_of_mem t ht', hi⟩]
    congr 1
    funext i
    by_cases hi : i = t
    · subst hi
      have : i ∉ T := fun h => lt_irrefl i (hT.1 i h)
      simp [this]
    · simp [hi]

/-- **CEMM §4; de Wolf §4.5**: the passes map `|k⟩` to the factors of `F_N|k⟩` in the reverse
order: wire `t` holds `(1/√2)(|0⟩ + e^{2πi 0.k_{t+1} ⋯ k_n}|1⟩)` (de Wolf's bits from `1`). -/
lemma act_passes_ket (k : Qubits n) :
    act (Circuit.eval (fun _ g => Gate.mat g) (passes n)) (ket k) =
      prodState (fun t : Fin n => qubitPhase (binFrac k (n - (t : ℕ)))) := by
  rw [ket_eq_prodState, passes,
    act_passes_list k _ (List.pairwise_lt_finRange n) _ fun i _ => rfl]
  congr 1
  funext i
  simp

/-- The wires paired by the SWAPs in `I`: `x` is `i` or `n - 1 - i` for some `i ∈ I`. -/
def Paired (I : List (Fin (n / 2))) (x : Fin n) : Prop :=
  ∃ i ∈ I, (i : ℕ) = x ∨ (i : ℕ) = n - 1 - x

instance (I : List (Fin (n / 2))) (x : Fin n) : Decidable (Paired I x) := by
  unfold Paired
  infer_instance

lemma act_swaps_list :
    ∀ I : List (Fin (n / 2)), I.Nodup → ∀ w : Fin n → Fin 2 → ℂ,
      act (Circuit.eval (fun _ g => Gate.mat g) (I.map swapInstr)) (prodState w) =
        prodState (fun x => if Paired I x then w (Fin.rev x) else w x) := by
  intro I
  induction I with
  | nil =>
    intro _ w
    simp [act_one, Paired]
  | cons j I ih =>
    intro hI w
    rw [List.nodup_cons] at hI
    rw [List.map_cons, Circuit.eval_cons, act_mul_apply, act_swapInstr, ih hI.2]
    congr 1
    funext x
    have hj := j.isLt
    have hx := x.isLt
    simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev]
    by_cases hp : Paired I x
    · obtain ⟨i, hi, hix⟩ := hp
      have hij : i ≠ j := fun h => hI.1 (h ▸ hi)
      have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      have hi2 := i.isLt
      have hP : Paired (j :: I) x := ⟨i, List.mem_cons_of_mem j hi, hix⟩
      rw [ite_eq_left ⟨i, hi, hix⟩, ite_eq_left hP, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hP : Paired (j :: I) x ↔ ((j : ℕ) = x ∨ (j : ℕ) = n - 1 - x) := by
        constructor
        · rintro ⟨i, hi, hix⟩
          rcases List.mem_cons.1 hi with rfl | hi
          · exact hix
          · exact absurd ⟨i, hi, hix⟩ hp
        · intro h
          exact ⟨j, List.mem_cons_self, h⟩
      rw [ite_eq_right hp]
      by_cases h1 : (x : ℕ) = j
      · rw [ite_eq_left (hP.2 (Or.inl h1.symm)), ite_eq_left h1]
        congr 1
        ext
        simp only [Fin.val_rev]
        omega
      · by_cases h2 : (x : ℕ) = n - 1 - j
        · rw [ite_eq_left (hP.2 (Or.inr (by omega))), ite_eq_right h1, ite_eq_left h2]
          congr 1
          ext
          simp only [Fin.val_rev]
          omega
        · rw [ite_eq_right h1, ite_eq_right h2,
            ite_eq_right (show ¬ Paired (j :: I) x from fun h => by rcases hP.1 h with h | h <;> omega)]

/-- The `⌊n/2⌋` SWAPs reverse the wires of a product state. -/
lemma act_reversal_prodState (w : Fin n → Fin 2 → ℂ) :
    act (Circuit.eval (fun _ g => Gate.mat g) (reversal n)) (prodState w) = prodState (w ∘ Fin.rev) := by
  rw [reversal, act_swaps_list _ (List.nodup_finRange _)]
  congr 1
  funext x
  have hx := x.isLt
  split_ifs with h
  · rfl
  · simp only [Paired, List.mem_finRange, true_and, not_exists, not_or] at h
    by_cases hx2 : (x : ℕ) < n / 2
    · exact ((h ⟨x, hx2⟩).1 rfl).elim
    · by_cases hx3 : n - 1 - (x : ℕ) < n / 2
      · exact ((h ⟨n - 1 - x, hx3⟩).2 rfl).elim
      · have : Fin.rev x = x := by
          ext
          simp only [Fin.val_rev]
          omega
        simp [this]

/-- The `⌊n/2⌋` SWAPs reverse the wires: `|x⟩ ↦ |x ∘ rev⟩`. -/
lemma act_reversal_ket (x : Qubits n) :
    act (Circuit.eval (fun _ g => Gate.mat g) (reversal n)) (ket x) = ket (x ∘ Fin.rev) := by
  rw [ket_eq_prodState, act_reversal_prodState, ket_eq_prodState]
  rfl

/-- **Block `qft`; de Wolf §4.5; CEMM §4**: the circuit implements `F_{2^n}`. -/
theorem eval_qftCircuit : Circuit.eval (fun _ g => Gate.mat g) (qftCircuit n) = qftOp n := by
  refine op_ext_ket fun k => ?_
  rw [qftCircuit, Circuit.eval_append, act_mul_apply, act_passes_ket, act_reversal_prodState,
    act_qftOp_ket_binFrac]
  congr 1
  funext ℓ
  simp only [Function.comp_apply, Fin.val_rev]
  congr 2
  have := ℓ.isLt
  omega

/-! ## The gates and their counts -/

lemma mem_qftCircuit {i : Instr Gate n} (hi : i ∈ qftCircuit n) :
    (∃ t, i = hInstr t) ∨ (∃ t j, i = crInstr t j) ∨ ∃ j, i = swapInstr j := by
  simp only [qftCircuit, passes, pass, reversal, List.mem_append, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.mem_map] at hi
  rcases hi with ⟨t, rfl | ⟨j, rfl⟩⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨t, rfl⟩
  · exact Or.inr (Or.inl ⟨t, j, rfl⟩)
  · exact Or.inr (Or.inr ⟨j, rfl⟩)

lemma gates_qftCircuit (i : Instr Gate n) (hi : i ∈ qftCircuit n) :
    isH i.gate = true ∨ isSWAP i.gate = true ∨
      ∃ s : ℕ, 2 ≤ s ∧ s ≤ n ∧ ctrlPhaseAngle i.gate = some (2 * Real.pi / 2 ^ s) := by
  rcases mem_qftCircuit hi with ⟨t, rfl⟩ | ⟨t, j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr (Or.inr ⟨(j : ℕ) + 2, by omega, by have := j.isLt; omega, rfl⟩)
  · exact Or.inr (Or.inl rfl)

lemma sum_finRange_sub (n : ℕ) :
    ((List.finRange n).map fun t : Fin n => n - 1 - (t : ℕ)).sum = n * (n - 1) / 2 := by
  rw [← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun t => n - 1 - t) n,
    Finset.sum_range_reflect (fun t => t) n, Finset.sum_range_id]

theorem counts_qftCircuit :
    Circuit.count (fun _ g => isH g) (qftCircuit n) = n ∧
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (qftCircuit n) = n * (n - 1) / 2 ∧
    Circuit.count (fun _ g => isSWAP g) (qftCircuit n) = n / 2 ∧
    Circuit.size (qftCircuit n) = n + n * (n - 1) / 2 + n / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Circuit.count, qftCircuit, passes, pass, reversal, List.countP_append,
      List.countP_flatMap, List.countP_map, Function.comp_def, hInstr, crInstr,
      swapInstr, isH]
  · simp [Circuit.count, qftCircuit, passes, pass, reversal, List.countP_append,
      List.countP_flatMap, List.countP_map, Function.comp_def, hInstr, crInstr,
      swapInstr, ctrlPhaseAngle, phaseAngle, Gate.R, ← sum_finRange_sub n]
  · simp [Circuit.count, qftCircuit, passes, pass, reversal, List.countP_append,
      List.countP_flatMap, List.countP_map, Function.comp_def, hInstr, crInstr,
      swapInstr, isSWAP]
  · simp only [Circuit.size, qftCircuit, passes, pass, reversal, List.length_append,
      List.length_flatMap, List.length_cons, List.length_map, List.length_finRange]
    rw [← sum_finRange_sub n, add_comm n]
    congr 1
    rw [List.sum_map_add]
    simp

lemma size_bound (n : ℕ) : n + n * (n - 1) / 2 + n / 2 ≤ n ^ 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h1 : n * (n - 1) / 2 * 2 = n * (n - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    have h3 : n * (n - 1) + n = n ^ 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have h4 : 2 * n ≤ n ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right n h
    generalize n * (n - 1) = P at *
    generalize n ^ 2 = S at *
    omega

/-! ## The inverse circuit -/

lemma isH_adjoint : ∀ {k : ℕ} (g : Gate k), isH g.adjoint = isH g
  | _, .H => rfl
  | _, .X => rfl
  | _, .phase _ => rfl
  | _, .Ry _ => rfl
  | _, .SWAP => rfl
  | _, .ctrl _ => rfl

lemma isSWAP_adjoint : ∀ {k : ℕ} (g : Gate k), isSWAP g.adjoint = isSWAP g
  | _, .H => rfl
  | _, .X => rfl
  | _, .phase _ => rfl
  | _, .Ry _ => rfl
  | _, .SWAP => rfl
  | _, .ctrl _ => rfl

lemma phaseAngle_adjoint : ∀ {k : ℕ} (g : Gate k),
    phaseAngle g.adjoint = (phaseAngle g).map Neg.neg
  | _, .H => rfl
  | _, .X => rfl
  | _, .phase _ => rfl
  | _, .Ry _ => rfl
  | _, .SWAP => rfl
  | _, .ctrl _ => rfl

lemma ctrlPhaseAngle_adjoint : ∀ {k : ℕ} (g : Gate k),
    ctrlPhaseAngle g.adjoint = (ctrlPhaseAngle g).map Neg.neg
  | _, .H => rfl
  | _, .X => rfl
  | _, .phase _ => rfl
  | _, .Ry _ => rfl
  | _, .SWAP => rfl
  | _, .ctrl g => phaseAngle_adjoint g

lemma hadj : ∀ (k : ℕ) (g : Gate k), Gate.mat g.adjoint = (Gate.mat g)ᴴ :=
  fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).2

theorem inverseCircuit : InverseCircuit := by
  intro n
  have hinv := Circuit.eval_inverse (fun _ g => Gate.mat g) (fun _ g => g.adjoint) hadj (qftCircuit n)
  have hcount : ∀ p : ∀ k, Gate k → Bool, (∀ k (g : Gate k), p k g.adjoint = p k g) →
      Circuit.count p ((qftCircuit n).inverse fun _ g => g.adjoint) =
        Circuit.count p (qftCircuit n) := by
    intro p hp
    simp only [Circuit.count, Circuit.inverse, List.countP_reverse, List.countP_map]
    congr 1
    funext i
    exact hp _ _
  obtain ⟨cH, cP, cS, -⟩ := counts_qftCircuit (n := n)
  refine ⟨by rw [hinv, eval_qftCircuit, inv_qftOp], inv_qftOp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Circuit.inverse, List.mem_reverse, List.mem_map] at hi
    obtain ⟨i', hi', rfl⟩ := hi
    rcases gates_qftCircuit i' hi' with h | h | ⟨s, hs1, hs2, hs⟩
    · exact Or.inl (by rw [isH_adjoint]; exact h)
    · exact Or.inr (Or.inl (by rw [isSWAP_adjoint]; exact h))
    · exact Or.inr (Or.inr ⟨s, hs1, hs2, by rw [ctrlPhaseAngle_adjoint, hs]; rfl⟩)
  · rw [hcount _ fun _ g => isH_adjoint g, cH]
  · rw [hcount _ fun _ g => by rw [ctrlPhaseAngle_adjoint, Option.isSome_map], cP]
  · rw [hcount _ fun _ g => isSWAP_adjoint g, cS]
  · simp [Circuit.size, Circuit.inverse]

theorem circuitClaim : CircuitClaim := by
  intro n
  obtain ⟨cH, cP, cS, hsize⟩ := counts_qftCircuit (n := n)
  exact ⟨act_passes_ket, act_reversal_ket, eval_qftCircuit, gates_qftCircuit, cH, cP, cS, hsize,
    hsize ▸ size_bound n⟩

end

end QCertBench.QFT
