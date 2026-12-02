import QCertBench.UNCOMPUTE.Basic

/-!
# UNCOMPUTE: uncomputation with a copy (Lin Lin §1.7; Dervovic §2.8)

The registers are input (`n` wires), output (`m`), work (`w`) and ancilla (`m`); the label
`|x, a, y, b⟩` is `Fin.append (Fin.append (Fin.append x a) y) b`.
* `copyLayer` XORs the output into the ancilla: `|x, a, y, b⟩ ↦ |x, a, y, b ⊕ a⟩`
  (`act_copyLayer`, through item `ARITH`'s `act_copyOut`), and so
  `|x, a⟩ ⊗ γ ⊗ |b⟩ ↦ |x, a⟩ ⊗ γ ⊗ |b ⊕ a⟩` for any state `γ` of the work register
  (`act_copyLayer_tensor`).
* `swapLayer` exchanges output and ancilla: `|x, a, y, b⟩ ↦ |x, b, y, a⟩` (`act_swapLayer`).
* `run_copyProgram`: the program applies `U ⊗ I`, the copy, `U† ⊗ I` and the swap.
* `uncompute_copy` is Lin Lin (1.78)–(1.81): after `U ⊗ I` and the copy, the state is
  `(U|x, 0, 0⟩) ⊗ |f(x)⟩`, so `U† ⊗ I` returns `|x, 0, 0, f(x)⟩` (Lin Lin (1.79)).
* `uncompute_error` is Dervovic (60), with the inner product taken against the ideal state
  pulled back through `U ⊗ I` (`ITEM.md`, proof route).
-/

namespace QCertBench.UNCOMPUTE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.ARITH QCertBench.AA Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {n m w : ℕ}

/-! ## The copy -/

lemma map_cnot_eq_copyOut : ∀ l : List (Fin m),
    l.map (fun j => (⟨Gate.CNOT, pairWires n m w j⟩ : Instr Gate (n + m + w + m))) =
      copyOut (outWire n m w) (ancWire n m w) l
  | [] => rfl
  | j :: l => by
    rw [List.map_cons, copyOut, cnotC, dite_eq_right (outWire_ne_ancWire j j),
      map_cnot_eq_copyOut l]
    rfl

/-- The copy on basis states: `|x, a, y, b⟩ ↦ |x, a, y, b ⊕ a⟩`. -/
lemma act_copyLayer (x : Qubits n) (a : Qubits m) (y : Qubits w) (b : Qubits m) :
    act (Circuit.eval (fun _ s => s.mat) (copyLayer n m w))
        (ket (Fin.append (Fin.append (Fin.append x a) y) b)) =
      ket (Fin.append (Fin.append (Fin.append x a) y) (b + a)) := by
  rw [copyLayer, map_cnot_eq_copyOut, act_copyOut _ _ ancWire_injective
    (fun i j => outWire_ne_ancWire i j) _ (List.nodup_finRange m)]
  congr 1
  funext z
  induction z using Fin.addCases with
  | left z =>
    rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => castAdd_ne_natAdd z j hj.symm,
      Pi.zero_apply, add_zero]
    simp only [Fin.append_left]
  | right j =>
    have hext : Function.extend (ancWire n m w)
        (fun j => if j ∈ List.finRange m then
          Fin.append (Fin.append (Fin.append x a) y) b (outWire n m w j) else 0) 0
        (Fin.natAdd (n + m + w) j) =
          if j ∈ List.finRange m then
            Fin.append (Fin.append (Fin.append x a) y) b (outWire n m w j) else 0 :=
      ancWire_injective.extend_apply _ _ j
    rw [hext, ite_eq_left (List.mem_finRange j)]
    simp only [outWire, Fin.append_left, Fin.append_right, Pi.add_apply]

/-- The copy with any state `γ` of the work register: `|x, a⟩ ⊗ γ ⊗ |b⟩ ↦ |x, a⟩ ⊗ γ ⊗ |b ⊕ a⟩`. -/
lemma act_copyLayer_tensor (x : Qubits n) (a : Qubits m) (γ : State w) (b : Qubits m) :
    act (Circuit.eval (fun _ s => s.mat) (copyLayer n m w))
        (tensor (tensor (ket (Fin.append x a)) γ) (ket b)) =
      tensor (tensor (ket (Fin.append x a)) γ) (ket (b + a)) := by
  rw [tensor_tensor_ket_mid, map_sum, tensor_tensor_ket_mid]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, act_copyLayer]

/-! ## The swap -/

lemma act_swapMat_ket (z : Qubits 2) : act swapMat (ket z) = ket (swapLabel z) := by
  have h := gate_actions.2.2.2.2.2 (z 0) (z 1)
  rw [← qubits2_eq z] at h
  exact h

lemma fill_pair_zero (j : Fin m) (v : Qubits 2) (Y : Qubits (n + m + w + m)) :
    fill (pairWires n m w j) v Y (outWire n m w j) = v 0 :=
  (pairWires n m w j).injective.extend_apply v Y 0

lemma fill_pair_one (j : Fin m) (v : Qubits 2) (Y : Qubits (n + m + w + m)) :
    fill (pairWires n m w j) v Y (ancWire n m w j) = v 1 :=
  (pairWires n m w j).injective.extend_apply v Y 1

lemma fill_pair_of_ne (j : Fin m) (v : Qubits 2) (Y : Qubits (n + m + w + m))
    {z : Fin (n + m + w + m)} (h0 : outWire n m w j ≠ z) (h1 : ancWire n m w j ≠ z) :
    fill (pairWires n m w j) v Y z = Y z := by
  rw [fill]
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  fin_cases i
  · exact h0 hi
  · exact h1 hi

/-- One SWAP of output wire `j` and ancilla wire `j`. -/
lemma act_swap_one (j : Fin m) (x : Qubits n) (a : Qubits m) (y : Qubits w) (b : Qubits m) :
    act (Circuit.eval (fun _ s => s.mat)
        [(⟨Gate.SWAP, pairWires n m w j⟩ : Instr Gate (n + m + w + m))])
        (ket (Fin.append (Fin.append (Fin.append x a) y) b)) =
      ket (Fin.append (Fin.append (Fin.append x (Function.update a j (b j))) y)
        (Function.update b j (a j))) := by
  rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
  show act (embed (pairWires n m w j) swapMat) _ = _
  rw [act_embed_ket_of_perm _ swapLabel act_swapMat_ket]
  congr 1
  funext z
  induction z using Fin.addCases with
  | left z =>
    induction z using Fin.addCases with
    | left z =>
      induction z using Fin.addCases with
      | left i =>
        rw [fill_pair_of_ne j _ _ (fun h => by
            have h' := congrArg Fin.val h
            have := i.isLt
            simp only [outWire, Fin.val_castAdd, Fin.val_natAdd] at h'
            omega) (fun h => by
            have h' := congrArg Fin.val h
            have := i.isLt
            simp only [ancWire, Fin.val_castAdd, Fin.val_natAdd] at h'
            omega)]
        simp only [Fin.append_left]
      | right j' =>
        by_cases hj : j' = j
        · subst hj
          rw [show (Fin.castAdd m (Fin.castAdd w (Fin.natAdd n j')) : Fin (n + m + w + m)) =
            outWire n m w j' from rfl, fill_pair_zero]
          simp [swapLabel, pairWires_one, ancWire, outWire, Fin.append_left, Fin.append_right]
        · rw [fill_pair_of_ne (z := Fin.castAdd m (Fin.castAdd w (Fin.natAdd n j'))) j _ _
            (fun h => hj (outWire_injective h).symm)
            (fun h => outWire_ne_ancWire j' j h.symm)]
          simp only [Fin.append_left, Fin.append_right, Function.update_of_ne hj]
    | right k =>
      rw [fill_pair_of_ne j _ _ (fun h => by
          have h' := congrArg Fin.val h
          have := j.isLt
          simp only [outWire, Fin.val_castAdd, Fin.val_natAdd] at h'
          omega) (fun h => by
          have h' := congrArg Fin.val h
          have := k.isLt
          simp only [ancWire, Fin.val_castAdd, Fin.val_natAdd] at h'
          omega)]
      simp only [Fin.append_left, Fin.append_right]
  | right j' =>
    by_cases hj : j' = j
    · subst hj
      rw [show (Fin.natAdd (n + m + w) j' : Fin (n + m + w + m)) = ancWire n m w j' from rfl,
        fill_pair_one]
      simp [swapLabel, pairWires_zero, ancWire, outWire, Fin.append_left, Fin.append_right]
    · rw [fill_pair_of_ne (z := Fin.natAdd (n + m + w) j') j _ _
        (fun h => outWire_ne_ancWire j j' h)
        (fun h => hj (ancWire_injective h).symm)]
      simp only [Fin.append_right, Function.update_of_ne hj]

/-- SWAPs of output wire `j` and ancilla wire `j` for each `j ∈ l`. -/
lemma act_swapList (x : Qubits n) (y : Qubits w) : ∀ l : List (Fin m), l.Nodup →
    ∀ a b : Qubits m,
      act (Circuit.eval (fun _ s => s.mat)
          (l.map fun j => (⟨Gate.SWAP, pairWires n m w j⟩ : Instr Gate (n + m + w + m))))
          (ket (Fin.append (Fin.append (Fin.append x a) y) b)) =
        ket (Fin.append (Fin.append (Fin.append x (fun j => if j ∈ l then b j else a j)) y)
          (fun j => if j ∈ l then a j else b j))
  | [], _, a, b => by
    simp only [List.map_nil, Circuit.eval_nil, act_one, one_apply_eq_self, List.not_mem_nil,
      ite_false]
  | j :: l, hl, a, b => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, ← List.singleton_append, act_append_ket, act_swap_one,
      act_swapList x y l hl.2]
    have h1 : (fun j' => if j' ∈ l then Function.update b j (a j) j' else
        Function.update a j (b j) j') = fun j' => if j' ∈ j :: l then b j' else a j' := by
      funext j'
      by_cases h : j' = j
      · subst h
        simp [hl.1]
      · simp [h]
    have h2 : (fun j' => if j' ∈ l then Function.update a j (b j) j' else
        Function.update b j (a j) j') = fun j' => if j' ∈ j :: l then a j' else b j' := by
      funext j'
      by_cases h : j' = j
      · subst h
        simp [hl.1]
      · simp [h]
    rw [h1, h2]

/-- The swap on basis states: `|x, a, y, b⟩ ↦ |x, b, y, a⟩`. -/
lemma act_swapLayer (x : Qubits n) (a : Qubits m) (y : Qubits w) (b : Qubits m) :
    act (Circuit.eval (fun _ s => s.mat) (swapLayer n m w))
        (ket (Fin.append (Fin.append (Fin.append x a) y) b)) =
      ket (Fin.append (Fin.append (Fin.append x b) y) a) := by
  rw [swapLayer, act_swapList x y _ (List.nodup_finRange m)]
  simp only [List.mem_finRange, ite_true]

lemma swapLayer_mem_unitaryGroup :
    Circuit.eval (fun _ s => s.mat) (swapLayer n m w) ∈ unitaryGroup (Qubits (n + m + w + m)) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (fun k g => (gates_unitary k g).1) _

/-! ## The program -/

lemma run_copyProgram (U : Op (n + m + w)) (φ : State (n + m + w + m)) :
    (copyProgram n m w).run (fun _ => U) φ =
      act (Circuit.eval (fun _ s => s.mat) (swapLayer n m w))
        (act (embed (Fin.castAddEmb m) Uᴴ)
          (act (Circuit.eval (fun _ s => s.mat) (copyLayer n m w))
            (act (embed (Fin.castAddEmb m) U) φ))) := by
  rw [Program.run_eq, copyProgram, Program.eval_append, Program.eval_append, Program.eval_append,
    Program.eval_ofCircuit, Program.eval_ofCircuit]
  simp only [Program.eval_cons, Program.eval_nil, one_mul]
  rw [act_mul_apply, act_mul_apply, act_mul_apply]
  rfl

lemma copyProgram_counts :
    (copyProgram n m w).calls () Call.fwd = 1 ∧ (copyProgram n m w).calls () Call.inv = 1 ∧
      (copyProgram n m w).queries = 2 ∧ Circuit.size (copyProgram n m w) = 2 * m + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [copyProgram, calls_append, calls_append, calls_append, calls_ofCircuit, calls_ofCircuit]
    rfl
  · rw [copyProgram, calls_append, calls_append, calls_append, calls_ofCircuit, calls_ofCircuit]
    rfl
  · rw [copyProgram, queries_append, queries_append, queries_append, queries_ofCircuit,
      queries_ofCircuit]
    rfl
  · simp only [Circuit.size, copyProgram, Program.ofCircuit, copyLayer, swapLayer,
      List.length_append, List.length_map, List.length_finRange, List.length_singleton]
    omega

/-! ## Claim `UncomputeCopy` -/

/-- **Lin Lin (1.78)–(1.81).** -/
theorem uncompute_copy : UncomputeCopy := by
  intro n m w
  refine ⟨copyProgram_counts.1, copyProgram_counts.2.1, copyProgram_counts.2.2.1,
    copyProgram_counts.2.2.2, fun U f γ hU hUf => ?_⟩
  have hbasis : ∀ x : Qubits n,
      (copyProgram n m w).run (fun _ => U)
          (ket (Fin.append (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))
            (0 : Qubits m))) =
        ket (Fin.append (Fin.append (Fin.append x (f x)) (0 : Qubits w)) (0 : Qubits m)) := by
    intro x
    rw [run_copyProgram, ← tensor_ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w)),
      act_embed_castAdd_tensor, hUf x, act_copyLayer_tensor, zero_add, ← hUf x,
      act_embed_castAdd_tensor, act_conjTranspose_act hU, tensor_ket, act_swapLayer]
  refine ⟨hbasis, fun ψ => ?_⟩
  conv_lhs => rw [← sum_smul_ket ψ]
  simp only [tensor_sum_smul_ket]
  rw [Program.run_eq, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul]
  exact congrArg (ψ x • ·) (hbasis x)

/-! ## Claim `UncomputeError` -/

/-- **Dervovic (59)–(60).** -/
theorem uncompute_error : UncomputeError := by
  intro n m w U hU x α fy z ε hUx hε
  set Ue := embed (Fin.castAddEmb m) U with hUe
  have hstart : ∀ b : Qubits m,
      act Ue (ket (Fin.append (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w)) b)) =
        ∑ y, α y • ket (Fin.append (Fin.append (Fin.append x (fy y)) y) b) := by
    intro b
    rw [← tensor_ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w)), hUe,
      act_embed_castAdd_tensor, hUx, tensor_sum_smul_ket]
  have hideal : ket (Fin.append (Fin.append (Fin.append x z) (0 : Qubits w)) (0 : Qubits m)) =
      act (Circuit.eval (fun _ s => s.mat) (swapLayer n m w))
        (ket (Fin.append (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w)) z)) :=
    (act_swapLayer x 0 0 z).symm
  rw [run_copyProgram, hideal, inner_act_unitary swapLayer_mem_unitaryGroup, embed_conjTranspose,
    ← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← hUe, hstart, hstart, map_sum]
  simp only [map_smul, act_copyLayer, zero_add, sum_inner, inner_smul_left, inner_ket_left]
  have hrow : ∀ y : Qubits w,
      (∑ y', α y' • ket (Fin.append (Fin.append (Fin.append x (fy y')) y') (fy y')))
          (Fin.append (Fin.append (Fin.append x (fy y)) y) z) =
        if fy y = z then α y else 0 := by
    intro y
    rw [sum_state_apply, Finset.sum_eq_single y]
    · rw [PiLp.smul_apply, ket_apply, smul_eq_mul]
      by_cases h : fy y = z
      · rw [h, ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right, ite_eq_right h, mul_zero]
        intro h'
        exact h ((append_inj _ _ _ _).1 h').2.symm
    · intro y' _ hy'
      rw [PiLp.smul_apply, ket_apply, smul_eq_mul, ite_eq_right, mul_zero]
      intro h'
      exact hy' ((append_inj _ _ _ _).1 ((append_inj _ _ _ _).1 h').1).2.symm
    · intro h
      exact absurd (Finset.mem_univ y) h
  simp only [hrow, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hconj : ∀ y : Qubits w, (starRingEnd ℂ) (α y) * α y = ((‖α y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [Complex.conj_mul', Complex.ofReal_pow]
  simp only [hconj]
  rw [← Complex.ofReal_sum, hε]

end

end QCertBench.UNCOMPUTE
