import QCertBench.AQFT.Derived
import QCertBench.AQFT.Counts
import QCertBench.HYBRID.Main

/-!
# AQFT: the block's operator-norm error and cost (`Derived`; the item's derivation, not counted)

The route of de Wolf's Exercise 4 (arXiv:1907.09415v6, p. 35), which no source carries out:
* (a)–(c) a controlled phase `CP` on two wires of an `N`-qubit register is the diagonal matrix
  with `e^{iφ}` where both wires are `1` and `1` elsewhere, so `‖I − CP‖ = |e^{iφ} − 1|`
  (Mathlib's `Matrix.l2_opNorm_diagonal`), and `|e^{iφ} − 1| = 2|sin(φ/2)| ≤ |φ|`;
* (d)–(e) deleting gates: by item HYBRID's accepted LL Eq. (1.68)
  (`QCertBench.HYBRID.eq168`), applied to two factors at each step, the error of the circuit
  with the deleted gates replaced by `I` is at most the sum of `‖I − CP‖` over the deleted gates;
* the sum: wire `t`'s pass deletes the phases `π/2^d` with `m ≤ d ≤ n - 1 - t`, so the total is at
  most `π ∑_t ∑_{d=m}^{n-1-t} 2^{-d} = π ∑_{d=m}^{n-1} (n − d) 2^{-d} ≤ 2πn2^{-m}`;
* the cost: `m = ⌈log₂(2πn/ε)⌉` gives error `≤ ε` with `≤ n(m + 2)` gates.
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## One controlled phase (dW Ex. 4 (a)–(c)) -/

section PerGate

variable {N : ℕ}

lemma act_diagonal_ket (d : Qubits N → ℂ) (x : Qubits N) :
    act (diagonal d) (ket x) = d x • ket x := by
  rw [act_ket]
  ext y
  simp only [diagonal_apply, ket_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h
    simp
  · simp [h]

lemma phaseMat_mulVec_basisVec (φ : ℝ) (b : Fin 2) :
    phaseMat φ *ᵥ basisVec b =
      (if b = 1 then Complex.exp (φ * Complex.I) else 1) • basisVec b := by
  funext a
  fin_cases b <;> fin_cases a <;> simp [phaseMat, basisVec, mulVec, dotProduct]

lemma prodState_update_smul (B : Fin N → Fin 2 → ℂ) (t : Fin N) (s : ℂ) :
    prodState (Function.update B t (s • B t)) = s • prodState B := by
  ext y
  rw [prodState_apply, PiLp.smul_apply, prodState_apply, smul_eq_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase _ (fun ℓ => B ℓ (y ℓ)) (Finset.mem_univ t), Function.update_self,
    Finset.prod_congr rfl fun ℓ hℓ => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- A controlled phase on the wires `w` multiplies `|x⟩` by `e^{iφ}` when both wires are `1`. -/
lemma act_embed_ctrlPhase_ket (w : Fin 2 ↪ Fin N) (φ : ℝ) (x : Qubits N) :
    act (embed w (controlled (op1 (phaseMat φ)))) (ket x) =
      (if x (w 0) = 1 ∧ x (w 1) = 1 then Complex.exp (φ * Complex.I) else 1) • ket x := by
  set B : Fin N → Fin 2 → ℂ := fun ℓ => basisVec (x ℓ) with hB
  set s : ℂ := if x (w 0) = 1 ∧ x (w 1) = 1 then Complex.exp (φ * Complex.I) else 1 with hs
  have hBw : B ∘ w = ![B (w 0), B (w 1)] := by
    funext j
    fin_cases j <;> rfl
  have hu : act (controlled (op1 (phaseMat φ))) (prodState (B ∘ w)) =
      prodState ![B (w 0), s • B (w 1)] := by
    rw [hBw, act_controlled_op1_prodState]
    congr 2
    rw [phaseMat_mulVec_basisVec]
    by_cases h0 : x (w 0) = 1
    · by_cases h1 : x (w 1) = 1
      · simp [hs, h0, h1, hB]
      · simp [hs, h0, h1, hB]
    · simp [hs, h0, hB]
  have hext : Function.extend w ![B (w 0), s • B (w 1)] B =
      Function.update B (w 1) (s • B (w 1)) := by
    have hne : w 0 ≠ w 1 := fun h => absurd (w.injective h) (by decide)
    funext i
    by_cases h1 : i = w 1
    · subst h1
      rw [Function.update_self]
      exact w.injective.extend_apply _ B 1
    · rw [Function.update_of_ne h1]
      by_cases h0 : i = w 0
      · subst h0
        exact w.injective.extend_apply _ B 0
      · rw [Function.extend_apply']
        rintro ⟨j, hj⟩
        fin_cases j
        · exact h0 hj.symm
        · exact h1 hj.symm
  rw [ket_eq_prodState, act_embed_prodState w _ B _ hu, hext, prodState_update_smul]

/-- A controlled phase on two wires is a diagonal matrix. -/
lemma embed_ctrlPhase_eq (w : Fin 2 ↪ Fin N) (φ : ℝ) :
    embed w (controlled (op1 (phaseMat φ))) =
      diagonal fun x => if x (w 0) = 1 ∧ x (w 1) = 1 then Complex.exp (φ * Complex.I) else 1 :=
  op_ext_ket fun x => by rw [act_embed_ctrlPhase_ket, act_diagonal_ket]

/-- **dW Ex. 4 (b)–(c)**: `‖I − CP‖ = |e^{iφ} − 1|` on any register of two or more qubits. -/
lemma norm_one_sub_ctrlPhase (w : Fin 2 ↪ Fin N) (φ : ℝ) :
    ‖(1 : Op N) - embed w (controlled (op1 (phaseMat φ)))‖ =
      ‖Complex.exp (φ * Complex.I) - 1‖ := by
  rw [embed_ctrlPhase_eq, ← diagonal_one, diagonal_sub, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_) ?_
  · by_cases h : x (w 0) = 1 ∧ x (w 1) = 1
    · rw [ite_eq_left h, norm_sub_rev]
    · rw [ite_eq_right h, sub_self, norm_zero]
      exact norm_nonneg _
  · have h := norm_le_pi_norm (fun x : Qubits N =>
      (1 : ℂ) - if x (w 0) = 1 ∧ x (w 1) = 1 then Complex.exp (φ * Complex.I) else 1) fun _ => 1
    rw [ite_eq_left ⟨rfl, rfl⟩, norm_sub_rev] at h
    exact h

/-- **dW Ex. 4 (a)**: `|e^{iφ} − 1| = 2|sin(φ/2)| ≤ |φ|`. -/
lemma norm_exp_sub_one_le (φ : ℝ) : ‖Complex.exp (φ * Complex.I) - 1‖ ≤ |φ| := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  calc 2 * |Real.sin (φ / 2)| ≤ 2 * |φ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |φ| := by rw [abs_div, abs_two]; ring

end PerGate

/-- The controlled `R_{j+2}` of wire `t`'s pass as an operator. -/
lemma crInstr_eval {n : ℕ} (t : Fin n) (j : Fin (n - 1 - (t : ℕ))) :
    (crInstr t j).eval (fun _ g => g.mat) =
      embed (wire2 (ctrlWire t j) t (ctrlWire_ne t j))
        (controlled (op1 (phaseMat (2 * Real.pi / 2 ^ ((j : ℕ) + 2))))) :=
  rfl

/-- The same gate on the wires `f` of a larger register. -/
lemma crInstr_eval_mapWires {n N : ℕ} (f : Fin n ↪ Fin N) (t : Fin n)
    (j : Fin (n - 1 - (t : ℕ))) :
    (⟨(crInstr t j).gate, (crInstr t j).wires.trans f⟩ : Instr Gate N).eval (fun _ g => g.mat) =
      embed ((wire2 (ctrlWire t j) t (ctrlWire_ne t j)).trans f)
        (controlled (op1 (phaseMat (2 * Real.pi / 2 ^ ((j : ℕ) + 2))))) :=
  rfl

/-- **Block `aqft`, sentence 2; dW Ex. 4 (a)–(c).** -/
theorem perGate : PerGate := by
  intro n m i hi hk
  rcases mem_qftCircuit hi with ⟨t, rfl⟩ | ⟨t, j, rfl⟩ | ⟨j, rfl⟩
  · exact absurd (keep_hInstr m t) (by rw [hk]; decide)
  · rw [keep_crInstr, decide_eq_false_iff_not] at hk
    have hj := j.isLt
    refine ⟨j + 1, by omega, by omega, by omega, ctrlPhaseAngle_crInstr t j, ?_, ?_⟩
    · rw [crInstr_eval, norm_one_sub_ctrlPhase, two_pi_div_pow_succ]
    · refine (norm_exp_sub_one_le _).trans (le_of_eq ?_)
      exact abs_of_pos (by positivity)
  · exact absurd (keep_swapInstr m j) (by rw [hk]; decide)

/-! ## Deleting gates (dW Ex. 4 (d)–(e), through item HYBRID's LL Eq. (1.68)) -/

/-- LL Eq. (1.68) (item HYBRID) for two factors: `‖AB − A'B'‖ ≤ ‖B − B'‖ + ‖A − A'‖`. -/
lemma norm_mul_sub_mul_le {N : ℕ} {A A' B B' : Op N}
    (hA : A ∈ unitaryGroup (Qubits N) ℂ) (hA' : A' ∈ unitaryGroup (Qubits N) ℂ)
    (hB : B ∈ unitaryGroup (Qubits N) ℂ) (hB' : B' ∈ unitaryGroup (Qubits N) ℂ) :
    ‖A * B - A' * B'‖ ≤ ‖B - B'‖ + ‖A - A'‖ := by
  have h := HYBRID.eq168 (Qubits N) 2 (fun k => if k = 1 then B else A)
    (fun k => if k = 1 then B' else A') (fun k _ => by
      by_cases hk : k = 1
      · simp only [hk, ite_true]
        exact ⟨hB, hB'⟩
      · simp only [hk, ite_false]
        exact ⟨hA, hA'⟩)
  have hU : HYBRID.orderedProd (fun k => if k = 1 then B else A) 2 = A * B := by
    show (if (2 : ℕ) = 1 then B else A) * ((if (1 : ℕ) = 1 then B else A) * 1) = A * B
    simp
  have hV : HYBRID.orderedProd (fun k => if k = 1 then B' else A') 2 = A' * B' := by
    show (if (2 : ℕ) = 1 then B' else A') * ((if (1 : ℕ) = 1 then B' else A') * 1) = A' * B'
    simp
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hU, hV, hI, Finset.sum_pair (by decide)] at h
  simpa using h

lemma instr_eval_mem {N : ℕ} (i : Instr Gate N) :
    i.eval (fun _ g => g.mat) ∈ unitaryGroup (Qubits N) ℂ :=
  embed_mem_unitaryGroup _ (gate_mem_unitaryGroup _ _)

/-- Deleting the gates that `keep m` rejects changes a circuit by at most the sum of
`‖I − U_i‖` over the deleted gates `U_i`. -/
lemma norm_eval_filter_sub_le {N : ℕ} (m : ℕ) (C : Circuit Gate N) :
    ‖Circuit.eval (fun _ g => g.mat) (C.filter (keep m)) - Circuit.eval (fun _ g => g.mat) C‖ ≤
      (C.map fun i => if keep m i then 0 else ‖(1 : Op N) - i.eval (fun _ g => g.mat)‖).sum := by
  induction C with
  | nil => simp
  | cons i C ih =>
    have hf : Circuit.eval (fun _ g => g.mat) ((i :: C).filter (keep m)) =
        Circuit.eval (fun _ g => g.mat) (C.filter (keep m)) *
          (if keep m i then i.eval (fun _ g => g.mat) else 1) := by
      by_cases h : keep m i <;> simp [h]
    have hV : (if keep m i then i.eval (fun _ g => g.mat) else 1) ∈ unitaryGroup (Qubits N) ℂ := by
      split_ifs
      · exact instr_eval_mem i
      · exact one_mem _
    rw [hf, Circuit.eval_cons, List.map_cons, List.sum_cons]
    refine (norm_mul_sub_mul_le (Circuit.eval_mem_unitaryGroup _ gate_mem_unitaryGroup _)
      (Circuit.eval_mem_unitaryGroup _ gate_mem_unitaryGroup _) hV (instr_eval_mem i)).trans
      (add_le_add (le_of_eq ?_) ih)
    by_cases h : keep m i
    · simp [h]
    · simp [h]

/-! ## The sum over the deleted gates -/

lemma sum_flatMap_eq {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

/-- Wire `t`'s pass (with `M = n - 1 - t` controlled phases): the deleted phases add up to at most
`∑_{d=m}^{M} 2^{-d}`. -/
lemma sum_pass_le (m : ℕ) : ∀ M : ℕ,
    ∑ j ∈ Finset.range M, (if j + 1 < m then 0 else 1 / (2 : ℝ) ^ (j + 1)) ≤
      ∑ d ∈ Finset.Ico m (M + 1), 1 / (2 : ℝ) ^ d
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => by positivity
  | M + 1 => by
    rw [Finset.sum_range_succ]
    by_cases h : M + 1 < m
    · rw [ite_eq_left h, add_zero]
      refine (sum_pass_le m M).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (by omega)) fun _ _ _ => by positivity)
    · rw [ite_eq_right h, Finset.sum_Ico_succ_top (by omega)]
      exact add_le_add (sum_pass_le m M) le_rfl

/-- `∑_{u<n} ∑_{d=m}^{u} 2^{-d} = ∑_{d=m}^{n-1} (n − d) 2^{-d}`. -/
lemma sum_triangle (m : ℕ) : ∀ n : ℕ,
    ∑ u ∈ Finset.range n, ∑ d ∈ Finset.Ico m (u + 1), 1 / (2 : ℝ) ^ d =
      ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_triangle m n]
    have hsplit : ∑ d ∈ Finset.Ico m (n + 1), (((n + 1 : ℕ) : ℝ) - d) / 2 ^ d =
        ∑ d ∈ Finset.Ico m (n + 1), ((n : ℝ) - d) / 2 ^ d +
          ∑ d ∈ Finset.Ico m (n + 1), 1 / (2 : ℝ) ^ d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast
      ring
    rw [hsplit]
    congr 1
    by_cases h : m ≤ n
    · rw [Finset.sum_Ico_succ_top h, sub_self, zero_div, add_zero]
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega)]

/-- `∑_{d=m}^{n-1} (n − d) 2^{-d} ≤ 2n 2^{-m}`. -/
lemma sum_le_two_mul (m n : ℕ) :
    ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d ≤ 2 * n / 2 ^ m := by
  calc ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d
      ≤ ∑ d ∈ Finset.Ico m n, (n : ℝ) * (1 / 2) ^ d := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [_root_.one_div_pow, mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
          (by positivity)
    _ = n * ((1 / 2) ^ m * ∑ k ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ k) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        congr 1
        rw [Finset.mul_sum]
        simp_rw [pow_add]
    _ ≤ n * ((1 / 2) ^ m * 2) := by
        gcongr
        exact sum_geometric_two_le _
    _ = 2 * n / 2 ^ m := by
        rw [_root_.one_div_pow]
        ring

/-- The deleted gates of item QFT's circuit, placed on the wires `f` of an `N`-qubit register,
add up to at most `π ∑_{d=m}^{n-1} (n − d) 2^{-d}`. -/
lemma sum_deleted_le {n N : ℕ} (f : Fin n ↪ Fin N) (m : ℕ) :
    (((qftCircuit n).mapWires f).map fun i =>
        if keep m i then 0 else ‖(1 : Op N) - i.eval (fun _ g => g.mat)‖).sum ≤
      Real.pi * ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d := by
  have hrev : (((reversal n).mapWires f).map fun i =>
      if keep m i then 0 else ‖(1 : Op N) - i.eval (fun _ g => g.mat)‖).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    simp only [Circuit.mapWires, reversal, List.map_map, List.mem_map, List.mem_finRange,
      true_and, Function.comp_apply] at hx
    obtain ⟨j, rfl⟩ := hx
    rfl
  have hpass : ∀ t : Fin n, (((pass t).mapWires f).map fun i =>
      if keep m i then 0 else ‖(1 : Op N) - i.eval (fun _ g => g.mat)‖).sum ≤
        Real.pi * ∑ d ∈ Finset.Ico m (n - t), 1 / (2 : ℝ) ^ d := by
    intro t
    have hcr : ∀ j : Fin (n - 1 - (t : ℕ)),
        (if keep m (⟨(crInstr t j).gate, (crInstr t j).wires.trans f⟩ : Instr Gate N) then 0
          else ‖(1 : Op N) - (⟨(crInstr t j).gate, (crInstr t j).wires.trans f⟩ :
            Instr Gate N).eval (fun _ g => g.mat)‖) ≤
        Real.pi * (if (j : ℕ) + 1 < m then 0 else 1 / (2 : ℝ) ^ ((j : ℕ) + 1)) := by
      intro j
      have hk : keep m (⟨(crInstr t j).gate, (crInstr t j).wires.trans f⟩ : Instr Gate N) =
          decide ((j : ℕ) + 1 < m) := keep_crInstr m t j
      rw [hk]
      by_cases h : (j : ℕ) + 1 < m
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        rw [crInstr_eval_mapWires, norm_one_sub_ctrlPhase]
        refine (norm_exp_sub_one_le _).trans (le_of_eq ?_)
        rw [abs_of_pos (by positivity), two_pi_div_pow_succ]
        ring
    unfold QFT.pass
    simp only [Circuit.mapWires, List.map_cons, List.map_map, List.sum_cons]
    rw [show (if keep m (⟨(hInstr t).gate, (hInstr t).wires.trans f⟩ : Instr Gate N) then (0 : ℝ)
        else ‖(1 : Op N) - (⟨(hInstr t).gate, (hInstr t).wires.trans f⟩ : Instr Gate N).eval
          (fun _ g => g.mat)‖) = 0 from rfl, zero_add, ← Fin.sum_univ_def]
    calc ∑ j : Fin (n - 1 - (t : ℕ)), _ ≤
          ∑ j : Fin (n - 1 - (t : ℕ)),
            Real.pi * (if (j : ℕ) + 1 < m then 0 else 1 / (2 : ℝ) ^ ((j : ℕ) + 1)) :=
          Finset.sum_le_sum fun j _ => hcr j
      _ = Real.pi * ∑ j ∈ Finset.range (n - 1 - (t : ℕ)),
            (if j + 1 < m then 0 else 1 / (2 : ℝ) ^ (j + 1)) := by
          rw [← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun j => if j + 1 < m then 0 else 1 / (2 : ℝ) ^ (j + 1))]
      _ ≤ Real.pi * ∑ d ∈ Finset.Ico m (n - t), 1 / (2 : ℝ) ^ d := by
          gcongr
          rw [show n - (t : ℕ) = n - 1 - t + 1 by omega]
          exact sum_pass_le m _
  rw [qftCircuit, passes, Circuit.mapWires, List.map_append, List.map_flatMap, List.map_append,
    List.sum_append]
  change ((List.flatMap (fun t => (pass t).mapWires f) (List.finRange n)).map _).sum +
    (((reversal n).mapWires f).map _).sum ≤ _
  rw [hrev, add_zero, sum_flatMap_eq, ← Fin.sum_univ_def]
  calc ∑ t : Fin n, _ ≤ ∑ t : Fin n, Real.pi * ∑ d ∈ Finset.Ico m (n - t), 1 / (2 : ℝ) ^ d :=
        Finset.sum_le_sum fun t _ => hpass t
    _ = Real.pi * ∑ u ∈ Finset.range n, ∑ d ∈ Finset.Ico m (u + 1), 1 / (2 : ℝ) ^ d := by
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun t => ∑ d ∈ Finset.Ico m (n - t), 1 / (2 : ℝ) ^ d) n,
          ← Finset.sum_range_reflect (fun u => ∑ d ∈ Finset.Ico m (u + 1), 1 / (2 : ℝ) ^ d) n]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        rw [show n - 1 - t + 1 = n - t by omega]
    _ = Real.pi * ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d := by rw [sum_triangle]

lemma mapWires_filter {n N : ℕ} (f : Fin n ↪ Fin N) (m : ℕ) (C : Circuit Gate n) :
    Circuit.mapWires f (C.filter (keep m)) = (C.mapWires f).filter (keep m) := by
  simp only [Circuit.mapWires]
  rw [List.filter_map]
  rfl

lemma mapWires_refl {n : ℕ} (C : Circuit Gate n) :
    C.mapWires (Function.Embedding.refl (Fin n)) = C := by
  simp only [Circuit.mapWires, Function.Embedding.trans_refl]
  exact List.map_id' C

/-- **Block `aqft`, sentence 3; library family target (reference system).** -/
theorem totalError : TotalError := by
  intro n m
  have href : ∀ (N : ℕ) (f : Fin n ↪ Fin N),
      ‖Circuit.eval (fun _ g => g.mat) ((aqftCircuit n m).mapWires f) -
          Circuit.eval (fun _ g => g.mat) ((qftCircuit n).mapWires f)‖ ≤
        Real.pi * ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d := by
    intro N f
    rw [aqftCircuit, mapWires_filter]
    exact (norm_eval_filter_sub_le m _).trans (sum_deleted_le f m)
  refine ⟨?_, ?_, href⟩
  · have h := href n (Function.Embedding.refl (Fin n))
    rwa [mapWires_refl, mapWires_refl, eval_qftCircuit] at h
  · calc Real.pi * ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d ≤ Real.pi * (2 * n / 2 ^ m) :=
          mul_le_mul_of_nonneg_left (sum_le_two_mul m n) Real.pi_pos.le
      _ = 2 * Real.pi * n / 2 ^ m := by ring

/-! ## The cost -/

/-- `logb 2 π ≤ 2`. -/
lemma logb_pi_le : Real.logb 2 Real.pi ≤ 2 := by
  calc Real.logb 2 Real.pi ≤ Real.logb 2 4 :=
        Real.logb_le_logb_of_le one_lt_two Real.pi_pos Real.pi_le_four
    _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]

/-- **Block `aqft`, sentence 3 ("so"); CW §1; dW §4.5.** With `C = 6`. -/
theorem cost : Cost := by
  refine ⟨6, fun n hn ε hε hε1 => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.logb 2 (2 * n / ε) with hL
  have h2n : 2 ≤ 2 * (n : ℝ) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos h2n
  set x := 2 * Real.pi * n / ε with hx
  have hxpos : 0 < x := by positivity
  have hxeq : x = Real.pi * (2 * n / ε) := by
    rw [hx]
    ring
  have hx1 : 1 ≤ x := by
    rw [hxeq]
    nlinarith [Real.pi_gt_three]
  have hlx0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two hx1
  set m := ⌈Real.logb 2 x⌉₊ with hm
  have hm1 : (m : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one hlx0
  have hpow : x ≤ 2 ^ m := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hxpos).symm
      _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = 2 ^ m := Real.rpow_natCast 2 m
  have hlogx : Real.logb 2 x ≤ L + 2 := by
    rw [hxeq, Real.logb_mul Real.pi_pos.ne' (by positivity)]
    linarith [logb_pi_le]
  have hmL : (m : ℝ) ≤ 4 * L := by linarith
  have hsize : (Circuit.size (aqftCircuit n m) : ℝ) ≤ n * (m + 2) := by
    have h1 := keptPhases_le n m
    have h2 : n / 2 ≤ n := Nat.div_le_self n 2
    have h3 : n * (m - 1) ≤ n * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h : Circuit.size (aqftCircuit n m) ≤ n * (m + 2) := by
      rw [size_aqft]
      nlinarith
    exact_mod_cast h
  refine ⟨m, by linarith, ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := totalError n m
    refine (h1.trans h2).trans ?_
    calc 2 * Real.pi * n / 2 ^ m ≤ 2 * Real.pi * n / x :=
          div_le_div_of_nonneg_left (by positivity) hxpos hpow
      _ = ε := by
          rw [hx]
          field_simp
  · calc (Circuit.size (aqftCircuit n m) : ℝ) ≤ n * (m + 2) := hsize
      _ ≤ n * (4 * L + 2) := by gcongr
      _ ≤ 6 * n * L := by nlinarith

end

end QCertBench.AQFT
