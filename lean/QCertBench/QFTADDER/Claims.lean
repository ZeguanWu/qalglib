import QCertBench.QFTADDER.Basic

/-!
# QFTADDER: the six claims

* `qftConvention`: item QFT's trace of the passes (`act_passes_ket`) in Draper's notation, and the
  passes as `F_{2^n}` followed by the reversal of the wires (QFT's `eval_qftCircuit`; the reversal
  is an involution).
* `transformAddition`: `act_addStage` and `exp_binFrac_add`.
* `adder`: the QFT on `a` gives `|b⟩ ⊗ ⨂_t |φ_{n-t}(a)⟩`, the rotations give the phases of
  `s = (a + b) mod 2^n`, which is §3's circuit applied to `|s⟩`, and the inverse circuit returns
  `|s⟩`.
* `commuting`: every rotation is diagonal in the computational basis (its matrix
  `diag(1, 1, 1, e(1/2^k))` is, and so is a gate on some wires made from it), and diagonal matrices
  commute; a circuit of diagonal gates is the diagonal matrix of the products of their entries,
  which do not depend on the order.
* `gates`, `counts`: from the lists, with item QFT's counts of its circuit.
-/

namespace QCertBench.QFTADDER

open QCertBench.CIRCUIT QCertBench.QFT Matrix

noncomputable section

variable {n : ℕ}

/-! ## `QFTConvention` -/

lemma act_passes_ket_phiState (a : Qubits n) :
    act (Circuit.eval (fun _ g => Gate.mat g) (passes n)) (ket a) = phiState n (toNat a) := by
  rw [act_passes_ket, phiState]
  congr 1
  funext t
  exact qubitPhase_congr (exp_toNat_div a (Nat.sub_le _ _)).symm

theorem qftConvention : QFTConvention := by
  intro n
  refine ⟨act_passes_ket_phiState, fun a => ?_⟩
  rw [← eval_qftCircuit, qftCircuit, Circuit.eval_append, act_mul_apply, act_passes_ket,
    act_reversal_prodState, act_reversal_prodState]
  congr 1
  funext t
  simp

/-! ## `TransformAddition` -/

theorem transformAddition : TransformAddition := by
  intro n b a
  simp only [phiState]
  rw [act_addStage]
  congr 2
  funext t
  apply qubitPhase_congr
  have hm : n - (t : ℕ) ≤ n := Nat.sub_le _ _
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_toNat_div a hm, ← Complex.exp_add,
    ← mul_add, ← Complex.ofReal_add, exp_binFrac_add a b hm]

/-! ## `Adder` -/

theorem adder : Adder := by
  intro n b a
  obtain ⟨s, -, hs⟩ := toNat_bijOn.surjOn
    (show (toNat a + toNat b) % 2 ^ n ∈ Set.Iio (2 ^ n) from Nat.mod_lt _ (by positivity))
  refine ⟨s, hs, ?_⟩
  have hphase : (prodState fun t : Fin n =>
      qubitPhase (binFrac a (n - (t : ℕ)) + binFrac b (n - (t : ℕ)))) =
      act (Circuit.eval (fun _ g => Gate.mat g) (passes n)) (ket s) := by
    rw [act_passes_ket]
    congr 1
    funext t
    apply qubitPhase_congr
    have hm : n - (t : ℕ) ≤ n := Nat.sub_le _ _
    rw [exp_binFrac_add a b hm, ← hs, exp_toNat_div s hm]
  rw [qftAdder, Circuit.eval_append, Circuit.eval_append, act_mul_apply, act_mul_apply,
    ← tensor_ket, qftStage, act_mapWires_natAdd, act_passes_ket, act_addStage, hphase, iqftStage,
    act_mapWires_natAdd, act_inverse_passes, tensor_ket]

/-! ## `Commuting` -/

lemma isDiag_proj {m : ℕ} (x : Qubits m) : (proj x).IsDiag := by
  intro i j hij
  rw [proj, Matrix.single_apply]
  exact ite_eq_right fun h => hij (h.1.symm.trans h.2)

lemma isDiag_op1_phaseMat (φ : ℝ) : (op1 (phaseMat φ)).IsDiag := by
  intro x y hxy
  have h0 : x 0 ≠ y 0 := fun h => hxy (by rw [qubits1_eq x, qubits1_eq y, h])
  show phaseMat φ (x 0) (y 0) = 0
  generalize x 0 = p at h0
  generalize y 0 = q at h0
  fin_cases p <;> fin_cases q <;> simp_all [phaseMat]

/-- Draper's `R_k = diag(1, 1, 1, e(1/2^k))` is diagonal. -/
lemma isDiag_controlled_phase (φ : ℝ) : (controlled (op1 (phaseMat φ))).IsDiag := by
  rw [controlled_eq, reindex_apply]
  exact ((((isDiag_proj _).kronecker isDiag_one).add
    ((isDiag_proj _).kronecker (isDiag_op1_phaseMat φ))).submatrix
      (Fin.appendEquiv 1 1).symm.injective)

/-- A diagonal gate on some wires of a register is diagonal. -/
lemma isDiag_embed {k : ℕ} (w : Fin k ↪ Fin n) {U : Op k} (hU : U.IsDiag) :
    (embed w U).IsDiag := by
  intro x y hxy
  rw [embed_apply]
  split_ifs with h
  · exact hU fun h' => hxy (eq_of_agree_of_comp_eq h h')
  · rfl

lemma mem_addStage {i : Instr Gate (n + n)} (hi : i ∈ addStage n) :
    ∃ t j, i = addInstr t j := by
  simp only [addStage, addPass, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map] at hi
  obtain ⟨t, j, rfl⟩ := hi
  exact ⟨t, j, rfl⟩

lemma isDiag_addStage {i : Instr Gate (n + n)} (hi : i ∈ addStage n) :
    (i.eval (fun _ g => Gate.mat g)).IsDiag := by
  obtain ⟨t, j, rfl⟩ := mem_addStage hi
  exact isDiag_embed _ (isDiag_controlled_phase _)

lemma comm_of_isDiag {m : ℕ} {A B : Op m} (hA : A.IsDiag) (hB : B.IsDiag) : A * B = B * A := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

/-- A circuit of diagonal gates is the diagonal matrix of the products of their diagonal
entries. -/
lemma eval_eq_diagonal {m : ℕ} (C : Circuit Gate m)
    (hC : ∀ i ∈ C, (i.eval (fun _ g => Gate.mat g)).IsDiag) :
    Circuit.eval (fun _ g => Gate.mat g) C =
      diagonal fun x => (C.map fun i => i.eval (fun _ g => Gate.mat g) x x).prod := by
  induction C with
  | nil => simp
  | cons i C ih =>
    rw [Circuit.eval_cons, ih fun i' hi' => hC i' (List.mem_cons_of_mem _ hi'),
      ← (hC i List.mem_cons_self).diagonal_diag, diagonal_mul_diagonal]
    congr 1
    funext x
    simp [mul_comm]

theorem commuting : Commuting := by
  intro n
  refine ⟨fun i hi i' hi' => comm_of_isDiag (isDiag_addStage hi) (isDiag_addStage hi'),
    fun C hC => ?_⟩
  rw [eval_eq_diagonal C fun i hi => isDiag_addStage (hC.subset hi),
    eval_eq_diagonal (addStage n) fun i hi => isDiag_addStage hi]
  congr 1
  funext x
  exact (hC.map _).prod_eq

/-! ## `Gates` -/

lemma mem_passes {i : Instr Gate n} (hi : i ∈ passes n) :
    (∃ t, i = hInstr t) ∨ ∃ t j, i = crInstr t j := by
  simp only [passes, QFT.pass, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.mem_map] at hi
  rcases hi with ⟨t, rfl | ⟨j, rfl⟩⟩
  · exact Or.inl ⟨t, rfl⟩
  · exact Or.inr ⟨t, j, rfl⟩

lemma gates_addStage (i : Instr Gate (n + n)) (hi : i ∈ addStage n) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧ ctrlPhaseAngle i.gate = some (2 * Real.pi / 2 ^ s) := by
  obtain ⟨t, j, rfl⟩ := mem_addStage hi
  exact ⟨(j : ℕ) + 1, by omega, by have := j.isLt; omega, rfl⟩

theorem gates : Gates := by
  intro n
  refine ⟨gates_addStage, fun i hi => ?_⟩
  simp only [qftAdder, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · simp only [qftStage, Circuit.mapWires, List.mem_map] at hi
    obtain ⟨i', hi', rfl⟩ := hi
    rcases mem_passes hi' with ⟨t, rfl⟩ | ⟨t, j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(j : ℕ) + 2, by omega, by have := j.isLt; have := t.isLt; omega, Or.inl rfl⟩
  · obtain ⟨s, h1, h2, h3⟩ := gates_addStage i hi
    exact Or.inr ⟨s, h1, h2, Or.inl h3⟩
  · simp only [iqftStage, Circuit.mapWires, Circuit.inverse, List.mem_map, List.mem_reverse] at hi
    obtain ⟨i', ⟨i'', hi'', rfl⟩, rfl⟩ := hi
    rcases mem_passes hi'' with ⟨t, rfl⟩ | ⟨t, j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(j : ℕ) + 2, by omega, by have := j.isLt; have := t.isLt; omega, Or.inr rfl⟩

/-! ## `Counts` -/

lemma tri (n : ℕ) : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by
  rcases n with _ | n
  · rfl
  · rw [Nat.add_sub_cancel,
      show (n + 1) * (n + 1 + 1) = (n + 1) * n + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    exact add_comm _ _

lemma count_mapWires {m k : ℕ} (p : ∀ k, Gate k → Bool) (f : Fin m ↪ Fin k)
    (C : Circuit Gate m) : Circuit.count p (Circuit.mapWires f C) = Circuit.count p C := by
  simp [Circuit.count, Circuit.mapWires, List.countP_map, Function.comp_def]

lemma size_mapWires {m k : ℕ} (f : Fin m ↪ Fin k) (C : Circuit Gate m) :
    Circuit.size (Circuit.mapWires f C) = Circuit.size C := by
  simp [Circuit.size, Circuit.mapWires]

lemma count_inverse {m : ℕ} (p : ∀ k, Gate k → Bool)
    (hp : ∀ k (g : Gate k), p k g.adjoint = p k g) (C : Circuit Gate m) :
    Circuit.count p (Circuit.inverse (fun _ g => g.adjoint) C) = Circuit.count p C := by
  simp only [Circuit.count, Circuit.inverse, List.countP_reverse, List.countP_map]
  congr 1
  funext i
  exact hp _ _

lemma size_inverse {m : ℕ} (C : Circuit Gate m) :
    Circuit.size (Circuit.inverse (fun _ g => g.adjoint) C) = Circuit.size C := by
  simp [Circuit.size, Circuit.inverse]

/-- §3's circuit: `n` Hadamards and `n(n - 1)/2` conditional rotations, `n(n + 1)/2` gates
(Draper §4: "`½ n(n + 1)` operations"). -/
lemma counts_passes (n : ℕ) :
    Circuit.count (fun _ g => isH g) (passes n) = n ∧
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (passes n) = n * (n - 1) / 2 ∧
    Circuit.size (passes n) = n * (n + 1) / 2 := by
  obtain ⟨cH, cP, -, cS⟩ := counts_qftCircuit (n := n)
  have hsplit : ∀ p : ∀ k, Gate k → Bool,
      Circuit.count p (qftCircuit n) = Circuit.count p (passes n) + Circuit.count p (reversal n) :=
    fun p => by simp [Circuit.count, qftCircuit, List.countP_append]
  have hrH : Circuit.count (fun _ g => isH g) (reversal n) = 0 := by
    simp [Circuit.count, reversal, List.countP_map, Function.comp_def, swapInstr, isH]
  have hrP : Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (reversal n) = 0 := by
    simp [Circuit.count, reversal, List.countP_map, Function.comp_def, swapInstr, ctrlPhaseAngle]
  have hsize : Circuit.size (qftCircuit n) = Circuit.size (passes n) + n / 2 := by
    simp [Circuit.size, qftCircuit, reversal]
  refine ⟨?_, ?_, ?_⟩
  · have := hsplit fun _ g => isH g
    omega
  · have := hsplit fun _ g => (ctrlPhaseAngle g).isSome
    omega
  · rw [← tri]
    omega

/-- §5's diagram: `n + (n - 1) + ⋯ + 1` conditional rotations. -/
lemma size_addStage (n : ℕ) : Circuit.size (addStage n) = n * (n + 1) / 2 := by
  simp only [Circuit.size, addStage, addPass, List.length_flatMap, List.length_map,
    List.length_finRange]
  have h : ∀ t : Fin n, n - (t : ℕ) = (n - 1 - (t : ℕ)) + 1 := fun t => by
    have := t.isLt
    omega
  simp_rw [h]
  rw [List.sum_map_add, ← tri, sum_finRange_sub n]
  simp [add_comm]

lemma count_addStage (n : ℕ) :
    Circuit.count (fun _ g => isH g) (addStage n) = 0 ∧
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (addStage n) = n * (n + 1) / 2 := by
  constructor
  · simp [Circuit.count, addStage, addPass, List.countP_flatMap, List.countP_map,
      Function.comp_def, addInstr, isH]
  · rw [← size_addStage]
    simp only [Circuit.count, Circuit.size]
    rw [List.countP_eq_length]
    intro i hi
    obtain ⟨s, -, -, h⟩ := gates_addStage i hi
    simp [h]

theorem counts : Counts := by
  intro n
  obtain ⟨cH, cP, cS⟩ := counts_passes n
  obtain ⟨aH, aP⟩ := count_addStage n
  have hH : ∀ k (g : Gate k), isH g.adjoint = isH g := fun _ g => isH_adjoint g
  have hP : ∀ k (g : Gate k), (ctrlPhaseAngle g.adjoint).isSome = (ctrlPhaseAngle g).isSome :=
    fun _ g => by rw [ctrlPhaseAngle_adjoint, Option.isSome_map]
  have hsplit : ∀ p : ∀ k, Gate k → Bool, Circuit.count p (qftAdder n) =
      Circuit.count p (qftStage n) + Circuit.count p (addStage n) + Circuit.count p (iqftStage n) :=
    fun p => by simp [Circuit.count, qftAdder, List.countP_append, add_assoc]
  have hsize : Circuit.size (qftAdder n) =
      Circuit.size (qftStage n) + Circuit.size (addStage n) + Circuit.size (iqftStage n) := by
    simp [Circuit.size, qftAdder, add_assoc]
  have hq : Circuit.size (qftStage n) = n * (n + 1) / 2 := by
    rw [qftStage, size_mapWires, cS]
  have hi : Circuit.size (iqftStage n) = n * (n + 1) / 2 := by
    rw [iqftStage, size_mapWires, size_inverse, cS]
  have heven : n * (n - 1) / 2 * 2 = n * (n - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  refine ⟨hq, size_addStage n, hi, ?_, ?_, ?_⟩
  · rw [hsplit, qftStage, iqftStage, count_mapWires, count_mapWires, count_inverse _ hH, cH, aH]
    omega
  · rw [hsplit, qftStage, iqftStage, count_mapWires, count_mapWires, count_inverse _ hP, cP, aP]
    generalize n * (n - 1) / 2 = P at *
    generalize n * (n + 1) / 2 = Q at *
    omega
  · rw [hsize, hq, hi, size_addStage]
    generalize n * (n + 1) / 2 = Q
    omega

end

end QCertBench.QFTADDER
