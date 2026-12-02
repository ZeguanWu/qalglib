import QCertBench.PAULI.Main

/-!
# PAULI: sanity checks

Not part of the proof. They show that the definitions are the objects of AG04's table on p. 2, that the
hypotheses of the statement hold for every `n`, `n = 0` included, and that the printed forms without a
global phase (issues PAULI-2, PAULI-3) are false.
-/

namespace QCertBench.PAULI

open Matrix QCertBench.CIRCUIT

noncomputable section

/-! ## The definitions at `n = 1` and `n = 0` -/

lemma pauliString_one (p : Fin 4) : pauliString ![p] = op1 (pauliMat p) :=
  pauliString_single p

/-- At `n = 0` the only Pauli string is the `1 × 1` identity. -/
lemma pauliString_zero (s : PauliIndex 0) : pauliString s = 1 := by
  ext x y
  obtain rfl : x = y := Subsingleton.elim _ _
  simp [pauliString]

/-- `|0ⁿ⟩` is a state at every `n`, `n = 0` included, so `StabilizerTheorem` applies to it. -/
lemma norm_ketZero (n : ℕ) : ‖ketZero n‖ = 1 :=
  norm_ket _

/-- The labels are `4ⁿ` in number, `4⁰ = 1` at `n = 0`. -/
lemma card_pauliIndex_zero : Fintype.card (PauliIndex 0) = 1 := by
  simp

/-- `|𝒫₀| = 4`: the phases. -/
lemma card_pauliGroup_zero : Nat.card (pauliGroup 0) = 4 := by
  rw [card_pauliGroup]
  norm_num

/-! ## AG04's table, p. 2: the states the Pauli matrices stabilize -/

/-- `Z` stabilizes `|0⟩`. -/
lemma act_Z_ket0 : act (pauliString ![3]) (ket ![0]) = ket ![0] := by
  rw [pauliString_one, act_op1_ket]
  simp [pauliMat, pauliZMat]

/-- `-Z` stabilizes `|1⟩`: `Z|1⟩ = -|1⟩`. -/
lemma act_Z_ket1 : act (pauliString ![3]) (ket ![1]) = -ket ![1] := by
  rw [pauliString_one, act_op1_ket]
  simp [pauliMat, pauliZMat]

/-- `X` stabilizes `|0⟩ + |1⟩`. -/
lemma act_X_plus :
    act (pauliString ![1]) (ket ![0] + ket ![1]) = ket ![0] + ket ![1] := by
  rw [map_add, pauliString_one, act_op1_ket, act_op1_ket]
  simp [pauliMat, pauliXMat, add_comm]

/-- `Y` stabilizes `|0⟩ + i|1⟩`. -/
lemma act_Y_plus :
    act (pauliString ![2]) (ket ![0] + Complex.I • ket ![1]) = ket ![0] + Complex.I • ket ![1] := by
  rw [map_add, map_smul, pauliString_one, act_op1_ket, act_op1_ket]
  simp [pauliMat, pauliYMat, smul_smul, add_comm]

/-! ## The wire order -/

/-- `Z ⊗ I` on two qubits has entry `(00, 00)` equal to `1` and `(10, 10)` equal to `-1`: wire `0`
is the first tensor factor. -/
lemma pauliString_ZI :
    pauliString ![3, 0] ![0, 0] ![0, 0] = 1 ∧ pauliString ![3, 0] ![1, 0] ![1, 0] = -1 := by
  simp [pauliString, Fin.prod_univ_two, pauliMat, pauliZMat]

/-! ## The hypotheses hold for every `n` -/

/-- `GroupDeterminesState`'s hypotheses hold for every `n`: `S(|0ⁿ⟩)`. -/
lemma group_exists (n : ℕ) : ∃ G : Subgroup (UOp n), G ≤ pauliGroup n ∧
    (∀ U ∈ G, (U : Op n) ≠ -1) ∧ Nat.card G = 2 ^ n :=
  ⟨pauliStabilizer (ketZero n), pauliStabilizer_le _, stab_neg (norm_ketZero n),
    (measRun_card MeasRun.init).2⟩

/-- `GeneratorsDetermineState`'s hypotheses hold for every `n`. -/
lemma generators_exist (n : ℕ) : ∃ g : Fin n → UOp n, (∀ i, g i ∈ pauliGroup n) ∧
    (∀ i j, g i * g j = g j * g i) ∧ IsIndependent g ∧
    ∀ U ∈ Subgroup.closure (Set.range g), (U : Op n) ≠ -1 := by
  have h : IsCliffordState (ketZero n) :=
    ⟨[], 1, by simp, by simp [cliffordOp, act_one_apply]⟩
  obtain ⟨g, hg, hc, hi, hf⟩ := exists_generators_of_clifford h
  refine ⟨g, hg, hc, hi, fun U hU => ?_⟩
  exact stab_neg (norm_ketZero n) U (mem_pauliStabilizer.2
    ⟨(Subgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hg i) hU, fixed_closure hf U hU⟩)

/-- **`n = 0`.** Every state is a phase times `|0⁰⟩`, and it is stabilized by exactly `2⁰ = 1` Pauli
operator. -/
lemma stabilizer_zero (ψ : State 0) (hψ : ‖ψ‖ = 1) : Nat.card (pauliStabilizer ψ) = 2 ^ 0 := by
  have hψ' : ψ = ψ (fun _ => 0) • ketZero 0 := by
    ext x
    obtain rfl : x = fun _ => 0 := Subsingleton.elim _ _
    simp [ketZero, ket_apply]
  have hact : act (cliffordOp ([] : Circuit CliffordGate 0)) (ketZero 0) = ketZero 0 := by
    rw [show cliffordOp ([] : Circuit CliffordGate 0) = 1 from rfl, act_one_apply]
  have hC : IsCliffordState ψ :=
    ⟨[], eqUpToPhase_of_smul hψ (by rw [hact]; exact norm_ketZero 0)
      (c := ψ (fun _ => 0)) (by rw [hact]; exact hψ')⟩
  exact ((stabilizerTheorem 0 ψ hψ).out 1 3).1 hC

/-! ## A state that is not a stabilizer state, at `n = 1` -/

/-- `(3/5)|0⟩ + (4/5)|1⟩`. -/
def exState : State 1 := ((3 / 5 : ℝ) : ℂ) • ket ![0] + ((4 / 5 : ℝ) : ℂ) • ket ![1]

lemma exState_zero : exState ![0] = ((3 / 5 : ℝ) : ℂ) := by
  simp [exState, ket_apply]

lemma exState_one : exState ![1] = ((4 / 5 : ℝ) : ℂ) := by
  simp [exState, ket_apply]

lemma exState_norm : ‖exState‖ = 1 := by
  have h : ‖exState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← (qubit1Equiv).sum_comp, Fin.sum_univ_two, qubit1Equiv_apply,
      qubit1Equiv_apply, exState_zero, exState_one, Complex.norm_real, Complex.norm_real]
    norm_num
  have h0 := norm_nonneg exState
  nlinarith [sq_nonneg (‖exState‖ - 1), sq_nonneg (‖exState‖ + 1)]

lemma act_op1_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : State 1) (a : Fin 2) :
    act (op1 A) φ ![a] = A a 0 * φ ![0] + A a 1 * φ ![1] := by
  rw [act_apply, ← (qubit1Equiv).sum_comp, Fin.sum_univ_two, qubit1Equiv_apply, qubit1Equiv_apply]
  rfl

/-- Only `I` stabilizes this state, so it has `1 ≠ 2¹` Pauli stabilizers. -/
lemma exState_stabilizer (U : UOp 1) (hU : U ∈ pauliStabilizer exState) : U = 1 := by
  obtain ⟨b, s, hs⟩ := stab_phase exState_norm hU
  have hfix := stab_fixed exState U hU
  rw [hs, act_smul_apply] at hfix
  have hsv : s = ![s 0] := by
    funext i
    fin_cases i
    rfl
  rw [hsv, pauliString_single] at hfix
  generalize s 0 = p at hfix hsv
  have h0 := congrArg (fun v : State 1 => v ![0]) hfix
  have h1 := congrArg (fun v : State 1 => v ![1]) hfix
  simp only [PiLp.smul_apply, smul_eq_mul, act_op1_apply, exState_zero, exState_one] at h0 h1
  have hc : ((-1 : ℂ) ^ (b : ℕ)) = 1 ∨ ((-1 : ℂ) ^ (b : ℕ)) = -1 := by
    rcases neg_one_pow_eq_or ℂ (b : ℕ) with h | h <;> simp [h]
  have hp4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases hp4 p with rfl | rfl | rfl | rfl <;> rcases hc with hc | hc <;> rw [hc] at h0 h1
  · apply uOp_ext
    rw [hs, hc, hsv]
    simp [pauliString_single, pauliMat, op1_one]
  · exfalso
    have hre := congrArg Complex.re h0
    norm_num [pauliMat, pauliXMat] at hre
  · exfalso
    have hre := congrArg Complex.re h0
    norm_num [pauliMat, pauliXMat] at hre
  · exfalso
    have hre := congrArg Complex.re h0
    norm_num [pauliMat, pauliXMat] at hre
  · exfalso
    have hre := congrArg Complex.re h0
    norm_num [pauliMat, pauliYMat] at hre
  · exfalso
    have hre := congrArg Complex.re h0
    norm_num [pauliMat, pauliYMat] at hre
  · exfalso
    have hre := congrArg Complex.re h1
    norm_num [pauliMat, pauliZMat] at hre
  · exfalso
    have hre := congrArg Complex.re h0
    norm_num [pauliMat, pauliZMat] at hre

/-- The conditions of `StabilizerTheorem` can fail: `(3/5)|0⟩ + (4/5)|1⟩` is no Clifford state. -/
theorem not_isCliffordState_example : ¬ IsCliffordState exState := by
  intro hC
  have hcard := ((stabilizerTheorem 1 exState exState_norm).out 1 3).1 hC
  have hsub : Subsingleton (pauliStabilizer exState) :=
    ⟨fun U V => Subtype.ext ((exState_stabilizer _ U.2).trans (exState_stabilizer _ V.2).symm)⟩
  have h1 : Nat.card (pauliStabilizer exState) = 1 := Nat.card_unique
  rw [h1] at hcard
  norm_num at hcard

/-! ## PAULI-2: the normalizer is not generated by the gates alone -/

/-- On one qubit, a circuit's determinant is a fourth root of `1`. -/
lemma det_pow_four_circuit (C : Circuit CliffordGate 1) : (cliffordOp C).det ^ 4 = 1 := by
  induction C with
  | nil => simp [cliffordOp]
  | cons i C ih =>
    have h : cliffordOp (i :: C) = cliffordOp C * i.eval cliffordMat := rfl
    rw [h, Matrix.det_mul, mul_pow, ih, one_mul]
    obtain ⟨g, w⟩ := i
    have hrefl : ∀ w : Fin 1 ↪ Fin 1, w = Function.Embedding.refl _ := fun w => by
      ext i
      exact congrArg _ (Subsingleton.elim _ _)
    have hdet : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, (op1 A).det = A.det := fun A => by
      rw [op1_eq, Matrix.det_reindex_self]
    cases g with
    | H =>
      show (embed w (op1 hadamardMat)).det ^ 4 = 1
      rw [hrefl w, embed_refl, hdet, Matrix.det_fin_two]
      have h2 := inv_sqrt_two_mul_self
      simp only [hadamardMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h3 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ -
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = -1 := by
        linear_combination (-2 : ℂ) * h2
      rw [h3]
      norm_num
    | P =>
      show (embed w (cliffordMat 1 .P)).det ^ 4 = 1
      rw [cliffordMat_P, hrefl w, embed_refl, hdet, Matrix.det_fin_two]
      simp [Complex.I_pow_four]
    | CNOT =>
      exact absurd (w.injective (a₁ := 0) (a₂ := 1) (Subsingleton.elim _ _)) (by decide)

/-- `e^{iπ/8} I` as a one-qubit unitary. -/
def phaseU : UOp 1 :=
  ⟨Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) • (1 : Op 1),
    smul_mem_unitaryGroup (Complex.norm_exp_ofReal_mul_I _) (one_mem _)⟩

lemma phaseU_mem : phaseU ∈ cliffordGroup 1 :=
  scalar_mem_cliffordGroup _ _ (Complex.norm_exp_ofReal_mul_I _) rfl

lemma phaseU_det_pow : ((phaseU : UOp 1) : Op 1).det ^ 4 = -1 := by
  have h : ((phaseU : UOp 1) : Op 1).det =
      Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) ^ 2 := by
    show (Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) • (1 : Op 1)).det = _
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    simp
  rw [h, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- **PAULI-2.** Literally "every element of the normalizer is a circuit" is false at `n = 1`. -/
theorem not_literal_generation :
    ∃ U ∈ cliffordGroup 1, ∀ C : Circuit CliffordGate 1, (U : Op 1) ≠ cliffordOp C := by
  refine ⟨phaseU, phaseU_mem, fun C h => ?_⟩
  have h1 := phaseU_det_pow
  rw [h, det_pow_four_circuit] at h1
  norm_num at h1

/-- **PAULI-2.** The gates alone do not generate the normalizer in `U(2ⁿ)`, at `n = 1`. -/
theorem not_generated_by_gates :
    cliffordGroup 1 ≠
      Subgroup.closure {U : UOp 1 | ∃ i : Instr CliffordGate 1, (U : Op 1) = i.eval cliffordMat} := by
  intro h
  have hmem := phaseU_mem
  rw [h] at hmem
  have hcirc : ∀ U ∈ Subgroup.closure
      {U : UOp 1 | ∃ i : Instr CliffordGate 1, (U : Op 1) = i.eval cliffordMat},
      ∃ C : Circuit CliffordGate 1, (U : Op 1) = cliffordOp C := by
    intro U hU
    refine Subgroup.closure_induction (p := fun (x : UOp 1) _ => ∃ C : Circuit CliffordGate 1,
      (x : Op 1) = cliffordOp C) ?_ ⟨[], rfl⟩ ?_ ?_ hU
    · rintro x ⟨i, hi⟩
      refine ⟨[i], ?_⟩
      rw [hi]
      show _ = 1 * i.eval cliffordMat
      rw [one_mul]
    · rintro x y _ _ ⟨C, hC⟩ ⟨D, hD⟩
      refine ⟨D ++ C, ?_⟩
      rw [coe_uMul, hC, hD]
      exact (Circuit.eval_append cliffordMat D C).symm
    · rintro x _ ⟨C, hC⟩
      obtain ⟨C', hC'⟩ := exists_circuit_inverse C
      refine ⟨C', ?_⟩
      rw [coe_uInv, hC, hC']
  obtain ⟨C, hC⟩ := hcirc _ hmem
  have h1 := phaseU_det_pow
  rw [hC, det_pow_four_circuit] at h1
  norm_num at h1

/-! ## PAULI-3: AG04 (i) needs a global phase -/

/-- Each gate symbol is one of three. -/
def gateCode : ∀ {k : ℕ}, CliffordGate k → Fin 3
  | _, .H => 0
  | _, .P => 1
  | _, .CNOT => 2

instance (n : ℕ) : Countable (Instr CliffordGate n) := by
  let f : Instr CliffordGate n → Fin 3 × List ℕ :=
    fun i => (gateCode i.gate, List.ofFn fun l => (i.wires l : ℕ))
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨g₁, w₁⟩ ⟨g₂, w₂⟩ heq
  have hc : gateCode g₁ = gateCode g₂ := congrArg Prod.fst heq
  have hl : (List.ofFn fun l => (w₁ l : ℕ)) = List.ofFn fun l => (w₂ l : ℕ) :=
    congrArg Prod.snd heq
  cases g₁ <;> cases g₂ <;> first
    | exact absurd hc (by decide)
    | (have h := List.ofFn_injective hl
       have hw : w₁ = w₂ := DFunLike.ext _ _ fun l => Fin.ext (congrFun h l)
       rw [hw])

/-- **PAULI-3.** At every `n` some state satisfies AG04 (iii) and is not literally `U|0ⁿ⟩` for any Clifford
circuit: the circuits are countable, and the phases `e^{iθ}|0ⁿ⟩` are not. -/
theorem exists_phase_not_circuit (n : ℕ) : ∃ ψ : State n, ‖ψ‖ = 1 ∧
    Nat.card (pauliStabilizer ψ) = 2 ^ n ∧ ∀ C : Circuit CliffordGate n, ψ ≠ act (cliffordOp C) (ketZero n) := by
  let φ : ℝ → State n := fun θ => Complex.exp ((θ : ℂ) * Complex.I) • ketZero n
  have hnorm : ∀ θ, ‖φ θ‖ = 1 := fun θ => by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, norm_ketZero, one_mul]
  have hinj : Set.InjOn φ (Set.Ioo 0 1) := by
    intro θ hθ θ' hθ' h
    have h1 := congrArg (fun v : State n => v (fun _ => 0)) h
    simp only [φ, PiLp.smul_apply, ketZero, ket_apply, ite_true, smul_eq_mul, mul_one] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h2
    have hpi := Real.pi_gt_three
    exact Real.injOn_cos ⟨hθ.1.le, by linarith [hθ.2]⟩ ⟨hθ'.1.le, by linarith [hθ'.2]⟩ h2
  have hcount : (Set.range fun C : Circuit CliffordGate n => act (cliffordOp C) (ketZero n)).Countable :=
    Set.countable_range _
  have hnot : ¬ (φ '' Set.Ioo 0 1 ⊆ Set.range fun C : Circuit CliffordGate n =>
      act (cliffordOp C) (ketZero n)) := by
    intro hsub
    have hc : (φ '' Set.Ioo 0 1).Countable := hcount.mono hsub
    have hc' : (Set.Ioo (0 : ℝ) 1).Countable := Set.countable_of_injective_of_countable_image hinj hc
    rw [Cardinal.Real.Ioo_countable_iff] at hc'
    norm_num at hc'
  obtain ⟨ψ, ⟨θ, -, rfl⟩, hψ⟩ := Set.not_subset.1 hnot
  refine ⟨φ θ, hnorm θ, ?_, fun C h => hψ ⟨C, h.symm⟩⟩
  have hS : pauliStabilizer (φ θ) = pauliStabilizer (ketZero n) :=
    pauliStabilizer_smul (Complex.exp_ne_zero _) _
  rw [hS]
  exact (measRun_card MeasRun.init).2

end

end QCertBench.PAULI
