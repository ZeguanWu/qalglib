import QCertBench.STABSIM.Statement
import QCertBench.PAULI.Main

/-!
# STABSIM: sanity checks (not part of the frozen statement)

The statement has no hypotheses, so these checks show that its objects mean what they should, on the
examples of the item's brief, computed independently on both sides:
* `n = 1`, Hadamard then a measurement: the algorithm takes Case I and outputs its random bit; both
  `simProb` and `qProb` give `1/2` to each outcome.
* `n = 2`, the Bell circuit (Hadamard on wire 0, CNOT from wire 0 to wire 1, measure both): the
  second measurement is determinate and repeats the first; `simProb` and `qProb` both give `1/2` to
  `00` and `11`, and `0` to `01` and `10`.
* `n = 1`, `H P P H` then a measurement: Case II with outcome `1` (`HZH = X`, so the state is `|1⟩`);
  this checks the phase bit of `rowsum`.
* STABSIM-2: AG04 Proposition 3 (i)'s "`R_1, …, R_{2n}` generate `𝒫ₙ`" is false as printed: for the
  initial tableau at `n = 1` the rows are `X` and `Z`, whose group has real entries only, so it misses
  `i·I ∈ 𝒫₁`.
* STABSIM-3: AG04's "(it will never be congruent to 1 or 3)" fails for one call of Case I: after `P`
  then `H`, the destabilizer row has `x_{1a} = 1` and anticommutes with the stabilizer row `p`.
* The step counts of the two examples.
-/

namespace QCertBench.STABSIM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

/-! ## The examples -/

/-- `n = 1`: Hadamard on wire 0, then a measurement of wire 0. -/
def circH : StabCircuit 1 := [.gate ⟨CliffordGate.H, wire 0⟩, .meas 0]

/-- `n = 1`: `H`, `P`, `P`, `H` on wire 0, then a measurement of wire 0. -/
def circHPPH : StabCircuit 1 :=
  [.gate ⟨CliffordGate.H, wire 0⟩, .gate ⟨CliffordGate.P, wire 0⟩, .gate ⟨CliffordGate.P, wire 0⟩,
    .gate ⟨CliffordGate.H, wire 0⟩, .meas 0]

/-- `n = 2`: the Bell circuit, `H` on wire 0, `CNOT` from wire 0 to wire 1, then both measured. -/
def bell : StabCircuit 2 :=
  [.gate ⟨CliffordGate.H, wire 0⟩, .gate ⟨CliffordGate.CNOT, Function.Embedding.refl (Fin 2)⟩,
    .meas 0, .meas 1]

/-! ## The algorithm on the examples -/

/-- After `H` the stabilizer row is `X`, so measuring wire 0 is Case I. -/
theorem circH_caseI :
    (findP 0 (simulate [.gate ⟨CliffordGate.H, wire 0⟩] [] (initMachine 1)).val.2.tab).val =
      some 0 := by
  decide

/-- `H` then a measurement outputs the random bit. -/
theorem circH_outputs : ∀ c : ZMod 2, (simulate circH [c] (initMachine 1)).val.1 = [c] := by
  decide

/-- `H P P H` then a measurement outputs `1`, whatever the random bit. -/
theorem circHPPH_outputs : ∀ c : ZMod 2, (simulate circHPPH [c] (initMachine 1)).val.1 = [1] := by
  decide

/-- After `H P P H` the stabilizer row is `-Z`: the measurement is Case II. -/
theorem circHPPH_caseII :
    (findP 0 (simulate (circHPPH.take 4) [] (initMachine 1)).val.2.tab).val = none := by
  decide

/-- The Bell circuit outputs the first random bit twice. -/
theorem bell_outputs : ∀ c d : ZMod 2, (simulate bell [c, d] (initMachine 2)).val.1 = [c, c] := by
  decide

/-- The step counts: `2 + 7` for `circH`, and `37` for the Bell circuit. -/
theorem example_costs :
    (∀ c : ZMod 2, (simulate circH [c] (initMachine 1)).cost = 9) ∧
      ∀ c d : ZMod 2, (simulate bell [c, d] (initMachine 2)).cost = 37 := by
  decide

lemma bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

lemma circH_card : ∀ b : ZMod 2,
    (Finset.univ.filter fun c : Fin circH.numMeas → ZMod 2 =>
      (simulate circH (List.ofFn c) (initMachine 1)).val.1 = [b]).card = 1 := by
  decide

lemma circH_numMeas : circH.numMeas = 1 := rfl

/-- The algorithm gives each outcome of `circH` probability `1/2`. -/
theorem circH_simProb (b : ZMod 2) : simProb circH [b] = 1 / 2 := by
  rw [simProb, circH_card b, circH_numMeas]
  norm_num

lemma bell_card : ∀ b b' : ZMod 2,
    (Finset.univ.filter fun c : Fin bell.numMeas → ZMod 2 =>
      (simulate bell (List.ofFn c) (initMachine 2)).val.1 = [b, b']).card =
        if b = b' then 2 else 0 := by
  decide

lemma bell_numMeas : bell.numMeas = 2 := rfl

/-- The algorithm gives the Bell outcomes `bb` probability `1/2` and the others `0`. -/
theorem bell_simProb (b b' : ZMod 2) : simProb bell [b, b'] = if b = b' then 1 / 2 else 0 := by
  rw [simProb, bell_card b b', bell_numMeas]
  split_ifs <;> norm_num

/-! ## The quantum circuits on the examples -/

/-- The amplitude `1/√2`. -/
noncomputable abbrev c2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma norm_c2_sq : ‖c2‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

lemma norm_c2 : (‖c2‖ : ℂ) = c2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  push_cast
  rfl

lemma c2_ne_zero : c2 ≠ 0 :=
  inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne')

lemma hadamardMat_col0 (u : Fin 2) : hadamardMat u 0 = c2 := by
  fin_cases u <;> rfl

lemma agree_wire0 (x y : Qubits 2) : Agree (wire (0 : Fin 2)) x y ↔ x 1 = y 1 := by
  constructor
  · intro h
    exact h 1 fun i => by fin_cases i; decide
  · intro h j hj
    fin_cases j
    · exact absurd rfl (hj 0)
    · exact h

/-- Measuring the wires `w` of a basis state. -/
lemma act_embed_proj_ket {k n : ℕ} (w : Fin k ↪ Fin n) (a : Qubits k) (y : Qubits n) :
    act (embed w (proj a)) (ket y) = if y ∘ w = a then ket y else 0 := by
  ext x
  rw [act_ket]
  show embed w (proj a) x y = (if y ∘ w = a then ket y else 0) x
  rw [embed_apply, proj, Matrix.single_apply]
  by_cases hy : y ∘ w = a
  · simp only [hy, ↓reduceIte]
    rw [ket_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [Agree.refl, hy]
    · simp only [hxy, ↓reduceIte]
      split_ifs with h1 h2
      · exact absurd (eq_of_agree_of_comp_eq h1 (h2.1.symm.trans hy.symm)) hxy
      · rfl
      · rfl
  · simp only [hy, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd h2.2.symm hy
    · simp
    · simp

lemma comp_wire_qubits {n : ℕ} (y : Qubits n) (a : Fin n) : y ∘ wire a = ![y a] := by
  funext i
  fin_cases i
  rfl

lemma wire_one_zero : wire (0 : Fin 1) = Function.Embedding.refl (Fin 1) :=
  DFunLike.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

lemma ketZero_one : ketZero 1 = ket ![0] := by
  rw [ketZero]
  congr 1
  funext i
  fin_cases i
  rfl

lemma ketZero_two : ketZero 2 = ket ![0, 0] := by
  rw [ketZero]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma prob_smul_ket {n : ℕ} (c : ℂ) (y : Qubits n) : ‖c • ket y‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [norm_smul, norm_ket, mul_one]

/-- `H` then a measurement: each outcome has Born probability `1/2`. -/
theorem circH_qProb (b : ZMod 2) : qProb circH [b] (ketZero 1) = 1 / 2 := by
  have hH : act ((⟨CliffordGate.H, wire 0⟩ : Instr CliffordGate 1).eval cliffordMat) (ketZero 1) =
      c2 • ket ![0] + c2 • ket ![1] := by
    show act (embed (wire 0) (op1 hadamardMat)) (ketZero 1) = _
    rw [wire_one_zero, embed_refl, ketZero_one, act_op1_ket]
    simp [hadamardMat]
  have hM : measProj (wire (0 : Fin 1)) ![b] (c2 • ket ![0] + c2 • ket ![1]) = c2 • ket ![b] := by
    rw [measProj, map_add, map_smul, map_smul, act_embed_proj_ket, act_embed_proj_ket,
      comp_wire_qubits, comp_wire_qubits]
    rcases bit_cases b with rfl | rfl <;> simp +decide <;> rfl
  simp only [circH, qProb]
  rw [hH, prob, hM, prob_smul_ket, norm_c2_sq, mul_one]

/-- The Bell circuit: the outcomes `bb` have Born probability `1/2`, the others `0`. -/
theorem bell_qProb (b b' : ZMod 2) :
    qProb bell [b, b'] (ketZero 2) = if b = b' then 1 / 2 else 0 := by
  have hH : act ((⟨CliffordGate.H, wire 0⟩ : Instr CliffordGate 2).eval cliffordMat) (ketZero 2) =
      c2 • ket ![0, 0] + c2 • ket ![1, 0] := by
    show act (embed (wire 0) (op1 hadamardMat)) (ketZero 2) = _
    rw [ketZero_two]
    ext x
    rw [act_ket, qubits2_eq x]
    generalize x 0 = u
    generalize x 1 = v
    simp only [embed_apply, agree_wire0, comp_wire_qubits, Matrix.cons_val_zero,
      Matrix.cons_val_one, op1_apply, hadamardMat_col0]
    fin_cases u <;> fin_cases v <;> simp +decide [ket_apply]
  have hC : act ((⟨CliffordGate.CNOT, Function.Embedding.refl (Fin 2)⟩ : Instr CliffordGate 2).eval
      cliffordMat) (c2 • ket ![0, 0] + c2 • ket ![1, 0]) = c2 • ket ![0, 0] + c2 • ket ![1, 1] := by
    have hk : ∀ y : Qubits 2, act (cliffordMat 2 .CNOT) (ket y) = ket (cnotLabel y) := by
      intro y
      ext x
      rw [act_ket, PiLp.toLp_apply, cnot_apply, ket_apply]
    show act (embed (Function.Embedding.refl (Fin 2)) (cliffordMat 2 .CNOT)) _ = _
    rw [embed_refl, map_add, map_smul, map_smul, hk, hk]
    rfl
  have hM1 : measProj (wire (0 : Fin 2)) ![b] (c2 • ket ![0, 0] + c2 • ket ![1, 1]) =
      c2 • ket ![b, b] := by
    rw [measProj, map_add, map_smul, map_smul, act_embed_proj_ket, act_embed_proj_ket,
      comp_wire_qubits, comp_wire_qubits]
    rcases bit_cases b with rfl | rfl <;> simp +decide <;> rfl
  have hpost : post (measProj (wire (0 : Fin 2))) (c2 • ket ![0, 0] + c2 • ket ![1, 1]) ![b] =
      ket ![b, b] := by
    rw [post, hM1, norm_smul, norm_ket, mul_one, norm_c2, smul_smul, inv_mul_cancel₀ c2_ne_zero,
      one_smul]
  have hM2 : measProj (wire (1 : Fin 2)) ![b'] (ket ![b, b]) =
      if b = b' then ket ![b, b] else 0 := by
    rw [measProj, act_embed_proj_ket, comp_wire_qubits]
    rcases bit_cases b with rfl | rfl <;> rcases bit_cases b' with rfl | rfl <;> simp +decide
  simp only [bell, qProb]
  rw [hH, hC, prob, hM1, prob_smul_ket, norm_c2_sq, hpost, prob, hM2]
  by_cases h : b = b'
  · simp only [h, ↓reduceIte, norm_ket]
    norm_num
  · simp [h]

/-- On both examples the algorithm's distribution is the Born distribution. -/
theorem examples_agree :
    (∀ b : ZMod 2, simProb circH [b] = qProb circH [b] (ketZero 1)) ∧
      ∀ b b' : ZMod 2, simProb bell [b, b'] = qProb bell [b, b'] (ketZero 2) := by
  refine ⟨fun b => ?_, fun b b' => ?_⟩
  · rw [circH_simProb, circH_qProb]
  · rw [bell_simProb, bell_qProb]

/-! ## STABSIM-2: Proposition 3 (i)'s "generate `𝒫ₙ`" without `i·I` -/

/-- The unitaries with real entries: a subgroup. -/
def realU (n : ℕ) : Subgroup (UOp n) where
  carrier := {U | ∀ x y, ((U : Op n) x y).im = 0}
  one_mem' := by
    intro x y
    show ((1 : Op n) x y).im = 0
    rw [Matrix.one_apply]
    split_ifs <;> simp
  mul_mem' := by
    intro U V hU hV x y
    show (((U : Op n) * (V : Op n)) x y).im = 0
    rw [Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Complex.mul_im, hU x z, hV z y]
    ring
  inv_mem' := by
    intro U hU x y
    show (((U : Op n))ᴴ x y).im = 0
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, hU y x, neg_zero]

/-- `i·I` as a unitary. -/
noncomputable def iI (n : ℕ) : UOp n :=
  ⟨Complex.I • 1, smul_mem_unitaryGroup (by simp) (one_mem _)⟩

lemma iI_mem (n : ℕ) : iI n ∈ pauliGroup n := by
  rw [mem_pauliGroup_iff]
  refine ⟨1, fun _ => 0, ?_⟩
  show Complex.I • (1 : Op n) = Complex.I ^ ((1 : Fin 4) : ℕ) • pauliString fun _ => 0
  rw [pauliString_zero']
  simp

lemma iI_not_mem_realU (n : ℕ) : iI n ∉ realU n := by
  intro h
  have := h (fun _ => 0) (fun _ => 0)
  simp [iI] at this

lemma initTableau_one_real : ∀ (k : RowIdx 1) (x y : Qubits 1), ((initTableau 1 k).op x y).im = 0 := by
  intro k x y
  rw [qubits1_eq x, qubits1_eq y]
  generalize x 0 = u
  generalize y 0 = v
  rcases k with k | k <;> fin_cases k <;> fin_cases u <;> fin_cases v <;>
    simp [Row.op, Row.label, pauliLabel, initTableau, pauliString, pauliMat, pauliXMat, pauliZMat]

/-- **STABSIM-2.** At `n = 1` the rows of the initial tableau, `X` and `Z`, do not generate `𝒫₁`. -/
theorem rows_not_generate :
    Subgroup.closure {U : UOp 1 | ∃ k, (U : Op 1) = (initTableau 1 k).op} ≠ pauliGroup 1 := by
  intro h
  have hle : Subgroup.closure {U : UOp 1 | ∃ k, (U : Op 1) = (initTableau 1 k).op} ≤ realU 1 := by
    rw [Subgroup.closure_le]
    rintro U ⟨k, hk⟩ x y
    show ((U : Op 1) x y).im = 0
    rw [hk]
    exact initTableau_one_real k x y
  exact iI_not_mem_realU 1 (hle (h ▸ iI_mem 1))

/-! ## STABSIM-3: an odd sum in `rowsum` -/

/-- **STABSIM-3.** After `P` then `H` on one qubit, a measurement is Case I with `p = n + 1`, and
the loop "`rowsum(i, p)` for all `i ≠ p` with `x_{ia} = 1`" includes `i = p - n`, whose row
anticommutes with row `p`: the sum `2r_h + 2r_i + ∑ g` is odd there (AG04 says it never is). The row
is overwritten in the next step, so the outcome is not affected. -/
theorem odd_rowsum_call :
    let T := (simulate [.gate ⟨CliffordGate.P, wire 0⟩, .gate ⟨CliffordGate.H, wire 0⟩] []
      (initMachine 1)).val.2.tab
    (findP 0 T).val = some 0 ∧ (T (.inl 0)).x 0 = 1 ∧ symp (T (.inl 0)) (T (.inr 0)) = 1 := by
  decide

end QCertBench.STABSIM
