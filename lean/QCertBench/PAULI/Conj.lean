import QCertBench.PAULI.Group
import QCertBench.CIRCUIT.Circuits

/-!
# PAULI: conjugating Pauli strings by gates

Conjugation of a string by a gate on wires reduces to the gate's own table (`conj_embed`). The tables
of `H`, `P` and `CNOT`, with the claims `GateConjugations` and `CliffordMembers`, and circuits for
inverses.
-/

namespace QCertBench.PAULI

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {n : ℕ}

/-! ## A gate on wires -/

lemma embed_commute {k : ℕ} (w : Fin k ↪ Fin n) (U : Op k) {s : PauliIndex n}
    (hs : ∀ i, s (w i) = 0) : embed w U * pauliString s = pauliString s * embed w U := by
  rw [pauli_expansion U, embed_smul, embed_sum, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [embed_smul, smul_mul_assoc, mul_smul_comm, embed_pauliString,
    pauliString_commute_of_disjoint]
  intro j
  by_cases hj : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := hj
    exact Or.inr (hs i)
  · exact Or.inl (Function.extend_apply' _ _ _ hj)

lemma pauliString_extend {k : ℕ} (w : Fin k ↪ Fin n) (r : PauliIndex k) (s : PauliIndex n) :
    pauliString (Function.extend w r s) =
      embed w (pauliString r) * pauliString (Function.extend w (fun _ => 0) s) := by
  rw [embed_pauliString, pauliString_mul_of_disjoint]
  · congr 1
    funext j
    by_cases hj : ∃ i, w i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [w.injective.extend_apply]
      by_cases h : r i = 0 <;> simp [h]
    · simp only [Function.extend_apply' _ _ _ hj, ite_true]
  · intro j
    by_cases hj : ∃ i, w i = j
    · obtain ⟨i, rfl⟩ := hj
      exact Or.inr (w.injective.extend_apply _ _ _)
    · exact Or.inl (Function.extend_apply' _ _ _ hj)

lemma extend_comp_self {k : ℕ} (w : Fin k ↪ Fin n) (s : PauliIndex n) :
    Function.extend w (s ∘ w) s = s := by
  funext j
  by_cases hj : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := hj
    exact w.injective.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hj

/-- **Conjugation on wires reduces to the gate's own table.** -/
lemma conj_embed {k : ℕ} (w : Fin k ↪ Fin n) {U : Op k}
    {r r' : PauliIndex k} {c : ℂ} (h : U * pauliString r * Uᴴ = c • pauliString r')
    (s : PauliIndex n) (hs : s ∘ w = r) :
    embed w U * pauliString s * (embed w U)ᴴ = c • pauliString (Function.extend w r' s) := by
  have hs0 : ∀ i, (Function.extend w (fun _ => 0) s : PauliIndex n) (w i) = 0 := fun i =>
    w.injective.extend_apply _ _ _
  have hS : pauliString s =
      embed w (pauliString r) * pauliString (Function.extend w (fun _ => 0) s) := by
    conv_lhs => rw [← extend_comp_self w s, hs]
    exact pauliString_extend w r s
  rw [pauliString_extend w r' s, hS, ← embed_conjTranspose]
  calc embed w U * (embed w (pauliString r) * pauliString (Function.extend w (fun _ => 0) s)) *
        embed w Uᴴ
      = embed w U * embed w (pauliString r) *
          (pauliString (Function.extend w (fun _ => 0) s) * embed w Uᴴ) := by
        simp only [mul_assoc]
    _ = embed w U * embed w (pauliString r) * embed w Uᴴ *
          pauliString (Function.extend w (fun _ => 0) s) := by
        rw [← embed_commute w Uᴴ hs0]
        simp only [mul_assoc]
    _ = embed w (U * pauliString r * Uᴴ) * pauliString (Function.extend w (fun _ => 0) s) := by
        rw [embed_mul, embed_mul]
    _ = _ := by rw [h, embed_smul, smul_mul_assoc]

/-! ## The gates -/

lemma cliffordMat_mem (k : ℕ) (g : CliffordGate k) :
    cliffordMat k g ∈ unitaryGroup (Qubits k) ℂ :=
  (gates_unitary k g.toGate).1

lemma cliffordMat_mul_conjTranspose (k : ℕ) (g : CliffordGate k) :
    cliffordMat k g * (cliffordMat k g)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 (cliffordMat_mem k g)

lemma phaseMat_pi_div_two : phaseMat (Real.pi / 2) = !![1, 0; 0, Complex.I] := by
  have h : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  rw [phaseMat, h]

lemma cliffordMat_P : cliffordMat 1 .P = op1 !![1, 0; 0, Complex.I] := by
  show op1 (phaseMat (Real.pi / 2)) = _
  rw [phaseMat_pi_div_two]

lemma cliffordMat_H : cliffordMat 1 .H = op1 hadamardMat := rfl

lemma cliffordMat_CNOT : cliffordMat 2 .CNOT = controlled (op1 pauliXMat) := rfl

lemma op1_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : c • op1 A = op1 (c • A) := by
  ext x y
  rfl

/-- The label of the Hadamard image: `I, Z, Y, X`. -/
def hIdx : Fin 4 → Fin 4 := ![0, 3, 2, 1]

/-- The sign of the Hadamard image: `Y ↦ -Y`. -/
def hSign : Fin 4 → ℂ := ![1, 1, -1, 1]

/-- The label of the phase-gate image: `I, Y, X, Z`. -/
def pIdx : Fin 4 → Fin 4 := ![0, 2, 1, 3]

/-- The sign of the phase-gate image: `Y ↦ -X`. -/
def pSign : Fin 4 → ℂ := ![1, 1, -1, 1]

lemma hadamard_table (p : Fin 4) :
    hadamardMat * pauliMat p * hadamardMatᴴ = hSign p • pauliMat (hIdx p) := by
  have h := inv_sqrt_two_mul_self
  rw [hadamardMat_conjTranspose]
  generalize hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = c at h
  have hH : hadamardMat = !![c, c; c, -c] := by rw [hadamardMat, hc]
  rw [hH]
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliXMat, pauliYMat, pauliZMat, hIdx, hSign, Matrix.mul_apply,
      Fin.sum_univ_two] <;> grind

lemma phase_table (p : Fin 4) :
    !![1, 0; 0, Complex.I] * pauliMat p * (!![1, 0; 0, Complex.I])ᴴ =
      pSign p • pauliMat (pIdx p) := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliXMat, pauliYMat, pauliZMat, pIdx, pSign, Matrix.mul_apply,
      Fin.sum_univ_two, conjTranspose_apply]

lemma H_conj (p : Fin 4) :
    cliffordMat 1 .H * pauliString ![p] * (cliffordMat 1 .H)ᴴ = hSign p • pauliString ![hIdx p] := by
  rw [cliffordMat_H, pauliString_single, pauliString_single, ← op1_conjTranspose, ← op1_mul,
    ← op1_mul, hadamard_table, op1_smul]

lemma P_conj (p : Fin 4) :
    cliffordMat 1 .P * pauliString ![p] * (cliffordMat 1 .P)ᴴ = pSign p • pauliString ![pIdx p] := by
  rw [cliffordMat_P, pauliString_single, pauliString_single, ← op1_conjTranspose, ← op1_mul,
    ← op1_mul, phase_table, op1_smul]

/-- The new control label under `CNOT`: `z_a ⊕ z_b`. -/
def cnotA : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 3, 3], ![1, 1, 2, 2], ![2, 2, 1, 1], ![3, 3, 0, 0]]

/-- The new target label under `CNOT`: `x_a ⊕ x_b`. -/
def cnotB : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![0, 1, 2, 3]]

/-- The sign under `CNOT`: `XZ ↦ -YY`, `YY ↦ -XZ`, all others `+`. -/
def cnotS (p q : Fin 4) : ℂ :=
  if (p = 1 ∧ q = 3) ∨ (p = 2 ∧ q = 2) then -1 else 1

/-- The label that `CNOT` sends `y` to. -/
def cnotLabel (y : Qubits 2) : Qubits 2 := ![y 0, y 0 + y 1]

lemma cnotLabel_cnotLabel (y : Qubits 2) : cnotLabel (cnotLabel y) = y := by
  funext i
  fin_cases i
  · rfl
  · show y 0 + (y 0 + y 1) = y 1
    generalize y 0 = a
    generalize y 1 = b
    revert a b
    decide

lemma qubits2_eq (y : Qubits 2) : y = ![y 0, y 1] := by
  funext i
  fin_cases i <;> rfl

lemma cnot_apply (x y : Qubits 2) :
    cliffordMat 2 .CNOT x y = if x = cnotLabel y then 1 else 0 := by
  have h := gate_actions.2.2.2.2.1 (y 0) (y 1)
  rw [← qubits2_eq y] at h
  have h2 := congrArg (fun v : State 2 => v x) h
  simp only [act_ket] at h2
  rw [ket_apply] at h2
  exact h2

lemma cnot_conjTranspose : (cliffordMat 2 .CNOT)ᴴ = cliffordMat 2 .CNOT :=
  (gates_unitary 2 Gate.CNOT).2.symm

lemma cnot_conj_apply (A : Op 2) (x y : Qubits 2) :
    (cliffordMat 2 .CNOT * A * (cliffordMat 2 .CNOT)ᴴ) x y = A (cnotLabel x) (cnotLabel y) := by
  rw [cnot_conjTranspose, Matrix.mul_apply]
  rw [Finset.sum_eq_single (cnotLabel y)]
  · rw [cnot_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (cnotLabel x)]
    · rw [cnot_apply, cnotLabel_cnotLabel, ite_eq_left rfl, one_mul]
    · intro z _ hz
      rw [cnot_apply, ite_eq_right fun h => hz (by rw [h, cnotLabel_cnotLabel]), zero_mul]
    · simp
  · intro z _ hz
    rw [cnot_apply, ite_eq_right fun h => hz h, mul_zero]
  · simp

lemma cnot_table (p q : Fin 4) (a b a' b' : Fin 2) :
    pauliMat p a a' * pauliMat q (a + b) (a' + b') =
      cnotS p q * (pauliMat (cnotA p q) a a' * pauliMat (cnotB p q) b b') := by
  fin_cases p <;> fin_cases q <;> fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [pauliMat, pauliXMat, pauliYMat, pauliZMat, cnotA, cnotB, cnotS]

lemma CNOT_conj (p q : Fin 4) :
    cliffordMat 2 .CNOT * pauliString ![p, q] * (cliffordMat 2 .CNOT)ᴴ =
      cnotS p q • pauliString ![cnotA p q, cnotB p q] := by
  ext x y
  rw [cnot_conj_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauliString, Matrix.of_apply, Fin.prod_univ_two, cnotLabel]
  exact cnot_table p q (x 0) (x 1) (y 0) (y 1)

theorem gateConjugations : GateConjugations := by
  refine ⟨cliffordMat_P, cliffordMat_H, cliffordMat_CNOT, ?_⟩
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hSign, hIdx] using H_conj 1
  · simpa [hSign, hIdx] using H_conj 3
  · simpa [hSign, hIdx] using H_conj 2
  · simpa [pSign, pIdx] using P_conj 1
  · simpa [pSign, pIdx] using P_conj 3
  · simpa [pSign, pIdx] using P_conj 2
  · simpa [cnotS, cnotA, cnotB] using CNOT_conj 1 0
  · simpa [cnotS, cnotA, cnotB] using CNOT_conj 0 1
  · simpa [cnotS, cnotA, cnotB] using CNOT_conj 3 0
  · simpa [cnotS, cnotA, cnotB] using CNOT_conj 0 3

/-! ## One instruction -/

/-- `H` on wire `a`. -/
def hI (a : Fin n) : Instr CliffordGate n := ⟨.H, wire a⟩

/-- `P` on wire `a`. -/
def pI (a : Fin n) : Instr CliffordGate n := ⟨.P, wire a⟩

/-- Two distinct wires, in order. -/
def pair (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij h | exact absurd hij.symm h⟩

/-- `CNOT` with control `a` and target `b`. -/
def cI (a b : Fin n) (h : a ≠ b) : Instr CliffordGate n := ⟨.CNOT, pair a b h⟩

lemma comp_wire (s : PauliIndex n) (a : Fin n) : s ∘ wire a = ![s a] := by
  funext i
  fin_cases i
  rfl

lemma comp_pair (s : PauliIndex n) {a b : Fin n} (h : a ≠ b) : s ∘ pair a b h = ![s a, s b] := by
  funext i
  fin_cases i <;> rfl

lemma extend_pair {a b : Fin n} (h : a ≠ b) (p q : Fin 4) (s : PauliIndex n) :
    Function.extend (pair a b h) ![p, q] s = Function.update (Function.update s a p) b q := by
  funext j
  by_cases hb : j = b
  · subst hb
    rw [Function.update_self]
    exact (pair a j h).injective.extend_apply ![p, q] s 1
  · rw [Function.update_of_ne hb]
    by_cases ha : j = a
    · subst ha
      rw [Function.update_self]
      exact (pair j b h).injective.extend_apply ![p, q] s 0
    · rw [Function.update_of_ne ha, Function.extend_apply']
      rintro ⟨i, hi⟩
      fin_cases i
      · exact ha hi.symm
      · exact hb hi.symm

lemma hI_conj (a : Fin n) (s : PauliIndex n) :
    (hI a).eval cliffordMat * pauliString s * ((hI a).eval cliffordMat)ᴴ =
      hSign (s a) • pauliString (Function.update s a (hIdx (s a))) := by
  have h := conj_embed (wire a) (H_conj (s a)) s (comp_wire s a)
  rwa [extend_wire] at h

lemma pI_conj (a : Fin n) (s : PauliIndex n) :
    (pI a).eval cliffordMat * pauliString s * ((pI a).eval cliffordMat)ᴴ =
      pSign (s a) • pauliString (Function.update s a (pIdx (s a))) := by
  have h := conj_embed (wire a) (P_conj (s a)) s (comp_wire s a)
  rwa [extend_wire] at h

lemma cI_conj {a b : Fin n} (hab : a ≠ b) (s : PauliIndex n) :
    (cI a b hab).eval cliffordMat * pauliString s * ((cI a b hab).eval cliffordMat)ᴴ =
      cnotS (s a) (s b) • pauliString (Function.update (Function.update s a (cnotA (s a) (s b))) b
        (cnotB (s a) (s b))) := by
  have h := conj_embed (pair a b hab)
    (CNOT_conj (s a) (s b)) s (comp_pair s hab)
  rwa [extend_pair] at h

/-- Each instruction sends a string to a string with a sign. -/
lemma instr_conj (i : Instr CliffordGate n) (s : PauliIndex n) :
    ∃ (c : ℂ) (t : PauliIndex n), (c = 1 ∨ c = -1) ∧
      i.eval cliffordMat * pauliString s * (i.eval cliffordMat)ᴴ = c • pauliString t := by
  obtain ⟨g, w⟩ := i
  have hw1 : ∀ w : Fin 1 ↪ Fin n, s ∘ w = ![s (w 0)] := fun w => by
    funext i
    fin_cases i
    rfl
  have hw2 : ∀ w : Fin 2 ↪ Fin n, s ∘ w = ![s (w 0), s (w 1)] := fun w => by
    funext i
    fin_cases i <;> rfl
  cases g with
  | H =>
    refine ⟨hSign (s (w 0)), _, ?_, conj_embed w
      (H_conj _) s (hw1 w)⟩
    generalize s (w 0) = p
    fin_cases p <;> simp [hSign]
  | P =>
    refine ⟨pSign (s (w 0)), _, ?_, conj_embed w
      (P_conj _) s (hw1 w)⟩
    generalize s (w 0) = p
    fin_cases p <;> simp [pSign]
  | CNOT =>
    refine ⟨cnotS (s (w 0)) (s (w 1)), _, ?_, conj_embed w
      (CNOT_conj _ _) s (hw2 w)⟩
    rw [cnotS]
    split_ifs <;> simp

lemma isPauliOp_sign_smul {c : ℂ} (hc : c = 1 ∨ c = -1) (t : PauliIndex n) :
    IsPauliOp (c • pauliString t) := by
  rcases hc with rfl | rfl
  · rw [one_smul]
    exact isPauliOp_pauliString t
  · rw [neg_smul, one_smul]
    exact isPauliOp_neg_iff.2 (isPauliOp_pauliString t)

/-! ## The Clifford group -/

lemma conj_mem_of_strings {U : UOp n}
    (h : ∀ s, IsPauliOp ((U : Op n) * pauliString s * (U : Op n)ᴴ)) :
    ∀ A ∈ pauliGroup n, U * A * U⁻¹ ∈ pauliGroup n := by
  intro A hA
  obtain ⟨k, s, hk⟩ := (mem_pauliGroup_iff A).1 hA
  rw [mem_pauliGroup_iff]
  show IsPauliOp ((U : Op n) * (A : Op n) * (U : Op n)ᴴ)
  rw [hk, mul_smul_comm, smul_mul_assoc]
  exact (h s).smul_I_pow _

lemma mem_cliffordGroup_iff (U : UOp n) :
    U ∈ cliffordGroup n ↔ ∀ A ∈ pauliGroup n, U * A * U⁻¹ ∈ pauliGroup n := by
  constructor
  · intro hU A hA
    exact (Subgroup.mem_normalizer_iff.1 hU A).1 hA
  · intro hU
    refine Subgroup.mem_normalizer_iff.2 fun A => ⟨hU A, fun hA => ?_⟩
    let f : pauliGroup n → pauliGroup n := fun B => ⟨U * B * U⁻¹, hU B B.2⟩
    have hinj : Function.Injective f := by
      intro B C h
      have h' : U * (B : UOp n) * U⁻¹ = U * (C : UOp n) * U⁻¹ := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h'))
    obtain ⟨B, hB⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨U * A * U⁻¹, hA⟩
    have h' : U * (B : UOp n) * U⁻¹ = U * A * U⁻¹ := congrArg Subtype.val hB
    rw [← mul_left_cancel (mul_right_cancel h')]
    exact B.2

lemma mem_cliffordGroup_of_strings {U : UOp n}
    (h : ∀ s, IsPauliOp ((U : Op n) * pauliString s * (U : Op n)ᴴ)) : U ∈ cliffordGroup n :=
  (mem_cliffordGroup_iff U).2 (conj_mem_of_strings h)

lemma scalar_mem_cliffordGroup (U : UOp n) (c : ℂ) (hc : ‖c‖ = 1) (hU : (U : Op n) = c • 1) :
    U ∈ cliffordGroup n := by
  refine mem_cliffordGroup_of_strings fun s => ?_
  have h : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [hU, conjTranspose_smul, conjTranspose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    smul_smul, h, one_smul]
  exact isPauliOp_pauliString s

lemma cliffordOp_mem (C : Circuit CliffordGate n) :
    cliffordOp C ∈ unitaryGroup (Qubits n) ℂ :=
  Circuit.eval_mem_unitaryGroup _ cliffordMat_mem C

lemma instr_mem (i : Instr CliffordGate n) :
    i.eval cliffordMat ∈ unitaryGroup (Qubits n) ℂ :=
  embed_mem_unitaryGroup _ (cliffordMat_mem _ _)

lemma instr_mem_cliffordGroup (U : UOp n) (i : Instr CliffordGate n)
    (hU : (U : Op n) = i.eval cliffordMat) : U ∈ cliffordGroup n := by
  refine mem_cliffordGroup_of_strings fun s => ?_
  obtain ⟨c, t, hc, h⟩ := instr_conj i s
  rw [hU, h]
  exact isPauliOp_sign_smul hc t

lemma circuit_mem_cliffordGroup (C : Circuit CliffordGate n) (U : UOp n)
    (hU : (U : Op n) = cliffordOp C) : U ∈ cliffordGroup n := by
  induction C generalizing U with
  | nil =>
    have : U = 1 := uOp_ext hU
    rw [this]
    exact one_mem _
  | cons i C ih =>
    have h : U = ⟨cliffordOp C, cliffordOp_mem C⟩ * ⟨i.eval cliffordMat, instr_mem i⟩ := uOp_ext hU
    rw [h]
    exact mul_mem (ih _ rfl) (instr_mem_cliffordGroup _ i rfl)

theorem cliffordMembers : CliffordMembers := fun _ =>
  ⟨mem_cliffordGroup_iff, scalar_mem_cliffordGroup, cliffordOp_mem,
    fun U C h => circuit_mem_cliffordGroup C U h⟩

/-! ## Circuits for inverses -/

lemma exists_instr_inverse (i : Instr CliffordGate n) :
    ∃ L : Circuit CliffordGate n, cliffordOp L = (i.eval cliffordMat)ᴴ := by
  obtain ⟨g, w⟩ := i
  cases g with
  | H =>
    refine ⟨[⟨.H, w⟩], ?_⟩
    show 1 * embed w (cliffordMat 1 .H) = (embed w (cliffordMat 1 .H))ᴴ
    rw [one_mul, ← embed_conjTranspose, cliffordMat_H, ← op1_conjTranspose,
      hadamardMat_conjTranspose]
  | CNOT =>
    refine ⟨[⟨.CNOT, w⟩], ?_⟩
    show 1 * embed w (cliffordMat 2 .CNOT) = (embed w (cliffordMat 2 .CNOT))ᴴ
    rw [one_mul, ← embed_conjTranspose, cnot_conjTranspose]
  | P =>
    refine ⟨[⟨.P, w⟩, ⟨.P, w⟩, ⟨.P, w⟩], ?_⟩
    show 1 * embed w (cliffordMat 1 .P) * embed w (cliffordMat 1 .P) * embed w (cliffordMat 1 .P) =
      (embed w (cliffordMat 1 .P))ᴴ
    rw [one_mul, ← embed_mul, ← embed_mul, ← embed_conjTranspose, cliffordMat_P,
      ← op1_conjTranspose, ← op1_mul, ← op1_mul]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

lemma exists_circuit_inverse (C : Circuit CliffordGate n) :
    ∃ C' : Circuit CliffordGate n, cliffordOp C' = (cliffordOp C)ᴴ := by
  induction C with
  | nil => exact ⟨[], by simp [cliffordOp]⟩
  | cons i C ih =>
    obtain ⟨C', hC'⟩ := ih
    obtain ⟨L, hL⟩ := exists_instr_inverse i
    refine ⟨C' ++ L, ?_⟩
    show Circuit.eval cliffordMat (C' ++ L) = (Circuit.eval cliffordMat (i :: C))ᴴ
    rw [Circuit.eval_append, show Circuit.eval cliffordMat L = _ from hL,
      show Circuit.eval cliffordMat C' = _ from hC', Circuit.eval_cons, conjTranspose_mul]

end

end QCertBench.PAULI
