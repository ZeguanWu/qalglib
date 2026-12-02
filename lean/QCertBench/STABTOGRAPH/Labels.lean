import QCertBench.STABTOGRAPH.Binary
import QCertBench.PAULI.Conj
import QCertBench.LOCALCOMP.Rot

/-!
# STABTOGRAPH: Pauli labels, their bits, and the local gates (proof)

The bridge between PAULI's Pauli strings and VDD04's binary picture (§II.B, p. 2), for the local
Clifford operation that `Binary.lean` builds.

* The bits of a label (`zBit`, `xBit`: VDD04's `σ_x = σ_01`, `σ_z = σ_10`, `σ_y = σ_11`) and the
  label with given bits (`lab`). PAULI's label product `pauliXor` adds bits; two labels
  anticommute iff their symplectic product is `1`.
* The one-qubit gate of a qubit: a Hadamard (off `K`) followed by a phase gate (where `δ = 1`),
  from PAULI's accepted conjugation tables (`hadamard_table`, `phase_table`): it maps `σ_p` to
  `±σ_q`, where the bits of `q` are the block `[[A_vv, B_vv], [C_vv, D_vv]]` of `Binary.lean`'s `Q`
  applied to the bits of `p`. A tensor product of such gates maps a Pauli string to `±` the string
  with transformed bits. This replaces, for these gates, the cited correspondence between Clifford
  operations and symplectic matrices (VDD04 refs. [4], [7]; issue GS-4).
* One-qubit Clifford matrices (`C1`, the condition of `IsLocalCliffordFamily`) are closed under
  products, adjoints and phases; `H`, `P` and `σ_z` are in it.
* A product of Pauli generators has the label whose bits are the sums of their bits, up to a phase.
-/

namespace QCertBench.STABTOGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.LOCALCOMP

noncomputable section

universe u

/-! ## Bits of a Pauli label -/

/-- The `u`-bit (`σ_z` part) of PAULI's label `0 = I, 1 = X, 2 = Y, 3 = Z`. -/
def zBit : Fin 4 → ZMod 2 := ![0, 0, 1, 1]

/-- The `v`-bit (`σ_x` part) of PAULI's label. -/
def xBit : Fin 4 → ZMod 2 := ![0, 1, 1, 0]

/-- The label with `σ_z`-bit `z` and `σ_x`-bit `x`. -/
def lab (z x : ZMod 2) : Fin 4 :=
  if z = 0 then (if x = 0 then 0 else 1) else (if x = 0 then 3 else 2)

lemma zBit_lab (z x : ZMod 2) : zBit (lab z x) = z := by
  revert z x
  decide

lemma xBit_lab (z x : ZMod 2) : xBit (lab z x) = x := by
  revert z x
  decide

lemma lab_bits (p : Fin 4) : lab (zBit p) (xBit p) = p := by
  revert p
  decide

lemma lab_zero : lab 0 0 = 0 := by
  decide

lemma pauliXor_eq (p q : Fin 4) : pauliXor p q = lab (zBit p + zBit q) (xBit p + xBit q) := by
  revert p q
  decide

lemma anticomm_bits (p q : Fin 4) :
    (if Anticommuting p q then (1 : ZMod 2) else 0) = zBit p * xBit q + xBit p * zBit q := by
  revert p q
  decide

/-! ## The local gates -/

/-- The Hadamard `H` when `h`, else `1`. -/
def hGate (h : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if h then hadamardMat else 1

/-- The phase gate `P = diag(1, i)` when `d = 1`, else `1`. -/
def pGate (d : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ := if d = 1 then !![1, 0; 0, Complex.I] else 1

/-- The gate of one qubit: `H^{[h]}` first, then `P^{[d]}`. -/
def gate (h : Bool) (d : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ := pGate d * hGate h

/-- The label after `H^{[h]}`. -/
def hIdx' (h : Bool) (p : Fin 4) : Fin 4 := if h then hIdx p else p

/-- The sign after `H^{[h]}`. -/
def hSign' (h : Bool) (p : Fin 4) : ℂ := if h then hSign p else 1

/-- The label after `P^{[d]}`. -/
def pIdx' (d : ZMod 2) (p : Fin 4) : Fin 4 := if d = 1 then pIdx p else p

/-- The sign after `P^{[d]}`. -/
def pSign' (d : ZMod 2) (p : Fin 4) : ℂ := if d = 1 then pSign p else 1

lemma hGate_conj (h : Bool) (p : Fin 4) :
    hGate h * pauliMat p * (hGate h)ᴴ = hSign' h p • pauliMat (hIdx' h p) := by
  cases h
  · simp [hGate, hSign', hIdx']
  · simpa [hGate, hSign', hIdx'] using hadamard_table p

lemma pGate_conj (d : ZMod 2) (p : Fin 4) :
    pGate d * pauliMat p * (pGate d)ᴴ = pSign' d p • pauliMat (pIdx' d p) := by
  by_cases hd : d = 1
  · simp only [pGate, pSign', pIdx', hd, ↓reduceIte]
    exact phase_table p
  · simp [pGate, pSign', pIdx', hd]

lemma gate_conj (h : Bool) (d : ZMod 2) (p : Fin 4) :
    gate h d * pauliMat p * (gate h d)ᴴ =
      (hSign' h p * pSign' d (hIdx' h p)) • pauliMat (pIdx' d (hIdx' h p)) := by
  have e : gate h d * pauliMat p * (gate h d)ᴴ =
      pGate d * (hGate h * pauliMat p * (hGate h)ᴴ) * (pGate d)ᴴ := by
    rw [gate, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, hGate_conj, Matrix.mul_smul, Matrix.smul_mul, pGate_conj, smul_smul]

lemma hSign_ne (p : Fin 4) : hSign p ≠ 0 := by
  fin_cases p <;> simp [hSign]

lemma pSign_ne (p : Fin 4) : pSign p ≠ 0 := by
  fin_cases p <;> simp [pSign]

lemma gateSign_ne (h : Bool) (d : ZMod 2) (p : Fin 4) : hSign' h p * pSign' d (hIdx' h p) ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · cases h <;> simp [hSign', hSign_ne]
  · by_cases hd : d = 1 <;> simp [pSign', hd, pSign_ne]

lemma gate_mul_conjTranspose (h : Bool) (d : ZMod 2) : gate h d * (gate h d)ᴴ = 1 := by
  have := gate_conj h d 0
  simp only [pauliMat_zero, Matrix.mul_one] at this
  rw [this]
  cases h <;> by_cases hd : d = 1 <;>
    simp [hSign', pSign', hIdx', pIdx', hd, hSign, pSign, hIdx, pIdx, pauliMat_zero]

/-- **The bits of the gate's image** (`Binary.lean`'s blocks): off `K` a Hadamard
(`(z, x) ↦ (x, z)`), then where `δ = 1` a phase gate (`(z, x) ↦ (z + x, x)`). -/
lemma gate_label {V : Type u} [DecidableEq V] (K : Finset V) (δ : V → ZMod 2) (v : V) (p : Fin 4) :
    pIdx' (δ v) (hIdx' (decide (v ∉ K)) p) =
      lab (qa K δ v * zBit p + qb K δ v * xBit p) (qc K v * zBit p + qd K v * xBit p) := by
  by_cases hv : v ∈ K
  · simp only [qa, qb, qc, qd, hv, ↓reduceIte, decide_not, decide_true, Bool.not_true]
    generalize δ v = d
    revert d p
    decide
  · simp only [qa, qb, qc, qd, hv, ↓reduceIte, decide_not, decide_false, Bool.not_false]
    generalize δ v = d
    revert d p
    decide

/-- **A tensor product of one-qubit matrices conjugates a Pauli string** site by site. -/
lemma siteProd_conj {n : ℕ} (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t t' : PauliIndex n)
    (sg : Fin n → ℂ) (h : ∀ j, B j * pauliMat (t j) * (B j)ᴴ = sg j • pauliMat (t' j)) :
    (siteProd B : Op n) * pauliString t * (siteProd B : Op n)ᴴ = (∏ j, sg j) • pauliString t' := by
  rw [siteProd_conjTranspose, ← vPauli_fin, ← vPauli_fin, vPauli, vPauli, siteProd_mul,
    siteProd_mul, siteProd_congr h, siteProd_smul_factor']

/-! ## One-qubit Clifford matrices -/

/-- `B` is the matrix of an element of PAULI's `cliffordGroup 1` (the condition of
`IsLocalCliffordFamily` at one vertex). -/
def C1 (B : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ U : UOp 1, (U : Op 1) = op1 B ∧ U ∈ cliffordGroup 1

lemma C1.mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : C1 A) (hB : C1 B) : C1 (A * B) := by
  obtain ⟨U, hU, hUm⟩ := hA
  obtain ⟨U', hU', hU'm⟩ := hB
  exact ⟨U * U', by rw [Submonoid.coe_mul, hU, hU', op1_mul], Subgroup.mul_mem _ hUm hU'm⟩

lemma C1.conjTranspose {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : C1 A) : C1 Aᴴ := by
  obtain ⟨U, hU, hUm⟩ := hA
  exact ⟨U⁻¹, by rw [coe_uInv, hU, op1_conjTranspose], Subgroup.inv_mem _ hUm⟩

lemma C1.smul {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : C1 A) {c : ℂ} (hc : ‖c‖ = 1) : C1 (c • A) := by
  obtain ⟨U, hU, hUm⟩ := hA
  let S : UOp 1 := ⟨c • 1, smul_mem_unitaryGroup hc (one_mem _)⟩
  have hS : S ∈ cliffordGroup 1 := scalar_mem_cliffordGroup S c hc rfl
  refine ⟨S * U, ?_, Subgroup.mul_mem _ hS hUm⟩
  rw [Submonoid.coe_mul, hU, ← op1_smul]
  show c • (1 : Op 1) * op1 A = c • op1 A
  rw [Matrix.smul_mul, Matrix.one_mul]

lemma C1_of_isLocalCliff {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsLocalCliff B) : C1 B :=
  exists_clifford_one hB

lemma isUnitSign {s : ℂ} (h : s = 1 ∨ s = -1) : ∃ m : ℕ, s = Complex.I ^ m := by
  rcases h with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp [pow_two]⟩

lemma C1_one : C1 1 := C1_of_isLocalCliff isLocalCliff_one

lemma C1_hadamard : C1 hadamardMat := by
  refine C1_of_isLocalCliff ⟨?_, fun k => ?_⟩
  · have h := hadamard_table 0
    simpa [hSign, hIdx, pauliMat_zero] using h
  · obtain ⟨m, hm⟩ := isUnitSign (s := hSign k) (by fin_cases k <;> simp [hSign])
    exact ⟨m, hIdx k, by rw [hadamard_table, hm]⟩

lemma C1_phase : C1 !![1, 0; 0, Complex.I] := by
  refine C1_of_isLocalCliff ⟨?_, fun k => ?_⟩
  · have h := phase_table 0
    simpa [pSign, pIdx, pauliMat_zero] using h
  · obtain ⟨m, hm⟩ := isUnitSign (s := pSign k) (by fin_cases k <;> simp [pSign])
    exact ⟨m, pIdx k, by rw [phase_table, hm]⟩

lemma C1_pauliZ : C1 pauliZMat := by
  refine C1_of_isLocalCliff ⟨?_, fun k => ?_⟩
  · rw [← pauliMat_three, pauliMat_conjTranspose, pauliMat_mul_self]
  · have hc := pauliMat_comm 3 k
    obtain ⟨m, hm⟩ := isUnitSign (s := if Anticommuting 3 k then -1 else 1)
      (by split_ifs <;> simp)
    refine ⟨m, k, ?_⟩
    rw [← pauliMat_three, pauliMat_conjTranspose, hc, Matrix.smul_mul, Matrix.mul_assoc,
      pauliMat_mul_self, Matrix.mul_one, hm]

lemma C1_gate (h : Bool) (d : ZMod 2) : C1 (gate h d) := by
  refine C1.mul ?_ ?_
  · by_cases hd : d = 1
    · simp only [pGate, hd, ↓reduceIte]
      exact C1_phase
    · simp only [pGate, hd, ↓reduceIte]
      exact C1_one
  · cases h
    · exact C1_one
    · exact C1_hadamard

/-! ## Products of Pauli generators -/

variable {n : ℕ}

/-- The label string of the product of the generators in `F`: bitwise sums. -/
def sumLabel (s : Fin n → PauliIndex n) (F : Finset (Fin n)) : PauliIndex n :=
  fun j => lab (∑ i ∈ F, zBit (s i j)) (∑ i ∈ F, xBit (s i j))

/-- **The product of the generators in `F`** lies in the group they generate and is a phase times
the Pauli string whose bits are the sums of their bits. -/
theorem prod_gens (g : Fin n → UOp n) (k : Fin n → ℕ) (s : Fin n → PauliIndex n)
    (hg : ∀ i, (g i : Op n) = Complex.I ^ k i • pauliString (s i)) (F : Finset (Fin n)) :
    ∃ h : UOp n, h ∈ Subgroup.closure (g '' (F : Set (Fin n))) ∧
      ∃ m : ℕ, (h : Op n) = Complex.I ^ m • pauliString (sumLabel s F) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨1, Subgroup.one_mem _, 0, ?_⟩
    have h0 : sumLabel s ∅ = fun _ => 0 := by
      funext j
      simp [sumLabel, lab_zero]
    rw [h0, pauliString_zero', pow_zero, one_smul]
    rfl
  | insert i F hi ih =>
    obtain ⟨h, hmem, m, hm⟩ := ih
    refine ⟨g i * h, Subgroup.mul_mem _
      (Subgroup.subset_closure ⟨i, Finset.mem_coe.2 (Finset.mem_insert_self i F), rfl⟩)
      (Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert i F)))
        hmem),
      k i + m + ∑ j, (pauliPhase (s i j) (sumLabel s F j) : ℕ), ?_⟩
    rw [Submonoid.coe_mul, hg i, hm, smul_mul_smul_comm, pauliString_mul, smul_smul, ← pow_add,
      ← pow_add]
    congr 2
    funext j
    rw [pauliXor_eq, sumLabel, zBit_lab, xBit_lab, sumLabel, Finset.sum_insert hi,
      Finset.sum_insert hi]

end

end QCertBench.STABTOGRAPH
