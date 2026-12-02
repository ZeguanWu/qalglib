import QCertBench.AMPTRANS.Main

/-!
# AMPTRANS: sanity checks

* The hypotheses of `Composite` can all hold, for every `k`, `n` and every `α` in the source's range:
  a value register exists (`exists_val`) and an operator with the action of Eq. (1) exists (`xorOp`,
  `act_xorOp`). The source's range is needed: `α = 1` has no `n`-bit value (`no_val_one`).
* `n = 0`: no digit, the comparator flips the flag, and the amplitude is `0`
  (`flagBit_zero_length`, `ampl_length_zero`).
* Value `0`: the good amplitude is `0` and the flag is always `1` (`ampl_value_zero`). The comparison
  is strict: `flagBit b b = 1` (`flagBit_self`).
* `n = 1`, value `1`, all four amplitudes (`ampl_one_*`), and `n = 2`, value `3`, the amplitude
  `3/4` (`ampl_two_three`).
* The cost at small `n`: `0` and `1` Toffoli gates (`toffoli_zero`, `toffoli_one`).
* The printed uniform case, `c_ℓ = 1/√d` on `d` labels (`uniform_case`).
-/

namespace QCertBench.AMPTRANS

open QCertBench.CIRCUIT

noncomputable section

/-! ## The hypotheses of `Composite` -/

/-- `⌊2^n α⌋` fits in `n` bits for `0 ≤ α < 1`. -/
lemma floor_lt_two_pow (n : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ⌊(2 : ℝ) ^ n * α⌋₊ < 2 ^ n :=
  (approximation n α h0 h1).1

/-- For `0 ≤ α < 1`, the value `⌊2^n α⌋` has an `n`-qubit label. -/
lemma exists_val (n : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∃ v : Qubits n, toNat v = ⌊(2 : ℝ) ^ n * α⌋₊ := by
  obtain ⟨v, -, hv⟩ := (toNat_bijOn (n := n)).surjOn (floor_lt_two_pow n h0 h1)
  exact ⟨v, hv⟩

/-- The source's range excludes `α = 1`, whose `⌊2^n α⌋ = 2^n` has no `n`-bit label. -/
lemma no_val_one (n : ℕ) (v : Qubits n) : toNat v ≠ ⌊(2 : ℝ) ^ n * 1⌋₊ := by
  have h : ⌊(2 : ℝ) ^ n * 1⌋₊ = 2 ^ n := by
    rw [mul_one]
    exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ n)
  rw [h]
  exact (toNat_lt v).ne

/-- An operator with the action of Eq. (1), for any values `val`. -/
def xorOp {k n : ℕ} (val : Qubits k → Qubits n) : Op (k + n) :=
  Matrix.of fun u v =>
    if u = Fin.append (fun i => v (Fin.castAdd n i))
        ((fun j => v (Fin.natAdd k j)) + val fun i => v (Fin.castAdd n i)) then 1 else 0

/-- `xorOp val` has the action of Eq. (1). -/
lemma act_xorOp {k n : ℕ} (val : Qubits k → Qubits n) (e : Qubits k) (z : Qubits n) :
    act (xorOp val) (ket (Fin.append e z)) = ket (Fin.append e (z + val e)) := by
  ext u
  rw [act_ket]
  simp only [xorOp, Matrix.of_apply, ket_apply, Fin.append_left, Fin.append_right]

/-- All the hypotheses of `Composite` hold together for every `k`, `n` and `α` in the source's
range. -/
lemma composite_hypotheses (k n : ℕ) (α : Qubits k → ℝ) (hα : ∀ e, 0 ≤ α e ∧ α e < 1) :
    ∃ (val : Qubits k → Qubits n) (U : Op (k + n)),
      (∀ e, toNat (val e) = ⌊(2 : ℝ) ^ n * α e⌋₊) ∧
      ∀ (e : Qubits k) (z : Qubits n),
        act U (ket (Fin.append e z)) = ket (Fin.append e (z + val e)) := by
  choose val hval using fun e => exists_val n (hα e).1 (hα e).2
  exact ⟨val, xorOp val, hval, act_xorOp val⟩

/-- The printed uniform case: `c_ℓ = 1/√d` on `d` labels of `out`, `0` elsewhere. The claim holds
for these coefficients, with `|ω⟩` having no good part. These coefficients are the printed
normalized state when `0 < d ≤ 2^k`; the lemma itself asserts no normalization, and for `d = 0` the
input is the zero vector (Astra's note N1). -/
lemma uniform_case (k n d : ℕ) (α : Qubits k → ℝ) (hα : ∀ e, 0 ≤ α e ∧ α e < 1)
    (m : Fin n → Fin 2) :
    ∃ (val : Qubits k → Qubits n) (U : Op (k + n)) (ω : State (Size k n)),
      (∀ e, toNat (val e) = ⌊(2 : ℝ) ^ n * α e⌋₊) ∧
      act (evalM (run k n m)) (input (act U (∑ e : Qubits k,
          (if toNat e < d then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) •
            ket (Fin.append e (0 : Qubits n))))) =
        branchScale n • ((∑ e : Qubits k,
          ((if toNat e < d then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) *
            ((toNat (val e) : ℂ) / 2 ^ n)) • ket (label e (val e) 0 0 0)) + ω) ∧
      ∀ (e : Qubits k) (b a : Qubits n), ω (label e b 0 0 a) = 0 := by
  obtain ⟨val, U, hval, hU⟩ := composite_hypotheses k n α hα
  obtain ⟨ω, h1, h2, -⟩ := composite k n α val U
    (fun e => if toNat e < d then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) m hα hval hU
  exact ⟨val, U, ω, hval, h1, h2⟩

/-! ## `n = 0` -/

/-- With no digit, `x ≥ b` always holds: the comparator sets the flag to `1`. -/
lemma flagBit_zero_length (x b : Qubits 0) : flagBit x b = 1 := by
  simp [flagBit, CIRCUIT.toNat]

/-- With no digit, the amplitude is `0`, and the failure amplitude `1`. -/
lemma ampl_length_zero (b : Qubits 0) : ampl b 0 0 = 0 ∧ ampl b 0 1 = 1 := by
  obtain ⟨h0, h1, -⟩ := amplitudes 0 b
  have ht : toNat b = 0 := by simp [CIRCUIT.toNat]
  rw [ht] at h0 h1
  simpa using And.intro h0 h1

/-! ## Value `0` and strictness -/

lemma toNat_zero (n : ℕ) : toNat (0 : Qubits n) = 0 := by
  simp [CIRCUIT.toNat]

/-- Value `0`: amplitude `0`, and the flag is `1` with amplitude `1` on `|0^n⟩_ref`. -/
lemma ampl_value_zero (n : ℕ) : ampl (0 : Qubits n) 0 0 = 0 ∧ ampl (0 : Qubits n) 0 1 = 1 := by
  obtain ⟨h0, h1, -⟩ := amplitudes n 0
  rw [toNat_zero] at h0 h1
  have hne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  constructor
  · simpa using h0
  · rw [h1]
    simp [hne]

/-- The comparison of Eq. (4) is strict. -/
lemma flagBit_self {n : ℕ} (b : Qubits n) : flagBit b b = 1 := by
  simp [flagBit]

/-! ## `n = 1`, value `1` -/

/-- A sum over the labels of one qubit. -/
lemma sum_qubits_one (F : Qubits 1 → ℂ) : ∑ x, F x = F ![0] + F ![1] := by
  have h : ∀ a, qubit1Equiv a = ![a] := fun a => by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  rw [← Equiv.sum_comp qubit1Equiv F, Fin.sum_univ_two, h, h]

lemma toNat_one_zero : toNat (![0] : Qubits 1) = 0 := by
  simp [CIRCUIT.toNat]

lemma toNat_one_one : toNat (![1] : Qubits 1) = 1 := by
  simp [CIRCUIT.toNat]

/-- The label `y = 1` of one qubit, in the form `![1]`. -/
lemma walsh_one_one : walsh (![1] : Qubits 1) ![1] = -1 := by
  simp [walsh]

lemma walsh_zero_one : walsh (![0] : Qubits 1) ![1] = 1 := by
  simp [walsh]

lemma flagBit_zero_one : flagBit (![0] : Qubits 1) ![1] = 0 := by
  simp [flagBit, toNat_one_zero, toNat_one_one]

lemma flagBit_one_one : flagBit (![1] : Qubits 1) ![1] = 1 := by
  simp [flagBit]

/-- `n = 1`, value `1`, `y = 1`: the amplitudes `1/2` and `-1/2` on the two flag values. -/
lemma ampl_one_y_one :
    ampl (![1] : Qubits 1) ![1] 0 = 1 / 2 ∧ ampl (![1] : Qubits 1) ![1] 1 = -(1 / 2) := by
  constructor
  · rw [ampl, sum_qubits_one, flagBit_zero_one, flagBit_one_one, walsh_zero_one]
    norm_num
  · rw [ampl, sum_qubits_one, flagBit_zero_one, flagBit_one_one, walsh_one_one]
    norm_num

/-- `n = 1`, value `1`, `y = 0`: the amplitudes `1/2` and `1/2`. -/
lemma ampl_one_y_zero :
    ampl (![1] : Qubits 1) 0 0 = 1 / 2 ∧ ampl (![1] : Qubits 1) 0 1 = 1 / 2 := by
  obtain ⟨h0, h1, -⟩ := amplitudes 1 ![1]
  rw [toNat_one_one] at h0 h1
  constructor
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-! ## `n = 2`, value `3` -/

/-- The block's explicit case: `n = 2`, value `3`, amplitude `3/4`. -/
lemma ampl_two_three : ampl (![1, 1] : Qubits 2) 0 0 = 3 / 4 := by
  rw [(amplitudes 2 ![1, 1]).1]
  have h : toNat (![1, 1] : Qubits 2) = 3 := by
    simp [CIRCUIT.toNat, Fin.sum_univ_two]
  rw [h]
  norm_num

/-! ## The cost at small `n` -/

lemma toffoli_zero (k : ℕ) (m : Fin 0 → Fin 2) :
    Circuit.count (fun j s => isToffoli ⟨j, s⟩) (comparator k 0 m) = 0 :=
  (cost k 0).1 m |>.1

lemma toffoli_one (k : ℕ) (m : Fin 1 → Fin 2) :
    Circuit.count (fun j s => isToffoli ⟨j, s⟩) (comparator k 1 m) = 1 :=
  (cost k 1).1 m |>.1

end

end QCertBench.AMPTRANS
