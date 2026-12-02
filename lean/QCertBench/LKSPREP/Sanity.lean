import QCertBench.LKSPREP.Statement

/-!
# LKSPREP: the hypotheses can hold together

Written before the statement was frozen; it needs no proof of the claims.

* `ToffoliCircuit`: three distinct wires exist.
* `SwapNetwork`: distinct control and register wires exist for every `k` and `b` (`swRb`, `swReg`).
* `GarbageLookup`, `DirtyLookup`, `LookupCost`: the wires `stdLW N k b` exist for every `N`, `k`, `b`,
  and for every `N ≥ 1` the basis label with the control on and every other wire at `0` (index `0`)
  is a unit vector that meets every hypothesis (`base_hyps`). Instances: `N = 1`; `N = 2` with
  `λ = 1` and the explicit `f : {0,1} → {0,1}`, `f x = x`; `N = 4` with `λ = 2`.
* `StatePrep`, `StatePrepCost`: a nonzero `a` and a unit `χ` exist for every `n`, `b`, `k`, `e`; the
  instances `N = 1` (`n = 0`) and `N = 2` (`n = 1`), with `λ = 1` (`k = 0`, so `b` borrowed qubits).
* `QubitCount`, `SqrtCost`, `PrecisionChoice`: their hypotheses hold (`k = 0`, `N = b = 1`, `ε = 1`).
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM

noncomputable section

/-! ## `ToffoliCircuit` and `SwapNetwork` -/

example : (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide

/-- The control wires of a swap network on `1 + k + 2^k b` wires: the first `k` after wire `0`. -/
def swRb (k b : ℕ) : Fin k → Fin (1 + k + 2 ^ k * b) :=
  fun j => ⟨1 + j, by omega⟩

/-- The registers: bit `j` of register `i` is wire `1 + k + (finProdFinEquiv (i, j))`. -/
def swReg (k b : ℕ) : Fin (2 ^ k) → Fin b → Fin (1 + k + 2 ^ k * b) :=
  fun i j => ⟨1 + k + (finProdFinEquiv (i, j) : ℕ), by have := (finProdFinEquiv (i, j)).isLt; omega⟩

/-- The wire hypotheses of `SwapNetwork` hold for every `k` and `b`. -/
lemma sw_hyps (k b : ℕ) :
    Function.Injective (swRb k b) ∧
      (∀ i j i' j', swReg k b i j = swReg k b i' j' → i = i' ∧ j = j') ∧
      (∀ l i j, swRb k b l ≠ swReg k b i j) := by
  refine ⟨fun i j h => ?_, fun i j i' j' h => ?_, fun l i j => ?_⟩
  · simpa [swRb, Fin.ext_iff] using h
  · have h' : (finProdFinEquiv (i, j) : ℕ) = finProdFinEquiv (i', j') := by
      simpa [swReg, Fin.ext_iff] using h
    have := finProdFinEquiv.injective (Fin.ext h')
    simp only [Prod.mk.injEq] at this
    exact this
  · simp only [swRb, swReg, ne_eq, Fin.ext_iff]
    have := l.isLt
    omega

/-! ## The lookup -/

/-- The number of quotient wires. -/
abbrev nq (N k : ℕ) : ℕ := Nat.clog 2 (numQ N k)

/-- The size of the standard register: control, quotient, ancillas, data, remainder, output. -/
abbrev stdSize (N k b : ℕ) : ℕ := 1 + Nat.clog 2 (numQ N k) + Nat.clog 2 (numQ N k) + 2 ^ k * b + k + b

/-- **Wires exist for every `N`, `k` and `b`**: wire `0` the control, then the quotient, its
ancillas, the `2^k b` data wires, the remainder, the output. -/
def stdLW (N k b : ℕ) :
    LookupWires (1 + Nat.clog 2 (numQ N k) + Nat.clog 2 (numQ N k) + 2 ^ k * b + k + b) N k b where
  sel :=
    { ctrl := ⟨0, by omega⟩
      idx := fun j => ⟨1 + j, by have := j.isLt; omega⟩
      anc := fun j => ⟨1 + Nat.clog 2 (numQ N k) + j, by have := j.isLt; omega⟩
      sys := fun j => ⟨1 + Nat.clog 2 (numQ N k) + Nat.clog 2 (numQ N k) + j, by have := j.isLt; omega⟩
      idx_inj := fun i j h => by simpa [Fin.ext_iff] using h
      anc_inj := fun i j h => by simpa [Fin.ext_iff] using h
      sys_inj := fun i j h => by simpa [Fin.ext_iff] using h
      ctrl_idx := fun j => by simp only [ne_eq, Fin.ext_iff]; omega
      ctrl_anc := fun j => by simp only [ne_eq, Fin.ext_iff]; omega
      ctrl_sys := fun j => by simp only [ne_eq, Fin.ext_iff]; omega
      idx_anc := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := i.isLt; omega
      idx_sys := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := i.isLt; omega
      anc_sys := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := i.isLt; omega }
  rb := fun j => ⟨1 + Nat.clog 2 (numQ N k) + Nat.clog 2 (numQ N k) + 2 ^ k * b + j, by have := j.isLt; omega⟩
  out := fun j => ⟨1 + Nat.clog 2 (numQ N k) + Nat.clog 2 (numQ N k) + 2 ^ k * b + k + j, by have := j.isLt; omega⟩
  rb_inj := fun i j h => by simpa [Fin.ext_iff] using h
  out_inj := fun i j h => by simpa [Fin.ext_iff] using h
  rb_out := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := i.isLt; omega
  rb_ctrl := fun i => by simp only [ne_eq, Fin.ext_iff]; omega
  rb_idx := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := j.isLt; omega
  rb_anc := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := j.isLt; omega
  rb_sys := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := j.isLt; omega
  out_ctrl := fun j => by simp only [ne_eq, Fin.ext_iff]; omega
  out_idx := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := j.isLt; omega
  out_anc := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := j.isLt; omega
  out_sys := fun i j => by simp only [ne_eq, Fin.ext_iff]; have := j.isLt; omega

/-- The label with the control on and every other wire at `0`. -/
def baseLabel (N k b : ℕ) : Qubits (stdSize N k b) :=
  fun t => if (t : ℕ) = 0 then 1 else 0

lemma toNat_zero_fun {m : ℕ} (x : Qubits m) (hx : ∀ j, x j = 0) : toNat x = 0 := by
  simp [CIRCUIT.toNat, hx]

lemma baseLabel_idx (N k b : ℕ) : (stdLW N k b).idx (baseLabel N k b) = 0 := by
  have h1 : (stdLW N k b).sel.val (baseLabel N k b) = 0 :=
    toNat_zero_fun _ fun j => by simp [stdLW, baseLabel]
  have h2 : (CIRCUIT.toNat fun j => baseLabel N k b ((stdLW N k b).rb j)) = 0 :=
    toNat_zero_fun _ fun j => by simp [stdLW, baseLabel]
  simp [LookupWires.idx, h1, h2]

/-- **For every `N ≥ 1`, `k`, `b`, the hypotheses of `GarbageLookup` and `DirtyLookup` hold** of the
basis label with the control on: a unit vector, ancillas and data registers at `|0⟩`, the control at
`|1⟩`, index `0 < N`. -/
lemma base_hyps (N k b : ℕ) (hN : 1 ≤ N) :
    ‖(ket (baseLabel N k b) : State (stdSize N k b))‖ = 1 ∧
      (stdLW N k b).sel.AncillasZero (ket (baseLabel N k b)) ∧
      (∀ z, z (stdLW N k b).sel.ctrl ≠ 1 → (ket (baseLabel N k b) : State _) z = 0) ∧
      (stdLW N k b).InRange (ket (baseLabel N k b)) ∧
      (stdLW N k b).RegsZero (ket (baseLabel N k b)) := by
  refine ⟨norm_ket _, fun j z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [ket_apply, ite_eq_right]
    rintro rfl
    exact hz (by simp [stdLW, baseLabel])
  · rw [ket_apply, ite_eq_right]
    rintro rfl
    exact hz (by simp [stdLW, baseLabel])
  · rw [ket_apply, ite_eq_right]
    rintro rfl
    rw [baseLabel_idx] at hz
    omega
  · rw [ket_apply, ite_eq_right]
    rintro rfl
    obtain ⟨i, j, hij⟩ := hz
    exact hij (by simp [LookupWires.reg, regOf, stdLW, baseLabel])

/-- `N = 1`: one index value, no quotient wires. -/
example : numQ 1 0 = 1 ∧ nq 1 0 = 0 := by norm_num [numQ, nq]

/-- `N = 2`, `λ = 1`, and the explicit `f : {0,1} → {0,1}`, `f x = x`, as one-bit words: one
quotient wire, and the hypotheses hold. -/
example : numQ 2 0 = 2 ∧ nq 2 0 = 1 ∧
    (let f : ℕ → Qubits 1 := fun x => ![if x = 1 then 1 else 0]
     f 0 = ![0] ∧ f 1 = ![1]) ∧
    ‖(ket (baseLabel 2 0 1) : State (stdSize 2 0 1))‖ = 1 ∧
    (stdLW 2 0 1).InRange (ket (baseLabel 2 0 1)) := by
  refine ⟨by norm_num [numQ], by norm_num [nq, numQ], ⟨rfl, rfl⟩, (base_hyps 2 0 1 (by norm_num)).1,
    (base_hyps 2 0 1 (by norm_num)).2.2.2.1⟩

/-- `N = 4`, `λ = 2`: two values of the quotient (one wire), one remainder wire, two registers. -/
example : numQ 4 1 = 2 ∧ nq 4 1 = 1 ∧ 2 ^ 1 * 3 = 6 := by norm_num [numQ, nq]

/-- `LookupCost`'s hypothesis `1 ≤ N` and `QubitCount`'s `k ≤ ⌈log₂ N⌉` hold. -/
example : 1 ≤ 1 ∧ 0 ≤ Nat.clog 2 5 := by norm_num

/-! ## State preparation -/

/-- For every `n`, `b`, `k`, `e`, the hypotheses of `StatePrep` hold: `a = 1` is nonzero and
`χ = |0⟩` is a unit vector; `StatePrepCost`'s `k ≤ n` holds at `k = 0`. -/
lemma prep_hyps (n b k e : ℕ) :
    (fun _ : Qubits n => (1 : ℂ)) ≠ 0 ∧ ‖(ket 0 : State (2 ^ k * b + e))‖ = 1 ∧ 0 ≤ n := by
  refine ⟨fun h => ?_, norm_ket _, Nat.zero_le _⟩
  have := congrFun h 0
  simp at this

/-- `N = 1` (`n = 0`) and `N = 2` (`n = 1`), with `λ = 1` (`k = 0`): the hypotheses hold; a nonzero
complex `a` with a phase, `a = (1, i)`, for `N = 2`. -/
example (b e : ℕ) : (fun _ : Qubits 0 => (1 : ℂ)) ≠ 0 ∧
    (fun x : Qubits 1 => if x 0 = 0 then (1 : ℂ) else Complex.I) ≠ 0 ∧
    ‖(ket 0 : State (2 ^ 0 * b + e))‖ = 1 := by
  refine ⟨(prep_hyps 0 b 0 e).1, fun h => ?_, norm_ket _⟩
  have := congrFun h 0
  simp at this

/-- `SqrtCost` and `PrecisionChoice`: `N = b = 1` and `ε = 1` meet their hypotheses. -/
example : (1 ≤ 1 ∧ 1 ≤ 1) ∧ ((0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) := by norm_num

end

end QCertBench.LKSPREP
