import QCertBench.QFTADDER.Statement
import QCertBench.QFT.Main

/-!
# QFTADDER: sanity checks of the statement

The statement has no hypotheses: every claim is about the circuit `qftAdder n` for every `n` and
every pair of labels, so it cannot be vacuous. These checks show instead that the definitions are
Draper's circuit and that the claims say what Draper says (AGENTS.md §3 step 2.3), for `n = 1` and
`n = 2` by hand.

* **The circuits are Draper's diagrams.** For `n = 1` and `n = 2` the adder unfolds to the gates of
  §3's QFT diagram, §5's Transform Addition diagram and the inverse QFT, wire by wire and angle by
  angle; gate counts for `n = 1, 2, 3`.
* **`n = 1` by hand.** The adder is a Hadamard, `R_1` and a Hadamard on the wire of `a`, with `R_1`
  controlled by `b`; as `H R_1 H = X`, it is the CNOT from `b` to `a`, `|b⟩|a⟩ ↦ |b⟩|a ⊕ b⟩`, which
  is addition modulo `2`.
* **`n = 2` by hand.** Draper's trace for `|φ_2(a)⟩` and `|φ_1(a)⟩`: the phases
  `0.a_2 a_1 + 0.b_2 + 0.0 b_1` and `0.a_1 + 0.b_1` are those of `(a + b) mod 4`.
* **The success condition is not trivial**: for `n = 2`, `3 + 2 = 1` in `ℤ_4`, and the output label
  is determined.
* **Issue QFTADDER-1.** Draper's printed factorization `Σ_k e(ak/2^n)|k⟩ = |φ_n(a)⟩ ⊗ ⋯ ⊗ |φ_1(a)⟩`
  has its factors in the reverse order for the paper's own `|a⟩ = |a_n⟩ ⊗ ⋯ ⊗ |a_1⟩`: for `n = 2`
  and `a = 1`, `F_4|01⟩` is not `|φ_2(1)⟩ ⊗ |φ_1(1)⟩` (normalization aside). The order printed is
  that of §3's circuit, which `QFTConvention` states.
-/

namespace QCertBench.QFTADDER.Sanity

open QCertBench.CIRCUIT QCertBench.QFT Matrix

noncomputable section

/-! ## The circuits are Draper's diagrams -/

/-- `n = 1`: a Hadamard on the wire of `a` (wire 1), `R_1` on it controlled by `b_1` (wire 0), and
a Hadamard on wire 1. Each instruction lists its wires, control first. -/
example : (qftAdder 1).map (fun i => List.ofFn fun j => (i.wires j : ℕ)) = [[1], [0, 1], [1]] := by
  decide

example : (qftAdder 1).map (fun i => (isH i.gate, ctrlPhaseAngle i.gate)) =
    [(true, none), (false, some (2 * Real.pi / 2 ^ 1)), (true, none)] := by
  rfl

/-- `n = 2`, wires `0, 1` for `b_2, b_1` and `2, 3` for `a_2, a_1`. §3's QFT on `a`: `H` on wire 2,
`R_2` on wire 2 controlled by wire 3, `H` on wire 3. §5's rotations: on `|φ_2(a)⟩` (wire 2), `R_1`
from `b_2` (wire 0) and `R_2` from `b_1` (wire 1); on `|φ_1(a)⟩` (wire 3), `R_1` from `b_1`. The
inverse QFT: `H` on wire 3, `R_2^†` on wire 2 controlled by wire 3, `H` on wire 2. -/
example : (qftAdder 2).map (fun i => List.ofFn fun j => (i.wires j : ℕ)) =
    [[2], [3, 2], [3], [0, 2], [1, 2], [1, 3], [3], [3, 2], [2]] := by
  decide

example : (qftAdder 2).map (fun i => (isH i.gate, ctrlPhaseAngle i.gate)) =
    [(true, none), (false, some (2 * Real.pi / 2 ^ 2)), (true, none),
      (false, some (2 * Real.pi / 2 ^ 1)), (false, some (2 * Real.pi / 2 ^ 2)),
      (false, some (2 * Real.pi / 2 ^ 1)),
      (true, none), (false, some (-(2 * Real.pi / 2 ^ 2))), (true, none)] := by
  rfl

/-- Gate counts: `3`, `9` and `18` gates for `n = 1, 2, 3`, that is `3 · n(n + 1)/2`; the rotation
stage has `1`, `3` and `6`. -/
example : Circuit.size (qftAdder 1) = 3 ∧ Circuit.size (qftAdder 2) = 9 ∧
    Circuit.size (qftAdder 3) = 18 ∧ Circuit.size (addStage 1) = 1 ∧
    Circuit.size (addStage 2) = 3 ∧ Circuit.size (addStage 3) = 6 := by
  decide

/-! ## `n = 1` by hand -/

/-- `n = 1`: `H R_1 H = X` (Draper's `R_1 = diag(1, e(1/2)) = diag(1, -1)` on the target), so the
adder, `H`, `R_1` controlled by `b`, `H`, is the CNOT from `b` to `a`: `|b⟩|a⟩ ↦ |b⟩|a + b mod 2⟩`. -/
theorem hadamard_R1_hadamard :
    hadamardMat * phaseMat (2 * Real.pi / 2 ^ 1) * hadamardMat = pauliXMat := by
  have h := inv_sqrt_two_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, phaseMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination 2 * h

/-! ## `n = 2` by hand -/

lemma toNat_two (x : Qubits 2) : toNat x = (x 0 : ℕ) * 2 + (x 1 : ℕ) := by
  simp [CIRCUIT.toNat, Fin.sum_univ_two]

lemma exp_add_nat (y : ℝ) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((y + k : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_natCast,
    show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `n = 2`, Draper's trace: `|φ_2(a)⟩` gets `R_1` from `b_2` and `R_2` from `b_1`, so its phase is
`e(a/4 + b_2/2 + b_1/4)`; `|φ_1(a)⟩` gets `R_1` from `b_1`, so its phase is `e(a/2 + b_1/2)`. These
are `e(s/4)` and `e(s/2)` for `s = (a + b) mod 4`, the phases of `|φ_2(s)⟩` and `|φ_1(s)⟩`. Here
`b_2` is wire `0` of `b` and `b_1` wire `1`. -/
theorem trace_two (a b : Qubits 2) :
    Complex.exp (2 * Real.pi * Complex.I *
        (((toNat a : ℝ) / 4 + ((b 0 : ℕ) : ℝ) / 2 + ((b 1 : ℕ) : ℝ) / 4 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((((toNat a + toNat b) % 4 : ℕ) : ℝ) / 4 : ℝ) : ℂ)) ∧
    Complex.exp (2 * Real.pi * Complex.I *
        (((toNat a : ℝ) / 2 + ((b 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((((toNat a + toNat b) % 4 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) := by
  have hb := toNat_two b
  have hdiv := Nat.mod_add_div (toNat a + toNat b) 4
  set r := (toNat a + toNat b) % 4 with hr
  set q := (toNat a + toNat b) / 4 with hq
  have hR : (toNat a : ℝ) + ((b 0 : ℕ) : ℝ) * 2 + ((b 1 : ℕ) : ℝ) = (r : ℝ) + 4 * (q : ℝ) := by
    exact_mod_cast (show toNat a + (b 0 : ℕ) * 2 + (b 1 : ℕ) = r + 4 * q by omega)
  constructor
  · have hx : (toNat a : ℝ) / 4 + ((b 0 : ℕ) : ℝ) / 2 + ((b 1 : ℕ) : ℝ) / 4 =
        (r : ℝ) / 4 + (q : ℝ) := by
      linarith
    rw [hx, exp_add_nat]
  · have hx : (toNat a : ℝ) / 2 + ((b 1 : ℕ) : ℝ) / 2 + ((b 0 : ℕ) : ℝ) =
        (r : ℝ) / 2 + ((2 * q : ℕ) : ℝ) := by
      push_cast
      linarith
    rw [← exp_add_nat ((toNat a : ℝ) / 2 + ((b 1 : ℕ) : ℝ) / 2) (b 0 : ℕ), hx, exp_add_nat]

/-! ## The success condition is not trivial -/

/-- `n = 2`, `b = |11⟩ = 3`, `a = |10⟩ = 2`: the output label is `|01⟩`, since `(2 + 3) mod 4 = 1`,
and it is the only label with this value. -/
example : toNat (![0, 1] : Qubits 2) =
    (toNat (![1, 0] : Qubits 2) + toNat (![1, 1] : Qubits 2)) % 2 ^ 2 := by
  simp [toNat_two]

example (s : Qubits 2)
    (h : toNat s = (toNat (![1, 0] : Qubits 2) + toNat (![1, 1] : Qubits 2)) % 2 ^ 2) :
    s = ![0, 1] :=
  toNat_bijOn.injOn (Set.mem_univ s) (Set.mem_univ _) (by rw [h]; simp [toNat_two])

/-! ## Issue QFTADDER-1: the printed order of the factors -/

/-- **Issue QFTADDER-1.** Draper §3 prints `Σ_k e(ak/2^n)|k⟩ = |φ_n(a)⟩ ⊗ ⋯ ⊗ |φ_2(a)⟩ ⊗ |φ_1(a)⟩`
with `|a⟩ = |a_n⟩ ⊗ ⋯ ⊗ |a_1⟩`. Read in that order (and normalized, as in Eq. (1)), the right side
is `phiState n a`, and it is not `F_{2^n}|a⟩`: for `n = 2` and `a = |01⟩ = 1`, the amplitude of
`|01⟩` is `i/2` in `F_4|01⟩` (item QFT's `act_qftOp_ket_prod`: the first wire holds `|φ_1(a)⟩`) and
`-1/2` in `|φ_2(1)⟩ ⊗ |φ_1(1)⟩`. The printed order is that of §3's circuit (`QFTConvention`). -/
lemma qubitPhase_zero (θ : ℝ) : qubitPhase θ 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [qubitPhase]

lemma qubitPhase_one (θ : ℝ) :
    qubitPhase θ 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
  simp [qubitPhase]

theorem printed_factor_order_false :
    act (qftOp 2) (ket ![0, 1]) ≠ phiState 2 (toNat (![0, 1] : Qubits 2)) := by
  intro h
  have h' := congrArg (fun φ : State 2 => φ ![0, 1]) h
  have h1 : toNat (![0, 1] : Qubits 2) = 1 := by simp [toNat_two]
  simp only [act_qftOp_ket_prod, phiState, prodState_apply, Fin.prod_univ_two, h1] at h'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, qubitPhase_zero,
    qubitPhase_one] at h'
  norm_num at h'
  have e4 : Complex.exp (2 * Real.pi * Complex.I * (1 / 4)) = Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 4) = Real.pi / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  have e2 : Complex.exp (2 * Real.pi * Complex.I * (1 / 2)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  rw [e4, e2] at h'
  simpa using congrArg Complex.re h'

end

end QCertBench.QFTADDER.Sanity
