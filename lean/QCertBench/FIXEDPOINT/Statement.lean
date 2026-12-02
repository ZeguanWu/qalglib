import QCertBench.QFT.Defs
import QCertBench.ADDERS.Statement

/-!
# FIXEDPOINT: fixed-point arithmetic and function evaluation (statement)

Item `FIXEDPOINT` (`items/FIXEDPOINT/ITEM.md`), library block `fixedpoint`: "Numbers in `[0,1)`
are stored as `d`-bit binary fractions `0.k₁⋯k_d`. Arithmetic and functions such as `1/x`, `√x`
and `arcsin x` are evaluated reversibly to `d'` bits with `poly(d, d')` gates and work qubits;
`1/x` needs inputs bounded away from 0 (for HHL, eigenvalue estimates in the well-conditioned
range) and a fixed output range, and the output error propagates into later rotation angles."
This file defines the representation and states the item's claims; it proves nothing.
`QCertBench.FIXEDPOINT.Main` states `statement : Statement`.

## Sources

Formulas were checked against rendered PDF pages on 2026-10-28.
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`; printed page = PDF page):
  * §1.8 (p. 23), Eqs. (1.85)–(1.88): the binary representation `k = ∑_{i∈[n]} k_i 2^i`, the
    value `k/2^m = (k_{n-1}⋯k_m.k_{m-1}⋯k_0)`, the fraction `k/2^n = (0.k_{n-1}⋯k_0)`, also
    written `0.k₁⋯k_n`, and "for a given floating number `0 ≤ a < 1` written as
    `a = (0.k₁⋯k_n k_{n+1}⋯)`, the number `(0.k₁⋯k_n)` is called the `n`-bit fixed point
    representation of `a`". Then "to represent `a` to additive precision `ε`, we will need
    `n = ⌈log₂ ε⌉` qubits" (printed so; issue FXP-1), and "Together with the reversible
    computational model, we can perform classical arithmetic operations, such as
    `(x, y) ↦ x + y`, `(x, y) ↦ xy`, `x ↦ x^α`, `x ↦ cos(x)` etc. using reversible quantum
    circuits. The number of ancilla qubits, and the number of elementary gates needed … is
    `O(poly(n))` (see [RP11, Chapter 6] …)": the cost is cited, not proved (issue FXP-2).
  * §4.3.2 (pp. 61–62), Eqs. (4.50)–(4.52): "Let `C > 0` be a lower bound to `λ₀`, so that
    `0 < C/λ_j < 1` for all `j`. Define `θ_j = (1/π) arcsin(C/λ_j)`, and `θ̃_j` be its `d'`-bit
    representation. Then `sin πθ̃_j ≡ C/λ̃_j ≈ C/λ_j`. Again for simplicity we assume `d'` is
    large enough so that the error of the fixed point representation is negligible in this step.
    The mapping `U_angle |0^{d'-d}⟩|λ_j⟩ = |θ̃_j⟩` can be implemented using classical arithmetics
    circuits in Section 1.8, which may require `poly(d')` gates and an additional working
    register of `poly(d')` qubits, which are not displayed here."
* VBE (arXiv:quant-ph/9511018v1), the plain adder, through item `ADDERS` (accepted).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers and bits** are CIRCUIT's: an `n`-bit label `x : Qubits n`, read as the integer
  `toNat x` with wire `0` most significant. Lin Lin's `k_i` in `k = ∑ k_i 2^i` is wire `n-1-i`,
  and the `i`-th binary digit `k_i` of `0.k₁⋯k_n` is wire `i-1`; QFT's `binFrac` uses the same
  order.
* **Fixed-point values**: `fixVal m x = toNat x / 2^m` (Eq. (1.86)) and
  `fracVal x = toNat x / 2^n` (Eq. (1.87)).
* **"Evaluated to `d'` bits"** is Lin Lin's `d'`-bit fixed-point representation (1.88): the
  truncation `trunc d' a`, whose value is `⌊2^{d'} a⌋ / 2^{d'}`; for `0 ≤ a < 1` it satisfies
  `trunc ≤ a < trunc + 2^{-d'}`. A function `f` is evaluated to `d'` bits on `d`-bit inputs by
  `x ↦ trunc d' (f (fracVal x))` (`evalBits`).
* **Reversible circuits** are CIRCUIT circuits of `X`, CNOT and Toffoli gates (ARITH's
  `InGateSet`), counted by `Circuit.size`, one per instruction (CIRCUIT note N1). The evaluation
  is the garbage-free form of Lin Lin (1.83): `|x⟩|y⟩|0⟩ ↦ |x⟩|y ⊕ F(x)⟩|0⟩`, input kept, work
  register returned to `|0⟩`. Classical functions are ARITH's Boolean circuits.
* **Costs.** The `poly(d, d')` cost of the block is not claimed (issue FXP-2): Lin Lin cites it
  without proof. What is claimed: a Boolean circuit of `g` gates gives a reversible circuit of at
  most `C · (g + d')` gates with `g` work qubits (ARITH and UNCOMPUTE's construction, Lin Lin
  §1.7), and fixed-point addition takes at most `C · d` gates (VBE, through ADDERS). Big-O is an
  explicit constant `C`, chosen first.
* **The HHL angle**: `hhlAngle C λ = arcsin(C/λ)/π`, Eq. (4.50), for `0 < C ≤ λ`.
-/

namespace QCertBench.FIXEDPOINT

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.ADDERS

noncomputable section

/-! ## Fixed-point numbers (Lin Lin §1.8) -/

/-- **Eq. (1.86)**: the number `k / 2^m` that the `n`-bit label `x` encodes when the binary point
is placed after its first `n - m` bits, `(k_{n-1}⋯k_m.k_{m-1}⋯k_0)` with `k = toNat x`. -/
def fixVal {n : ℕ} (m : ℕ) (x : Qubits n) : ℝ :=
  (toNat x : ℝ) / 2 ^ m

/-- **Eq. (1.87)**: the `n`-bit binary fraction `0.k₁⋯k_n = k / 2^n` with `k = toNat x`; digit
`k_i` is wire `i - 1`. -/
def fracVal {n : ℕ} (x : Qubits n) : ℝ :=
  fixVal n x

/-- **Eq. (1.88)**: the `n`-bit fixed-point representation of a real number `a`, the label of the
integer `⌊2^n a⌋` (reduced modulo `2^n`, which changes nothing for `0 ≤ a < 1`). For
`0 ≤ a < 1` its bits are the first `n` binary digits of `a` (`Truncation`). -/
def trunc (n : ℕ) (a : ℝ) : Qubits n :=
  (QFT.labelEquiv n).symm ⟨⌊(2 : ℝ) ^ n * a⌋₊ % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

/-- A function `f` evaluated to `d'` bits on `d`-bit inputs: `x ↦ trunc d' (f (fracVal x))`. -/
def evalBits (f : ℝ → ℝ) (d d' : ℕ) (x : Qubits d) : Qubits d' :=
  trunc d' (f (fracVal x))

/-- A function `f` of two fixed-point numbers, of `d₁` and `d₂` bits, evaluated to `d'` bits. -/
def evalBits2 (f : ℝ → ℝ → ℝ) (d₁ d₂ d' : ℕ) (x₁ : Qubits d₁) (x₂ : Qubits d₂) : Qubits d' :=
  trunc d' (f (fracVal x₁) (fracVal x₂))

/-- **Eq. (4.50)**: the HHL rotation angle `θ = (1/π) arcsin(C/λ)`. -/
def hhlAngle (C lam : ℝ) : ℝ :=
  Real.arcsin (C / lam) / Real.pi

/-! ## Claims -/

/-- **The representation** (Lin Lin Eqs. (1.85)–(1.87)). For every `n`-bit label `x`:
* (1.85) `toNat x = ∑_{i∈[n]} k_i 2^i`, where `k_i` is wire `n - 1 - i`;
* (1.86) `k/2^m = ∑_{i∈[n]} k_i 2^{i-m}` for `0 ≤ m ≤ n`;
* (1.87) `k/2^n = 0.k₁⋯k_n = ∑_{i=1}^{n} k_i 2^{-i}`, where `k_i` is wire `i - 1`, which is QFT's
  binary fraction `binFrac x n`;
* the value lies in `[0, 1)`, distinct labels have distinct values, and every `j/2^n` with
  `j < 2^n` is a value: the `n`-bit fractions are exactly the grid `{j/2^n : 0 ≤ j < 2^n}`. -/
def Representation : Prop :=
  (∀ (n : ℕ) (x : Qubits n), toNat x = ∑ i : Fin n, (x i.rev : ℕ) * 2 ^ (i : ℕ)) ∧
  (∀ (n m : ℕ) (x : Qubits n), m ≤ n →
    fixVal m x = ∑ i : Fin n, ((x i.rev : ℕ) : ℝ) * (2 : ℝ) ^ ((i : ℤ) - m)) ∧
  (∀ (n : ℕ) (x : Qubits n), fracVal x = ∑ i : Fin n, ((x i : ℕ) : ℝ) / 2 ^ ((i : ℕ) + 1)) ∧
  (∀ (n : ℕ) (x : Qubits n), fracVal x = QFT.binFrac x n) ∧
  (∀ (n : ℕ) (x : Qubits n), 0 ≤ fracVal x ∧ fracVal x < 1) ∧
  (∀ n : ℕ, Function.Injective (fracVal (n := n))) ∧
  (∀ n j : ℕ, j < 2 ^ n → ∃ x : Qubits n, fracVal x = (j : ℝ) / 2 ^ n)

/-- **The `n`-bit fixed-point representation** (Lin Lin Eq. (1.88)). For `0 ≤ a < 1` written as
`a = (0.k₁⋯k_n k_{n+1}⋯)`, the representation `trunc n a` is `(0.k₁⋯k_n)`: its bit on wire `i` is
the binary digit `k_{i+1} = ⌊2^{i+1} a⌋ mod 2` of `a`. Its value lies in `(a - 2^{-n}, a]`, and it
is the only `n`-bit label whose value does. -/
def Truncation : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 ≤ a → a < 1 →
    (∀ i : Fin n, ((trunc n a i : Fin 2) : ℕ) = ⌊(2 : ℝ) ^ ((i : ℕ) + 1) * a⌋₊ % 2) ∧
    fracVal (trunc n a) ≤ a ∧ a < fracVal (trunc n a) + 1 / 2 ^ n ∧
    ∀ x : Qubits n, fracVal x ≤ a → a < fracVal x + 1 / 2 ^ n → x = trunc n a

/-- **Precision** (Lin Lin §1.8, after Eq. (1.88): "to represent `a` to additive precision `ε`,
we will need `n = ⌈log₂ ε⌉` qubits", read as `⌈log₂ ε⁻¹⌉`; issue FXP-1). For every `ε > 0`, the
`n`-bit representation is within `ε` of every `a ∈ [0, 1)` exactly when `n ≥ ⌈log₂ ε⁻¹⌉` (a
negative ceiling meaning `0` bits). -/
def Precision : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
    (∀ a : ℝ, 0 ≤ a → a < 1 → a - fracVal (trunc n a) < ε) ↔ (⌈Real.logb 2 ε⁻¹⌉).toNat ≤ n

/-- **Classical functions are evaluated reversibly** (Lin Lin §1.8: "Together with the reversible
computational model, we can perform classical arithmetic operations … using reversible quantum
circuits"; §1.7, Eq. (1.83)). Every function `F` from `d ≥ 1` bits to `d'` bits is computed by
some Boolean circuit (item `ARITH`'s model), and there is a constant `C` such that every Boolean
circuit with `d` inputs, `d'` outputs and `g` gates has a circuit `R` of `X`, CNOT and Toffoli
gates with at most `C · (g + d')` gates and `g` work qubits that maps `|x⟩|y⟩|0⟩` to
`|x⟩|y ⊕ F(x)⟩|0⟩`. So the gate count and the work qubits are linear in the size of a classical
circuit for `F`; `poly(d, d')` classical circuits give `poly(d, d')` reversible ones. -/
def ClassicalEvaluation : Prop :=
  ∃ C : ℕ,
    (∀ (d d' : ℕ) (F : Qubits d → Qubits d'), 1 ≤ d →
      ∃ (g : ℕ) (c : BoolCircuit d d' g), c.eval = F) ∧
    ∀ (d d' g : ℕ) (c : BoolCircuit d d' g),
      ∃ R : Circuit Gate (d + d' + g),
        (∀ i ∈ R, InGateSet i) ∧ Circuit.size R ≤ C * (g + d') ∧
        ∀ (x : Qubits d) (y : Qubits d'),
          act (Circuit.eval (fun _ s => s.mat) R)
              (ket (Fin.append (Fin.append x y) (0 : Qubits g))) =
            ket (Fin.append (Fin.append x (y + c.eval x)) (0 : Qubits g))

/-- **Functions evaluated reversibly to `d'` bits** (the block; Lin Lin §1.8, "`x ↦ x^α`,
`x ↦ cos(x)` etc."). For every real function `f` and all `d ≥ 1`, `d'`, a circuit of `X`, CNOT
and Toffoli gates on input, output and a work register maps `|x⟩|y⟩|0⟩` to
`|x⟩|y ⊕ f̃(x)⟩|0⟩`, where `f̃(x) = trunc d' (f (fracVal x))` is the `d'`-bit representation of
`f` at the input's value; when `0 ≤ f(x) < 1`, its value lies in `(f(x) - 2^{-d'}, f(x)]`. No
gate count is claimed (issue FXP-2). -/
def FunctionEvaluation : Prop :=
  ∀ (f : ℝ → ℝ) (d d' : ℕ), 1 ≤ d →
    ∃ (w : ℕ) (R : Circuit Gate (d + d' + w)),
      (∀ i ∈ R, InGateSet i) ∧
      ∀ (x : Qubits d) (y : Qubits d'),
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append x y) (0 : Qubits w))) =
          ket (Fin.append (Fin.append x (y + evalBits f d d' x)) (0 : Qubits w)) ∧
        (0 ≤ f (fracVal x) → f (fracVal x) < 1 →
          fracVal (evalBits f d d' x) ≤ f (fracVal x) ∧
            f (fracVal x) < fracVal (evalBits f d d' x) + 1 / 2 ^ d')

/-- **Arithmetic of two numbers evaluated reversibly to `d'` bits** (Lin Lin §1.8,
"`(x, y) ↦ x + y`, `(x, y) ↦ xy`"): as `FunctionEvaluation`, for a function `f` of two
fixed-point numbers with `d₁` and `d₂` bits, stored one after the other in the input register
(`d₁ + d₂ ≥ 1`). -/
def FunctionEvaluation2 : Prop :=
  ∀ (f : ℝ → ℝ → ℝ) (d₁ d₂ d' : ℕ), 1 ≤ d₁ + d₂ →
    ∃ (w : ℕ) (R : Circuit Gate (d₁ + d₂ + d' + w)),
      (∀ i ∈ R, InGateSet i) ∧
      ∀ (x₁ : Qubits d₁) (x₂ : Qubits d₂) (y : Qubits d'),
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append (Fin.append x₁ x₂) y) (0 : Qubits w))) =
          ket (Fin.append (Fin.append (Fin.append x₁ x₂) (y + evalBits2 f d₁ d₂ d' x₁ x₂))
            (0 : Qubits w)) ∧
        (0 ≤ f (fracVal x₁) (fracVal x₂) → f (fracVal x₁) (fracVal x₂) < 1 →
          fracVal (evalBits2 f d₁ d₂ d' x₁ x₂) ≤ f (fracVal x₁) (fracVal x₂) ∧
            f (fracVal x₁) (fracVal x₂) < fracVal (evalBits2 f d₁ d₂ d' x₁ x₂) + 1 / 2 ^ d')

/-- **Fixed-point addition** (Lin Lin §1.8, "`(x, y) ↦ x + y`"; block edge `fixedpoint` →
`adders`): there is a constant `C` such that for every `d ≥ 1`, VBE's plain adder (item
`ADDERS`) on `d`-bit fractions `a`, `b` (the second register with a leading `0`) and `d` carry
qubits uses at most `C · d` gates of `X`, CNOT and Toffoli, and returns the exact sum as a
`(d + 1)`-bit number with one integer bit (Eq. (1.86) with `m = d`), the carries back in `|0⟩`. -/
def FixedPointAddition : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, 1 ≤ d →
    (∀ i ∈ plainAdder d, InGateSet i) ∧ Circuit.size (plainAdder d) ≤ C * d ∧
    ∀ a b : Qubits d, ∃ s : Qubits (d + 1),
      fixVal d s = fracVal a + fracVal b ∧
      act (Circuit.eval (fun _ g => g.mat) (plainAdder d))
          (ket (Fin.append (Fin.append a (Fin.cons (0 : Fin 2) b : Qubits (d + 1)))
            (0 : Qubits d))) =
        ket (Fin.append (Fin.append a s) (0 : Qubits d))

/-- **The scaled reciprocal and the HHL angle** (Lin Lin Eq. (4.50); the block's "`1/x` needs
inputs bounded away from 0 … and a fixed output range"). For inputs bounded below by `C > 0`,
`C/λ` lies in `(0, 1]`, and in `(0, 1)` when `C < λ` (Lin Lin: "so that `0 < C/λ_j < 1`"); the
angle `θ = arcsin(C/λ)/π` lies in `(0, 1/2]`, inside the fixed-point range `[0, 1)`, with
`sin πθ = C/λ` and `cos πθ = √(1 - C²/λ²)`. -/
def AngleRange : Prop :=
  ∀ C lam : ℝ, 0 < C → C ≤ lam →
    0 < C / lam ∧ C / lam ≤ 1 ∧ (C < lam → C / lam < 1) ∧
    0 < hhlAngle C lam ∧ hhlAngle C lam ≤ 1 / 2 ∧
    Real.sin (Real.pi * hhlAngle C lam) = C / lam ∧
    Real.cos (Real.pi * hhlAngle C lam) = Real.sqrt (1 - (C / lam) ^ 2)

/-- **The error of the angle propagates into the rotation** (Lin Lin Eq. (4.51),
"`sin πθ̃_j ≈ C/λ_j`", with the error that Lin Lin assumes negligible bounded; the block's "the
output error propagates into later rotation angles"). For `0 < C ≤ λ` and every `d'`, the
`d'`-bit representation `θ̃` of `θ = arcsin(C/λ)/π` satisfies `θ - 2^{-d'} < θ̃ ≤ θ`, and the
rotation amplitudes it gives are within `π/2^{d'}` of the exact ones:
`|sin πθ̃ - C/λ| < π/2^{d'}` and `|cos πθ̃ - √(1 - C²/λ²)| < π/2^{d'}`. -/
def AngleError : Prop :=
  ∀ (C lam : ℝ) (d' : ℕ), 0 < C → C ≤ lam →
    fracVal (trunc d' (hhlAngle C lam)) ≤ hhlAngle C lam ∧
    hhlAngle C lam < fracVal (trunc d' (hhlAngle C lam)) + 1 / 2 ^ d' ∧
    |Real.sin (Real.pi * fracVal (trunc d' (hhlAngle C lam))) - C / lam| < Real.pi / 2 ^ d' ∧
    |Real.cos (Real.pi * fracVal (trunc d' (hhlAngle C lam))) - Real.sqrt (1 - (C / lam) ^ 2)| <
      Real.pi / 2 ^ d'

/-- The statement of item `FIXEDPOINT`. -/
def Statement : Prop :=
  Representation ∧ Truncation ∧ Precision ∧ ClassicalEvaluation ∧ FunctionEvaluation ∧
    FunctionEvaluation2 ∧ FixedPointAddition ∧ AngleRange ∧ AngleError

end

end QCertBench.FIXEDPOINT
