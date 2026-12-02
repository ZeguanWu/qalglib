import QCertBench.ADDERS.Statement

/-!
# MODEXP: modular exponentiation (statement)

Item `MODEXP` (`items/MODEXP/ITEM.md`), library block `modexp`: "`|x⟩|0⟩ ↦ |x⟩|a^x mod N⟩` by
repeated squaring: controlled modular multiplications by `a^{2^j}`, each built from modular adders,
with intermediate garbage uncomputed. Schoolbook arithmetic gives `O(n³)` gates." The target is the
ARITH family's target for this block, Vedral–Barenco–Ekert §III C–D. This file defines the networks
of Figs. 5 and 6 and states the item's claims; it proves nothing. `QCertBench.MODEXP.Main` states
`statement : Statement`.

## Source

Formulas and figures were checked against rendered PDF pages on 2026-11-01.
* V. Vedral, A. Barenco, A. Ekert, *Quantum networks for elementary arithmetic operations*,
  arXiv:quant-ph/9511018v1 (library source `VBE`): §II (p. 2, Eqs. (4)–(7): multiply, exchange the
  registers, run backwards the multiplication by `a⁻¹ mod N`), §III C (p. 4, the controlled
  multiplier, Eq. (11)), §III D (p. 4, exponentiation, Eqs. (12)–(14)), §IV (p. 5, orders of growth
  and qubit counts), §V (p. 5, "when `a` and `N` are coprime"), Fig. 5 (p. 11), Fig. 6 (p. 12).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Gates, reversal, registers and the adder modulo `N`** are item `ADDERS`'s (accepted
  2026-10-28): `xC`, `cnotC`, `toffC`, `reversed`, `modAdderOn`, values read by `toNat` (first wire
  most significant). The gate count is CIRCUIT's `Circuit.size`, one per instruction.
* **Parameters.** `n`, `m`, the modulus `N` (a label of `n` qubits, so `N < 2^n`), the multiplier
  `a` and its inverse `b` modulo `N` are classical and are chosen before the network: the network
  is built from the digits of `N`, of `2^j a^{2^i} mod N` and of `2^j b^{2^i} mod N`. VBE §III D:
  the inverse powers "can be efficiently precomputed in a classical way"; that computation is not
  a part of the network and is not counted.
* **Values loaded.** VBE §III C loads "`2^i a`"; §IV says the register "always stores either `0`
  and `2^i a mod N`". The adder modulo `N` needs its input below `N`, so the value is
  `2^i a mod N` (`ITEM.md`, issue ARITH-9).
* **Registers**, in this order: `x` (`m` qubits, the exponent), `r` (`n` qubits, the result, Fig. 6's
  register labelled `1` at the input), `s` (`n + 1` qubits, Fig. 6's register labelled `0`, the
  second register of the adders), the temporary register `T` (`n` qubits, Fig. 5's middle `0`
  register), `W` (`n` qubits, the adders' temporary register holding `N`), the overflow qubit `t`
  and the carries (`n` qubits).
* **The swap** of Fig. 6 and of Eq. (14) ("swapping"; §II: "`S` is a unitary operation that
  exchanges the states of the two registers") is three CNOTs per digit, on the `n` digits of `r`
  and the low `n` digits of `s`. (Fig. 4's swaps in item `ADDERS` are rewiring; here the swaps do
  not come in pairs inside a block, and real gates keep the result in a fixed register.)
* **Big-O** is an explicit constant `C`, chosen before everything else (AGENTS.md §4).
-/

namespace QCertBench.MODEXP

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.ADDERS

noncomputable section

/-! ## The networks on any wires -/

/-- The `n` binary digits of `v`, least significant first (VBE §II: "the binary form"). -/
def digits (n v : ℕ) (i : Fin n) : Fin 2 :=
  ⟨v / 2 ^ (i : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The digits of a label read as a register of `n` qubits, least significant first. -/
def lsb {n : ℕ} (N : Qubits n) (i : Fin n) : Fin 2 :=
  N i.rev

/-- The number of `1` digits. -/
def weight {n : ℕ} (d : Fin n → Fin 2) : ℕ :=
  ∑ i, (d i : ℕ)

/-- The workspace of a controlled multiplier: the temporary register `T`, the adders' register `W`
holding `N`, the overflow qubit `t` and the carries `c`. -/
structure Work (M n : ℕ) where
  /-- Fig. 5's temporary register, loaded with `2^i a mod N` or `0`. -/
  T : Fin n → Fin M
  /-- The adder modulo `N`'s temporary register, holding `N`. -/
  W : Fin n → Fin M
  /-- The adder modulo `N`'s overflow qubit. -/
  t : Fin M
  /-- The carries of the plain adders. -/
  c : Fin n → Fin M

/-- Loading (VBE §III C): "the Toffoli gate" with "the control qubits `|c⟩` and `|x_i⟩`" on "the
appropriate target qubit in the register; the gate is applied each time value `1` appears in the
binary form of the number". Applied again, it resets the register. -/
def loadC {M n : ℕ} (c x : Fin M) (T : Fin n → Fin M) (d : Fin n → Fin 2) : Circuit Gate M :=
  (List.finRange n).flatMap fun j => if d j = 1 then toffC c x (T j) else []

/-- The rightmost elements of VBE Fig. 5: the conditional copy `y ← y ⊕ x` when `c = 0`, "an array
of Toffoli gates" between two NOT gates on the control `c`. -/
def copyC {M n : ℕ} (c : Fin M) (X : Fin n → Fin M) (Y : Fin (n + 1) → Fin M) : Circuit Gate M :=
  xC c ++ (List.finRange n).flatMap (fun i => toffC c (X i) (Y i.castSucc)) ++ xC c

/-- **The controlled multiplier modulo `N`** (VBE Fig. 5, §III C): for each digit `i` of the input
`X`, from the least significant, load `2^i A mod N` into `T` under the controls `c, x_i`, add `T`
into `Y` modulo `N`, and unload `T`; then the conditional copy. -/
def ctrlMultOn {M n : ℕ} (w : Work M n) (N : Qubits n) (c : Fin M) (X : Fin n → Fin M)
    (Y : Fin (n + 1) → Fin M) (A : ℕ) : Circuit Gate M :=
  (List.finRange n).flatMap (fun i =>
      loadC c (X i) w.T (digits n (2 ^ (i : ℕ) * A % toNat N)) ++
        modAdderOn w.T Y w.W w.t w.c (lsb N) ++
        loadC c (X i) w.T (digits n (2 ^ (i : ℕ) * A % toNat N))) ++
    copyC c X Y

/-- The exchange of two registers (VBE §II, Eq. (5); §III D, Eq. (14) "swapping"): three CNOTs per
digit. -/
def swapOn {M n : ℕ} (P Q : Fin n → Fin M) : Circuit Gate M :=
  (List.finRange n).flatMap fun i => cnotC (P i) (Q i) ++ cnotC (Q i) (P i) ++ cnotC (P i) (Q i)

/-- **One stage of exponentiation** (VBE Eq. (14), Fig. 6): the controlled multiplier by `A` with
input `P` and output `Q`, the swap, and the controlled multiplier by `B` (the inverse of `A` modulo
`N`) run backwards. -/
def stageOn {M n : ℕ} (w : Work M n) (N : Qubits n) (c : Fin M) (P : Fin n → Fin M)
    (Q : Fin (n + 1) → Fin M) (A B : ℕ) : Circuit Gate M :=
  ctrlMultOn w N c P Q A ++ swapOn P (Q ∘ Fin.castSucc) ++ reversed (ctrlMultOn w N c P Q B)

/-- **Exponentiation** (VBE Fig. 6, §III D): the `m` stages, from the least significant digit `x_i`
of the exponent, with the multiplier `a^{2^i}` and the inverse `b^{2^i}`. -/
def expOn {M n m : ℕ} (w : Work M n) (N : Qubits n) (X : Fin m → Fin M) (P : Fin n → Fin M)
    (Q : Fin (n + 1) → Fin M) (a b : ℕ) : Circuit Gate M :=
  (List.finRange m).flatMap fun i => stageOn w N (X i) P Q (a ^ 2 ^ (i : ℕ)) (b ^ 2 ^ (i : ℕ))

/-- Preparing a classical value: a NOT gate on the wire of each digit that is `1`. -/
def setC {M n : ℕ} (R : Fin n → Fin M) (d : Fin n → Fin 2) : Circuit Gate M :=
  (List.finRange n).flatMap fun i => if d i = 1 then xC (R i) else []

/-! ## The registers `x, r, s, T, W, t, c` -/

/-- The number of wires: `m` for the exponent, `n` for the result, `n + 1` for the second register,
`n` each for `T`, `W` and the carries, and the overflow qubit. -/
abbrev Wires (m n : ℕ) : ℕ := m + n + (n + 1) + n + n + 1 + n

/-- Digit `i` of the exponent register `x`. -/
def xW (m n : ℕ) (i : Fin m) : Fin (Wires m n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd n (Fin.castAdd (n + 1)
    (Fin.castAdd n i.rev)))))

/-- Digit `i` of the result register `r`. -/
def rW (m n : ℕ) (i : Fin n) : Fin (Wires m n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd n (Fin.castAdd (n + 1)
    (Fin.natAdd m i.rev)))))

/-- Digit `i` of the second register `s`. -/
def sW (m n : ℕ) (i : Fin (n + 1)) : Fin (Wires m n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd n (Fin.natAdd (m + n) i.rev))))

/-- The workspace on the registers `T, W, t, c`. -/
def workW (m n : ℕ) : Work (Wires m n) n where
  T i := Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.natAdd (m + n + (n + 1)) i.rev)))
  W i := Fin.castAdd n (Fin.castAdd 1 (Fin.natAdd (m + n + (n + 1) + n) i.rev))
  t := Fin.castAdd n (Fin.natAdd (m + n + (n + 1) + n + n) 0)
  c i := Fin.natAdd (m + n + (n + 1) + n + n + 1) i.rev

/-- The basis label with the given contents of the registers `x, r, s, T, W, t, c`. -/
def label {m n : ℕ} (x : Qubits m) (r : Qubits n) (s : Qubits (n + 1)) (T W : Qubits n)
    (t : Qubits 1) (c : Qubits n) : Qubits (Wires m n) :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append x r) s) T) W) t) c

/-- **The controlled multiplier** (VBE Fig. 5) on the registers, with the one-qubit register `x`
as the control `c`, input `r` and output `s`. -/
def ctrlMult (n : ℕ) (N : Qubits n) (A : ℕ) : Circuit Gate (Wires 1 n) :=
  ctrlMultOn (workW 1 n) N (xW 1 n 0) (rW 1 n) (sW 1 n) A

/-- **One stage** (VBE Eq. (14)) on the registers, with the one-qubit register `x` as the control. -/
def stage (n : ℕ) (N : Qubits n) (A B : ℕ) : Circuit Gate (Wires 1 n) :=
  stageOn (workW 1 n) N (xW 1 n 0) (rW 1 n) (sW 1 n) A B

/-- **The network of VBE Fig. 6** on the registers. -/
def modExp (n m : ℕ) (N : Qubits n) (a b : ℕ) : Circuit Gate (Wires m n) :=
  expOn (workW m n) N (xW m n) (rW m n) (sW m n) a b

/-- **The block's map on `|x⟩|0⟩`**: VBE's "setting initially the result register to `|1⟩`", and
loading `W` with `N`, around the network of Fig. 6; `W` is cleared at the end, so that every
register but `x` and `r` starts and ends in `|0⟩`. -/
def modExpZero (n m : ℕ) (N : Qubits n) (a b : ℕ) : Circuit Gate (Wires m n) :=
  setC (rW m n) (digits n 1) ++ setC (workW m n).W (lsb N) ++ modExp n m N a b ++
    setC (workW m n).W (lsb N)

/-! ## Claims -/

/-- **The number-theoretic hypothesis** (VBE §II: "if `a` and `N` are coprime"; "`a⁻¹ mod N`, the
inverse of `a` modulo `N`"; §V). The inverses used by the networks exist exactly for coprime `a`
and `N`. The claims below assume `a * b ≡ 1 [MOD N]` for the given `b`, which therefore also says
that `a` and `N` are coprime. -/
def InverseExists : Prop :=
  ∀ a N : ℕ, (∃ b, a * b ≡ 1 [MOD N]) ↔ Nat.Coprime a N

/-- **The controlled multiplier modulo `N`** (VBE Eq. (11), Fig. 5): `|c; x, 0⟩ ↦ |c; x, a x mod N⟩`
if `c = 1` and `|c; x, x⟩` if `c = 0`, on every `n`-digit `x` (for `N > 0`; here `A` is VBE's `a`
and need not be coprime to `N`). The temporary register, `W`, `t` and the carries return to `|0⟩`,
`|N⟩`, `|0⟩` and `|0⟩`, jointly with the result. -/
def CtrlMult : Prop :=
  ∀ (n : ℕ) (N : Qubits n) (A : ℕ), 0 < toNat N → ∀ (c : Qubits 1) (x : Qubits n),
    ∃ y : Qubits (n + 1), toNat y = (if c 0 = 1 then A * toNat x % toNat N else toNat x) ∧
      act (Circuit.eval (fun _ g => g.mat) (ctrlMult n N A)) (ket (label c x 0 0 N 0 0)) =
        ket (label c x y 0 N 0 0)

/-- **One stage of exponentiation** (VBE Eqs. (12)–(14)): for `v < N` and `A B ≡ 1` modulo `N`,
`|c; v, 0⟩ ↦ |c; A v mod N, 0⟩` if `c = 1` and `|c; v, 0⟩` if `c = 0`. Eq. (14) writes this with
`v = a^{2^0 x_0 + … + 2^{i-1} x_{i-1}}` and `A = a^{2^i}`. The register `s`, which held the
intermediate value, returns to `|0⟩` jointly with the result. -/
def Stage : Prop :=
  ∀ (n : ℕ) (N : Qubits n) (A B : ℕ), A * B ≡ 1 [MOD toNat N] →
    ∀ (c : Qubits 1) (v : Qubits n), toNat v < toNat N →
    ∃ r : Qubits n, toNat r = (if c 0 = 1 then A * toNat v % toNat N else toNat v) ∧
      act (Circuit.eval (fun _ g => g.mat) (stage n N A B)) (ket (label c v 0 0 N 0 0)) =
        ket (label c r 0 0 N 0 0)

/-- **Modular exponentiation** (VBE §III D, Fig. 6): the network maps
`|x; 1, 0⟩ ↦ |x; a^x mod N, 0⟩` for every `m`-digit `x`, with `T`, `W`, `t` and the carries
returning to `|0⟩`, `|N⟩`, `|0⟩` and `|0⟩`, jointly with the result. It needs `2 ≤ N` (`1` must be
a residue) and the inverse `b` of `a` modulo `N`. -/
def ModExp : Prop :=
  ∀ (n m : ℕ) (N : Qubits n) (a b : ℕ), 2 ≤ toNat N → a * b ≡ 1 [MOD toNat N] →
    ∀ (x : Qubits m) (one : Qubits n), toNat one = 1 →
    ∃ r : Qubits n, toNat r = a ^ toNat x % toNat N ∧
      act (Circuit.eval (fun _ g => g.mat) (modExp n m N a b)) (ket (label x one 0 0 N 0 0)) =
        ket (label x r 0 0 N 0 0)

/-- **The block's map** (block `modexp`): `|x⟩|0⟩ ↦ |x⟩|a^x mod N⟩`, with every other register
starting and ending in `|0⟩`, jointly with the result. -/
def ModExpZero : Prop :=
  ∀ (n m : ℕ) (N : Qubits n) (a b : ℕ), 2 ≤ toNat N → a * b ≡ 1 [MOD toNat N] →
    ∀ x : Qubits m,
    ∃ r : Qubits n, toNat r = a ^ toNat x % toNat N ∧
      act (Circuit.eval (fun _ g => g.mat) (modExpZero n m N a b)) (ket (label x 0 0 0 0 0 0)) =
        ket (label x r 0 0 0 0 0)

/-- **The action on a superposition of exponents**, which the users `orderfind` and `dlog` need
(VBE §II, "computation is defined as a unitary evolution"; Shor §5): the network's operator is
unitary, and it maps `Σ_x ψ_x |x⟩|0⟩` to `Σ_x ψ_x |x⟩|a^x mod N⟩`, for one function `f` of `x` and
every amplitude vector `ψ`. -/
def Superposition : Prop :=
  ∀ (n m : ℕ) (N : Qubits n) (a b : ℕ), 2 ≤ toNat N → a * b ≡ 1 [MOD toNat N] →
    Circuit.eval (fun _ g => g.mat) (modExpZero n m N a b) ∈
        Matrix.unitaryGroup (Qubits (Wires m n)) ℂ ∧
      ∃ f : Qubits m → Qubits n, (∀ x, toNat (f x) = a ^ toNat x % toNat N) ∧
        ∀ ψ : Qubits m → ℂ,
          act (Circuit.eval (fun _ g => g.mat) (modExpZero n m N a b))
              (∑ x, ψ x • ket (label x 0 0 0 0 0 0)) =
            ∑ x, ψ x • ket (label x (f x) 0 0 0 0 0)

/-- **The gate set** (VBE §III, Fig. 1): every gate is a NOT, a Control-NOT or a Toffoli gate. -/
def GateSet : Prop :=
  ∀ (n m : ℕ) (N : Qubits n) (a b A B : ℕ),
    (∀ i ∈ ctrlMult n N A, InGateSet i) ∧ (∀ i ∈ stage n N A B, InGateSet i) ∧
      (∀ i ∈ modExp n m N a b, InGateSet i) ∧ ∀ i ∈ modExpZero n m N a b, InGateSet i

/-- **The qubit count of the network as drawn**: `m + 5n + 2` wires, so `7n + 2` for VBE's `m = 2n`.
VBE §IV print `7n + 1`, leaving out the top qubit of the second register and rounding the carries
up (`ITEM.md`, issue ARITH-3). -/
def QubitCount : Prop :=
  (∀ m n, Wires m n = m + 5 * n + 2) ∧ ∀ n, Wires (2 * n) n = 7 * n + 2

/-- The gate count of the adder modulo `N`: five plain adders of `8n - 2` gates, the four single
gates of Fig. 4, and two conditional resets. -/
def modAdderSize {n : ℕ} (N : Qubits n) : ℕ :=
  5 * (8 * n - 2) + 4 + 2 * weight (lsb N)

/-- The gate count of the controlled multiplier: for each digit, two loads and an adder modulo `N`;
then `n` Toffoli gates and two NOT gates. -/
def multSize {n : ℕ} (N : Qubits n) (A : ℕ) : ℕ :=
  ∑ j : Fin n, (2 * weight (digits n (2 ^ (j : ℕ) * A % toNat N)) + modAdderSize N) + n + 2

/-- **The exact gate counts** of the same programs (`Circuit.size`; VBE give only orders of growth),
for `n ≥ 1`. -/
def ExactSize : Prop :=
  ∀ (n m : ℕ) (N : Qubits n) (a b A B : ℕ), 1 ≤ n →
    Circuit.size (ctrlMult n N A) = multSize N A ∧
    Circuit.size (stage n N A B) = multSize N A + 3 * n + multSize N B ∧
    Circuit.size (modExp n m N a b) =
      ∑ i : Fin m, (multSize N (a ^ 2 ^ (i : ℕ)) + 3 * n + multSize N (b ^ 2 ^ (i : ℕ))) ∧
    Circuit.size (modExpZero n m N a b) =
      Circuit.size (modExp n m N a b) + 1 + 2 * weight (lsb N)

/-- **The orders of growth** (VBE §IV: "the controlled modular multiplication contains `n`
controlled modular additions, and thus requires of the order of `n²` elementary operations.
Similarly the network for exponentiation contains of the order of `n` controlled modular
multiplications and the total number of elementary operations is of the order of `n³`"): there is a
constant `C`, chosen first, such that for every `n ≥ 1` the multiplier has at most `C n²` gates, and
for every `κ` and every `m ≤ κ n` (VBE and Shor: `m = 2n`) the networks have at most `C κ n³` and
`C (κ + 1) n³` gates. -/
def CubicSize : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (N : Qubits n) (A : ℕ), 1 ≤ n →
    Circuit.size (ctrlMult n N A) ≤ C * n ^ 2 ∧
    ∀ (κ m a b : ℕ), m ≤ κ * n →
      Circuit.size (modExp n m N a b) ≤ C * κ * n ^ 3 ∧
      Circuit.size (modExpZero n m N a b) ≤ C * (κ + 1) * n ^ 3

/-- The statement of item `MODEXP`. -/
def Statement : Prop :=
  InverseExists ∧ CtrlMult ∧ Stage ∧ ModExp ∧ ModExpZero ∧ Superposition ∧ GateSet ∧ QubitCount ∧
    ExactSize ∧ CubicSize

end

end QCertBench.MODEXP
