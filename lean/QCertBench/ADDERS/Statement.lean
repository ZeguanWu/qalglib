import QCertBench.ARITH.Basic

/-!
# ADDERS: quantum adders and comparators (statement)

Item `ADDERS` (`items/ADDERS/ITEM.md`), library block `adders`: "Reversible circuits for
`|a⟩|b⟩ ↦ |a⟩|a+b⟩` and for comparison: ripple-carry adders with `O(n)` gates
(Vedral–Barenco–Ekert; Cuccaro et al. with one ancilla) and the QFT adder (Draper)". The target is
the ARITH family's adder target, Vedral–Barenco–Ekert §III A–B: the plain adder and the adder
modulo `N`. This file defines their networks (Figs. 2–4) and states the item's claims; it proves
nothing. `QCertBench.ADDERS.Main` states `statement : Statement`.

## Source

Formulas and figures were checked against rendered PDF pages on 2026-10-28.
* V. Vedral, A. Barenco, A. Ekert, *Quantum networks for elementary arithmetic operations*,
  arXiv:quant-ph/9511018v1 (library source `VBE`): §II (p. 2, registers
  `|a⟩ = |a_n⟩ ⋯ |a_0⟩` with value `Σ 2^i a_i`), §III (p. 2, the elementary gates NOT,
  Control-NOT and Toffoli of Fig. 1), §III A (p. 3, the plain adder, Eq. (9), and its reversal),
  §III B (pp. 3–4, the adder modulo `N`, Eq. (10)), §IV (p. 5, "the number of elementary gates in
  the plain adder, the modular addition … scales linearly with `n`"), Fig. 2 (p. 8, the plain
  adder network), Fig. 3 (p. 9, the CARRY and SUM networks), Fig. 4 (p. 10, the adder modulo `N`).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Gates.** VBE's elementary gates NOT, Control-NOT and Toffoli (Fig. 1) are item `ARITH`'s gate
  set (`InGateSet`): `ARITH.xC t`, `ARITH.cnotC s t` and `ARITH.toffC a b t` place one `X`, CNOT or
  Toffoli gate on the given wires (accepted with item `ARITH`; on wires that are not distinct they
  place nothing, which never happens in the networks below). The gate count is CIRCUIT's
  `Circuit.size`, one per instruction.
* **Reversed networks.** VBE: "a network with a bar on the left side represents the reversed
  sequence of elementary gates" (Fig. 2) and "if we apply each gate of the network in the reversed
  order" (§III A). Here this is CIRCUIT's inverse circuit, `Circuit.inverse` with `Gate.adjoint`;
  the three gates are their own adjoints, so it is the reversed sequence of the same gates.
* **Registers.** A register holds a number in binary, VBE's `a = Σ 2^i a_i`, read by CIRCUIT's
  `toNat` (first wire most significant): digit `i` of an `m`-qubit register is its wire
  `Fin.rev i`. Numbers `a` have `n` digits and the second register `n + 1` qubits (§III A: "if
  both `a` and `b` are encoded on `n` qubits, the second register should be of size `n + 1`").
  Fig. 2 numbers the digits `0, …, n` instead; here they are `0, …, n - 1`.
* **The plain adder** (Fig. 2) acts on the registers `a` (`n` qubits), `b` (`n + 1` qubits) and
  the carries `c_0, …, c_{n-1}` (`n` qubits, all `0` before and after), in that order. Fig. 2
  draws the wires of the three registers interleaved; the order of wires is a representation
  choice.
* **The adder modulo `N`** (Fig. 4) acts on the registers `a` (`n` qubits), `b` (`n + 1`
  qubits), the temporary register loaded with `N` (`n` qubits), the temporary qubit `t`, and the
  carries of its plain adders (`n` qubits), in that order. Fig. 4 swaps the first register with
  the temporary register and later swaps them back, drawn as crossing wires; here the networks in
  between act on the temporary register's wires instead (the same map, with no gates for the
  swaps). The network depends on the classical parameter `N`: the conditional resets of the
  register holding `N` are CNOTs on the wires of the digits of `N` that are `1` (Fig. 4 caption).
* **Big-O** is an explicit constant `C`, chosen before everything else (AGENTS.md §4).
-/

namespace QCertBench.ADDERS

open QCertBench.CIRCUIT QCertBench.ARITH

noncomputable section

/-! ## The networks -/

/-- The reversed network: CIRCUIT's inverse circuit, the reversed sequence of adjoint gates; `X`,
CNOT and Toffoli are their own adjoints (VBE Fig. 2 caption, §III A). -/
def reversed {M : ℕ} (C : Circuit Gate M) : Circuit Gate M :=
  Circuit.inverse (fun _ g => g.adjoint) C

/-- **CARRY** (VBE Fig. 3 i) on the wires `c, a, b, c'` (top to bottom): a Toffoli gate with
controls `a, b` and target `c'`, a CNOT from `a` to `b`, and a Toffoli gate with controls `c, b`
and target `c'`. -/
def carryC {M : ℕ} (c a b c' : Fin M) : Circuit Gate M :=
  toffC a b c' ++ cnotC a b ++ toffC c b c'

/-- **SUM** (VBE Fig. 3 ii) on the wires `c, a, b`: a CNOT from `a` to `b`, then a CNOT from `c`
to `b`. -/
def sumC {M : ℕ} (c a b : Fin M) : Circuit Gate M :=
  cnotC a b ++ cnotC c b

/-- The plain adder network of VBE Fig. 2 on numbers with `k + 1` digits. Digit `i` of the first
number is on the wire `A i`, digit `i` of the second register on `B i` (`B (k + 1)` is its most
significant qubit), and the carry `c_i` on `c i`. It is CARRY on `c_0, a_0, b_0, c_1`, then the
same network for the digits `1, …, k` (with `c_1` as their incoming carry), then CARRY reversed and
SUM on `c_0, a_0, b_0`. For the last digit the network is CARRY into the most significant qubit of
the second register, a CNOT from `a` to `b`, and SUM. Unfolded, this is Fig. 2: CARRY on every
digit from the least significant up, the CNOT and SUM on the last digit, then CARRY reversed and
SUM on every other digit from the most significant down. -/
def ripple {M : ℕ} : (k : ℕ) → (Fin (k + 1) → Fin M) → (Fin (k + 2) → Fin M) →
    (Fin (k + 1) → Fin M) → Circuit Gate M
  | 0, A, B, c => carryC (c 0) (A 0) (B 0) (B 1) ++ cnotC (A 0) (B 0) ++ sumC (c 0) (A 0) (B 0)
  | k + 1, A, B, c =>
    carryC (c 0) (A 0) (B 0) (c 1) ++ ripple k (A ∘ Fin.succ) (B ∘ Fin.succ) (c ∘ Fin.succ) ++
      reversed (carryC (c 0) (A 0) (B 0) (c 1)) ++ sumC (c 0) (A 0) (B 0)

/-- The plain adder network (VBE Fig. 2) for `n`-digit numbers on the wires `A`, `B`, `c`; it has
no gate when `n = 0`. -/
def adderOn {M : ℕ} : (n : ℕ) → (Fin n → Fin M) → (Fin (n + 1) → Fin M) → (Fin n → Fin M) →
    Circuit Gate M
  | 0, _, _, _ => []
  | k + 1, A, B, c => ripple k A B c

/-- The conditional reset of VBE Fig. 4 (caption: "the first register is set to `|0⟩` if the value
of the temporary qubit `|t⟩` is 1 … easily done with Control-NOT gates, as we know that the first
register is in the state `|N⟩`"): a CNOT from `t` to the wire `W i` of every digit `i` with
`d i = 1`, where `d` are the digits of `N`. -/
def resetC {M n : ℕ} (t : Fin M) (W : Fin n → Fin M) (d : Fin n → Fin 2) : Circuit Gate M :=
  (List.finRange n).flatMap fun i => if d i = 1 then cnotC t (W i) else []

/-- The adder modulo `N` (VBE Fig. 4) on the wires `A` (the first register, `a`), `B` (the second
register), `W` (the temporary register loaded with `N`), `t` (the temporary qubit) and `c` (the
carries), where `d` are the digits of `N`. In time order:
1. the plain adder on `A, B`;
2. the plain adder on `W, B` reversed (Fig. 4 swaps the first and the temporary register; here
   the networks act on `W` until the swap back);
3. the most significant qubit of `B` "copied" into `t` through a CNOT, between two NOT gates on
   that qubit (Fig. 4);
4. the conditional reset of `W`;
5. the plain adder on `W, B`;
6. the conditional reset of `W` again ("resets the first register to its original value");
7. the plain adder on `A, B` reversed;
8. a CNOT from the most significant qubit of `B` to `t`;
9. the plain adder on `A, B`. -/
def modAdderOn {M n : ℕ} (A : Fin n → Fin M) (B : Fin (n + 1) → Fin M) (W : Fin n → Fin M)
    (t : Fin M) (c : Fin n → Fin M) (d : Fin n → Fin 2) : Circuit Gate M :=
  adderOn n A B c ++ reversed (adderOn n W B c) ++
    xC (B (Fin.last n)) ++ cnotC (B (Fin.last n)) t ++ xC (B (Fin.last n)) ++
    resetC t W d ++ adderOn n W B c ++ resetC t W d ++
    reversed (adderOn n A B c) ++ cnotC (B (Fin.last n)) t ++ adderOn n A B c

/-! ## Registers -/

/-- Digit `i` of `a` in the plain adder's registers `a, b, c`. -/
def plainA (n : ℕ) (i : Fin n) : Fin (n + (n + 1) + n) :=
  Fin.castAdd n (Fin.castAdd (n + 1) i.rev)

/-- Digit `i` of `b` in the plain adder's registers `a, b, c`. -/
def plainB (n : ℕ) (i : Fin (n + 1)) : Fin (n + (n + 1) + n) :=
  Fin.castAdd n (Fin.natAdd n i.rev)

/-- Carry `c_i` in the plain adder's registers `a, b, c`. -/
def plainC (n : ℕ) (i : Fin n) : Fin (n + (n + 1) + n) :=
  Fin.natAdd (n + (n + 1)) i.rev

/-- **The plain adder** (VBE Fig. 2) on the registers `a` (`n` qubits), `b` (`n + 1` qubits) and
the carries (`n` qubits). -/
def plainAdder (n : ℕ) : Circuit Gate (n + (n + 1) + n) :=
  adderOn n (plainA n) (plainB n) (plainC n)

/-- **The subtractor**, the plain adder reversed (VBE §III A: "if we apply each gate of the network
in the reversed order"; §III B: "a subtractor (i.e. an adder whose network is run backwards)"). -/
def subtractor (n : ℕ) : Circuit Gate (n + (n + 1) + n) :=
  reversed (plainAdder n)

/-- Digit `i` of `a` in the modular adder's registers `a, b, N, t, c`. -/
def modA (n : ℕ) (i : Fin n) : Fin (n + (n + 1) + n + 1 + n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd (n + 1) i.rev)))

/-- Digit `i` of `b` in the modular adder's registers `a, b, N, t, c`. -/
def modB (n : ℕ) (i : Fin (n + 1)) : Fin (n + (n + 1) + n + 1 + n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.natAdd n i.rev)))

/-- Digit `i` of the temporary register holding `N`, in the registers `a, b, N, t, c`. -/
def modN (n : ℕ) (i : Fin n) : Fin (n + (n + 1) + n + 1 + n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.natAdd (n + (n + 1)) i.rev))

/-- The temporary qubit `t` in the registers `a, b, N, t, c`. -/
def modT (n : ℕ) : Fin (n + (n + 1) + n + 1 + n) :=
  Fin.castAdd n (Fin.natAdd (n + (n + 1) + n) 0)

/-- Carry `c_i` in the registers `a, b, N, t, c`. -/
def modC (n : ℕ) (i : Fin n) : Fin (n + (n + 1) + n + 1 + n) :=
  Fin.natAdd (n + (n + 1) + n + 1) i.rev

/-- **The adder modulo `N`** (VBE Fig. 4) on the registers `a` (`n` qubits), `b` (`n + 1`
qubits), the temporary register loaded with `N` (`n` qubits), the temporary qubit `t` and the
carries (`n` qubits), for the number `N` with the `n`-qubit label `N` (digit `i` is `N i.rev`). -/
def modAdder (n : ℕ) (N : Qubits n) : Circuit Gate (n + (n + 1) + n + 1 + n) :=
  modAdderOn (modA n) (modB n) (modN n) (modT n) (modC n) fun i => N i.rev

/-! ## Claims -/

/-- The carry of the sum of three bits: `1` when at least two of them are `1`. -/
def carryBit (a b c : Fin 2) : Fin 2 :=
  if 2 ≤ (a : ℕ) + b + c then 1 else 0

/-- **The CARRY and SUM networks** (VBE Fig. 3, §III A). CARRY maps `|c, a, b, c'⟩` to
`|c, a, a ⊕ b, c' ⊕ carry(a, b, c)⟩` ("the carry operation perturbs the state of the qubit `b`",
Fig. 3 caption), and SUM maps `|c, a, b⟩` to `|c, a, a ⊕ b ⊕ c⟩` ("`b_i ← a_i XOR b_i XOR c_{i-1}`",
"the summation of three qubits modulo 2"). In `Fin 2`, `+` is XOR. VBE print the carry relation as
"`c_i ← a_i AND b_i AND c_{i-1}`", which is false; the network computes the carry (`ITEM.md`,
issue ARITH-5). -/
def CarrySum : Prop :=
  (∀ c a b c' : Fin 2,
      act (Circuit.eval (fun _ g => g.mat) (carryC (0 : Fin 4) 1 2 3)) (ket ![c, a, b, c']) =
        ket ![c, a, a + b, c' + carryBit a b c]) ∧
    ∀ c a b : Fin 2,
      act (Circuit.eval (fun _ g => g.mat) (sumC (0 : Fin 3) 1 2)) (ket ![c, a, b]) =
        ket ![c, a, a + b + c]

/-- **The plain adder** (VBE Eq. (9), Fig. 2): `|a, b⟩ ↦ |a, a + b⟩` for `n`-digit numbers `a`
and `b`, with `b` in a register of `n + 1` qubits; the carries start and end in `|0⟩`. -/
def PlainAdder : Prop :=
  ∀ (n : ℕ) (a : Qubits n) (b : Qubits (n + 1)), toNat b < 2 ^ n →
    ∃ s : Qubits (n + 1), toNat s = toNat a + toNat b ∧
      act (Circuit.eval (fun _ g => g.mat) (plainAdder n))
          (ket (Fin.append (Fin.append a b) (0 : Qubits n))) =
        ket (Fin.append (Fin.append a s) (0 : Qubits n))

/-- **The plain adder on every input**: for any content `b` of the second register, it adds `a`
modulo `2^{n+1}`. VBE §III B feeds the plain adder a second register whose most significant qubit
may be `1` (after the subtraction of `N`), and VBE §III A's description of the reversed network
(`2^{n+1} - (b - a)`) is this case run backwards. -/
def PlainAdderWrap : Prop :=
  ∀ (n : ℕ) (a : Qubits n) (b : Qubits (n + 1)),
    ∃ s : Qubits (n + 1), toNat s = (toNat a + toNat b) % 2 ^ (n + 1) ∧
      act (Circuit.eval (fun _ g => g.mat) (plainAdder n))
          (ket (Fin.append (Fin.append a b) (0 : Qubits n))) =
        ket (Fin.append (Fin.append a s) (0 : Qubits n))

/-- **The reversed adder and comparison** (VBE §III A, last paragraph, as its network supports it).
On `|a, b⟩` with `n`-digit `a` and `b`, the reversed network outputs `|a, b - a⟩` when `a ≤ b` and
`|a, 2^{n+1} - (a - b)⟩` when `b < a`, so the most significant qubit of the second register (its
first wire) is `1` exactly when `b < a`: "by checking this overflow bit it is therefore possible to
compare the two numbers". VBE print `(a, a - b)` when `a ≥ b` and `(a, 2^{n+1} - (b - a))` when
`a < b`, with `a` and `b` exchanged (`ITEM.md`, issue ARITH-6). -/
def Subtractor : Prop :=
  ∀ (n : ℕ) (a : Qubits n) (b : Qubits (n + 1)), toNat b < 2 ^ n →
    ∃ s : Qubits (n + 1),
      act (Circuit.eval (fun _ g => g.mat) (subtractor n))
          (ket (Fin.append (Fin.append a b) (0 : Qubits n))) =
        ket (Fin.append (Fin.append a s) (0 : Qubits n)) ∧
      (toNat a ≤ toNat b → toNat s = toNat b - toNat a) ∧
      (toNat b < toNat a → toNat s = 2 ^ (n + 1) - (toNat a - toNat b)) ∧
      (s 0 = 1 ↔ toNat b < toNat a)

/-- **The adder modulo `N`** (VBE Eq. (10), Fig. 4): `|a, b⟩ ↦ |a, a + b mod N⟩` for
`0 ≤ a, b < N` (issue ARITH-2: the precondition is a hypothesis). The temporary register holding
`N`, the temporary qubit `t` and the carries are returned to `|N⟩`, `|0⟩` and `|0⟩`, jointly with
the result. -/
def ModularAdder : Prop :=
  ∀ (n : ℕ) (N a : Qubits n) (b : Qubits (n + 1)), toNat a < toNat N → toNat b < toNat N →
    ∃ s : Qubits (n + 1), toNat s = (toNat a + toNat b) % toNat N ∧
      act (Circuit.eval (fun _ g => g.mat) (modAdder n N))
          (ket (Fin.append (Fin.append (Fin.append (Fin.append a b) N) (0 : Qubits 1))
            (0 : Qubits n))) =
        ket (Fin.append (Fin.append (Fin.append (Fin.append a s) N) (0 : Qubits 1))
          (0 : Qubits n))

/-- **The gate set** (VBE §III, Fig. 1): every gate of the plain adder, the subtractor and the
adder modulo `N` is a NOT, a Control-NOT or a Toffoli gate. -/
def GateSet : Prop :=
  ∀ (n : ℕ) (N : Qubits n), (∀ i ∈ plainAdder n, InGateSet i) ∧
    (∀ i ∈ subtractor n, InGateSet i) ∧ ∀ i ∈ modAdder n N, InGateSet i

/-- **Linear size** (VBE §IV: "the number of elementary gates in the plain adder, the modular
addition … scales linearly with `n`"): there is a constant `C` such that for every `n ≥ 1` and
every `N`, the plain adder, the subtractor and the adder modulo `N` have at most `C · n` gates. -/
def LinearSize : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (N : Qubits n), 1 ≤ n →
    Circuit.size (plainAdder n) ≤ C * n ∧ Circuit.size (subtractor n) ≤ C * n ∧
      Circuit.size (modAdder n N) ≤ C * n

/-- The statement of item `ADDERS`. -/
def Statement : Prop :=
  CarrySum ∧ PlainAdder ∧ PlainAdderWrap ∧ Subtractor ∧ ModularAdder ∧ GateSet ∧ LinearSize

end

end QCertBench.ADDERS
