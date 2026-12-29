import QAlgLib.CIRCUIT.Model

/-!
# RECURSIVECSD: the recursive cosine–sine decomposition (statement)

Item `RECURSIVECSD` (`items/RECURSIVECSD/ITEM.md`), library block `recursivecsd` of family `USYN`
(wave 12, library version 2026-12-07). This file defines and states; it proves nothing.
`QAlgLib.RECURSIVECSD.Main` proves `statement : Statement`.

## Source (formulas checked on rendered pages, 2026-12-07)

`Tan25`: X. Tan, *Unitary synthesis with fewer T gates*, arXiv:2509.25702v1, §3:
**Definition 3.1** (p. 4), **Definition 3.3**, **Proposition 3.4**, **Theorem 3.5** with its proof
(p. 5), and §4: Eqs. **(3)–(4)** (pp. 6–7) and the notation `[A]_{t(i)}` (p. 7).

* Definition 3.1, as printed: "Let `k` be a positive integer smaller than `n`. We call
  `U ∈ U(2ⁿ)` an `(n − k)`-fold controlled `k`-qubit unitary if, up to a permutation of qubits,
  `U = ∑_{x ∈ {0,1}^{n−k}} |x⟩⟨x| ⊗ V_x`, where `V_x ∈ U(2^k)`."
* Definition 3.3, as printed: "For each `i ∈ [2ⁿ − 1]`, let `t_n(i) ∈ [n]` denote the position of
  the rightmost 1 in the binary representation of `i` in `n` bits, where the most significant bit
  has index 1 and the least significant bit has index `n`." Examples: `t_n(1) = n`,
  `t_n(2ⁿ − 2) = n − 1`, and `t₃(1..7) = 3, 2, 3, 1, 3, 2, 3`.
* Proposition 3.4, as printed (no proof given; issue USYN-11): "For each `i ∈ [2^{n−1} − 1]`, we
  have that `t_n(i) = t_n(i + 2^{n−1}) = t_{n−1}(i) + 1 ≥ 2`."
* Theorem 3.5, as printed: "For any `U ∈ U(2ⁿ)`, there exist `U₁, …, U_{2ⁿ−1} ∈ U(2ⁿ)` such that
  `U = U₁U₂ ⋯ U_{2ⁿ−1}`, where each `U_i` is a multi-controlled single-qubit unitary targeting the
  qubit indexed by `t_n(i)`." Proof: induction on `n` from Theorem 3.2 (item `CSD`), base case
  `n = 2`; `U_{2^{n−1}} = D`; the factors of `V₁, V₂` (resp. `W₁, W₂`) are joined into
  `U_i = diag(V_{1,i}, V_{2,i})` (resp. `U_{i+2^{n−1}} = diag(W_{1,i}, W_{2,i})`), "with the first
  qubit acting as an additional control".
* Eqs. (3)–(4), as printed (with `k ∈ [n − 1]`, `t = t_n`): "For each `j ∈ {0, 1, …, 2^{n−k} − 1}`,
  let `W_j := U_{j·2^k+1} · U_{j·2^k+2} ⋯ U_{j·2^k+2^k−1} = ∑_{x ∈ {0,1}^{n−k}} |x⟩⟨x| ⊗ V_{j,x}`,
  where `V_{j,x} ∈ U(2^k)`. (3) Overall, `U = W₀ · ∏_{j=1}^{2^{n−k}−1} U_{j·2^k} · W_j`. (4)" The
  text before them: "`t(1), …, t(2^k − 1) ∈ {n − k + 1, …, n}`" and "`t(2^k + i) = t(i)` for any
  `i ∈ [2^k − 1]`".
* Notation (p. 7): `U_i = ∑_{x ∈ {0,1}^{n−1}} |x⟩⟨x| ⊗ [V_{i,x}]_{t(i)}`, `V_{i,x} ∈ U(2)`, "where
  the subscript `t(i)` in `[A]_{t(i)}` indicates that `A` actually acts on the qubit indexed by
  `t(i)` and the control qubits are indexed by `[n] \ {t(i)}`."

## Modeling choices (reading choices R1–R9 in `ITEM.md`)

* **Registers** are item `CIRCUIT`'s: `Qubits n = Fin n → Fin 2`, `Op n` the matrices indexed by
  `Qubits n`, `proj x = |x⟩⟨x|`. Wire `ℓ` (from `0`) is the first, most significant wire when
  `ℓ = 0` (`CIRCUIT.toNat`). **Tan's qubit `q ∈ [n]` is wire `q − 1`** (R2): Definition 3.3's
  "most significant bit has index 1" is wire `0`, and Theorem 3.2's `D` "acts on the first qubit",
  wire `0`, which is the bit that item `CSD`'s `halves` splits on (issue USYN-11).
* **Multi-controlled single-qubit unitary** (Definition 3.1 at `k = 1`, Tan's `[A]_{t(i)}`
  notation; R3). `mcOne t V` has entry `(x, y)` equal to `V_c (x_t, y_t)` when `x` and `y` agree on
  every wire other than `t`, with `c` their common bits off `t`, and `0` otherwise: that is
  `∑_c |c⟩⟨c| ⊗ V_c` with the controls `c ∈ {0,1}^{n−1}` on the wires other than `t` and `V_c`
  on wire `t`, written without the permutation that moves `t` last (Definition 3.1's "up to a
  permutation of qubits"; `Sanity.lean` checks that for `t` the last wire it is the unpermuted
  sum). `IsMCSingle q U`: `U = mcOne t V` with `t` Tan's qubit `q` and every `V_c ∈ U(2)`.
* **Multi-controlled `k`-qubit unitary on the last `k` qubits** (Definition 3.1 without
  permutation, Eq. (3); R4). The register is `Qubits (c + k)` with `c = n − k` controls first:
  `ucOp V = ∑_{x ∈ {0,1}^c} |x⟩⟨x| ⊗ V_x`, the two registers joined by `Fin.appendEquiv` as in item
  `CIRCUIT`; `IsMCLast c k U`: `U = ucOp V` with every `V_x ∈ U(2^k)`.
* **Definition 3.3** (R5) is read literally: `tpos n i` is the largest `p ∈ [1, n]` whose bit is
  `1`, bit `p` (MSB index `1`) of `i` in `n` bits being `Nat.testBit i (n − p)`.
* **Products in order** (R6): `oprod F a len = F a · F (a+1) ⋯ F (a+len−1)`; the factors
  `U₁, …, U_{2ⁿ−1}` are a function `F : ℕ → Op n` of which only `F 1, …, F (2ⁿ − 1)` are used.
* **Ranges** (R7, issue USYN-9): Theorem 3.5 for `n ≥ 2`, as its proof (base case `n = 2`) and
  Definition 3.1 (`k < n`) need; Eqs. (3)–(4) and the converse (d) for `n = c + k` with `c ≥ 1`,
  `k ≥ 1` (Tan's `k ∈ [n − 1]`).
* **Claims** (R1): Definition 3.3's range `t_n(i) ∈ [n]`; Proposition 3.4; the two facts about
  `t` used before Eq. (3); Theorem 3.5; Eqs. (3)–(4) for the factors of Theorem 3.5 (one
  existential for both); and the converse (d) of the block, the form in which Lemma 4.3's proof
  uses Theorem 3.5.
-/

namespace QAlgLib.RECURSIVECSD

open Matrix QAlgLib.CIRCUIT
open scoped Kronecker

noncomputable section

/-! ## Definition 3.3 -/

/-- **Tan25 Definition 3.3**: `t_n(i)`, the position of the rightmost `1` in the `n`-bit binary
representation of `i`, the most significant bit having index `1` and the least significant bit
index `n`. Bit `p` of `i` (in this indexing) is `Nat.testBit i (n − p)`, the bit of weight
`2^{n−p}`; `tpos n i` is the largest `p ∈ [1, n]` with that bit set (`0` if there is none, which
happens only outside `i ∈ [2ⁿ − 1]`). -/
def tpos (n i : ℕ) : ℕ :=
  Nat.findGreatest (fun p => 1 ≤ p ∧ i.testBit (n - p) = true) n

/-! ## Definition 3.1 -/

/-- **A multi-controlled single-qubit operator with target wire `t`** (Tan25 Definition 3.1 at
`k = 1`; the notation `∑_x |x⟩⟨x| ⊗ [V_x]_{t}` of p. 7): `V c` is applied to wire `t` when the
other `n − 1` wires hold `c`. Entry `(x, y)` is `V c (x t) (y t)` if `x` and `y` agree off `t`
(with `c` the common value there), and `0` otherwise. -/
def mcOne {n : ℕ} (t : Fin n) (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    Op n :=
  Matrix.of fun x y => if ∀ j, j ≠ t → x j = y j then V (fun j => x j.1) (x t) (y t) else 0

/-- **`U` is an `(n − 1)`-fold controlled single-qubit unitary targeting Tan's qubit `q`**
(Definition 3.1 at `k = 1`): `U = mcOne t V` for the wire `t = q − 1` and some `V` with every
`V c ∈ U(2)`. -/
def IsMCSingle {n : ℕ} (q : ℕ) (U : Op n) : Prop :=
  ∃ t : Fin n, (t : ℕ) + 1 = q ∧
    ∃ V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ c, V c ∈ unitaryGroup (Fin 2) ℂ) ∧ U = mcOne t V

/-- **`∑_{x ∈ {0,1}^c} |x⟩⟨x| ⊗ V_x`** on `c + k` wires (Definition 3.1, Eq. (3)): the controls
are the first `c` wires, `V x` acts on the last `k`. -/
def ucOp {c k : ℕ} (V : Qubits c → Op k) : Op (c + k) :=
  reindex (Fin.appendEquiv c k) (Fin.appendEquiv c k) (∑ x : Qubits c, proj x ⊗ₖ V x)

/-- **`U` is a `c`-fold controlled `k`-qubit unitary on the last `k` qubits** (Definition 3.1 with
the identity permutation, Eq. (3)): `U = ucOp V` with every `V x ∈ U(2^k)`. -/
def IsMCLast (c k : ℕ) (U : Op (c + k)) : Prop :=
  ∃ V : Qubits c → Op k, (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) ∧ U = ucOp V

/-- The ordered product `F a · F (a + 1) ⋯ F (a + len − 1)` (`1` if `len = 0`). -/
def oprod {M : Type*} [Monoid M] (F : ℕ → M) (a len : ℕ) : M :=
  ((List.range' a len).map F).prod

/-! ## Claims -/

/-- **Definition 3.3's range**: `t_n(i) ∈ [n]` for `i ∈ [2ⁿ − 1]`. -/
def TposRange : Prop :=
  ∀ n i : ℕ, 1 ≤ i → i < 2 ^ n → 1 ≤ tpos n i ∧ tpos n i ≤ n

/-- **Tan25 Proposition 3.4**: for each `i ∈ [2^{n−1} − 1]`,
`t_n(i) = t_n(i + 2^{n−1}) = t_{n−1}(i) + 1 ≥ 2`. -/
def Prop34 : Prop :=
  ∀ n i : ℕ, 1 ≤ i → i < 2 ^ (n - 1) →
    tpos n i = tpos n (i + 2 ^ (n - 1)) ∧ tpos n (i + 2 ^ (n - 1)) = tpos (n - 1) i + 1 ∧
      2 ≤ tpos (n - 1) i + 1

/-- **The facts about `t` used before Eq. (3)** (Tan25 §4, p. 6), with `n = c + k`:
`t(j·2^k + i) = t(i) ∈ {n − k + 1, …, n}` for `i ∈ [2^k − 1]` and `j ∈ {0, …, 2^{n−k} − 1}`. -/
def TposBlocks : Prop :=
  ∀ c k j i : ℕ, 1 ≤ i → i < 2 ^ k → j < 2 ^ c →
    tpos (c + k) (j * 2 ^ k + i) = tpos (c + k) i ∧ c + 1 ≤ tpos (c + k) i ∧ tpos (c + k) i ≤ c + k

/-- **Tan25 Theorem 3.5** (recursive CS decomposition): for `n ≥ 2` and every `U ∈ U(2ⁿ)` there
are `U₁, …, U_{2ⁿ−1} ∈ U(2ⁿ)` with `U = U₁U₂ ⋯ U_{2ⁿ−1}`, each `U_i` an `(n − 1)`-fold controlled
single-qubit unitary targeting the qubit `t_n(i)`. -/
def TanTheorem35 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ U ∈ unitaryGroup (Qubits n) ℂ,
    ∃ F : ℕ → Op n,
      (∀ i, 1 ≤ i → i < 2 ^ n → F i ∈ unitaryGroup (Qubits n) ℂ ∧ IsMCSingle (tpos n i) (F i)) ∧
      U = oprod F 1 (2 ^ n - 1)

/-- **Tan25 Theorem 3.5 with the grouping of Eqs. (3)–(4)**: for `n = c + k` with `c, k ≥ 1`
(Tan's `k ∈ [n − 1]`) and every `U ∈ U(2ⁿ)`, there are factors `U₁, …, U_{2ⁿ−1}` as in Theorem 3.5
such that each `W_j := U_{j·2^k+1} ⋯ U_{j·2^k+2^k−1}`, `j ∈ {0, …, 2^{n−k} − 1}`, is an
`(n − k)`-fold controlled `k`-qubit unitary on the last `k` qubits (Eq. (3)) and
`U = W₀ · ∏_{j=1}^{2^{n−k}−1} (U_{j·2^k} · W_j)` (Eq. (4)). -/
def Grouping : Prop :=
  ∀ c k : ℕ, 1 ≤ c → 1 ≤ k → ∀ U ∈ unitaryGroup (Qubits (c + k)) ℂ,
    ∃ F : ℕ → Op (c + k),
      (∀ i, 1 ≤ i → i < 2 ^ (c + k) →
        F i ∈ unitaryGroup (Qubits (c + k)) ℂ ∧ IsMCSingle (tpos (c + k) i) (F i)) ∧
      U = oprod F 1 (2 ^ (c + k) - 1) ∧
      (∀ j, j < 2 ^ c → IsMCLast c k (oprod F (j * 2 ^ k + 1) (2 ^ k - 1))) ∧
      U = oprod F 1 (2 ^ k - 1) *
        oprod (fun j => F (j * 2 ^ k) * oprod F (j * 2 ^ k + 1) (2 ^ k - 1)) 1 (2 ^ c - 1)

/-- **The converse (block `recursivecsd` (d))**, the form in which Tan25 Lemma 4.3's proof uses
Theorem 3.5: for `n = c + k` with `c, k ≥ 1`, every `c`-fold controlled `k`-qubit unitary `W` on
the last `k` qubits is a product `U₁ ⋯ U_{2^k−1}` of unitaries, each an `(n − 1)`-fold controlled
single-qubit unitary targeting the qubit `t_n(i) ∈ {n − k + 1, …, n}`. -/
def Converse : Prop :=
  ∀ c k : ℕ, 1 ≤ c → 1 ≤ k → ∀ W : Op (c + k), IsMCLast c k W →
    ∃ F : ℕ → Op (c + k),
      (∀ i, 1 ≤ i → i < 2 ^ k →
        F i ∈ unitaryGroup (Qubits (c + k)) ℂ ∧ IsMCSingle (tpos (c + k) i) (F i)) ∧
      W = oprod F 1 (2 ^ k - 1)

/-- The statement of item `RECURSIVECSD`: block `recursivecsd` (a)–(d) with Definition 3.3's
range and the facts about `t` before Eq. (3). -/
def Statement : Prop :=
  TposRange ∧ Prop34 ∧ TposBlocks ∧ TanTheorem35 ∧ Grouping ∧ Converse

end

end QAlgLib.RECURSIVECSD
