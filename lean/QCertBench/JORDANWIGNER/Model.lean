import QCertBench.PAULI.Strings
import QCertBench.EXACTUNIV.Model

/-!
# JORDANWIGNER (with PAULIROT): Jordan–Wigner operators, Kitaev and Hubbard chains, Pauli-string rotations (definitions)

Combined item `JORDANWIGNER` (`items/JORDANWIGNER/ITEM.md`): library blocks `jordanwigner` (D, the
shared model of family MBSIM) and `paulirot` (T). This file only defines; it states and proves
nothing. `QCertBench.JORDANWIGNER.Statement` states the item's claims. The later MBSIM items
(`zzpattern`, `compactify`, `kitaevmbqc`, `hubbardmbqc`, `angleerror`) build on this file, so every
definition below is part of the frozen statement.

## Sources

* S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, *Measurement-based time evolution for
  quantum simulation of fermionic systems*, arXiv:2110.14642v2 (library source `LQRSS22`): p. 2 (the
  JW transformation; `R^{(1,2⋯N)}_{a_1⋯a_N}(θ)`); Eq. (1) and the sentence before Eq. (2) (p. 3);
  Eq. (5) and the qubit Hamiltonian (pp. 3–4). Supplemental Material (SM page `k` is PDF page
  `k + 7`): §I, Eqs. (S6)–(S7) (p. 2); §III.A, Eqs. (S30)–(S31) (p. 6); §III.B, Eqs. (S54)–(S56)
  (p. 9).
* M. A. Nielsen, *The Fermionic canonical commutation relations and the Jordan–Wigner transform*
  (notes, 2005; library source `Nie05`), §III, Eq. (31): another convention (occupied state `|1⟩`),
  used only for comparison.

Formulas checked against rendered PDF pages on 2026-11-16 (LQRSS22 PDF pp. 2–4, 9, 13, 16; Nie05
p. 7).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers and Pauli strings** are CIRCUIT's and PAULI's: `Op n` on `n` qubits, wire `0` first;
  `pauliString s` for `s : PauliIndex n` (letters `0 = I, 1 = X, 2 = Y, 3 = Z`). The paper's sites
  and qubits `1, …, N` are the wires `0, …, N - 1`. `str1`, `str2`, `str3` put one, two or three
  letters on given wires and `I` elsewhere.
* **Rotations** (Eq. (S6)): `pauliRot s θ = exp(-i (θ/2) P_s)`, Mathlib's matrix exponential. A
  rotation `R^{(j_1, …, j_N)}_{a_1⋯a_N}(θ)` on some wires of a larger register is the rotation of the
  string with `a_i` on wire `j_i` and `I` elsewhere. A one-qubit gate on a wire is CIRCUIT's `embed`
  (`onWire`). The one-qubit `R_x`, `R_z` are EXACTUNIV's `rxMat`, `rzMat` (NC Eqs. (4.4), (4.6)) and
  `R_y` is CIRCUIT's `ryMat` (NC Eq. (4.5)); that these are Eq. (S6)'s `R_a(θ) = exp(-iθσ_a/2)` is a
  claim. `U_rot = R_x(γ) R_z(β) R_x(α)` is `eulerMat α β γ`.
* **JW operators** (p. 2): `jwCreate j = ∏_{k<j} [-σ_z^{(k)}] [σ_x^{(j)} + iσ_y^{(j)}]/2`, the
  product over the wires before `j` in increasing order (its factors commute); `jwAnnihilate j` is
  its adjoint.
* **The Kitaev chain** on `N` qubits: `kitaevFermion N w μ` is Eq. (1); `kitaevQubit N w μ` is
  `-w ∑ X_j X_{j+1} - (μ/2) ∑ Z_j`, the "quantum Ising model" that the paper says Eq. (1) maps to
  (p. 3), in the form whose first-order Trotter step is Eq. (2).
* **The Hubbard chain** on `2N` qubits, the mode `(j, σ)` on wire `2j + σ` (`spinWire`; the paper's
  `c̃_{2j-1} = c_{j,↑}`, `c̃_{2j} = c_{j,↓}`, with sites from `1`): `hubbardFermion N w U` is Eq. (5);
  `hubbardQubit N w U` is the qubit Hamiltonian printed on p. 4.
* **Bonds.** Sums over nearest neighbours run over all pairs of wires `(j, k)` with `k = j + 1`
  (triples `(j, k, l)` with `k = j + 1`, `l = j + 2` for the Hubbard hopping strings). These are
  exactly the paper's ranges `j = 1, …, N - 1` and `j = 1, …, 2N - 2` inside the register.
* **Parameters** `w, μ, U` are any real numbers (the paper takes `w, μ ≥ 0`).
* **Not claimed** (issue MBS-3): that `jwCreate`, `jwAnnihilate` satisfy the canonical
  anticommutation relations, and that `kitaevFermion = kitaevQubit` and
  `hubbardFermion = hubbardQubit`. The paper asserts these without derivation. The fermionic forms
  are defined here so that these identities can be stated later.
-/

namespace QCertBench.JORDANWIGNER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV

noncomputable section

variable {n : ℕ}

/-! ## Pauli strings on chosen wires -/

/-- `σ_a^{(j)}`: the letter `a` on wire `j`, `I` elsewhere. -/
def str1 (j : Fin n) (a : Fin 4) : PauliIndex n :=
  Function.update (fun _ => 0) j a

/-- `σ_a^{(j)} σ_b^{(k)}`: the letters `a, b` on the wires `j, k` (distinct, in the claims), `I`
elsewhere. -/
def str2 (j k : Fin n) (a b : Fin 4) : PauliIndex n :=
  Function.update (str1 j a) k b

/-- `σ_a^{(j)} σ_b^{(k)} σ_c^{(l)}`: the letters `a, b, c` on the wires `j, k, l` (distinct, in the
claims), `I` elsewhere. -/
def str3 (j k l : Fin n) (a b c : Fin 4) : PauliIndex n :=
  Function.update (str2 j k a b) l c

/-! ## Rotations (block `paulirot`) -/

/-- **LQRSS22 Eq. (S6)** (and p. 2 of the main text): `R_s(θ) = exp[-i (θ/2) P_s]`, Mathlib's
exponential of the matrix `-i (θ/2) P_s`, for the Pauli string `P_s = pauliString s`. -/
def pauliRot (s : PauliIndex n) (θ : ℝ) : Op n :=
  NormedSpace.exp ((-(Complex.I * ((θ : ℂ) / 2))) • pauliString s)

/-- A one-qubit gate `A` on wire `j`: CIRCUIT's `embed` along PAULI's one-wire placement `wire j`. -/
def onWire (j : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) : Op n :=
  embed (wire j) (op1 A)

/-- **The Euler rotation** below LQRSS22 Eq. (S7): `U_rot = R_x(γ) R_z(β) R_x(α)`, with EXACTUNIV's
`rxMat`, `rzMat`. -/
def eulerMat (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rxMat γ * rzMat β * rxMat α

/-! ## The Jordan–Wigner operators (block `jordanwigner`) -/

/-- **LQRSS22 p. 2**: `c_j† = ∏_{k=1}^{j-1} [-σ_z^{(k)}] [σ_x^{(j)} + iσ_y^{(j)}]/2`. With wires from
`0`, the product runs over the `j` wires before `j` (`Fin.castLE` of `0, …, j - 1`), in increasing
order. -/
def jwCreate (j : Fin n) : Op n :=
  ((List.finRange (j : ℕ)).map fun k => -pauliString (str1 (Fin.castLE j.isLt.le k) 3)).prod *
    ((1 / 2 : ℂ) • (pauliString (str1 j 1) + Complex.I • pauliString (str1 j 2)))

/-- `c_j = (c_j†)†` (LQRSS22 p. 2). -/
def jwAnnihilate (j : Fin n) : Op n :=
  (jwCreate j)ᴴ

/-! ## The Kitaev chain -/

/-- **LQRSS22 Eq. (1)**: `H_K = w ∑_{j=1}^{N-1} (-c_j† c_{j+1} + c_j c_{j+1} + H.c.) - μ ∑_{j=1}^N δn_j`
with `δn_j = c_j† c_j - 1/2`, on `N` qubits. -/
def kitaevFermion (N : ℕ) (w μ : ℝ) : Op N :=
  (w : ℂ) • (∑ j : Fin N, ∑ k : Fin N,
      if (k : ℕ) = (j : ℕ) + 1 then
        (-(jwCreate j * jwAnnihilate k) + jwAnnihilate j * jwAnnihilate k) +
          (-(jwCreate j * jwAnnihilate k) + jwAnnihilate j * jwAnnihilate k)ᴴ
      else 0) -
    (μ : ℂ) • ∑ j : Fin N, (jwCreate j * jwAnnihilate j - (1 / 2 : ℂ) • (1 : Op N))

/-- **The qubit form of `H_K`**: `-w ∑_{j=1}^{N-1} X_j X_{j+1} - (μ/2) ∑_{j=1}^N Z_j`, the "quantum
Ising model" of LQRSS22 p. 3, whose first-order Trotter step is Eq. (2). -/
def kitaevQubit (N : ℕ) (w μ : ℝ) : Op N :=
  (-(w : ℂ)) • (∑ j : Fin N, ∑ k : Fin N,
      if (k : ℕ) = (j : ℕ) + 1 then pauliString (str2 j k 1 1) else 0) -
    ((μ : ℂ) / 2) • ∑ j : Fin N, pauliString (str1 j 3)

/-! ## The Hubbard chain -/

/-- The wire of the mode `(j, σ)`, site `j` and spin `σ` (`0 = ↑`, `1 = ↓`): `2j + σ`. This is LQRSS22
p. 4's `c̃_{2j-1} = c_{j,↑}`, `c̃_{2j} = c_{j,↓}`, with sites and modes counted from `0`. -/
def spinWire {N : ℕ} (j : Fin N) (σ : Fin 2) : Fin (2 * N) :=
  ⟨2 * (j : ℕ) + (σ : ℕ), by have := j.isLt; have := σ.isLt; omega⟩

/-- **LQRSS22 Eq. (5)**:
`H_H = -w ∑_{j=1}^{N-1} ∑_σ (c_{j,σ}† c_{j+1,σ} + H.c.) + U ∑_{j=1}^N n_{j,↑} n_{j,↓}` with
`n_{j,σ} = c_{j,σ}† c_{j,σ}`, on `2N` qubits through `spinWire`. -/
def hubbardFermion (N : ℕ) (w U : ℝ) : Op (2 * N) :=
  (-(w : ℂ)) • (∑ j : Fin N, ∑ k : Fin N, ∑ σ : Fin 2,
      if (k : ℕ) = (j : ℕ) + 1 then
        jwCreate (spinWire j σ) * jwAnnihilate (spinWire k σ) +
          (jwCreate (spinWire j σ) * jwAnnihilate (spinWire k σ))ᴴ
      else 0) +
    (U : ℂ) • ∑ j : Fin N,
      (jwCreate (spinWire j 0) * jwAnnihilate (spinWire j 0)) *
        (jwCreate (spinWire j 1) * jwAnnihilate (spinWire j 1))

/-- **The qubit form of `H_H`** (LQRSS22 p. 4, as printed):
`(w/2) ∑_{j=1}^{2N-2} (σ_x^{(j)} σ_z^{(j+1)} σ_x^{(j+2)} + σ_y^{(j)} σ_z^{(j+1)} σ_y^{(j+2)})
+ (U/4) ∑_{j=1}^N (I_{2j-1} + σ_z^{(2j-1)})(I_{2j} + σ_z^{(2j)})`, on `2N` qubits; the on-site factors
act on the wires of `(j, ↑)` and `(j, ↓)`. -/
def hubbardQubit (N : ℕ) (w U : ℝ) : Op (2 * N) :=
  ((w : ℂ) / 2) • (∑ j : Fin (2 * N), ∑ k : Fin (2 * N), ∑ l : Fin (2 * N),
      if (k : ℕ) = (j : ℕ) + 1 ∧ (l : ℕ) = (j : ℕ) + 2 then
        pauliString (str3 j k l 1 3 1) + pauliString (str3 j k l 2 3 2)
      else 0) +
    ((U : ℂ) / 4) • ∑ j : Fin N,
      (1 + pauliString (str1 (spinWire j 0) 3)) * (1 + pauliString (str1 (spinWire j 1) 3))

end

end QCertBench.JORDANWIGNER
