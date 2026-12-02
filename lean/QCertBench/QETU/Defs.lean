import QCertBench.QSPSYM.Statement
import QCertBench.AA.Query
import QCertBench.BLOCKENC.Model

/-!
# QETU: quantum eigenvalue transformation of unitaries (definitions)

Item `QETU` (`items/QETU/ITEM.md`), library block `qetu`, the target of family `QETU`. This file only
defines; it states and proves nothing. `QCertBench.QETU.Statement` states the item's claims.

## Source

Y. Dong, L. Lin, Y. Tong, arXiv:2204.05955v2 (library source `DLT22`): **Theorem 1** (p. 5),
**Fig. 1(c)** (p. 3), its proof in Appendix B ((B10)–(B14), p. 27), **(B15), Fig. 7 and
Corollary 17** with its proof ((B16)–(B17), p. 28). Checked against the rendered pages on
2026-11-10.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers.** One ancilla (wire `0`, the top wire of Fig. 1(c)) and `n` system qubits: item
  CIRCUIT's `1 + n`-qubit register, ancilla first.
* **The input is a black box** of item AA's query model (`QCertBench.Query`). For Theorem 1 the box
  is `U` on the `n` system qubits, called only as controlled `U` and controlled `U†` (control on
  the ancilla), the access Fig. 1(c) uses ("the controlled forward and backward time evolution").
  For Corollary 17 the box is `V` on all `1 + n` qubits, called as `V` and `V†` (Fig. 7). A program
  is fixed before its box: the theorems hold for `U = e^{−iH}` (`evolution`) and `V` of (B15)
  (`vOracle`) for every Hermitian `H`.
* **`e^{iφX}` on the ancilla** is item CIRCUIT's gates `H, R_{−φ}, X, R_φ, X, H` (time order), whose
  product is exactly `H · diag(e^{iφ}, e^{−iφ}) · H = e^{iφX}` (`rotX`).
* **Fig. 1(c)** (`qetu`): in time order `e^{iφ_d X}`, then for `j = d, d − 1, …, 1` the `j`-th call
  followed by `e^{iφ_{j−1} X}`; the `j`-th call is controlled `U†` for odd `j` and controlled `U`
  for even `j`. For even `d` its operator is `e^{iφ₀X} C(U†) e^{iφ₁X} C(U) ⋯ C(U†) e^{iφ_{d−1}X} C(U)
  e^{iφ_d X}`: the first call in time is controlled `U`, the last controlled `U†`, the order of
  item QSPSYM's (B4) product `uzProd` with `W_z^*` for odd `j`. **Fig. 7** (`qetuV`) is the same with
  `V` for controlled `U` and `V†` for controlled `U†`.
* **Functions of `H`**: `e^{±iH}` is Mathlib's matrix exponential `NormedSpace.exp`; `F(cos(H/2))`
  and `F(cos H)` are Mathlib's continuous functional calculus `cfc` of the Hermitian `H` (the
  function applied to the eigenvalues).
-/

namespace QCertBench.QETU

open Matrix QCertBench.CIRCUIT QCertBench.Query Polynomial
open scoped Kronecker

noncomputable section

/-! ## The black boxes -/

/-- Theorem 1's access to `U`: the inverse and the controlled version (so controlled `U` and
controlled `U†`). -/
def accU : Access :=
  ⟨true, true⟩

/-- Corollary 17's access to `V`: the inverse (`V†`), no controlled use. -/
def accV : Access :=
  ⟨true, false⟩

/-- Programs for Theorem 1: `1 + n` qubits, one box `U` on `n` qubits. -/
abbrev ProgU (n : ℕ) : Type :=
  Program Unit (fun _ => n) (fun _ => accU) (1 + n)

/-- Programs for Corollary 17: `1 + n` qubits, one box `V` on `1 + n` qubits. -/
abbrev ProgV (n : ℕ) : Type :=
  Program Unit (fun _ => 1 + n) (fun _ => accV) (1 + n)

/-- `U = e^{−iH}`. -/
def evolution {n : ℕ} (H : Op n) : Op n :=
  NormedSpace.exp (-(Complex.I • H))

/-- **(B15)**: `V = diag(e^{iH}, e^{−iH}) = |0⟩⟨0| ⊗ e^{iH} + |1⟩⟨1| ⊗ e^{−iH}`, ancilla first. -/
def vOracle {n : ℕ} (H : Op n) : Op (1 + n) :=
  reindex (Fin.appendEquiv 1 n) (Fin.appendEquiv 1 n)
    (proj ![0] ⊗ₖ NormedSpace.exp (Complex.I • H) + proj ![1] ⊗ₖ NormedSpace.exp (-(Complex.I • H)))

/-! ## The circuits -/

/-- The ancilla wire. -/
def anc (n : ℕ) : Fin 1 ↪ Fin (1 + n) :=
  Fin.castAddEmb n

/-- `e^{iφX}` on the ancilla: item CIRCUIT's gates `H, R_{−φ}, X, R_φ, X, H` in time order. -/
def rotX {ι : Type} {size : ι → ℕ} {acc : ι → Access} (n : ℕ) (φ : ℝ) :
    Program ι size acc (1 + n) :=
  Program.ofCircuit
    [⟨Gate.H, anc n⟩, ⟨Gate.phase (-φ), anc n⟩, ⟨Gate.X, anc n⟩, ⟨Gate.phase φ, anc n⟩,
      ⟨Gate.X, anc n⟩, ⟨Gate.H, anc n⟩]

/-- The `j`-th call of Fig. 1(c): controlled `U†` for odd `j`, controlled `U` for even `j`; the
control is the ancilla, the target the system. -/
def callU (n j : ℕ) : Instr (QSym Unit (fun _ => n) (fun _ => accU)) (1 + n) :=
  if Odd j then ⟨Sum.inr ⟨(), BoxSym.ctrlInv rfl rfl⟩, Function.Embedding.refl _⟩
  else ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, Function.Embedding.refl _⟩

/-- The `j`-th call of Fig. 7: `V†` for odd `j`, `V` for even `j`, on all wires. -/
def callV (n j : ℕ) : Instr (QSym Unit (fun _ => 1 + n) (fun _ => accV)) (1 + n) :=
  if Odd j then ⟨Sum.inr ⟨(), BoxSym.inv rfl⟩, Function.Embedding.refl _⟩
  else ⟨Sum.inr ⟨(), BoxSym.fwd⟩, Function.Embedding.refl _⟩

/-- The common shape of Figs. 1(c) and 7, in time order: `e^{iφ_d X}`, then for `j = d, …, 1` the
`j`-th call followed by `e^{iφ_{j−1} X}`. -/
def shape {ι : Type} {size : ι → ℕ} {acc : ι → Access} {n d : ℕ}
    (call : ℕ → Instr (QSym ι size acc) (1 + n)) (Φ : Fin (d + 1) → ℝ) :
    Program ι size acc (1 + n) :=
  rotX n (Φ (Fin.last d)) ++
    (List.finRange d).reverse.flatMap fun j => call (j.val + 1) :: rotX n (Φ j.castSucc)

/-- **Fig. 1(c)**, the QET-U circuit with phases `Φ`. -/
def qetu {d : ℕ} (n : ℕ) (Φ : Fin (d + 1) → ℝ) : ProgU n :=
  shape (callU n) Φ

/-- **Fig. 7**, QET-U with the oracle `V`. -/
def qetuV {d : ℕ} (n : ℕ) (Φ : Fin (d + 1) → ℝ) : ProgV n :=
  shape (callV n) Φ

/-! ## Functions of `H` -/

/-- `F(cos(H/2))` for Hermitian `H`: `x ↦ F(cos(x/2))` applied to `H` by the functional calculus. -/
def fCosHalf {n : ℕ} (F : ℝ[X]) (H : Op n) : Op n :=
  cfc (fun x : ℝ => F.eval (Real.cos (x / 2))) H

/-- `F(cos H)` for Hermitian `H`. -/
def fCos {n : ℕ} (F : ℝ[X]) (H : Op n) : Op n :=
  cfc (fun x : ℝ => F.eval (Real.cos x)) H

end

end QCertBench.QETU
