import QCertBench.SSOHAM.Model
import QCertBench.DUHAMEL.Basic

/-!
# SSOLCU: the block-encoding identity (40) and the 32-term LCU (48)–(49) of SSO19 (statement)

Item `SSOLCU` (`items/SSOLCU/ITEM.md`), library block `ssolcu` (wave 11, family SSOQLSP; layer 2 of the
SSO job). This file defines and states; it proves nothing. `QCertBench.SSOLCU.Main` proves
`statement : Statement`.

## Source

Y. Subaşı, R. D. Somma, D. Orsucci, arXiv:1805.10549v2 (library source `SSO19`), Supplementary Material,
"Gate-based implementations": Eqs. (37)–(40) and the text between them (PDF p. 8), Eqs. (48)–(49) and the
sentence after (49) (PDF p. 9); main text p. 4. Formulas checked on 200-dpi crops of pp. 8–9.

* (37) `U_x|j⟩|0⟩|0⟩|0⟩ = (d+1)^{-1/2} ∑_{i∈F_j} |j⟩|i⟩|0⟩(√(A(s)*_{ji})|0⟩ + √(1 − |A(s)_{ji}|)|1⟩)`;
  (38) `U_y|0⟩|j'⟩|0⟩|0⟩ = (d+1)^{-1/2} ∑_{i'∈F_{j'}} |i'⟩|j'⟩(√(A(s)_{i'j'})|0⟩ + √(1 − |A(s)_{i'j'}|)|1⟩)|0⟩`;
  (39) `S|j⟩|j'⟩|·⟩|·⟩ = |j'⟩|j⟩|·⟩|·⟩`. "The first two registers have `n + 1` qubits each, the last two
  registers have a single qubit each, and `F_j` is the set of indices `i` for which `A(s)_{ji}` is nonzero."
* (40) `A(s) ⊗ |0̃⟩⟨0̃| = (d+1)|0̃⟩⟨0̃|U_x†U_yS|0̃⟩⟨0̃| = ((d+1)/4)(1 − e^{iπP})U_x†U_yS(1 − e^{iπP})`, with
  `|0̃⟩ := |0⟩|0⟩|0⟩` "for the state of the last three registers and `P = |0̃⟩⟨0̃|`".
* (48) `H̃'(s) := H'(s) ⊗ P = ((d+1)/16) X(1 − Z) ⊗ (1 − e^{iπP})U_x†U_yS(1 − e^{iπP})(1 + U_b̄e^{iπP}U_b̄†)
  + ((d+1)/16) X(1 + Z) ⊗ (1 + U_b̄e^{iπP}U_b̄†)(1 − e^{iπP})U_x†U_yS(1 − e^{iπP})`, `U_b̄ = H ⊗ U_b`.
* (49) "a linear combination of 32 unitaries with equal weights of `(d+1)/16`". After (49): "evolving any
  state `|ψ⟩` with `H'(s)` can be done by evolving the state `|ψ⟩ ⊗ |0̃⟩` with `H̃'(s)`."

## Model (each point is a reading choice in `ITEM.md`)

* **Registers.** CIRCUIT's, in SSO19's order: `R₁` is `A(s)`'s register (`1 + n` qubits, the ancilla of
  `A(s)` first, as in item SSOHAM's `Amat`), then `R₂` (`1 + n` qubits), `q₃`, `q₄`; the last three
  registers have `L n = (1 + n) + (1 + 1)` qubits. `H'(s)` is SSOHAM's `H' A b s` on `1 + (1 + n)` qubits
  (the qubit of `σ^±` first), so `H̃'(s) = H'(s) ⊗ P` lives on `(1 + (1 + n)) + L n` qubits. The right sides
  of (48)–(49) are written with `X(1 ∓ Z)` on the first qubit and the rest on `R₁R₂q₃q₄`, that is on
  `1 + ((1 + n) + L n)` qubits; `unassoc` regroups them, wire for wire, as `(1 + (1 + n)) + L n`.
* **The root** (issue SSO-15). `√` is the principal root `z^{1/2}` (`csqrt`). As printed, with
  `√(A(s)*_{ji})` in (37) (`gPrinted`), (40) fails for every `s < 1` (`Printed40Fails`); it holds with the
  conjugate outside the root in `U_x`, `conj(√(A(s)_{ji}))` (`gX`), and (38) as printed (`Eq40`).
* **`F_j`** (issue SSO-16). With the printed `F_j` (the nonzero entries) the vector in (37) is not normalized
  when a row has fewer than `d + 1` nonzero entries (always at `s = 1`). Here `F_j` is any set of exactly
  `d + 1` indices containing the nonzero entries of row `j` of `A(s)` (`IsPad`); `A` is Hermitian (the QLSP
  promise), so `A(s)` is Hermitian and the same `F_{j'}` serves the column `j'` in (38).
* **The `P` inside `U_b̄e^{iπP}U_b̄†`** (issue SSO-19). With `P = |0̃⟩⟨0̃|` there, the right side of (48) is `0`
  (`Printed48Zero`). (48) holds with `P₀ = |0^{n+1}⟩⟨0^{n+1}|` on `R₁` there (`Eq48`), for every unitary
  `U_b̄` with `U_b̄|0⟩ = |b̄⟩` (SSO19's `H ⊗ U_b` is one).
* **`e^{iπQ}`** is Mathlib's exponential of the matrix `iπQ`; `ExpPiProj` gives `e^{iπQ} = 1 − 2Q` for a
  projector.
* **(49)**: the 32 unitaries are indexed by five bits `l = (c, a, b₁, b₂, b₃)` (`Vterm`), with
  `V = (−1)^{a[c=0]+b₁+b₂} XZ^a ⊗ L e^{iπb₁P} W e^{iπb₂P} R'`, `W = U_x†U_yS`, `G = U_b̄e^{iπP₀}U_b̄†`,
  `(L, R') = (1, G^{b₃})` for `c = 0` and `(G^{b₃}, 1)` for `c = 1`; the sum is over `l : Qubits 5`.
* **Hypotheses.** `U_x`, `U_y`, `U_b̄` are unitary, as in SSO19 ("unitary operations"); they are abstract here:
  item SSOORACLE builds them from the oracles. No promise on `A` beyond Hermitian is needed for the identities.
* **Evolution.** `e^{−itH}` is item DUHAMEL's `evol H t`, as in layer 1 (RANDDEPHASE).

Auto-approved (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SSOLCU

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron)
open QCertBench.SSOHAM (Amat bbar H')

noncomputable section

/-- The last three registers `R₂ q₃ q₄`: `(1 + n) + (1 + 1)` qubits (SSO19 p. 8). -/
abbrev L (n : ℕ) : ℕ := (1 + n) + (1 + 1)

/-- `U` is unitary. -/
def IsU {k : ℕ} (U : Op k) : Prop :=
  U ∈ unitaryGroup (Qubits k) ℂ

/-! ## Scalars and one-qubit vectors -/

/-- The principal square root `z^{1/2}` (Mathlib's `cpow`; `(−r)^{1/2} = i√r` for `r > 0`). -/
def csqrt (z : ℂ) : ℂ :=
  z ^ (1 / 2 : ℂ)

/-- **The amplitude of `|0⟩` in `U_x`, as read** (issue SSO-15): `conj(√z)`, the conjugate outside the root. -/
def gX (z : ℂ) : ℂ :=
  star (csqrt z)

/-- **The amplitude of `|0⟩` in `U_x`, as printed in (37)**: `√(z*)`. -/
def gPrinted (z : ℂ) : ℂ :=
  csqrt (star z)

/-- The one-qubit vector `u|0⟩ + v|1⟩`. -/
def qb (u v : ℂ) : State 1 :=
  u • ket 0 + v • ket 1

/-- The normalization `(d + 1)^{−1/2}`. -/
def nrm (d : ℕ) : ℂ :=
  ((Real.sqrt ((d : ℝ) + 1))⁻¹ : ℝ)

/-! ## The registers' operators -/

/-- `|0̃⟩ = |0⟩|0⟩|0⟩` on the last three registers. -/
def zt (n : ℕ) : State (L n) :=
  ket 0

/-- `P = |0̃⟩⟨0̃|` (p. 8). -/
def P (n : ℕ) : Op (L n) :=
  proj 0

/-- `P` acting on `R₁R₂q₃q₄`: `1 ⊗ |0̃⟩⟨0̃|`, as in (40). -/
def Pl (n : ℕ) : Op ((1 + n) + L n) :=
  kron 1 (P n)

/-- `P₀ = |0^{n+1}⟩⟨0^{n+1}|` on `R₁` (issue SSO-19). -/
def P0 (n : ℕ) : Op (1 + n) :=
  proj 0

/-- `e^{iπQ}`: Mathlib's exponential of the matrix `iπQ`. -/
def ePi {k : ℕ} (Q : Op k) : Op k :=
  NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • Q)

/-- The label `|j⟩|j'⟩|z⟩ ↦ |j'⟩|j⟩|z⟩` of `R₁R₂q₃q₄`. -/
def swapLab {n : ℕ} (y : Qubits ((1 + n) + L n)) : Qubits ((1 + n) + L n) :=
  Fin.append (fun i : Fin (1 + n) => y (Fin.natAdd (1 + n) (Fin.castAdd (1 + 1) i)))
    (Fin.append (fun i : Fin (1 + n) => y (Fin.castAdd (L n) i))
      (fun i : Fin (1 + 1) => y (Fin.natAdd (1 + n) (Fin.natAdd (1 + n) i))))

/-- **Eq. (39)**: the swap `S` of `R₁` and `R₂`, the permutation matrix of `swapLab`. -/
def S (n : ℕ) : Op ((1 + n) + L n) :=
  Matrix.of fun x y => if x = swapLab y then 1 else 0

/-- `W = U_x†U_yS`. -/
def W {n : ℕ} (Ux Uy : Op ((1 + n) + L n)) : Op ((1 + n) + L n) :=
  Uxᴴ * Uy * S n

/-! ## The hypotheses on `F`, `U_x`, `U_y` -/

/-- **`F` pads the rows of `A(s)`** (issue SSO-16): each `F j` has exactly `d + 1` indices and contains every
`i` with `A(s)_{ji} ≠ 0`. -/
def IsPad {n : ℕ} (d : ℕ) (A : Op n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n))) : Prop :=
  ∀ j, (F j).card = d + 1 ∧ ∀ i, Amat A s j i ≠ 0 → i ∈ F j

/-- **Eq. (37)** with the amplitude `g(A(s)_{ji})` of `|0⟩` on `q₄`:
`U_x|j⟩|0̃⟩ = (d+1)^{−1/2} ∑_{i∈F_j} |j⟩|i⟩|0⟩(g(A(s)_{ji})|0⟩ + √(1 − |A(s)_{ji}|)|1⟩)`. -/
def IsUx {n : ℕ} (d : ℕ) (A : Op n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n))) (g : ℂ → ℂ)
    (Ux : Op ((1 + n) + L n)) : Prop :=
  ∀ j : Qubits (1 + n), act Ux (tensor (ket j) (zt n)) =
    nrm d • ∑ i ∈ F j, tensor (ket j) (tensor (ket i) (tensor (ket 0 : State 1)
      (qb (g (Amat A s j i)) ((Real.sqrt (1 - ‖Amat A s j i‖) : ℝ) : ℂ))))

/-- **Eq. (38)** as printed:
`U_y|0⟩|j'⟩|0⟩|0⟩ = (d+1)^{−1/2} ∑_{i'∈F_{j'}} |i'⟩|j'⟩(√(A(s)_{i'j'})|0⟩ + √(1 − |A(s)_{i'j'}|)|1⟩)|0⟩`. -/
def IsUy {n : ℕ} (d : ℕ) (A : Op n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n)))
    (Uy : Op ((1 + n) + L n)) : Prop :=
  ∀ j' : Qubits (1 + n), act Uy (tensor (ket 0) (tensor (ket j') (ket 0 : State (1 + 1)))) =
    nrm d • ∑ i' ∈ F j', tensor (ket i') (tensor (ket j') (tensor
      (qb (csqrt (Amat A s i' j')) ((Real.sqrt (1 - ‖Amat A s i' j'‖) : ℝ) : ℂ)) (ket 0 : State 1)))

/-! ## Eqs. (48)–(49) -/

/-- `G = U_b̄e^{iπP₀}U_b̄†` on `R₁` (with `P₀`, issue SSO-19). -/
def G {n : ℕ} (Ub : Op (1 + n)) : Op (1 + n) :=
  Ub * ePi (P0 n) * Ubᴴ

/-- An operator on `R₁`, acting on `R₁R₂q₃q₄`. -/
def liftR {n : ℕ} (Y : Op (1 + n)) : Op ((1 + n) + L n) :=
  kron Y 1

/-- The wires of `a + (b + c)` qubits read as those of `(a + b) + c` qubits, in the same order. -/
def regroup (a b c : ℕ) : Qubits (a + (b + c)) ≃ Qubits ((a + b) + c) :=
  Equiv.arrowCongr (finCongr (Nat.add_assoc a b c).symm) (Equiv.refl (Fin 2))

/-- An operator on `a + (b + c)` qubits as one on `(a + b) + c` qubits (the same wires, regrouped). -/
def unassoc {a b c : ℕ} (M : Op (a + (b + c))) : Op ((a + b) + c) :=
  Matrix.reindex (regroup a b c) (regroup a b c) M

/-- `X(1 − Z)`. -/
def xmz : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat * (1 - PAULI.pauliZMat)

/-- `X(1 + Z)`. -/
def xpz : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat * (1 + PAULI.pauliZMat)

/-- **The right side of (48)** on `1 + ((1 + n) + L n)` qubits, with `R` in place of `U_b̄e^{iπ·}U_b̄†`. -/
def rhs48 {n : ℕ} (d : ℕ) (Ux Uy R : Op ((1 + n) + L n)) : Op (1 + ((1 + n) + L n)) :=
  (((d + 1 : ℕ) : ℂ) / 16) •
    (kron (op1 xmz) ((1 - ePi (Pl n)) * W Ux Uy * (1 - ePi (Pl n)) * (1 + R)) +
      kron (op1 xpz) ((1 + R) * (1 - ePi (Pl n)) * W Ux Uy * (1 - ePi (Pl n))))

/-- **The 32 unitaries of (49)**, indexed by `l = (c, a, b₁, b₂, b₃)`:
`(−1)^{a[c=0]+b₁+b₂} XZ^a ⊗ L e^{iπb₁P} W e^{iπb₂P} R'`, `(L, R') = (1, G^{b₃})` for `c = 0`, `(G^{b₃}, 1)` for
`c = 1`. -/
def Vterm {n : ℕ} (Ux Uy : Op ((1 + n) + L n)) (Ub : Op (1 + n)) (l : Qubits 5) :
    Op (1 + ((1 + n) + L n)) :=
  let E : Fin 2 → Op ((1 + n) + L n) := fun β => if β = 1 then ePi (Pl n) else 1
  let Gb : Op ((1 + n) + L n) := if l 4 = 1 then liftR (G Ub) else 1
  let Lf : Op ((1 + n) + L n) := if l 0 = 1 then Gb else 1
  let Rf : Op ((1 + n) + L n) := if l 0 = 0 then Gb else 1
  ((-1 : ℂ) ^ ((if l 0 = 0 ∧ l 1 = 1 then 1 else 0) + (l 2 : ℕ) + (l 3 : ℕ))) •
    kron (op1 (pauliXMat * (if l 1 = 1 then PAULI.pauliZMat else 1))) (Lf * E (l 2) * W Ux Uy * E (l 3) * Rf)

/-! ## The claims -/

/-- **`e^{iπQ} = 1 − 2Q`** for a projector `Q` (the form (40) and (48) use). -/
def ExpPiProj : Prop :=
  ∀ (k : ℕ) (Q : Op k), Q * Q = Q → ePi Q = 1 - (2 : ℂ) • Q

/-- **Eq. (39)**: `S|j⟩|j'⟩|z⟩ = |j'⟩|j⟩|z⟩`, and `S` is unitary. -/
def SwapAction : Prop :=
  ∀ n : ℕ, IsU (S n) ∧ ∀ (j j' : Qubits (1 + n)) (z : Qubits (1 + 1)),
    act (S n) (tensor (ket j) (tensor (ket j') (ket z))) = tensor (ket j') (tensor (ket j) (ket z))

/-- **Eq. (40)** (issues SSO-15, SSO-16): for Hermitian `A`, every `s`, every padding `F`, and unitaries `U_x`,
`U_y` acting as (37) with the conjugate outside the root and as (38),
`A(s) ⊗ |0̃⟩⟨0̃| = (d+1)PU_x†U_ySP = ((d+1)/4)(1 − e^{iπP})U_x†U_yS(1 − e^{iπP})`. -/
def Eq40 : Prop :=
  ∀ (n d : ℕ) (A : Op n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n))) (Ux Uy : Op ((1 + n) + L n)),
    A.IsHermitian → IsPad d A s F → IsU Ux → IsU Uy → IsUx d A s F gX Ux → IsUy d A s F Uy →
      kron (Amat A s) (P n) = ((d + 1 : ℕ) : ℂ) • (Pl n * W Ux Uy * Pl n) ∧
      kron (Amat A s) (P n) = (((d + 1 : ℕ) : ℂ) / 4) • ((1 - ePi (Pl n)) * W Ux Uy * (1 - ePi (Pl n)))

/-- **(40) as printed fails** (issue SSO-15): with `√(A(s)*_{ji})` in (37), for every `0 ≤ s < 1`,
`A(s) ⊗ |0̃⟩⟨0̃| ≠ (d+1)PU_x†U_ySP` (the entries at the negative diagonal entries `−(1 − s)` come out `1 − s`). -/
def Printed40Fails : Prop :=
  ∀ (n d : ℕ) (A : Op n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n))) (Ux Uy : Op ((1 + n) + L n)),
    A.IsHermitian → IsPad d A s F → 0 ≤ s → s < 1 → IsU Ux → IsU Uy →
    IsUx d A s F gPrinted Ux → IsUy d A s F Uy →
      kron (Amat A s) (P n) ≠ ((d + 1 : ℕ) : ℂ) • (Pl n * W Ux Uy * Pl n)

/-- **Eq. (48)** (issue SSO-19): with the hypotheses of `Eq40`, a unit `b` and a unitary `U_b̄` with
`U_b̄|0⟩ = |b̄⟩`, `H'(s) ⊗ P` is the right side of (48) with `P₀` inside `U_b̄e^{iπ·}U_b̄†`. -/
def Eq48 : Prop :=
  ∀ (n d : ℕ) (A : Op n) (b : State n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n)))
    (Ux Uy : Op ((1 + n) + L n)) (Ub : Op (1 + n)),
    A.IsHermitian → IsPad d A s F → IsU Ux → IsU Uy → IsUx d A s F gX Ux → IsUy d A s F Uy →
    ‖b‖ = 1 → IsU Ub → act Ub (ket 0) = bbar b →
      kron (H' A b s) (P n) = unassoc (rhs48 d Ux Uy (liftR (G Ub)))

/-- **(48) as printed is `0`** (issue SSO-19): with the `P` of (40) inside `U_b̄e^{iπP}U_b̄†`, for any `U_x`,
`U_y` and unitary `U_b̄` on `R₁`, the right side vanishes. -/
def Printed48Zero : Prop :=
  ∀ (n d : ℕ) (Ux Uy : Op ((1 + n) + L n)) (Ub : Op (1 + n)), IsU Ub →
    rhs48 d Ux Uy (liftR Ub * ePi (Pl n) * (liftR Ub)ᴴ) = 0

/-- **Eq. (49)**: with the hypotheses of `Eq48`, `H'(s) ⊗ P = ((d+1)/16) ∑_l V_l(s)` over the 32 labels. -/
def Eq49 : Prop :=
  ∀ (n d : ℕ) (A : Op n) (b : State n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n)))
    (Ux Uy : Op ((1 + n) + L n)) (Ub : Op (1 + n)),
    A.IsHermitian → IsPad d A s F → IsU Ux → IsU Uy → IsUx d A s F gX Ux → IsUy d A s F Uy →
    ‖b‖ = 1 → IsU Ub → act Ub (ket 0) = bbar b →
      kron (H' A b s) (P n) = ∑ l : Qubits 5, (((d + 1 : ℕ) : ℂ) / 16) • unassoc (Vterm Ux Uy Ub l)

/-- **The 32 terms are unitary** (p. 9: "a linear combination of 32 unitaries"), for any unitaries `U_x`,
`U_y`, `U_b̄`. -/
def VUnitary : Prop :=
  ∀ (n : ℕ) (Ux Uy : Op ((1 + n) + L n)) (Ub : Op (1 + n)), IsU Ux → IsU Uy → IsU Ub →
    ∀ l : Qubits 5, IsU (unassoc (Vterm Ux Uy Ub l))

/-- **`H̃'(s)` is Hermitian** for Hermitian `A` (the hypothesis TAYLORSIM puts on `H`). -/
def HtilHermitian : Prop :=
  ∀ (n : ℕ) (A : Op n) (b : State n) (s : ℝ), A.IsHermitian → (kron (H' A b s) (P n)).IsHermitian

/-- **Evolution under `H̃'(s)`** (p. 9, after (49)): `e^{−itH̃'} = e^{−itH'} ⊗ P + 1 ⊗ (1 − P)`, so evolving
`ψ ⊗ |0̃⟩` under `H̃'(s)` gives `(e^{−itH'}ψ) ⊗ |0̃⟩`. -/
def EvolTilde : Prop :=
  ∀ (n : ℕ) (A : Op n) (b : State n) (s t : ℝ),
    DUHAMEL.evol (kron (H' A b s) (P n)) t =
        kron (DUHAMEL.evol (H' A b s) t) (P n) + kron 1 (1 - P n) ∧
      ∀ ψ : State (1 + (1 + n)),
        act (DUHAMEL.evol (kron (H' A b s) (P n)) t) (tensor ψ (zt n)) =
          tensor (act (DUHAMEL.evol (H' A b s) t) ψ) (zt n)

/-- The statement of item `SSOLCU`. -/
def Statement : Prop :=
  ExpPiProj ∧ SwapAction ∧ Eq40 ∧ Printed40Fails ∧ Eq48 ∧ Printed48Zero ∧ Eq49 ∧ VUnitary ∧
    HtilHermitian ∧ EvolTilde

end

end QCertBench.SSOLCU
