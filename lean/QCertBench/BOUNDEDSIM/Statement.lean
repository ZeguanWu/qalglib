import QCertBench.BOUNDEDSIM.Defs

/-!
# BOUNDEDSIM: the statement (VDVB07 Theorem 3, with Eq. (19) as its proof supports it)

Item `BOUNDEDSIM` (`items/BOUNDEDSIM/ITEM.md`), library block `boundedsim`. The definitions are in
`QCertBench.BOUNDEDSIM.Defs`; the subcubic trees and the Schmidt rank `χ_{A,B}` are item ENTWIDTH's.

* `Theorem3` (VDVB07 Theorem 3, p. 7, and its proof, pp. 7–9): for every state `|ψ⟩` on `n ≥ 3` qubits and every subcubic
  tree `T` whose leaves are the qubits, there is a tree tensor network on `T` that describes `|ψ⟩`, is in normal form,
  has bond dimension `χ_{A^e_T,B^e_T}(|ψ⟩)` on every inner edge `e`, and has dimension
  `D = max(2, max_{e inner} χ_{A^e_T,B^e_T}(|ψ⟩))`.

VDVB07 prints Eq. (19) as `log₂ D = max_{e∈T} χ_{A^e_T,B^e_T}(|ψ⟩)`, with `χ` the Schmidt rank. That is false: for the
four-qubit GHZ state every cut has `χ = 2`, so the printed form gives `D = 4`, while the network of the proof has bonds and
physical indices of range `2`, so `D = 2` (`Sanity`). The proof's network has the Schmidt rank as the range of each inner
bond and `2` for each physical index (its footnote [21]: only inner edges are used), which is the form claimed here
(issue MBR-4). With `n = 2` the tree is a single edge with no inner vertex and no tensor, and describes only
`|00⟩ + |11⟩`; the proof roots the tree at an inner vertex, so the claim is for `n ≥ 3` (`ITEM.md`, R3).

Not claimed (`ITEM.md`): Theorem 2 (cited from Shi–Duan–Vidal) and Theorems 4–5, which rest on it (scope exclusions with
a cited dependency; a simulation claim would also need a model of classical computation); Theorem 6 and §III C
(a)–(c) (cited algorithms; Theorem 6 also asserted without proof); the eigenvector sketch (46)–(52); the `O(nD³)`
parameter count and the χ-width interpretation of §III C, asserted without proof (rule 5; issues BOUNDEDSIM-1 and
BOUNDEDSIM-2).
-/

namespace QCertBench.BOUNDEDSIM

open QCertBench.ENTWIDTH QCertBench.VREG

/-- **VDVB07 Theorem 3** (p. 7), with Eq. (19) in the form its proof supports: for a state `|ψ⟩` on `n ≥ 3` qubits and a
subcubic tree `T` with the qubits as leaves, some tree tensor network on `T` describes `|ψ⟩`, is in normal form, has
the Schmidt rank `χ_{A^e_T,B^e_T}(|ψ⟩)` as the range of the bond on every inner edge `e`, and has dimension
`D = max(2, max_{e inner} χ_{A^e_T,B^e_T}(|ψ⟩))`. -/
def Theorem3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SubcubicTree V) (ψ : VState V),
    3 ≤ Fintype.card V → ‖ψ‖ = 1 →
      ∃ N : TTN T, N.Describes ψ ∧ N.NormalForm ψ ∧ N.Bonds ψ ∧ N.dim = max 2 (maxInner T ψ)

/-- **The statement of item `BOUNDEDSIM`.** -/
def Statement : Prop :=
  Theorem3

end QCertBench.BOUNDEDSIM
