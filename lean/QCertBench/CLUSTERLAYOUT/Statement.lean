import QCertBench.CLUSTERLAYOUT.Model

/-!
# CLUSTERLAYOUT: universality of the one-way quantum computer on a 2D cluster (statement)

Item `CLUSTERLAYOUT` (`items/CLUSTERLAYOUT/ITEM.md`), library block `cluster2duniv`, the layout part.
The definitions are in `QCertBench.CLUSTERLAYOUT.Model`. This file states; it proves nothing.
`QCertBench.CLUSTERLAYOUT.Main` proves `statement : Statement`.

## What is claimed (reading choices R1–R4)

Here `N` is the number of wires (logical qubits) of a circuit `K` over item EXACTUNIV's
`{R_φ, R_y, CNOT}`, with CNOTs between any two wires, and `|K|` (`K.length`) is its number of gates.

* `Simulation` (RBB03 §II, "simulates" read per branch, reading choice R1): for `N ≥ 1` and every
  circuit `K`, there are a number of layers `L ≤ 1 + 7 · N · |K|`, a gate simulation on the rectangle
  `rect N L` with the layout specification (inputs on column `0`, outputs on column `8L`, a
  measurement order, directions adaptive to earlier outcomes, unit directions along `ẑ` or in the
  `x`-`y` plane), and byproduct exponents, such that on every branch `s` the simulation realizes
  `U_Σ(s) · U_K` (item CLUSTER2DUNIV's `Realizes`): the output is `μ_s(x|_{C∖C_O}) · (U_Σ(s) U_K ψ)(x ∘ out)`
  with `μ_s ≠ 0` the same for every input `ψ`. All qubits but the `N` outputs are measured.
* `RectCard` (the size of the layout, reading choice R3): `|rect N L| = (2N − 1)(8L + 1)`; so the
  layout of `Simulation` has at most `(2N − 1)(8(1 + 7N|K|) + 1)` qubits, and as many measurements
  less `N`. This bound is for this layout only (issue MBU-3).
* `Universality` (RBB03 p. 3, RB01 d), with item EXACTUNIV's universality): for `n ≥ 1` and every
  unitary `U` on `n` qubits there is such a simulation on `N = n + (n − 2)` wires that, on every
  branch, outputs `μ_s · U_Σ(s) (U|ψ⟩ ⊗ |0…0⟩)` for every input `|ψ⟩ ⊗ |0…0⟩`, the `n − 2` work wires
  in `|0⟩`.

**Not claimed** (R5): round counts and the logical depth (RBB03 (138), RB02 §5.3); the resource
bounds (137)–(140) and RB02 Eq. (104) as printed (issue MBU-3); the long-range CNOT of RBB03 §IV C;
the Clifford part in one round (block cliffordround).
-/

namespace QCertBench.CLUSTERLAYOUT

open QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.CLUSTER2DUNIV
  QCertBench.EXACTUNIV

/-- **Universal simulation of a circuit on a rectangle of `ℤ²`** (RBB03 §II; RB01 d)): for `N ≥ 1`
wires and every circuit `K` over `{R_φ, R_y, CNOT}`, a layout of `L ≤ 1 + 7 · N · |K|` layers on
`rect N L` with its measurement order, adaptive directions and byproducts realizes `U_Σ(s) U_K` on every
branch `s`; all qubits but the outputs are measured. -/
def Simulation : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ K : Circuit UnivGate N,
    ∃ L : ℕ, L ≤ 1 + 7 * N * K.length ∧
      ∃ (g : GateCluster (rect N L) N) (ord : List (rect N L))
        (r : (rect N L → Fin 2) → rect N L → EuclideanSpace ℝ (Fin 3))
        (b : (rect N L → Fin 2) → (Fin N → Fin 2) × (Fin N → Fin 2)),
        LayoutSpec N L g ord r ∧ ord.length + N = (rect N L).card ∧
          ∀ s : rect N L → Fin 2,
            Realizes (rect N L) g (r s) s (byp (b s) * Circuit.eval univMat K)

/-- **The size of the layout**: `rect N L` has `(2N − 1)(8L + 1)` qubits. -/
def RectCard : Prop :=
  ∀ N L : ℕ, 1 ≤ N → (rect N L).card = (2 * N - 1) * (8 * L + 1)

/-- **Universality** (RBB03 p. 3: "the QC_C is a universal quantum computer"; with item EXACTUNIV's
`Universality`): for `n ≥ 1` and every unitary `U` on `n` qubits, a layout on `N = n + (n − 2)` wires
with its measurement order, adaptive directions and byproducts outputs, on every branch `s`,
`μ_s(x|_{C∖C_O}) · (U_Σ(s) (U|ψ⟩ ⊗ |0…0⟩))(x ∘ out)` for every input `|ψ⟩ ⊗ |0…0⟩`, with `μ_s ≠ 0` the same
for every `ψ`. -/
def Universality : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ U : Op n, U ∈ Matrix.unitaryGroup (Qubits n) ℂ →
    ∃ (L : ℕ) (g : GateCluster (rect (n + (n - 2)) L) (n + (n - 2)))
      (ord : List (rect (n + (n - 2)) L))
      (r : (rect (n + (n - 2)) L → Fin 2) → rect (n + (n - 2)) L → EuclideanSpace ℝ (Fin 3))
      (b : (rect (n + (n - 2)) L → Fin 2) →
        (Fin (n + (n - 2)) → Fin 2) × (Fin (n + (n - 2)) → Fin 2)),
      LayoutSpec (n + (n - 2)) L g ord r ∧
        ∀ s : rect (n + (n - 2)) L → Fin 2,
          ∃ μ : ({a // a ∉ g.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
            ∀ (ψ : State n) (x : VREG.VQubits (rect (n + (n - 2)) L)),
              gadgetOut (rect (n + (n - 2)) L) g (r s) s (tensor ψ (ket fun _ => 0)) x =
                μ (fun a => x a.1) *
                  act (byp (b s)) (tensor (act U ψ) (ket fun _ => 0)) (fun i => x (g.out i))

/-- The statement of item `CLUSTERLAYOUT`. -/
def Statement : Prop :=
  Simulation ∧ RectCard ∧ Universality

end QCertBench.CLUSTERLAYOUT
