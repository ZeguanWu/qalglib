import QCertBench.CLUSTER2DUNIV.Model
import QCertBench.EXACTUNIV.Model

/-!
# CLUSTERLAYOUT: universality of the one-way quantum computer on a 2D cluster (definitions)

Item `CLUSTERLAYOUT` (`items/CLUSTERLAYOUT/ITEM.md`), library block `cluster2duniv` (family MBUNIV),
the layout part (the calculus is item `CLUSTER2DUNIV`). This file only defines;
`QCertBench.CLUSTERLAYOUT.Statement` states the claims. Every definition below is part of the frozen
statement.

## Sources

* R. Raussendorf, D. E. Browne, H. J. Briegel, *Measurement-based quantum computation with cluster
  states*, arXiv:quant-ph/0301052v2 (library source `RBB03`): §II, p. 3 ("In this section we prove
  that the QC_C is a universal quantum computer"); §II B–E, pp. 4–12 (the gates, their combination,
  the removal of redundant qubits, the byproducts); §II H, p. 21 ("Already the next-neighbor CNOT
  with general rotations is universal since a general CNOT can be assembled of a next-neighbor CNOT
  and swap gates which can themselves be composed of next-neighbor CNOTs"; the rectangular cluster
  with the qubit wires horizontal, the register propagating from left to right).
* R. Raussendorf, H. J. Briegel, *A one-way quantum computer*, arXiv:quant-ph/0010033v1 (`RB01`),
  pp. 2–3, d): "The gates described - the CNOT and arbitrary one-qubit rotations - form a universal
  set".
* R. Raussendorf, H. J. Briegel, *Computational model underlying the one-way quantum computer*,
  arXiv:quant-ph/0108067v2 (`RB02`), §1 and §5.3 (rounds and logical depth, not claimed here).

Formulas checked against rendered PDF pages on 2026-11-12 (RBB03 pp. 20–21; RB01 pp. 2–3).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Circuits** are item EXACTUNIV's circuits over `{R_φ, R_y, CNOT}` (`Circuit UnivGate N`): one-qubit
  gates and CNOTs between any two of the `N` wires, first instruction first. `|K|` is the number of
  instructions (`K.length`).
* **The cluster** is a rectangle of `ℤ²` (`rect N L`): the columns `0, …, 8L` and the rows
  `0, …, 2N − 2`. Wire `i` runs along row `2i` from its input `(0, 2i)` to its output `(8L, 2i)`
  (`pos`), the register propagating from left to right (RBB03 p. 21).
* **A gate simulation on it** is item GADGETTHM's gate cluster with Scheme 1's output (`gadgetOut`),
  and "realizes `U` on a branch" is item CLUSTER2DUNIV's `Realizes`; the byproduct is item
  CLUSTER2DUNIV's `byp`, `⊗_i σ_x^{x_i} σ_z^{z_i}`.
* **Adaptivity** (RBB03 Eq. (78), "fixes the order of measurements"): the measured qubits are listed
  in a measurement order `ord`; the measurement direction of a qubit on a branch depends only on the
  outcomes of the qubits measured before it (`Earlier`).
* **The layout specification** (`LayoutSpec`): the inputs and outputs at the ends of the rows `2i`;
  `ord` lists every measured qubit (every qubit but the outputs) once; the directions are adaptive;
  every direction is a unit vector, either `ẑ` (a redundant qubit, RBB03 §II C) or in the `x`-`y`
  plane.
-/

namespace QCertBench.CLUSTERLAYOUT

open QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.CLUSTER2DUNIV
  QCertBench.EXACTUNIV

noncomputable section

/-- The site `(x, y)` of `ℤ²`. -/
def pos (x y : ℤ) : Site 2 :=
  ![x, y]

/-- **The rectangular cluster** of the layout: the columns `0, …, 8L` and the rows `0, …, 2N − 2` of
`ℤ²` (`N` wires on the rows `0, 2, …, 2N − 2`, `L` layers of width `8`). -/
def rect (N L : ℕ) : Finset (Site 2) :=
  ((Finset.Icc (0 : ℤ) (8 * (L : ℤ))) ×ˢ (Finset.Icc (0 : ℤ) (2 * (N : ℤ) - 2))).image fun p =>
    pos p.1 p.2

/-- **`p` is measured before `a`** in the measurement order `ord` (its index is smaller; a qubit not
in `ord`, an output, comes after all of them). -/
def Earlier {α : Type*} [DecidableEq α] (ord : List α) (p a : α) : Prop :=
  ord.idxOf p < ord.idxOf a

/-- **The layout specification** of a gate simulation on the rectangle `rect N L`:
* the input of wire `i` is `(0, 2i)` and its output is `(8L, 2i)`;
* `ord` lists the measured qubits, every qubit but the outputs, each once;
* the direction of a qubit on a branch `s` depends only on the outcomes of the qubits measured before
  it (RBB03 Eq. (78));
* every measured qubit is measured along a unit vector that is `ẑ` or lies in the `x`-`y` plane. -/
def LayoutSpec (N L : ℕ) (g : GateCluster (rect N L) N) (ord : List (rect N L))
    (r : (rect N L → Fin 2) → rect N L → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i : Fin N, ((g.inp i : rect N L) : Site 2) = pos 0 (2 * ((i : ℕ) : ℤ))) ∧
    (∀ i : Fin N, ((g.out i : rect N L) : Site 2) = pos (8 * (L : ℤ)) (2 * ((i : ℕ) : ℤ))) ∧
    ord.Nodup ∧ (∀ a, a ∈ ord ↔ a ∉ g.CO) ∧
    (∀ (s s' : rect N L → Fin 2) (a : rect N L),
      (∀ p, Earlier ord p a → s p = s' p) → r s a = r s' a) ∧
    ∀ (s : rect N L → Fin 2) (a : rect N L), a ∉ g.CO →
      ‖r s a‖ = 1 ∧ (r s a = zDir ∨ r s a 2 = 0)

end

end QCertBench.CLUSTERLAYOUT
