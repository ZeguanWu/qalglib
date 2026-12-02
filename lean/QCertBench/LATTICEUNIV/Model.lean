import QCertBench.UNIVRESOURCE.Model
import QCertBench.PAULIYZ.Defs
import QCertBench.EXACTUNIV.Model
import QCertBench.CLUSTER.Model

/-!
# LATTICEUNIV: lattice graph states and efficient universal resources (definitions)

Item `LATTICEUNIV` (`items/LATTICEUNIV/ITEM.md`), library block `latticeuniv` (family MBRES). This file only defines;
`QCertBench.LATTICEUNIV.Statement` states the item's claims. Every definition below is part of the frozen statement.

## Sources

* M. Van den Nest, A. Miyake, W. Dür, H. J. Briegel, *Universal resources for measurement-based quantum computation*,
  arXiv:quant-ph/0604010v2 (`VMDB06`): Theorem 2 and Fig. 1, p. 3.
* M. Van den Nest, W. Dür, A. Miyake, H. J. Briegel, *Fundamentals of universality in one-way quantum computation*,
  arXiv:quant-ph/0702116v2 (`VDMB07`): §3.3, Definition 2 (pp. 15–16); §7, Theorem 11 and Fig. 2 (pp. 31–32).
  VMDB06 Fig. 1 and VDMB07 Fig. 2 are the same picture. Checked on rendered pages (2026-11-14).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Coordinates.** The triangular lattice of Fig. 2(b) is `ℤ²` with the neighbours `±(1, 0)`, `±(0, 1)`, `±(1, −1)`
  (`triLattice`). The hexagonal lattice of Fig. 2(a) has two copies of `ℤ²`, `A` (`0`) and `B` (`1`); `A(i, j)` is
  adjacent to `B(i, j)`, `B(i + 1, j)`, `B(i, j + 1)` (`hexLattice`), so two `B` sites have a common `A` neighbour iff
  they are neighbours in the triangular lattice, and there is one hexagon per `B` site. The Kagome lattice of
  Fig. 2(c) is the triangular lattice without the sites with both coordinates odd (the `σ_z` sites ♦ of Fig. 2(b)).
  The square lattice of Fig. 2(d), the 2D cluster, is item CLUSTER's lattice `ℤ²` (`CLUSTER.lattice 2`).
* **Finite patches.** The figures show infinite lattices; a resource is a family of finite states. The patch of side
  `d` of each lattice is the lattice's graph induced on a `d × d` block of cells (parallelogram patches in the
  lattice's own coordinates), with its sites numbered by `finProdFinEquiv`: the triangular and square patches have
  the `d²` sites `(i, j)`, `0 ≤ i, j < d`; the hexagonal patch the `2d²` sites `A(i, j)`, `B(i, j)`; the Kagome patch
  the `3d²` sites `(2m, 2n)`, `(2m + 1, 2n)`, `(2m, 2n + 1)`, `0 ≤ m, n < d`. Each member is GRAPHSTATE's graph state
  of the patch, an `N`-qubit state (CIRCUIT's `State N`). The four families are indexed by the side `d ≥ 1`.
* **Protocols** are item UNIVRESOURCE's deterministic LOCC protocols with every qubit a party. `pdepth` is
  the length of the longest branch (the number of local operations one after the other), the reading of "LOCC in
  poly(n) time". `IsPauliYZ` says that every operation with more than one outcome is a projective
  measurement of `σ_y` or `σ_z` (item PAULIYZ's `pauliProj`) and every other operation is a local unitary (VDMB07
  p. 31: "we translationally apply `σ_y` and `σ_z` measurements … applying local Clifford unitary corrections").
* **Definition 2** (`IsEffUniversal`): for every family of states `|φ_n⟩` obtained from `|0…0⟩` by circuits `C_n` on
  `n` wires over item EXACTUNIV's gates `{R_φ, R_y, CNOT}` with `|C_n| ≤ c·n^k + c` (`PolyCircuitFamily`; the
  circuits need not be uniform), there are constants `c', k'` such that for every `n ≥ 1` some member on
  `N ≤ c'·n^k' + c'` qubits is transformed into `|φ_n⟩_A|0⟩_Ā` (UNIVRESOURCE's `pad`, for some output set `A`) by a
  deterministic LOCC protocol of depth at most `c'·n^k' + c'`. Classical side processing is not modelled.
-/

namespace QCertBench.LATTICEUNIV

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE
  QCertBench.EXACTUNIV

noncomputable section

/-! ## The lattices (VDMB07 Fig. 2; VMDB06 Fig. 1) -/

/-- **The triangular lattice** (Fig. 2(b)) on `ℤ²`: `p` and `q` are neighbours iff `q − p` is one of `±(1, 0)`,
`±(0, 1)`, `±(1, −1)` (Mathlib's `SimpleGraph.fromRel` adds the reversed directions). -/
def triLattice : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q => q - p = (1, 0) ∨ q - p = (0, 1) ∨ q - p = (1, -1)

instance : DecidableRel triLattice.Adj := fun p q =>
  inferInstanceAs (Decidable (p ≠ q ∧ ((q - p = (1, 0) ∨ q - p = (0, 1) ∨ q - p = (1, -1)) ∨
    (p - q = (1, 0) ∨ p - q = (0, 1) ∨ p - q = (1, -1)))))

/-- **The hexagonal (honeycomb) lattice** (Fig. 2(a)): the sites `A(i, j) = (0, i, j)` and `B(i, j) = (1, i, j)`;
`A(i, j)` is adjacent to `B(i, j)`, `B(i + 1, j)` and `B(i, j + 1)`, and there are no other edges. -/
def hexLattice : SimpleGraph (Fin 2 × ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q =>
    p.1 = 0 ∧ q.1 = 1 ∧ (q.2 - p.2 = (0, 0) ∨ q.2 - p.2 = (1, 0) ∨ q.2 - p.2 = (0, 1))

instance : DecidableRel hexLattice.Adj := fun p q =>
  inferInstanceAs (Decidable (p ≠ q ∧
    ((p.1 = 0 ∧ q.1 = 1 ∧ (q.2 - p.2 = (0, 0) ∨ q.2 - p.2 = (1, 0) ∨ q.2 - p.2 = (0, 1))) ∨
      (q.1 = 0 ∧ p.1 = 1 ∧ (p.2 - q.2 = (0, 0) ∨ p.2 - q.2 = (1, 0) ∨ p.2 - q.2 = (0, 1))))))

/-! ## Finite patches and their graph states -/

/-- The site `(i, j)` (`0 ≤ i, j < d`) of the `d × d` block, numbered `k = d·i + j` (Mathlib's `finProdFinEquiv`). -/
def blockCoord (d : ℕ) (k : Fin (d * d)) : ℤ × ℤ :=
  (((finProdFinEquiv.symm k).1 : ℕ), ((finProdFinEquiv.symm k).2 : ℕ))

/-- The sites of the hexagonal patch of side `d`: the sublattice label and the cell, `k = d²·s + (d·i + j)`. -/
def hexCoord (d : ℕ) (k : Fin (2 * (d * d))) : Fin 2 × ℤ × ℤ :=
  ((finProdFinEquiv.symm k).1, blockCoord d (finProdFinEquiv.symm k).2)

/-- The sites of the Kagome patch of side `d`: cell `(m, n)` holds `(2m, 2n)` (label `0`), `(2m + 1, 2n)` (label `1`)
and `(2m, 2n + 1)` (label `2`) of the triangular lattice, `k = d²·c + (d·m + n)`. -/
def kagCoord (d : ℕ) (k : Fin (3 * (d * d))) : ℤ × ℤ :=
  (2 * (blockCoord d (finProdFinEquiv.symm k).2).1 + if (finProdFinEquiv.symm k).1 = 1 then 1 else 0,
    2 * (blockCoord d (finProdFinEquiv.symm k).2).2 + if (finProdFinEquiv.symm k).1 = 2 then 1 else 0)

/-- The site `(i, j)` of the `d × d` block as a site of item CLUSTER's lattice `ℤ²`. -/
def sqCoord (d : ℕ) (k : Fin (d * d)) : CLUSTER.Site 2 :=
  ![(blockCoord d k).1, (blockCoord d k).2]

/-- **The hexagonal patch of side `d`**: the hexagonal lattice induced on `A(i, j)`, `B(i, j)`, `0 ≤ i, j < d`. -/
def hexPatch (d : ℕ) : SimpleGraph (Fin (2 * (d * d))) :=
  hexLattice.comap (hexCoord d)

/-- **The triangular patch of side `d`**: the triangular lattice induced on `(i, j)`, `0 ≤ i, j < d`. -/
def triPatch (d : ℕ) : SimpleGraph (Fin (d * d)) :=
  triLattice.comap (blockCoord d)

/-- **The Kagome patch of side `d`**: the triangular lattice induced on the `3d²` sites of `kagCoord d`, which are
the sites of `[0, 2d)²` with not both coordinates odd. -/
def kagPatch (d : ℕ) : SimpleGraph (Fin (3 * (d * d))) :=
  triLattice.comap (kagCoord d)

/-- **The square patch of side `d`**: item CLUSTER's lattice `ℤ²` induced on the `d × d` block, the graph of the
`d × d` cluster (VDMB07's `|C_{d×d}⟩`). -/
def sqPatch (d : ℕ) : SimpleGraph (Fin (d * d)) :=
  (CLUSTER.lattice 2).comap (sqCoord d)

instance (d : ℕ) : DecidableRel (hexPatch d).Adj := fun a b =>
  inferInstanceAs (Decidable (hexLattice.Adj (hexCoord d a) (hexCoord d b)))

instance (d : ℕ) : DecidableRel (triPatch d).Adj := fun a b =>
  inferInstanceAs (Decidable (triLattice.Adj (blockCoord d a) (blockCoord d b)))

instance (d : ℕ) : DecidableRel (kagPatch d).Adj := fun a b =>
  inferInstanceAs (Decidable (triLattice.Adj (kagCoord d a) (kagCoord d b)))

instance (d : ℕ) : DecidableRel (sqPatch d).Adj := fun a b =>
  inferInstanceAs (Decidable ((CLUSTER.lattice 2).Adj (sqCoord d a) (sqCoord d b)))

/-- The hexagonal-lattice graph state of side `d`, a state on `2d²` qubits. -/
def hexState (d : ℕ) : State (2 * (d * d)) := graphState (hexPatch d)

/-- The triangular-lattice graph state of side `d`, a state on `d²` qubits. -/
def triState (d : ℕ) : State (d * d) := graphState (triPatch d)

/-- The Kagome-lattice graph state of side `d`, a state on `3d²` qubits. -/
def kagState (d : ℕ) : State (3 * (d * d)) := graphState (kagPatch d)

/-- The `d × d` cluster state `|C_{d×d}⟩`, a state on `d²` qubits. -/
def sqState (d : ℕ) : State (d * d) := graphState (sqPatch d)

/-! ## The four resources (VMDB06 p. 2; VDMB07 Eq. (2)) -/

/-- **The hexagonal-lattice resource**: the patches of side `d ≥ 1`. -/
def hexFamily : {d : ℕ // 1 ≤ d} → Σ N : ℕ, State N :=
  fun d => ⟨2 * (d.1 * d.1), hexState d.1⟩

/-- **The triangular-lattice resource**: the patches of side `d ≥ 1`. -/
def triFamily : {d : ℕ // 1 ≤ d} → Σ N : ℕ, State N :=
  fun d => ⟨d.1 * d.1, triState d.1⟩

/-- **The Kagome-lattice resource**: the patches of side `d ≥ 1`. -/
def kagFamily : {d : ℕ // 1 ≤ d} → Σ N : ℕ, State N :=
  fun d => ⟨3 * (d.1 * d.1), kagState d.1⟩

/-- **The square-lattice resource** `Ψ_2D = {|C_{d×d}⟩}`: the `d × d` cluster states, `d ≥ 1`. -/
def sqFamily : {d : ℕ // 1 ≤ d} → Σ N : ℕ, State N :=
  fun d => ⟨d.1 * d.1, sqState d.1⟩

/-! ## Protocols: depth and the `σ_y`/`σ_z` form -/

universe u

/-- **The depth** of a protocol: the number of local operations on its longest branch. -/
def pdepth {V : Type u} : Protocol V → ℕ
  | .done => 0
  | .meas _ _ _ next => (Finset.univ.sup fun j => pdepth (next j)) + 1

/-- **A protocol of `σ_y` and `σ_z` measurements and local unitaries** (VDMB07 p. 31): every operation with more
than one outcome is a projective measurement of `σ_y` or `σ_z` on one qubit (outcome `s` has item PAULIYZ's
projector `P_{j,s} = (1 ± σ_j)/2`, `j = 2` or `3`), and every other operation is a unitary on one qubit. -/
def IsPauliYZ {V : Type u} : Protocol V → Prop
  | .done => True
  | .meas _ k M next =>
      ((∃ (h : k = 2) (j : Fin 4), (j = 2 ∨ j = 3) ∧ ∀ s, M s = PAULIYZ.pauliProj j (Fin.cast h s)) ∨
        (k = 1 ∧ ∀ s, M s ∈ unitaryGroup (Fin 2) ℂ)) ∧ ∀ j, IsPauliYZ (next j)

/-- **`|ψ⟩ → |φ⟩` by `σ_y`/`σ_z` measurements and local unitaries, with unit probability**: some valid protocol of
that form ends in `|φ⟩` (up to a scalar) on every branch. -/
def PauliLOCC {N : ℕ} (ψ φ : State N) : Prop :=
  ∃ P : Protocol (Fin N), P.Valid ∧ IsPauliYZ P ∧ P.Ends ψ φ

/-! ## Efficient universal resources (VDMB07 Definition 2) -/

/-- **A family of states obtained by a poly(n)-sized family of circuits** (VDMB07 Definition 2): there are constants
`c, k` such that for every `n ≥ 1`, `|φ_n⟩ = C_n|0…0⟩` for a circuit `C_n` on `n` wires over item EXACTUNIV's gates
`{R_φ, R_y, CNOT}` with at most `c·n^k + c` gates. The circuits need not be uniform. -/
def PolyCircuitFamily (φ : ∀ n : ℕ, State n) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ C : Circuit UnivGate n,
    C.size ≤ c * n ^ k + c ∧ φ n = act (Circuit.eval univMat C) (ket fun _ => 0)

/-- **An efficient universal resource** (VDMB07 Definition 2): for every family `{|φ_n⟩}` obtained by a
poly(n)-sized family of circuits there are constants `c, k` such that for every `n ≥ 1` some member `|ψ⟩` of `Ψ`, on
`N ≤ c·n^k + c` qubits, is transformed into `|φ_n⟩_A|0⟩_Ā` (UNIVRESOURCE's `pad`, Eq. (7) read with Eq. (3)'s output
set `A`) by a deterministic LOCC protocol of depth at most `c·n^k + c`. Classical side processing is not modelled. -/
def IsEffUniversal {ι : Type*} (Ψ : ι → Σ N : ℕ, State N) : Prop :=
  ∀ φ : ∀ n : ℕ, State n, PolyCircuitFamily φ →
    ∃ c k : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ i, (Ψ i).1 ≤ c * n ^ k + c ∧
      ∃ (e : Fin n ↪ Fin (Ψ i).1) (P : Protocol (Fin (Ψ i).1)),
        P.Valid ∧ P.Ends (Ψ i).2 (pad e (φ n)) ∧ pdepth P ≤ c * n ^ k + c

/-! ## The output sites of Fig. 2(d) -/

/-- **The output site `(m, n)`** of the Kagome → square step: `(3, 2) + m·(3, 1) + n·(1, 3)` of the triangular
lattice. The square lattice of Fig. 2(d) has these sites, with the neighbours `±(3, 1)`, `±(1, 3)`. -/
def outSite (m n : ℤ) : ℤ × ℤ :=
  (3 + 3 * m + n, 2 + m + 3 * n)

end

end QCertBench.LATTICEUNIV
