import QCertBench.CIRCUIT.Model
import QCertBench.PAULI.Model
import QCertBench.DENSITY.Model

/-!
# VREG: qubit registers indexed by a finite vertex set (definitions)

Item `VREG` (`items/VREG/ITEM.md`), library block `vreg` (shared model of the MBQC families
GRAPHSTATE, MCALC, MBFLOW, MBUNIV, MBRES). This file only defines; it states and proves nothing
beyond the injectivity of `sitePair` and the bijectivity of `vertexSplit` and `addQubitEquiv`.
`QCertBench.VREG.Statement` states the item's claims about these definitions. Later MBQC items
build on this file, so every definition below is part of the frozen statement.

## Sources

* M. Hein, J. Eisert, H. J. Briegel, *Multi-party entanglement in graph states*,
  arXiv:quant-ph/0307130v7 (library source `HEB04`), §II.B, p. 2: "`𝓗_V = (ℂ²)^{⊗V}`", "each
  vertex labels a two-level quantum system or qubit", Eqs. (5)–(6) `K_G^{(a)} = σ_x^{(a)}
  ∏_{b∈N_a} σ_z^{(b)}`, "where the upper index specifies the Hilbert space on which the operator
  acts" (p. 3).
* M. Hein, W. Dür, J. Eisert, R. Raussendorf, M. Van den Nest, H.-J. Briegel, *Entanglement in
  graph states and its applications*, arXiv:quant-ph/0602096v1 (library source `HDERVB06`), §1.2,
  pp. 9–10: `𝐇^a ≃ ℂ²`, `σ_0^a = 1_a, σ_1^a = σ_x^a, σ_2^a = σ_y^a, σ_3^a = σ_z^a`, "the upper
  index specifies the Hilbert space on which the operator acts"; Eq. (7) `P^a_{z,±} =
  (1 ± σ_z^a)/2`; Eq. (8) `|+⟩^V = ⊗_{a∈V} |+⟩^a`, `𝒫^V = ⊗_{a∈V} 𝒫^a`; Eq. (9) `σ_z^U =
  ⊗_{b∈U} σ_z^b`; "`a` refers to both the vertex and the corresponding one-element set `{a}`
  ensuring that `σ_x^a ≡ σ_x^{{a}}`"; partitions `(A_1, …, A_M)` of `V`.
* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (library
  source `DKP07`), §2.2, Definition 1, pp. 6–7: "we write `𝔥_V` for the associated quantum state
  space `⊗_{i∈V} ℂ²`", and `𝔥_I`, `𝔥_O` for the inputs and outputs; §3.1, p. 9: `q ↦ q ⊗ |+⟩_i`
  (`N_i`) and the unnormalized `⟨+_α|_i q` on the qubits not yet measured (measurement).

Formulas checked against rendered PDF pages on 2026-11-08 (HEB04 p. 2; HDERVB06 pp. 9–10;
DKP07 pp. 7, 9).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Vertex sets are finite types.** A register is indexed by any type `V` with `[Fintype V]` and
  `[DecidableEq V]`: the vertices of a graph (HEB04: a finite `V ⊂ ℕ`; HDERVB06: `V = {1, …, N}`),
  the qubits of a pattern, or a subset of them as the subtype `{a // a ∈ S}` of a `Finset`.
* **Registers.** Basis labels are `x : V → Fin 2` (`VQubits V`; HDERVB06 identifies `U ⊆ V` with
  `U ∈ 𝔽₂^V`), states are `EuclideanSpace ℂ (V → Fin 2)` (`VState V`, `𝓗_V = (ℂ²)^{⊗V}`), and
  operators are matrices indexed by labels (`VOp V`), acting through `Matrix.toEuclideanCLM`
  (`vact`), with basis states `vket x`. For `V = Fin n` these are CIRCUIT's `Qubits n`, `State n`,
  `Op n`, `act`, `ket` by definition.
* **Operators on sites.** `place w U` puts a `k`-qubit operator `U` (CIRCUIT's `Op k`) on the
  distinct vertices `w 0, …, w (k-1)` with the entry formula of CIRCUIT's `embed`;
  `onSite a A = place (site a) (op1 A)` is the source's `A^a` for a `2 × 2` matrix `A`;
  `siteProd B = ⊗_{a∈V} B_a` has entry `∏_a B_a(x_a, y_a)`; `onSet U A = ⊗_{b∈U} A^b`
  (HDERVB06 Eq. (9), the identity off `U`); `vPauli s` is the vertex Pauli string
  `⊗_a σ_{s a}` with PAULI's labels (`0 = I, 1 = X, 2 = Y, 3 = Z`, HDERVB06's `σ_0, …, σ_3`).
* **Product states.** `prodState φ = ⊗_{a∈V} φ_a` for one-qubit states `φ_a` (CIRCUIT's
  `State 1`), HDERVB06 Eq. (8).
* **Phases.** `VEqUpToPhase φ ψ` is PAULI's `EqUpToPhase` on `𝓗_V`, for the MBQC rules that the
  sources prove up to a global phase.
* **Relabelling.** A bijection `e : V ≃ W` relabels labels by `x ↦ x ∘ e.symm` (`labelEquiv`),
  states by the linear isometry `relabel e` (`Mathlib`'s `LinearIsometryEquiv.piLpCongrLeft`) and
  operators by `relabelOp e` (`Matrix.reindex`). With `W = Fin n` this is the block's bridge (C)
  to CIRCUIT's `n`-qubit register.
* **Two registers side by side** are indexed by the sum type `A ⊕ B`: `vtensor u v = u ⊗ v`
  (left summand first), `opTensor P Q = P ⊗ Q`, the partial traces `ptraceR` (over `B`, DENSITY's
  `trB`) and `ptraceL` (over `A`, DENSITY's `trA`) by DENSITY's entry formula, and the partial
  bras `braR φ ψ = ⟨φ|_B ψ` and `braL φ ψ = ⟨φ|_A ψ`: the unnormalized state of the qubits that
  remain after a measurement of `B` (or `A`) with outcome `φ` (DKP07 §3.1).
* **Splits of a vertex set.** A partition `V = S ∪ (V ∖ S)` is `splitEquiv S : {a // a ∈ S} ⊕
  {a // a ∉ S} ≃ V` (Mathlib's `Equiv.sumCompl`). One vertex is split off by `vertexSplit a :
  {b // b ≠ a} ⊕ Fin 1 ≃ V`; one qubit is added to (or, read backwards, removed from) a `Finset`
  register by `addQubitEquiv : {a // a ∈ S} ⊕ Fin 1 ≃ {a // a ∈ T}` for `T = insert i S`,
  `i ∉ S`. The single qubit is always the `Fin 1` summand, so its register is CIRCUIT's
  `State 1`.
-/

namespace QCertBench.VREG

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

universe u v

/-! ## Registers (HEB04 §II.B; HDERVB06 §1.2; DKP07 Definition 1) -/

/-- Basis labels of the register `𝓗_V`: maps `x : V → Fin 2`, one bit per vertex (HDERVB06 §1.2
identifies `U ⊆ V` with the binary vector `(U_b)_{b∈V} ∈ 𝔽₂^V`). -/
abbrev VQubits (V : Type u) : Type u := V → Fin 2

/-- The register `𝓗_V = (ℂ²)^{⊗V} = ⊗_{a∈V} ℂ²` (HEB04 §II.B; DKP07 §2.2): the Euclidean space with
orthonormal basis `|x⟩`, `x ∈ {0,1}^V`. For `V = Fin n` it is CIRCUIT's `State n`. -/
abbrev VState (V : Type u) : Type u := EuclideanSpace ℂ (VQubits V)

/-- Operators on `𝓗_V`: complex matrices indexed by basis labels. For `V = Fin n` it is CIRCUIT's
`Op n`. -/
abbrev VOp (V : Type u) : Type u := Matrix (VQubits V) (VQubits V) ℂ

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The operator `U` acting on states, `φ ↦ U φ` (`Matrix.toEuclideanCLM`, as CIRCUIT's `act`). -/
def vact (U : VOp V) : VState V →L[ℂ] VState V :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V) U

/-- The basis state `|x⟩` of `𝓗_V`. -/
def vket (x : VQubits V) : VState V :=
  EuclideanSpace.single x 1

/-! ## Operators on sites (HEB04 p. 3; HDERVB06 Eqs. (7)–(9)) -/

/-- `place w U`: the `k`-qubit operator `U` applied to the distinct vertices `w 0, …, w (k-1)` and
the identity on the other vertices. Entry `(x, y)` is `U (x ∘ w) (y ∘ w)` when `x` and `y` agree
off the vertices `w`, and `0` otherwise: the entry formula of CIRCUIT's `embed`. -/
def place {k : ℕ} (w : Fin k ↪ V) (U : Op k) : VOp V :=
  Matrix.of fun x y => if ∀ b, (∀ i, w i ≠ b) → x b = y b then U (x ∘ w) (y ∘ w) else 0

/-- The single vertex `a` as a placement of one qubit. -/
def site (a : V) : Fin 1 ↪ V :=
  ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

/-- The two distinct vertices `a, b` (in this order) as a placement of two qubits, for example of a
controlled gate with its control on `a`. -/
def sitePair (a b : V) (h : a ≠ b) : Fin 2 ↪ V :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- `A^a`: the one-qubit operator with `2 × 2` matrix `A` (in the basis `|0⟩, |1⟩`) on vertex `a`,
and the identity elsewhere ("the upper index specifies the Hilbert space on which the operator
acts", HEB04 p. 3, HDERVB06 p. 9). -/
def onSite (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) : VOp V :=
  place (site a) (op1 A)

/-- `⊗_{a∈V} B_a`: the tensor product of one `2 × 2` matrix per vertex, with entry
`∏_a B_a(x_a, y_a)`. -/
def siteProd (B : V → Matrix (Fin 2) (Fin 2) ℂ) : VOp V :=
  Matrix.of fun x y => ∏ a, B a (x a) (y a)

/-- `A^U = ⊗_{b∈U} A^b` for `U ⊆ V` (HDERVB06 Eq. (9), printed for `σ_z`; "the subsets are also
used to label those vertices where the operator acts non-trivially"): `A` on every vertex of `U`
and the identity on the others. -/
def onSet (U : Finset V) (A : Matrix (Fin 2) (Fin 2) ℂ) : VOp V :=
  siteProd fun a => if a ∈ U then A else 1

/-- The vertex Pauli string `⊗_{a∈V} σ_{s a}`, with PAULI's labels `0 = I, 1 = X, 2 = Y, 3 = Z`
(HDERVB06's `σ_0^a, …, σ_3^a`; its group `𝒫^V = ⊗_{a∈V} 𝒫^a`, Eq. (8)). -/
def vPauli (s : V → Fin 4) : VOp V :=
  siteProd fun a => pauliMat (s a)

/-- `⊗_{a∈V} φ_a`: the product of one one-qubit state (CIRCUIT's `State 1`) per vertex, with entry
`∏_a φ_a(x_a)` (HDERVB06 Eq. (8): `|+⟩^V = ⊗_{a∈V} |+⟩^a`). -/
def prodState (φ : V → State 1) : VState V :=
  WithLp.toLp 2 fun x => ∏ a, φ a ![x a]

/-- Measuring the vertices `w` in the computational basis: outcome `c : Qubits m` has the projection
`|c⟩⟨c|` on the vertices `w` and the identity elsewhere (CIRCUIT's `measProj`, placed on
vertices). -/
def vMeasProj {m : ℕ} (w : Fin m ↪ V) (c : Qubits m) : VState V →L[ℂ] VState V :=
  vact (place w (proj c))

/-- Two vectors of `𝓗_V` that differ by a global phase (PAULI's `EqUpToPhase`, on `𝓗_V`). -/
def VEqUpToPhase (φ ψ : VState V) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ

/-! ## Relabelling along a bijection (the block's bridge (C)) -/

section Relabel

variable {W : Type v} [Fintype W] [DecidableEq W]

/-- Labels along a bijection `e : V ≃ W`: `x ↦ x ∘ e.symm`, so the bit of vertex `a` becomes the
bit of `e a`. -/
def labelEquiv (e : V ≃ W) : VQubits V ≃ VQubits W :=
  e.arrowCongr (Equiv.refl (Fin 2))

/-- **The relabelling of states** along `e : V ≃ W`: `(relabel e ψ)(z) = ψ(z ∘ e)`, a linear
isometry onto `𝓗_W`. For `W = Fin n` it identifies `𝓗_V` with CIRCUIT's `n`-qubit register,
vertex `a` becoming wire `e a` (block `vreg` (C)). -/
def relabel (e : V ≃ W) : VState V ≃ₗᵢ[ℂ] VState W :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (labelEquiv e)

/-- **The relabelling of operators** along `e : V ≃ W`: `(relabelOp e U)(z, z') = U(z ∘ e, z' ∘ e)`
(`Matrix.reindex`). -/
def relabelOp (e : V ≃ W) (U : VOp V) : VOp W :=
  Matrix.reindex (labelEquiv e) (labelEquiv e) U

end Relabel

/-! ## Two registers side by side: `𝓗_{A ⊔ B} ≅ 𝓗_A ⊗ 𝓗_B` -/

section Sum

variable {A : Type u} {B : Type v} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `u ⊗ v` on the disjoint union of the vertex sets, `u` on the left summand. -/
def vtensor (u : VState A) (v : VState B) : VState (A ⊕ B) :=
  WithLp.toLp 2 fun z => u (fun a => z (Sum.inl a)) * v (fun b => z (Sum.inr b))

/-- `P ⊗ Q` on the disjoint union of the vertex sets, `P` on the left summand. -/
def opTensor (P : VOp A) (Q : VOp B) : VOp (A ⊕ B) :=
  Matrix.of fun z z' =>
    P (fun a => z (Sum.inl a)) (fun a => z' (Sum.inl a)) *
      Q (fun b => z (Sum.inr b)) (fun b => z' (Sum.inr b))

/-- **The partial trace over the right summand** `B` (DENSITY's `trB`, by the same entry formula):
`(tr_B ρ)_{x x'} = ∑_y ρ_{(x,y),(x',y)}`. -/
def ptraceR (ρ : VOp (A ⊕ B)) : VOp A :=
  Matrix.of fun x x' => ∑ y : VQubits B, ρ (Sum.elim x y) (Sum.elim x' y)

/-- **The partial trace over the left summand** `A` (DENSITY's `trA`):
`(tr_A ρ)_{y y'} = ∑_x ρ_{(x,y),(x,y')}`. -/
def ptraceL (ρ : VOp (A ⊕ B)) : VOp B :=
  Matrix.of fun y y' => ∑ x : VQubits A, ρ (Sum.elim x y) (Sum.elim x y')

/-- **The partial bra on the right summand**, `⟨φ|_B ψ ∈ 𝓗_A`, with entry
`∑_y conj(φ_y) ψ_{(x,y)}`: the unnormalized state of the qubits `A` that remain after the qubits
`B` are measured with outcome `φ` (DKP07 §3.1: "`⟨+_α|_i q`", "the probability of reaching a given
state can be read off its norm"). -/
def braR (φ : VState B) (ψ : VState (A ⊕ B)) : VState A :=
  WithLp.toLp 2 fun x => ∑ y : VQubits B, star (φ y) * ψ (Sum.elim x y)

/-- **The partial bra on the left summand**, `⟨φ|_A ψ ∈ 𝓗_B`, with entry
`∑_x conj(φ_x) ψ_{(x,y)}`: the unnormalized state of the qubits `B` that remain after the qubits
`A` are measured with outcome `φ`. -/
def braL (φ : VState A) (ψ : VState (A ⊕ B)) : VState B :=
  WithLp.toLp 2 fun y => ∑ x : VQubits A, star (φ x) * ψ (Sum.elim x y)

end Sum

/-! ## Splits of a vertex set -/

/-- The partition `V = S ∪ (V ∖ S)` of a vertex set by a `Finset` `S`: `{a // a ∈ S} ⊕
{a // a ∉ S} ≃ V` (Mathlib's `Equiv.sumCompl`), `S` on the left. -/
def splitEquiv (S : Finset V) : {a // a ∈ S} ⊕ {a // a ∉ S} ≃ V :=
  Equiv.sumCompl fun a => a ∈ S

/-- One vertex split off: `{b // b ≠ a} ⊕ Fin 1 ≃ V`, with the vertex `a` as the `Fin 1`
summand. -/
def vertexSplit (a : V) : {b // b ≠ a} ⊕ Fin 1 ≃ V where
  toFun := Sum.elim (fun b => b.1) fun _ => a
  invFun b := if h : b = a then Sum.inr 0 else Sum.inl ⟨b, h⟩
  left_inv := by
    rintro (⟨b, hb⟩ | i)
    · simp [hb]
    · simp [Subsingleton.elim i 0]
  right_inv := by
    intro b
    by_cases h : b = a
    · simp [h]
    · simp [h]

/-- One qubit `i ∉ S` added to the register of a `Finset` `S` of vertices: `{a // a ∈ S} ⊕ Fin 1 ≃
{a // a ∈ T}` for `T = insert i S`, with `i` as the `Fin 1` summand. Read from right to left it
removes `i` from `T`, for example with `S = T.erase i`. -/
def addQubitEquiv {S T : Finset V} {i : V} (hi : i ∉ S) (hT : T = insert i S) :
    {a // a ∈ S} ⊕ Fin 1 ≃ {a // a ∈ T} where
  toFun := Sum.elim (fun a => ⟨a.1, hT ▸ Finset.mem_insert_of_mem a.2⟩)
    fun _ => ⟨i, hT ▸ Finset.mem_insert_self i S⟩
  invFun a := if h : a.1 ∈ S then Sum.inl ⟨a.1, h⟩ else Sum.inr 0
  left_inv := by
    rintro (⟨a, ha⟩ | j)
    · simp [ha]
    · simp [hi, Subsingleton.elim j 0]
  right_inv := by
    rintro ⟨a, ha⟩
    by_cases h : a ∈ S
    · simp [h]
    · have : a = i := by
        subst hT
        simpa [h] using ha
      subst this
      simp [h]

end

end QCertBench.VREG
