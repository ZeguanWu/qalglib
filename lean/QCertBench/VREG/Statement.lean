import QCertBench.VREG.Model

/-!
# VREG: qubit registers indexed by a finite vertex set (statement)

Item `VREG` (`items/VREG/ITEM.md`), library block `vreg`. The definitions are in
`QCertBench.VREG.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.VREG.Main` states `statement : Statement`, which step 3 proves.

## What is stated

The block is mostly notation. Its part (D) fixes the register `𝓗_V`, the operators `A^a` and
`σ^U`, the splitting `𝓗_V ≅ 𝓗_A ⊗ 𝓗_B` of a partition with its partial traces and post-measurement
states; its part (C) identifies `𝓗_V` with the `n`-qubit register of block `tensor` along a
bijection `e : V → {1, …, n}`, and says that statements about `𝓗_V` do not depend on `e`. The
claims below are the content of these sentences, each with its locator.

* (D) `Register`, `SiteOperators`, `SiteProducts`, `ProductStates` (HEB04 §II.B; HDERVB06 §1.2,
  Eqs. (8)–(9); DKP07 Definition 1).
* (D) `TensorSplit`, `Partition`, `PartialTrace`, `PostMeasurement`, `Splits`, `SplitOperators`
  (a partition `V = A ∪ B`, "`𝓗_V ≅ 𝓗_A ⊗ 𝓗_B`", partial traces, and the state of the qubits that
  remain; HDERVB06 §1.2 partitions; DKP07 §3.1).
* (C) `FinRegisters`, `Relabel`, `RelabelFunctor`, `CircuitBridge`, `DensityBridge`, `Invariance`
  (the bijection `e`, the image of `A^a` on wire `e a`, kets, vertex Pauli strings in PAULI's
  `pauliGroup`, DENSITY's `trB`, `trA`, CIRCUIT's `measProj`, `prob`, `post`, and the independence
  of the choice of `e` up to a permutation of wires).
-/

namespace QCertBench.VREG

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY
open scoped InnerProductSpace TensorProduct

noncomputable section

universe u v w

/-! ## (D) The register, its basis and its operators -/

/-- **The register** (HEB04 §II.B: `𝓗_V = (ℂ²)^{⊗V}`; DKP07 §2.2: `𝔥_V = ⊗_{i∈V} ℂ²`): the basis
states `|x⟩`, `x ∈ {0,1}^V`, are orthonormal and span `𝓗_V`, whose dimension is `2^{|V|}`. -/
def Register : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    Orthonormal ℂ (fun x : VQubits V => vket x) ∧
    (∀ ψ : VState V, ψ = ∑ x, ψ x • vket x) ∧
    Module.finrank ℂ (VState V) = 2 ^ Fintype.card V

/-- **Operators on vertices** (HEB04 p. 3, HDERVB06 p. 9: "the upper index specifies the Hilbert
space on which the operator acts"). A `k`-qubit operator placed on distinct vertices is
multiplicative, unital and commutes with `ᴴ`, so it keeps unitaries unitary, and operators on
disjoint vertices commute. For one vertex, `A^a` changes only the bit of `a`:
`A^a |x⟩ = ∑_c A_{c, x_a} |x[a ↦ c]⟩`. -/
def SiteOperators : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    (∀ (k : ℕ) (w : Fin k ↪ V),
      place w (1 : Op k) = 1 ∧
      (∀ U U' : Op k, place w (U * U') = place w U * place w U') ∧
      (∀ U : Op k, place w Uᴴ = (place w U)ᴴ) ∧
      (∀ U : Op k, U ∈ unitaryGroup (Qubits k) ℂ → place w U ∈ unitaryGroup (VQubits V) ℂ) ∧
      ∀ (k' : ℕ) (w' : Fin k' ↪ V), (∀ i j, w i ≠ w' j) →
        ∀ (U : Op k) (U' : Op k'), Commute (place w U) (place w' U')) ∧
    (∀ (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (x : VQubits V),
      vact (onSite a A) (vket x) = ∑ c : Fin 2, A c (x a) • vket (Function.update x a c)) ∧
    (∀ a : V, onSite a 1 = 1) ∧
    (∀ (a : V) (A A' : Matrix (Fin 2) (Fin 2) ℂ), onSite a (A * A') = onSite a A * onSite a A') ∧
    (∀ (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ), onSite a Aᴴ = (onSite a A)ᴴ) ∧
    ∀ (a b : V), a ≠ b → ∀ A A' : Matrix (Fin 2) (Fin 2) ℂ, Commute (onSite a A) (onSite b A')

/-- **Tensor products of one-qubit operators and HDERVB06 Eq. (9)**, `σ_z^U = ⊗_{b∈U} σ_z^b`, "the
same notation for the other Pauli operators" (the block). `⊗_a B_a` multiplies and takes adjoints
factor by factor, and equals the product `∏_a B_a^a` of its one-vertex factors, in any order.
`A^U = ⊗_{b∈U} A^b` is the product `∏_{b∈U} A^b` in any order (the block's form of Eq. (9)), with
`A^∅ = 1` and `A^{{a}} = A^a` ("`σ_x^a ≡ σ_x^{{a}}`", HDERVB06 p. 10). -/
def SiteProducts : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    (∀ B B' : V → Matrix (Fin 2) (Fin 2) ℂ,
      siteProd B * siteProd B' = siteProd fun a => B a * B' a) ∧
    siteProd (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 ∧
    (∀ B : V → Matrix (Fin 2) (Fin 2) ℂ, (siteProd B)ᴴ = siteProd fun a => (B a)ᴴ) ∧
    (∀ (B : V → Matrix (Fin 2) (Fin 2) ℂ) (l : List V), l.Nodup → (∀ a, a ∈ l) →
      siteProd B = (l.map fun a => onSite a (B a)).prod) ∧
    (∀ (U : Finset V) (A : Matrix (Fin 2) (Fin 2) ℂ) (l : List V), l.Nodup →
      (∀ a, a ∈ l ↔ a ∈ U) → onSet U A = (l.map fun b => onSite b A).prod) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ, onSet (∅ : Finset V) A = 1) ∧
    ∀ (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ), onSet {a} A = onSite a A

/-- **Product states** (HDERVB06 Eq. (8): `|+⟩^V = ⊗_{a∈V} |+⟩^a`). The norm of `⊗_a φ_a` is the
product of the norms, the basis state `|x⟩` is `⊗_a |x_a⟩`, and `⊗_a B_a` acts factor by factor. -/
def ProductStates : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    (∀ φ : V → State 1, ‖prodState φ‖ = ∏ a, ‖φ a‖) ∧
    (∀ x : VQubits V, prodState (fun a => ket ![x a]) = vket x) ∧
    ∀ (B : V → Matrix (Fin 2) (Fin 2) ℂ) (φ : V → State 1),
      vact (siteProd B) (prodState φ) = prodState fun a => act (op1 (B a)) (φ a)

/-! ## (D) Partitions: `𝓗_V ≅ 𝓗_A ⊗ 𝓗_B`, partial traces and post-measurement states -/

/-- **Two registers side by side** (the block: "for a partition `V = A ∪ B`, `𝓗_V ≅ 𝓗_A ⊗ 𝓗_B`").
On the disjoint union `A ⊕ B`, `u ⊗ v ↦ vtensor u v` is a linear isomorphism from Mathlib's tensor
product `𝓗_A ⊗ 𝓗_B` onto `𝓗_{A⊕B}`, inner products multiply, `|x⟩ ⊗ |y⟩` is the basis state of the
joined label, and `P ⊗ Q` acts factor by factor and multiplies and takes adjoints factor by
factor. -/
def TensorSplit : Prop :=
  ∀ (A : Type u) (B : Type v) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
    (∃ f : VState A ⊗[ℂ] VState B ≃ₗ[ℂ] VState (A ⊕ B), ∀ u v, f (u ⊗ₜ v) = vtensor u v) ∧
    (∀ (u u' : VState A) (v v' : VState B),
      ⟪vtensor u v, vtensor u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ) ∧
    (∀ (x : VQubits A) (y : VQubits B), vtensor (vket x) (vket y) = vket (Sum.elim x y)) ∧
    (∀ (P : VOp A) (Q : VOp B) (u : VState A) (v : VState B),
      vact (opTensor P Q) (vtensor u v) = vtensor (vact P u) (vact Q v)) ∧
    opTensor (1 : VOp A) (1 : VOp B) = 1 ∧
    (∀ (P P' : VOp A) (Q Q' : VOp B), opTensor P Q * opTensor P' Q' = opTensor (P * P') (Q * Q')) ∧
    ∀ (P : VOp A) (Q : VOp B), (opTensor P Q)ᴴ = opTensor Pᴴ Qᴴ

/-- **A partition of a vertex set** (HDERVB06 §1.2: disjoint subsets whose union is `V`). For a
subset `S ⊆ V` and its complement, `u ⊗ v ↦ |u⟩_S |v⟩_{V∖S}` is a linear isomorphism
`𝓗_S ⊗ 𝓗_{V∖S} ≅ 𝓗_V` that multiplies inner products. -/
def Partition : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (S : Finset V),
    ∃ f : VState {a // a ∈ S} ⊗[ℂ] VState {a // a ∉ S} ≃ₗ[ℂ] VState V,
      (∀ u v, f (u ⊗ₜ v) = relabel (splitEquiv S) (vtensor u v)) ∧
      ∀ u u' v v', ⟪f (u ⊗ₜ v), f (u' ⊗ₜ v')⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ

/-- **The partial traces** of a split `A ⊕ B` (the block: "this gives partial traces `tr_B`"; the
same claims as DENSITY's `PartialTrace` and `Subsystem` for its registers). `ptraceR` (`tr_B`) and
`ptraceL` (`tr_A`) are linear, satisfy `tr_B(P ⊗ Q) = tr(Q) P` and `tr_A(P ⊗ Q) = tr(P) Q`, are the
only linear maps that do, map states to states, describe the subsystem
(`tr((P ⊗ 1) ρ) = tr(P tr_B ρ)`), and reduce `|u⟩|v⟩` to `‖v‖² |u⟩⟨u|` and `‖u‖² |v⟩⟨v|`. -/
def PartialTrace : Prop :=
  ∀ (A : Type u) (B : Type v) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
    IsLinearMap ℂ (ptraceR (A := A) (B := B)) ∧ IsLinearMap ℂ (ptraceL (A := A) (B := B)) ∧
    (∀ (P : VOp A) (Q : VOp B),
      ptraceR (opTensor P Q) = trace Q • P ∧ ptraceL (opTensor P Q) = trace P • Q) ∧
    (∀ Φ : VOp (A ⊕ B) →ₗ[ℂ] VOp A, (∀ (P : VOp A) (Q : VOp B), Φ (opTensor P Q) = trace Q • P) →
      ∀ ρ, Φ ρ = ptraceR ρ) ∧
    (∀ Φ : VOp (A ⊕ B) →ₗ[ℂ] VOp B, (∀ (P : VOp A) (Q : VOp B), Φ (opTensor P Q) = trace P • Q) →
      ∀ ρ, Φ ρ = ptraceL ρ) ∧
    (∀ ρ : VOp (A ⊕ B), IsDensity ρ → IsDensity (ptraceR ρ) ∧ IsDensity (ptraceL ρ)) ∧
    (∀ (P : VOp A) (ρ : VOp (A ⊕ B)), trace (opTensor P 1 * ρ) = trace (P * ptraceR ρ)) ∧
    (∀ (Q : VOp B) (ρ : VOp (A ⊕ B)), trace (opTensor 1 Q * ρ) = trace (Q * ptraceL ρ)) ∧
    ∀ (u : VState A) (v : VState B),
      ptraceR (ketbra (vtensor u v)) = ((‖v‖ ^ 2 : ℝ) : ℂ) • ketbra u ∧
      ptraceL (ketbra (vtensor u v)) = ((‖u‖ ^ 2 : ℝ) : ℂ) • ketbra v

/-- **The state of the qubits that remain after a measurement** (the block: "the post-measurement
state on the qubits that remain after measuring some of them"; DKP07 §3.1: the measured qubit is
removed and the state `⟨+_α|_i q` is left unnormalized, "the probability of reaching a given state
can be read off its norm").
* Projecting the measured part `B` onto `φ` leaves `⟨φ|_B ψ ⊗ φ`, and `⟨φ|_B` is the adjoint of
  `χ ↦ χ ⊗ φ` (likewise for `A`).
* For a measurement of `B` in any orthonormal basis `(b_m)`, the projections `1 ⊗ |b_m⟩⟨b_m|` form
  a projective measurement (CIRCUIT's `IsProjMeas`), outcome `m` has CIRCUIT's probability
  `‖⟨b_m|_B ψ‖²`, the probabilities add up to `‖ψ‖²`, and CIRCUIT's state after outcome `m` is the
  normalized `⟨b_m|_B ψ` on `A` next to `b_m` on `B` (likewise for a measurement of `A`). -/
def PostMeasurement : Prop :=
  ∀ (A : Type u) (B : Type v) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
    (∀ (φ : VState B) (ψ : VState (A ⊕ B)),
      vact (opTensor (1 : VOp A) (ketbra φ)) ψ = vtensor (braR φ ψ) φ) ∧
    (∀ (φ : VState A) (ψ : VState (A ⊕ B)),
      vact (opTensor (ketbra φ) (1 : VOp B)) ψ = vtensor φ (braL φ ψ)) ∧
    (∀ (φ : VState B) (χ : VState A) (ψ : VState (A ⊕ B)),
      ⟪vtensor χ φ, ψ⟫_ℂ = ⟪χ, braR φ ψ⟫_ℂ) ∧
    (∀ (φ : VState A) (χ : VState B) (ψ : VState (A ⊕ B)),
      ⟪vtensor φ χ, ψ⟫_ℂ = ⟪χ, braL φ ψ⟫_ℂ) ∧
    (∀ (M : Type) [Fintype M] (b : OrthonormalBasis M ℂ (VState B)) (ψ : VState (A ⊕ B)),
      IsProjMeas (fun m => vact (opTensor (1 : VOp A) (ketbra (b m)))) ∧
      (∀ m, prob (fun m => vact (opTensor (1 : VOp A) (ketbra (b m)))) ψ m = ‖braR (b m) ψ‖ ^ 2) ∧
      ∑ m, ‖braR (b m) ψ‖ ^ 2 = ‖ψ‖ ^ 2 ∧
      ∀ m, post (fun m => vact (opTensor (1 : VOp A) (ketbra (b m)))) ψ m =
        vtensor (((‖braR (b m) ψ‖ : ℂ))⁻¹ • braR (b m) ψ) (b m)) ∧
    ∀ (M : Type) [Fintype M] (b : OrthonormalBasis M ℂ (VState A)) (ψ : VState (A ⊕ B)),
      IsProjMeas (fun m => vact (opTensor (ketbra (b m)) (1 : VOp B))) ∧
      (∀ m, prob (fun m => vact (opTensor (ketbra (b m)) (1 : VOp B))) ψ m = ‖braL (b m) ψ‖ ^ 2) ∧
      ∑ m, ‖braL (b m) ψ‖ ^ 2 = ‖ψ‖ ^ 2 ∧
      ∀ m, post (fun m => vact (opTensor (ketbra (b m)) (1 : VOp B))) ψ m =
        vtensor (b m) (((‖braL (b m) ψ‖ : ℂ))⁻¹ • braL (b m) ψ)

/-- **The splits of a vertex set**: where each summand goes. `splitEquiv S` puts `S` on the left and
`V ∖ S` on the right; `vertexSplit a` puts `a` on the `Fin 1` summand; `addQubitEquiv` puts the
new qubit `i` on the `Fin 1` summand and keeps the vertices of `S`. -/
def Splits : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    (∀ (S : Finset V) (a : {a // a ∈ S}), splitEquiv S (Sum.inl a) = a.1) ∧
    (∀ (S : Finset V) (b : {a // a ∉ S}), splitEquiv S (Sum.inr b) = b.1) ∧
    (∀ (a : V) (b : {b // b ≠ a}), vertexSplit a (Sum.inl b) = b.1) ∧
    (∀ (a : V) (j : Fin 1), vertexSplit a (Sum.inr j) = a) ∧
    ∀ (S T : Finset V) (i : V) (hi : i ∉ S) (hT : T = insert i S),
      (∀ a : {a // a ∈ S}, (addQubitEquiv hi hT (Sum.inl a)).1 = a.1) ∧
      ∀ j : Fin 1, (addQubitEquiv hi hT (Sum.inr j)).1 = i

/-- **Operators and basis states across a split.** For any bijection `E : A ⊕ B ≃ C`, `A^a ⊗ 1`
becomes `A^{E a}` and `1 ⊗ A^b` becomes `A^{E b}`; a one-qubit operator `1 ⊗ A` on a `Fin 1`
summand becomes `A^{E 0}`; and `|x⟩ ⊗ |y⟩` becomes the basis state of the joined label. -/
def SplitOperators : Prop :=
  ∀ (A : Type u) (B : Type v) (C : Type w) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C],
    (∀ (E : A ⊕ B ≃ C) (a : A) (M : Matrix (Fin 2) (Fin 2) ℂ),
      relabelOp E (opTensor (onSite a M) 1) = onSite (E (Sum.inl a)) M) ∧
    (∀ (E : A ⊕ B ≃ C) (b : B) (M : Matrix (Fin 2) (Fin 2) ℂ),
      relabelOp E (opTensor 1 (onSite b M)) = onSite (E (Sum.inr b)) M) ∧
    (∀ (E : A ⊕ Fin 1 ≃ C) (M : Matrix (Fin 2) (Fin 2) ℂ),
      relabelOp E (opTensor 1 (op1 M)) = onSite (E (Sum.inr 0)) M) ∧
    ∀ (E : A ⊕ B ≃ C) (x : VQubits A) (y : VQubits B),
      relabel E (vtensor (vket x) (vket y)) = vket fun c => Sum.elim x y (E.symm c)

/-! ## (C) The bridge to the `n`-qubit register of CIRCUIT -/

/-- **For `V = Fin n` the register is CIRCUIT's** `n`-qubit register, by definition: the same
states, operators, kets, action, placement (`embed`), one-qubit operators on wires, Pauli strings
(PAULI's `pauliString`) and computational-basis measurement (`measProj`). -/
def FinRegisters : Prop :=
  ∀ n : ℕ,
    VState (Fin n) = State n ∧ VOp (Fin n) = Op n ∧
    (∀ x : Qubits n, vket x = ket x) ∧
    (∀ U : Op n, vact U = act U) ∧
    (∀ (k : ℕ) (w : Fin k ↪ Fin n) (U : Op k), place w U = embed w U) ∧
    (∀ (a : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ), onSite a A = embed (wire a) (op1 A)) ∧
    (∀ s : PauliIndex n, vPauli s = pauliString s) ∧
    ∀ (m : ℕ) (w : Fin m ↪ Fin n) (c : Qubits m), vMeasProj w c = measProj w c

/-- **Relabelling along a bijection** `e : V ≃ W` (the block's (C)). In coordinates
`(relabel e ψ)(z) = ψ(z ∘ e)` and `(relabelOp e U)(z, z') = U(z ∘ e, z' ∘ e)`. It sends `|x⟩` to
`|x ∘ e⁻¹⟩`, intertwines the actions, is a `⋆`-algebra map on operators (so unitaries correspond),
sends the operators placed on vertices `w` to the same operators on `e ∘ w` (`A^a` to `A^{e a}`),
tensor products and Pauli strings to the relabelled ones, `|ψ⟩⟨ψ|` to the relabelled projector,
density operators to density operators, keeps equality up to a global phase, and keeps
CIRCUIT's probabilities and post-measurement states of every measurement. -/
def Relabel : Prop :=
  ∀ (V : Type u) (W : Type v) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (e : V ≃ W),
    (∀ (ψ : VState V) (z : VQubits W), relabel e ψ z = ψ fun a => z (e a)) ∧
    (∀ (U : VOp V) (z z' : VQubits W),
      relabelOp e U z z' = U (fun a => z (e a)) (fun a => z' (e a))) ∧
    (∀ x : VQubits V, relabel e (vket x) = vket fun b => x (e.symm b)) ∧
    (∀ (U : VOp V) (ψ : VState V), relabel e (vact U ψ) = vact (relabelOp e U) (relabel e ψ)) ∧
    relabelOp e (1 : VOp V) = 1 ∧
    (∀ U U' : VOp V, relabelOp e (U * U') = relabelOp e U * relabelOp e U') ∧
    (∀ U : VOp V, relabelOp e Uᴴ = (relabelOp e U)ᴴ) ∧
    (∀ U : VOp V,
      U ∈ unitaryGroup (VQubits V) ℂ ↔ relabelOp e U ∈ unitaryGroup (VQubits W) ℂ) ∧
    (∀ (k : ℕ) (w : Fin k ↪ V) (U : Op k),
      relabelOp e (place w U) = place (w.trans e.toEmbedding) U) ∧
    (∀ (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ), relabelOp e (onSite a A) = onSite (e a) A) ∧
    (∀ B : V → Matrix (Fin 2) (Fin 2) ℂ,
      relabelOp e (siteProd B) = siteProd fun b => B (e.symm b)) ∧
    (∀ (U : Finset V) (A : Matrix (Fin 2) (Fin 2) ℂ),
      relabelOp e (onSet U A) = onSet (U.map e.toEmbedding) A) ∧
    (∀ s : V → Fin 4, relabelOp e (vPauli s) = vPauli fun b => s (e.symm b)) ∧
    (∀ φ : V → State 1, relabel e (prodState φ) = prodState fun b => φ (e.symm b)) ∧
    (∀ ψ : VState V, relabelOp e (ketbra ψ) = ketbra (relabel e ψ)) ∧
    (∀ ρ : VOp V, IsDensity ρ ↔ IsDensity (relabelOp e ρ)) ∧
    (∀ φ ψ : VState V, VEqUpToPhase φ ψ ↔ VEqUpToPhase (relabel e φ) (relabel e ψ)) ∧
    ∀ (M : Type) (P : M → VOp V) (ψ : VState V) (c : M),
      prob (fun c => vact (relabelOp e (P c))) (relabel e ψ) c = prob (fun c => vact (P c)) ψ c ∧
      post (fun c => vact (relabelOp e (P c))) (relabel e ψ) c =
        relabel e (post (fun c => vact (P c)) ψ c)

/-- **Relabelling is functorial**: along the identity it does nothing, along a composite it is the
composite, and along `e⁻¹` it undoes `e`. -/
def RelabelFunctor : Prop :=
  ∀ (V : Type u) (W : Type v) (X : Type w) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype X] [DecidableEq X] (e : V ≃ W) (e' : W ≃ X),
    (∀ ψ : VState V, relabel (Equiv.refl V) ψ = ψ) ∧
    (∀ U : VOp V, relabelOp (Equiv.refl V) U = U) ∧
    (∀ ψ : VState V, relabel (e.trans e') ψ = relabel e' (relabel e ψ)) ∧
    (∀ U : VOp V, relabelOp (e.trans e') U = relabelOp e' (relabelOp e U)) ∧
    (∀ ψ : VState V, relabel e.symm (relabel e ψ) = ψ) ∧
    ∀ U : VOp V, relabelOp e.symm (relabelOp e U) = U

/-- **The bridge to CIRCUIT and PAULI** (the block's (C): "a bijection `e : V → {1, …, n}`,
`n = |V|`, identifies `𝓗_V` with the `n`-qubit register of block tensor and `A^a` with `A` on wire
`e(a)`"). Such a bijection exists for `n = |V|` and for no other `n`. Along it, `|x⟩` is CIRCUIT's
`ket`, the action is CIRCUIT's `act`, equality up to a global phase is PAULI's `EqUpToPhase`, an
operator placed on vertices `w` is CIRCUIT's `embed` on
the wires `e ∘ w` (so `A^a` is `A` on wire `e a`), a vertex Pauli string is PAULI's `pauliString`
and with any phase `i^c` lies in PAULI's `pauliGroup`, and measuring vertices is CIRCUIT's
`measProj` on the corresponding wires, with the same probabilities and post-measurement states. -/
def CircuitBridge : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    Nonempty (V ≃ Fin (Fintype.card V)) ∧
    ∀ (n : ℕ) (e : V ≃ Fin n),
      n = Fintype.card V ∧
      (∀ x : VQubits V, relabel e (vket x) = ket fun j => x (e.symm j)) ∧
      (∀ (U : VOp V) (ψ : VState V), relabel e (vact U ψ) = act (relabelOp e U) (relabel e ψ)) ∧
      (∀ (k : ℕ) (w : Fin k ↪ V) (U : Op k),
        relabelOp e (place w U) = embed (w.trans e.toEmbedding) U) ∧
      (∀ (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ),
        relabelOp e (onSite a A) = embed (wire (e a)) (op1 A)) ∧
      (∀ φ ψ : VState V, VEqUpToPhase φ ψ ↔ EqUpToPhase (relabel e φ) (relabel e ψ)) ∧
      (∀ s : V → Fin 4, relabelOp e (vPauli s) = pauliString fun j => s (e.symm j)) ∧
      (∀ (c : Fin 4) (s : V → Fin 4),
        ∃ g ∈ pauliGroup n, (g : Op n) = relabelOp e (Complex.I ^ (c : ℕ) • vPauli s)) ∧
      ∀ (m : ℕ) (w : Fin m ↪ V) (c : Qubits m) (ψ : VState V),
        relabel e (vMeasProj w c ψ) = measProj (w.trans e.toEmbedding) c (relabel e ψ) ∧
        prob (vMeasProj w) ψ c = prob (measProj (w.trans e.toEmbedding)) (relabel e ψ) c ∧
        relabel e (post (vMeasProj w) ψ c) = post (measProj (w.trans e.toEmbedding)) (relabel e ψ) c

/-- **The bridge to DENSITY and to CIRCUIT's measurements for a split** (the block: partial traces
and post-measurement states of a partition, through (C)). With bijections `e_A : A ≃ Fin m` and
`e_B : B ≃ Fin n`, the split `A ⊕ B` becomes CIRCUIT's `m + n` qubits with `A` on the first `m`
wires: `vtensor` is CIRCUIT's `tensor`, `opTensor` is DENSITY's `kron`, `ptraceR` and `ptraceL` are
DENSITY's `trB` and `trA`, and measuring the last `n` (or first `m`) wires with CIRCUIT's
`measProj` leaves `⟨c|_B ψ` next to `|c⟩` (or `|c⟩` next to `⟨c|_A ψ`), with probability
`‖⟨c|_B ψ‖²` (or `‖⟨c|_A ψ‖²`) and CIRCUIT's post-measurement state. -/
def DensityBridge : Prop :=
  ∀ (A : Type u) (B : Type v) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (m n : ℕ) (eA : A ≃ Fin m) (eB : B ≃ Fin n),
    let E : A ⊕ B ≃ Fin (m + n) := (eA.sumCongr eB).trans finSumFinEquiv
    (∀ (u : VState A) (v : VState B),
      relabel E (vtensor u v) = tensor (relabel eA u) (relabel eB v)) ∧
    (∀ (P : VOp A) (Q : VOp B),
      relabelOp E (opTensor P Q) = kron (relabelOp eA P) (relabelOp eB Q)) ∧
    (∀ ρ : VOp (A ⊕ B), trB (relabelOp E ρ) = relabelOp eA (ptraceR ρ)) ∧
    (∀ ρ : VOp (A ⊕ B), trA (relabelOp E ρ) = relabelOp eB (ptraceL ρ)) ∧
    (∀ (ψ : VState (A ⊕ B)) (c : Qubits n),
      measProj (Fin.natAddEmb m) c (relabel E ψ) =
        tensor (relabel eA (braR (vket fun b => c (eB b)) ψ)) (ket c) ∧
      prob (measProj (Fin.natAddEmb m)) (relabel E ψ) c = ‖braR (vket fun b => c (eB b)) ψ‖ ^ 2 ∧
      post (measProj (Fin.natAddEmb m)) (relabel E ψ) c =
        tensor (relabel eA (((‖braR (vket fun b => c (eB b)) ψ‖ : ℂ))⁻¹ •
          braR (vket fun b => c (eB b)) ψ)) (ket c)) ∧
    ∀ (ψ : VState (A ⊕ B)) (c : Qubits m),
      measProj (Fin.castAddEmb n) c (relabel E ψ) =
        tensor (ket c) (relabel eB (braL (vket fun a => c (eA a)) ψ)) ∧
      prob (measProj (Fin.castAddEmb n)) (relabel E ψ) c = ‖braL (vket fun a => c (eA a)) ψ‖ ^ 2 ∧
      post (measProj (Fin.castAddEmb n)) (relabel E ψ) c =
        tensor (ket c) (relabel eB (((‖braL (vket fun a => c (eA a)) ψ‖ : ℂ))⁻¹ •
          braL (vket fun a => c (eA a)) ψ))

/-- **Invariance under the choice of `e`** (the block: "every statement about `𝓗_V` is invariant
under the choice of `e`"). Two bijections `e, e' : V ≃ Fin n` differ by a permutation `σ` of the
wires, `e' = σ ∘ e`, and the two identifications differ by relabelling along `σ`. That relabelling
is conjugation by one unitary of CIRCUIT's register; it moves an operator on the wires `w` to the
same operator on the wires `σ ∘ w`, `|x⟩` to `|x ∘ σ⁻¹⟩`, Pauli strings to Pauli strings, and
CIRCUIT's measurement of the wires `w` to the measurement of the wires `σ ∘ w`. -/
def Invariance : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (n : ℕ) (e e' : V ≃ Fin n),
    ∃ σ : Equiv.Perm (Fin n),
      e' = e.trans σ ∧
      (∀ ψ : VState V, relabel e' ψ = relabel σ (relabel e ψ)) ∧
      (∀ U : VOp V, relabelOp e' U = relabelOp σ (relabelOp e U)) ∧
      (∃ P ∈ unitaryGroup (Qubits n) ℂ,
        ∀ (ψ : State n) (U : Op n), relabel σ ψ = act P ψ ∧ relabelOp σ U = P * U * Pᴴ) ∧
      (∀ (k : ℕ) (w : Fin k ↪ Fin n) (U : Op k),
        relabelOp σ (embed w U) = embed (w.trans σ.toEmbedding) U) ∧
      (∀ x : Qubits n, relabel σ (ket x) = ket fun j => x (σ.symm j)) ∧
      (∀ s : PauliIndex n, relabelOp σ (pauliString s) = pauliString fun j => s (σ.symm j)) ∧
      ∀ (m : ℕ) (w : Fin m ↪ Fin n) (c : Qubits m) (ψ : State n),
        relabel σ (measProj w c ψ) = measProj (w.trans σ.toEmbedding) c (relabel σ ψ)

/-- The statement of item `VREG`. -/
def Statement : Prop :=
  Register.{u} ∧ SiteOperators.{u} ∧ SiteProducts.{u} ∧ ProductStates.{u} ∧
  TensorSplit.{u, v} ∧ Partition.{u} ∧ PartialTrace.{u, v} ∧ PostMeasurement.{u, v} ∧
  Splits.{u} ∧ SplitOperators.{u, v, w} ∧
  FinRegisters ∧ Relabel.{u, v} ∧ RelabelFunctor.{u, v, w} ∧ CircuitBridge.{u} ∧
  DensityBridge.{u, v} ∧ Invariance.{u}

end

end QCertBench.VREG
