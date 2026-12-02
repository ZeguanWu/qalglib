import QCertBench.KITAEVCHAIN.Idle
import QCertBench.ZZPATTERN.Main

/-!
# KITAEVCHAIN: sanity checks

The hypotheses of the claims can hold together (with the claim `Idle`, proved in
`QCertBench.KITAEVCHAIN.Idle`, and item ZZPATTERN's accepted `eulerLeg`), the glued graph of two panels
has one qubit for the shared site, and the product of (S33) is in the time order.
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.ZZPATTERN

noncomputable section

/-! ## `Gluing`: all hypotheses at once, with a gate on one of two wires -/

/-- Two idle wires on the qubits `0, 1` of `ℕ`. -/
def w01 : Fin 2 ↪ ℕ :=
  ⟨fun i => i, fun _ _ h => Fin.ext h⟩

/-- One idle wire on the qubit `1`. -/
def w1 : Fin 1 ↪ ℕ :=
  ⟨fun _ => 1, fun i j _ => Subsingleton.elim i j⟩

lemma gluing_hov : ∀ a ∈ (OPat.idle w01).C, a ∈ (OPat.idle w1).C →
    ∃ i, ((OPat.idle w01).out (wire 1 i) : ℕ) = a := by
  intro a _ hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
  exact ⟨0, rfl⟩

/-- The hypotheses of `Gluing` hold together: `B` (the qubit `1`) on wire `1` of `A` (the qubits `0, 1`). -/
example (r : ℕ → EuclideanSpace ℝ (Fin 3)) (s : ℕ → Fin 2) :
    (∀ i, ((OPat.idle w01).out (wire 1 i) : ℕ) = (OPat.idle w1).inp i) ∧
      Disjoint (OPat.idle w01).E (OPat.idle w1).E ∧
      (OPat.idle w01).Realizes r s 1 ∧ (OPat.idle w1).Realizes r s 1 ∧
      ((OPat.idle w01).glue (OPat.idle w1) (wire 1) gluing_hov).C = {0, 1} := by
  refine ⟨fun i => rfl, by simp [OPat.idle], idleWires ℕ 2 w01 r s, idleWires ℕ 1 w1 r s, ?_⟩
  decide

/-! ## `LatticePiece`: item ZZPATTERN's Euler leg -/

/-- The hypotheses of `LatticePiece` hold together, with RBB03's leg (item ZZPATTERN's `EulerLeg`). -/
example (α β γ : ℝ) (s : chain5 → Fin 2) :
    let r' : Site 1 → EuclideanSpace ℝ (Fin 3) := fun a =>
      if h : a ∈ chain5 then (if (⟨a, h⟩ : chain5) ∈ gChain.CI then xDir else rRot α β γ s ⟨a, h⟩)
      else xDir
    let s' : Site 1 → Fin 2 := fun a => if h : a ∈ chain5 then s ⟨a, h⟩ else 0
    (∀ a : chain5, a ∈ gChain.CI → r' a = xDir) ∧
      (∀ a : chain5, a ∈ gChain.CM → r' a = rRot α β γ s a) ∧ (∀ a : chain5, s' a = s a) ∧
      ∃ U, CLUSTER2DUNIV.Realizes chain5 gChain (rRot α β γ s) s U := by
  refine ⟨fun a ha => by simp [ha], fun a ha => ?_, fun a => by simp, ⟨_, eulerLeg α β γ s⟩⟩
  have : a ∉ gChain.CI := fun h => (Finset.mem_sdiff.1 ha).2 (Finset.mem_union_left _ h)
  simp [this]

/-! ## `Transport` and `NonzeroOutput` -/

/-- The qubits `5, 6`. -/
def w56 : Fin 2 ↪ ℕ :=
  ⟨fun i => (i : ℕ) + 5, fun _ _ h => Fin.ext (by simpa using h)⟩

/-- The hypotheses of `Transport` hold together: two idle wires moved by `5`. -/
example (r : ℕ → EuclideanSpace ℝ (Fin 3)) (s : ℕ → Fin 2) :
    Set.InjOn (· + 5) ((OPat.idle w01).C : Set ℕ) ∧
      (OPat.idle w56).C = (OPat.idle w01).C.image (· + 5) ∧
      (∀ a ∈ (OPat.idle w01).C, ∀ b ∈ (OPat.idle w01).C,
        (s(a + 5, b + 5) ∈ (OPat.idle w56).E ↔ s(a, b) ∈ (OPat.idle w01).E)) ∧
      (∀ i, ((OPat.idle w56).inp i : ℕ) = ((OPat.idle w01).inp i : ℕ) + 5) ∧
      (∀ i, ((OPat.idle w56).out i : ℕ) = ((OPat.idle w01).out i : ℕ) + 5) ∧
      (∀ a ∈ (OPat.idle w01).C, (fun b => r (b - 5)) (a + 5) = r a) ∧
      (∀ a ∈ (OPat.idle w01).C, (fun b => s (b - 5)) (a + 5) = s a) ∧
      (OPat.idle w01).Realizes r s 1 :=
  ⟨fun a _ b _ h => by simpa using h, by decide, fun _ _ _ _ => by simp [OPat.idle],
    fun _ => rfl, fun _ => rfl, fun a _ => by simp, fun a _ => by simp, idleWires ℕ 2 w01 r s⟩

/-- The hypotheses of `NonzeroOutput` hold together. -/
example (r : ℕ → EuclideanSpace ℝ (Fin 3)) (s : ℕ → Fin 2) :
    (1 : Op 2) ∈ unitaryGroup (Qubits 2) ℂ ∧ (OPat.idle w01).Realizes r s 1 :=
  ⟨Submonoid.one_mem _, idleWires ℕ 2 w01 r s⟩

/-! ## The glued graph of two panels -/

/-- Two copies of RBB03's 5-qubit chain (item CLUSTERGATES' `chain5`, sites `1`–`5` of `ℤ`), the second
moved by `4`, so that site `5` of the first and site `1` of the second are one qubit. -/
def twoChains : Fin 2 → Panel (Site 1) 1 :=
  ![⟨chain5, id⟩, ⟨chain5, fun p => ![p 0 + 4]⟩]

/-- The glued graph has `5 + 5 − 1 = 9` qubits and `4 + 4 = 8` edges. -/
example : (gluedVerts Finset.univ twoChains).card = 9 ∧
    (gluedEdges Finset.univ twoChains).card = 8 := by
  decide

/-! ## Eq. (S33): the order of the `V_g^{(j)}` -/

example (φ g : ℝ) : vChain 3 φ g = 1 := by
  simp [vChain]

example (φ g : ℝ) : vChain 4 φ g = vGate 4 2 φ g := by
  simp [vChain]

/-- For `N = 5`, `∏_{j=2}^{3} V_g^{(j)}` is read as `V_g^{(3)} V_g^{(2)}`: `V_g^{(2)}` acts first (MBS-17). -/
example (φ g : ℝ) : vChain 5 φ g = vGate 5 3 φ g * vGate 5 2 φ g := by
  simp [vChain, List.range_succ]

end

end QCertBench.KITAEVCHAIN
