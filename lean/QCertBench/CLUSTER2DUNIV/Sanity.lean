import QCertBench.CLUSTER2DUNIV.Statement
import QCertBench.GADGETTHM.Sanity

/-!
# CLUSTER2DUNIV: sanity checks

Not part of the proof. They show that the hypotheses of each claim can hold together, and check
two definitions:

* **Eq. (67)'s hypotheses** hold on the chain `0 – 1 – 2` of `ℤ` with `C(g₁) = {0, 1}`,
  `C(g₂) = {1, 2}`, `C_O(g₁) = C_I(g₂) = {1}`, `C_O(g₂) = {2}`.
* **Gate simulations exist**: the wire `k – (k+1)` of `ℤ`, input `k`, output `k + 1`, with an empty
  body, realizes `H σ_z^{s_k}` on every branch (item GADGETTHM's Theorem 1, as in its `n = 1` sanity
  check, at every position `k`).
* **The hypotheses of `ConcatOutput`, `SideBySide` and `Removal` hold together** with such wires:
  `0 – 1` then `1 – 2`; `0 – 1` beside `3 – 4`; `0 – 1` inside `{0, 1, 2}`.
* **App. A's closing sentence fails for (49)** (issue R2 in `ITEM.md`): for the chains
  `(0,0)…(4,0)` and `(4,1)…(8,1)` of `ℤ²` the lattice edge `(4,0) – (4,1)` joins the two clusters
  outside their common qubits (they have none), so (49) fails although each chain's inputs and
  outputs carry no edge (A3) and the bodies are not adjacent (A5).
* **The concatenation's inputs and outputs** are those of Eq. (53): on the wires above, input `0` and
  output `2`.
-/

namespace QCertBench.CLUSTER2DUNIV.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.CLUSTER2DUNIV

noncomputable section

/-! ## Eq. (67)'s hypotheses on a chain -/

/-- The chain `0 – 1 – 2` of `ℤ`. -/
abbrev C3 : Finset (Site 1) := {![0], ![1], ![2]}

/-- Its sites. -/
def q0 : C3 := ⟨![0], by decide⟩
/-- Its sites. -/
def q1 : C3 := ⟨![1], by decide⟩
/-- Its sites. -/
def q2 : C3 := ⟨![2], by decide⟩

/-- **The hypotheses of `Concatenation` hold together**: `T₁ = {0, 1}`, `T₂ = {1, 2}`,
`O₁ = I₂ = {1}`, `O₂ = {2}`. -/
theorem concatenation_hypotheses :
    ({q1} : Finset C3) ⊆ {q0, q1} ∧ ({q1} : Finset C3) ⊆ {q1, q2} ∧
      ({q2} : Finset C3) ⊆ {q1, q2} ∧ Disjoint ({q1} : Finset C3) {q2} ∧
      ({q0, q1} : Finset C3) ∩ {q1, q2} ⊆ {q1} ∩ {q1} ∧
      (∀ p ∈ latticePairs C3, p.1 ∈ ({q1} : Finset C3) → p.2 ∉ ({q1} : Finset C3)) ∧
      (∀ p ∈ latticePairs C3, p.1 ∈ ({q0, q1} : Finset C3) ∪ {q1, q2} →
        p.2 ∈ ({q0, q1} : Finset C3) ∪ {q1, q2} →
        (p.1 ∈ ({q0, q1} : Finset C3) ∧ p.2 ∈ ({q0, q1} : Finset C3)) ∨
          (p.1 ∈ ({q1, q2} : Finset C3) ∧ p.2 ∈ ({q1, q2} : Finset C3))) := by
  have h49 : ∀ p ∈ latticePairs C3,
      (p.1 ∈ ({q0, q1} : Finset C3) ∧ p.2 ∈ ({q0, q1} : Finset C3)) ∨
        (p.1 ∈ ({q1, q2} : Finset C3) ∧ p.2 ∈ ({q1, q2} : Finset C3)) := by decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    fun p hp _ _ => h49 p hp⟩

/-! ## The wire `k – (k+1)` -/

section Wire

variable (k : ℤ)

/-- The sites `k` and `k + 1` of `ℤ`. -/
abbrev Cw : Finset (Site 1) := {![k], ![k + 1]}

/-- The site `k`. -/
def w0 : Cw k := ⟨![k], by simp⟩

/-- The site `k + 1`. -/
def w1 : Cw k := ⟨![k + 1], by simp⟩

lemma w0_ne_w1 : w0 k ≠ w1 k := by
  intro h
  have := congrArg (fun a : Cw k => (a : Site 1) 0) h
  simp [w0, w1] at this

lemma Cw_cases (a : Cw k) : a = w0 k ∨ a = w1 k := by
  obtain ⟨v, hv⟩ := a
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The gate cluster: input `k`, output `k + 1`. -/
def gw : GateCluster (Cw k) 1 :=
  ⟨site (w0 k), site (w1 k), fun _ _ => w0_ne_w1 k⟩

lemma gw_CM : (gw k).CM = ∅ := by
  ext a
  simp only [GateCluster.CM, GateCluster.CI, GateCluster.CO, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_union, Finset.mem_map, true_and, Finset.notMem_empty, iff_false, not_not]
  rcases Cw_cases k a with rfl | rfl
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨0, rfl⟩

lemma neighbors_w0 : (clusterGraph (Cw k)).neighborFinset (w0 k) = {w1 k} := by
  ext b
  rw [SimpleGraph.mem_neighborFinset, clusterGraph_adj, lattice_adj_iff, Finset.mem_singleton]
  rcases Cw_cases k b with rfl | rfl
  · exact iff_of_false (by simp [w0]) (w0_ne_w1 k)
  · exact iff_of_true (by simp [w0, w1]) rfl

lemma neighbors_w1 : (clusterGraph (Cw k)).neighborFinset (w1 k) = {w0 k} := by
  ext b
  rw [SimpleGraph.mem_neighborFinset, clusterGraph_adj, lattice_adj_iff, Finset.mem_singleton]
  rcases Cw_cases k b with rfl | rfl
  · exact iff_of_true (by simp [w0, w1]) rfl
  · exact iff_of_false (by simp [w1]) (w0_ne_w1 k).symm

/-- **The wire realizes `H σ_z^{s_k}` on every branch** (item GADGETTHM's Theorem 1 with `U = H`,
`λ_x = λ_z = 0`; the correlation operators are the cluster stabilizers, as in GADGETTHM's `n = 1`
sanity check). -/
theorem wire_realizes (r : Cw k → EuclideanSpace ℝ (Fin 3)) (s : Cw k → Fin 2) :
    Realizes (Cw k) (gw k) r s (Uh * byproduct (gw k) s 0 0) := by
  obtain ⟨hK, -, -, -, hnorm, heqs⟩ := (QCertBench.CLUSTER.statement.{0}).2.2.2.1 1 (Cw k)
  have hP : measProj (gw k).CM r s = 1 := by
    rw [GADGETTHM.measProj, gw_CM]
    simpa using siteProd_one
  have hφ : ∀ a, vact (corrOp (clusterGraph (Cw k)) a) (clusterState (Cw k)) =
      clusterState (Cw k) := fun a => by
    rw [heqs a]
    simp [kSign]
  have hHX : Uh * onSite (0 : Fin 1) pauliXMat * Uhᴴ = op1 pauliZMat := by
    rw [onSite_fin_one, ← op1_conjTranspose, ← op1_mul, ← op1_mul, hadamard_X_hadamard]
  have hHZ : Uh * onSite (0 : Fin 1) pauliZMat * Uhᴴ = op1 pauliXMat := by
    rw [onSite_fin_one, ← op1_conjTranspose, ← op1_mul, ← op1_mul, hadamard_Z_hadamard]
  have hU : Uh ∈ Matrix.unitaryGroup (Qubits 1) ℂ :=
    op1_mem_unitaryGroup (by rw [hadamardMat_conjTranspose, hadamardMat_mul_self])
  have hr : ∀ a ∈ (gw k).CM, ‖r a‖ = 1 := fun a ha => by
    rw [gw_CM] at ha
    exact absurd ha (Finset.notMem_empty a)
  have hψ : vact (measProj (gw k).CM r s) (clusterState (Cw k)) ≠ 0 := by
    rw [hP, vact_one_apply]
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hx : ∀ i, vact (corrX (gw k) Uh i) (vact (measProj (gw k).CM r s) (clusterState (Cw k))) =
      (-1 : ℂ) ^ ((0 : Fin 2) : ℕ) • vact (measProj (gw k).CM r s) (clusterState (Cw k)) := by
    intro i
    rw [Fin.fin_one_eq_zero i, hP, vact_one_apply, Fin.val_zero, pow_zero, one_smul, corrX, hHX]
    show vact (onSite (w0 k) pauliXMat * onSite (w1 k) pauliZMat) (clusterState (Cw k)) = _
    rw [← onSet_singleton (w1 k), ← neighbors_w0, ← hK (w0 k), hφ]
  have hz : ∀ i, vact (corrZ (gw k) Uh i) (vact (measProj (gw k).CM r s) (clusterState (Cw k))) =
      (-1 : ℂ) ^ ((0 : Fin 2) : ℕ) • vact (measProj (gw k).CM r s) (clusterState (Cw k)) := by
    intro i
    rw [Fin.fin_one_eq_zero i, hP, vact_one_apply, Fin.val_zero, pow_zero, one_smul, corrZ, hHZ]
    show vact (onSite (w0 k) pauliZMat * onSite (w1 k) pauliXMat) (clusterState (Cw k)) = _
    rw [← (onSite_commute (w0_ne_w1 k).symm _ _).eq, ← onSet_singleton (w0 k), ← neighbors_w1,
      ← hK (w1 k), hφ]
  obtain ⟨μ, hμ, hout, -⟩ := theorem1 1 1 (Cw k) (gw k) Uh r s 0 0 hU hr hψ hx hz
  exact ⟨μ, hμ, hout⟩

end Wire

/-! ## The hypotheses of the gate-level claims hold together -/

/-- **`ConcatOutput`'s hypotheses hold together**: the wire `0 – 1` then the wire `1 – 2`, on any
branches. -/
theorem concatOutput_hypotheses (r₁ : Cw 0 → EuclideanSpace ℝ (Fin 3))
    (r₂ : Cw 1 → EuclideanSpace ℝ (Fin 3)) (s₁ : Cw 0 → Fin 2) (s₂ : Cw 1 → Fin 2) :
    (∀ a ∈ Cw 0, a ∈ Cw 1 → ∃ i, (((gw 0).out i : Cw 0) : Site 1) = a) ∧
      (∀ i, (((gw 0).out i : Cw 0) : Site 1) = ((gw 1).inp i : Cw 1)) ∧
      (∀ i j, (((gw 0).out j : Cw 0) : Site 1) - ((gw 0).out i : Cw 0) ∉ gamma 1) ∧
      (∀ a ∈ Cw 0, a ∉ Cw 1 → ∀ b ∈ Cw 1, b ∉ Cw 0 → b - a ∉ gamma 1 ∧ a - b ∉ gamma 1) ∧
      Realizes (Cw 0) (gw 0) r₁ s₁ (Uh * byproduct (gw 0) s₁ 0 0) ∧
      Realizes (Cw 1) (gw 1) r₂ s₂ (Uh * byproduct (gw 1) s₂ 0 0) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_, by decide, wire_realizes 0 r₁ s₁, wire_realizes 1 r₂ s₂⟩
  · intro a ha hb
    refine ⟨0, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl
    · exact absurd hb (by decide)
    · show ![(0 : ℤ) + 1] = ![1]
      decide
  · rw [Fin.fin_one_eq_zero i]
    show ![(0 : ℤ) + 1] = ![1]
    decide
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    show ![(0 : ℤ) + 1] - ![(0 : ℤ) + 1] ∉ gamma 1
    decide

/-- **`SideBySide`'s hypotheses hold together**: the wire `0 – 1` beside the wire `3 – 4`. -/
theorem sideBySide_hypotheses (r₁ : Cw 0 → EuclideanSpace ℝ (Fin 3))
    (r₂ : Cw 3 → EuclideanSpace ℝ (Fin 3)) (s₁ : Cw 0 → Fin 2) (s₂ : Cw 3 → Fin 2) :
    Disjoint (Cw 0) (Cw 3) ∧
      (∀ a ∈ Cw 0, ∀ b ∈ Cw 3, b - a ∉ gamma 1 ∧ a - b ∉ gamma 1) ∧
      Realizes (Cw 0) (gw 0) r₁ s₁ (Uh * byproduct (gw 0) s₁ 0 0) ∧
      Realizes (Cw 3) (gw 3) r₂ s₂ (Uh * byproduct (gw 3) s₂ 0 0) :=
  ⟨by decide, by decide, wire_realizes 0 r₁ s₁, wire_realizes 3 r₂ s₂⟩

lemma Cw0_sub_C3 : Cw 0 ⊆ C3 := by decide

/-- **`Removal`'s hypotheses hold together**: the wire `0 – 1` inside the chain `0 – 1 – 2`, the
site `2` measured along `ẑ`; the body of the wire is empty. -/
theorem removal_hypotheses (r : Cw 0 → EuclideanSpace ℝ (Fin 3)) (s : C3 → Fin 2) :
    (∀ a ∈ (gw 0).CM, r a 2 = 0) ∧
      Realizes (Cw 0) (gw 0) r (shiftOut Cw0_sub_C3 s)
        (Uh * byproduct (gw 0) (shiftOut Cw0_sub_C3 s) 0 0) := by
  refine ⟨fun a ha => ?_, wire_realizes 0 r _⟩
  rw [gw_CM] at ha
  exact absurd ha (Finset.notMem_empty a)

/-! ## Definition checks -/

/-- **The concatenation's sections** (Eq. (53)): the wires `0 – 1` and `1 – 2` concatenated have
input `0` and output `2`. -/
theorem seqGate_sections
    (hov : ∀ a ∈ Cw 0, a ∈ Cw 1 → ∃ i, (((gw 0).out i : Cw 0) : Site 1) = a) :
    (((seqGate (gw 0) (gw 1) hov).inp 0 : (Cw 0 ∪ Cw 1 : Finset (Site 1))) : Site 1) = ![0] ∧
      (((seqGate (gw 0) (gw 1) hov).out 0 : (Cw 0 ∪ Cw 1 : Finset (Site 1))) : Site 1) = ![2] := by
  refine ⟨rfl, ?_⟩
  show ![(1 : ℤ) + 1] = ![2]
  decide

/-- Two chains of `ℤ²` for App. A's closing sentence. -/
abbrev chainA : Finset (Site 2) := {![0, 0], ![1, 0], ![2, 0], ![3, 0], ![4, 0]}

/-- Two chains of `ℤ²` for App. A's closing sentence. -/
abbrev chainB : Finset (Site 2) := {![4, 1], ![5, 1], ![6, 1], ![7, 1], ![8, 1]}

/-- **App. A's closing sentence fails for (49)** (issue R2): the chains `(0,0)…(4,0)` and
`(4,1)…(8,1)` share no qubit, their bodies `(1,0)…(3,0)` and `(5,1)…(7,1)` are not adjacent (A5),
and neither chain has an edge between its input and output (A3); yet the lattice edge
`(4,0) – (4,1)` joins `C(g₁) ∖ C(g₂)` and `C(g₂) ∖ C(g₁)`, so (49) fails. -/
theorem appA_counterexample :
    Disjoint chainA chainB ∧
      (∀ a ∈ ({![1, 0], ![2, 0], ![3, 0]} : Finset (Site 2)),
        ∀ b ∈ ({![5, 1], ![6, 1], ![7, 1]} : Finset (Site 2)), ¬ (lattice 2).Adj a b) ∧
      ¬ (lattice 2).Adj ![0, 0] ![4, 0] ∧ ¬ (lattice 2).Adj ![4, 1] ![8, 1] ∧
      (lattice 2).Adj ![4, 0] ![4, 1] ∧ ![4, 0] ∈ chainA \ chainB ∧ ![4, 1] ∈ chainB \ chainA := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end

end QCertBench.CLUSTER2DUNIV.Sanity
