import QCertBench.LATTICEUNIV.Protocols
import QCertBench.PAULIYZ.Main
import QCertBench.LOCALCOMP.Rule

/-!
# LATTICEUNIV: `σ_y` and `σ_z` measurements as protocol steps (VDMB07 p. 31)

The state after some qubits `M` have been measured and reset to `|0⟩` is `zstate G M = P_{z,+}^M |G⟩` (unnormalized):
`|G[V ∖ M]⟩ ⊗ |0⟩_M` up to a scalar. One step at a qubit `a ∉ M`:
* **`σ_y`** (`yStep`): measure `σ_y` (item PAULIYZ's `pauliProj 2`); on outcome `s`, the local unitary
  `X^{1−s} e^{iπ/4σ_x}` at `a` (which takes `|y,s⟩` to `|0⟩` up to a phase) and the correction
  `u_{y,s}† = e^{±iπ/4σ_z}` on every neighbour of `a`. By item PAULIYZ's `σ_y` rule the state becomes
  `zstate (τ_a(G)) (M ∪ {a})` up to a scalar (`yStep_state`).
* **`σ_z`** (`zStep`): measure `σ_z`; on outcome `s`, `X^s` at `a` and `σ_z^s` on every neighbour. By the `σ_z` rule the
  state becomes `zstate G (M ∪ {a})` up to a scalar (`zStep_state`).
`run G L` performs the steps of the list `L` one after another (`ends_run`); every multi-outcome node is a `σ_y` or
`σ_z` measurement and every other node a local unitary.
-/

namespace QCertBench.LATTICEUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE
  QCertBench.PAULIYZ QCertBench.LOCALCOMP

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## One-qubit matrices -/

/-- `P_{z,+} = |0⟩⟨0|`. -/
abbrev P0 : Matrix (Fin 2) (Fin 2) ℂ := pauliProj 3 0

/-- The reset after `σ_z` with outcome `s`: `X^s` (`|z,s⟩ ↦ |0⟩`). -/
def zReset (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := if s = 0 then 1 else pauliMat 1

/-- The reset after `σ_y` with outcome `s`: `X^{1−s} e^{iπ/4σ_x}` (`|y,s⟩ ↦ |0⟩` up to a phase). -/
def yReset (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := zReset (1 - s) * expPauli (Real.pi / 4) 1

/-- The angle of `U^a_{y,±} = ∏ e^{∓iπ/4σ_z}` (item PAULIYZ's `uY`). -/
def yAngle (s : Fin 2) : ℝ := if s = 0 then -(Real.pi / 4) else Real.pi / 4

/-- The correction after `σ_y` with outcome `s`, on each neighbour: `u_{y,s}† = e^{∓ (∓iπ/4) σ_z}`, VDMB07's
`u_{y,1−s}`. -/
def yCorr (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := expPauli (-yAngle s) 3

/-- The correction after `σ_z` with outcome `s`, on each neighbour: `σ_z^s` (VDMB07's `u_{z,s}`). -/
def zCorr (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := if s = 0 then 1 else pauliMat 3

lemma pauliX_mem : pauliMat 1 ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, pauliMat_conjTranspose, pauliMat_mul_self]

lemma pauliZ_mem : pauliMat 3 ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, pauliMat_conjTranspose, pauliMat_mul_self]

lemma expPauli_mem (θ : ℝ) (j : Fin 4) : expPauli θ j ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact expPauli_mul_conjTranspose θ j

lemma zReset_mem (s : Fin 2) : zReset s ∈ unitaryGroup (Fin 2) ℂ := by
  unfold zReset
  split_ifs
  · exact one_mem _
  · exact pauliX_mem

lemma yReset_mem (s : Fin 2) : yReset s ∈ unitaryGroup (Fin 2) ℂ :=
  mul_mem (zReset_mem _) (expPauli_mem _ _)

lemma yCorr_mem (s : Fin 2) : yCorr s ∈ unitaryGroup (Fin 2) ℂ := expPauli_mem _ _

lemma zCorr_mem (s : Fin 2) : zCorr s ∈ unitaryGroup (Fin 2) ℂ := by
  unfold zCorr
  split_ifs
  · exact one_mem _
  · exact pauliZ_mem

lemma st1_ext {φ ψ : State 1} (h0 : φ ![0] = ψ ![0]) (h1 : φ ![1] = ψ ![1]) : φ = ψ := by
  ext x
  have hx : x = ![x 0] := funext fun i => by fin_cases i; rfl
  rw [hx]
  generalize x 0 = t
  fin_cases t
  · exact h0
  · exact h1

lemma act_op1_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (φ : State 1) :
    act (op1 (A * B)) φ = act (op1 A) (act (op1 B) φ) := by
  rw [op1_mul, act_mul]
  rfl

lemma act_one_apply {m : ℕ} (φ : State m) : act (1 : Op m) φ = φ := by
  rw [act_one]
  rfl

/-- `X^s|z,s⟩ = |0⟩`. -/
lemma zReset_zKet (s : Fin 2) : act (op1 (zReset s)) (zKet s) = zKet 0 := by
  fin_cases s
  · simp [zReset, op1_one, act_one]
  · refine st1_ext ?_ ?_ <;>
      simp [op1_apply_state, zReset, zKet, ket_apply, pauliMat, pauliXMat]

/-- `X^{1−s} e^{iπ/4σ_x}|y,s⟩ = c|0⟩`. -/
lemma yReset_yKet (s : Fin 2) : ∃ c : ℂ, act (op1 (yReset s)) (yKet s) = c • zKet 0 := by
  obtain ⟨c, hc, h⟩ := expPauli_x_zKet s
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    exact zero_ne_one hc
  have hinv : act (op1 (expPauli (Real.pi / 4) 1)) (yKet s) = c⁻¹ • zKet (1 - s) := by
    have h2 := congrArg (act (op1 (expPauli (Real.pi / 4) 1))) h
    rw [← act_op1_mul, expPauli_mul, add_neg_cancel, expPauli_zero, op1_one, act_one_apply, map_smul] at h2
    rw [h2, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨c⁻¹, ?_⟩
  rw [yReset, act_op1_mul, hinv, map_smul, zReset_zKet]

/-! ## Commuting with the projections of measured qubits -/

lemma commute_P0_Z : Commute P0 (pauliMat 3) := by
  show Commute ((1 / 2 : ℂ) • (1 + sgn 0 • pauliMat 3)) (pauliMat 3)
  exact ((Commute.one_left _).add_left ((Commute.refl _).smul_left _)).smul_left _

lemma commute_P0_expZ (θ : ℝ) : Commute P0 (expPauli θ 3) := by
  rw [expPauli_eq θ (by decide)]
  exact ((Commute.one_right _).smul_right _).add_right (commute_P0_Z.smul_right _)

lemma commute_P0_zCorr (s : Fin 2) : Commute P0 (zCorr s) := by
  unfold zCorr
  split_ifs
  · exact Commute.one_right _
  · exact commute_P0_Z

/-- A tensor product of one-site operators that commute with `P_{z,+}` on `M` commutes with `P_{z,+}^M`. -/
lemma siteProd_onSet_comm (F : V → Matrix (Fin 2) (Fin 2) ℂ) (M : Finset V) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : ∀ c ∈ M, Commute (F c) A) : siteProd F * onSet M A = onSet M A * siteProd F := by
  rw [onSet, siteProd_mul, siteProd_mul]
  refine siteProd_congr fun c => ?_
  by_cases hc : c ∈ M
  · simp only [hc, ite_true]
    exact (hF c hc).eq
  · simp [hc]

lemma vact_siteProd_onSet (F : V → Matrix (Fin 2) (Fin 2) ℂ) (M : Finset V) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : ∀ c ∈ M, Commute (F c) A) (ψ : VState V) :
    vact (siteProd F) (vact (onSet M A) ψ) = vact (onSet M A) (vact (siteProd F) ψ) := by
  rw [← vact_mul_apply, ← vact_mul_apply, siteProd_onSet_comm F M A hF]

lemma vact_onSite_onSet {a : V} {M : Finset V} (ha : a ∉ M) (B A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : VState V) :
    vact (onSite a B) (vact (onSet M A) ψ) = vact (onSet M A) (vact (onSite a B) ψ) := by
  rw [onSite_eq_siteProd]
  refine vact_siteProd_onSet _ M A (fun c hc => ?_) ψ
  have hca : c ≠ a := fun h => ha (by rw [← h]; exact hc)
  rw [Function.update_of_ne hca]
  exact Commute.one_left _

lemma onSet_one' (U : Finset V) : onSet U (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [onSet, ← siteProd_one]
  exact siteProd_congr fun c => by split_ifs <;> rfl

/-! ## The state after measuring and resetting -/

/-- **`P_{z,+}^M |G⟩`**: the graph state with the qubits of `M` projected on `|0⟩` (unnormalized), i.e.
`|G[V ∖ M]⟩ ⊗ |0⟩_M` up to a scalar. -/
def zstate (G : SimpleGraph V) (M : Finset V) : VState V :=
  haveI := Classical.decRel G.Adj
  vact (onSet M P0) (graphState G)

lemma zstate_eq (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) :
    zstate G M = vact (onSet M P0) (graphState G) := by
  unfold zstate
  rw [@graphState_congr' V _ _ G G (Classical.decRel _) _ rfl]

lemma zstate_empty (G : SimpleGraph V) [DecidableRel G.Adj] : zstate G ∅ = graphState G := by
  rw [zstate_eq, onSet_empty, vact_one_apply]

/-- `|0⟩^a ⊗ |G ∖ a⟩ = √2 P^a_{z,+}|G⟩` (item PAULIYZ's `σ_z` rule with outcome `+`). -/
lemma withVertex_zero (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    withVertex a (zKet 0) (graphState (deleteVertex G a)) =
      ((Real.sqrt 2 : ℝ) : ℂ) • pauliMeas a 3 0 (graphState G) := by
  rw [zRule_apply G a 0, smul_smul, mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'),
    one_smul]
  simp [uZ, vact_one_apply]

/-- `P_{z,+}^M P^a_{z,+} |G⟩ = zstate G (M ∪ {a})`. -/
lemma onSet_pauliMeas (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {M : Finset V} (ha : a ∉ M) :
    vact (onSet M P0) (pauliMeas a 3 0 (graphState G)) = zstate G (insert a M) := by
  rw [zstate_eq, onSet_insert ha, vact_mul_apply, pauliMeas, ← vact_onSite_onSet ha]

/-- The neighbours of `a`, listed. -/
def nbrs (G : SimpleGraph V) (a : V) : List V :=
  haveI := Classical.decRel G.Adj
  (G.neighborFinset a).toList

omit [DecidableEq V] in
lemma mem_nbrs (G : SimpleGraph V) (a b : V) : b ∈ nbrs G a ↔ G.Adj a b := by
  classical
  rw [nbrs, Finset.mem_toList, SimpleGraph.mem_neighborFinset]

omit [DecidableEq V] in
lemma nodup_nbrs (G : SimpleGraph V) (a : V) : (nbrs G a).Nodup := by
  rw [nbrs]
  exact Finset.nodup_toList _

omit [DecidableEq V] in
lemma length_nbrs_le (G : SimpleGraph V) (a : V) : (nbrs G a).length ≤ Fintype.card V := by
  rw [nbrs, Finset.length_toList]
  exact Finset.card_le_univ _

/-- The tensor product of the corrections `U` on the neighbours of `a`, on `|φ⟩^a ⊗ χ`: `|φ⟩^a ⊗ U^{N_a} χ`. -/
lemma corr_withVertex (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (φ : State 1) (χ : VState {b // b ≠ a}) :
    vact (siteProd fun b => if b ∈ nbrs G a then U else 1) (withVertex a φ χ) =
      withVertex a φ (vact (onSet (nbhdDel G a a) U) χ) := by
  rw [siteProd_withVertex]
  have h1 : (if a ∈ nbrs G a then U else 1) = 1 := by
    rw [ite_eq_right fun h => G.irrefl ((mem_nbrs G a a).1 h)]
  have h2 : (siteProd fun b : {b // b ≠ a} => if b.1 ∈ nbrs G a then U else 1) = onSet (nbhdDel G a a) U := by
    rw [onSet]
    refine siteProd_congr fun b => ?_
    simp only [mem_nbrs, nbhdDel, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h1, h2, op1_one, act_one_apply]

/-- A one-site operator at `a`, on `|φ⟩^a ⊗ χ`. -/
lemma onSite_withVertex (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : State 1) (χ : VState {b // b ≠ a}) :
    vact (onSite a A) (withVertex a φ χ) = withVertex a (act (op1 A) φ) χ := by
  have h : (siteProd fun b : {b // b ≠ a} => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) a A b.1) = 1 := by
    have h' : (siteProd fun b : {b // b ≠ a} => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) a A b.1) =
        siteProd fun _ : {b // b ≠ a} => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      siteProd_congr fun b => Function.update_of_ne b.2 _ _
    rw [h', siteProd_one]
  rw [onSite_eq_siteProd, siteProd_withVertex, Function.update_self, h, vact_one_apply]

/-! ## The steps -/

/-- **A `σ_y` step at `a`**, then `P`. -/
def yStep (G : SimpleGraph V) (a : V) (P : Protocol V) : Protocol V :=
  .meas a 2 (fun s => pauliProj 2 s) fun s => unode a (yReset s) (uchain (fun _ => yCorr s) (nbrs G a) P)

/-- **A `σ_z` step at `a`**, then `P`. -/
def zStep (G : SimpleGraph V) (a : V) (P : Protocol V) : Protocol V :=
  .meas a 2 (fun s => pauliProj 3 s) fun s => unode a (zReset s) (uchain (fun _ => zCorr s) (nbrs G a) P)

/-- **The state after a `σ_y` step** at `a ∉ M`, outcome `s`: `zstate (τ_a(G)) (M ∪ {a})` up to a scalar. -/
theorem yStep_state (G : SimpleGraph V) {a : V} {M : Finset V} (ha : a ∉ M) (s : Fin 2) :
    ∃ c : ℂ, vact (siteProd fun b => if b ∈ nbrs G a then yCorr s else 1)
        (vact (onSite a (yReset s)) (vact (onSite a (pauliProj 2 s)) (zstate G M))) =
      c • zstate (localComp G a) (insert a M) := by
  classical
  obtain ⟨c₁, -, h₁⟩ := yRule_apply G a s
  obtain ⟨c₂, h₂⟩ := yReset_yKet s
  set χ := graphState (deleteVertex (localComp G a) a)
  have e1 : vact (onSite a (pauliProj 2 s)) (zstate G M) =
      c₁ • vact (onSet M P0) (withVertex a (yKet s) (vact (uY G a s) χ)) := by
    rw [zstate_eq G M, vact_onSite_onSet ha, ← pauliMeas, h₁, map_smul]
  have e2 : vact (onSite a (yReset s)) (c₁ • vact (onSet M P0) (withVertex a (yKet s) (vact (uY G a s) χ))) =
      (c₁ * c₂) • vact (onSet M P0) (withVertex a (zKet 0) (vact (uY G a s) χ)) := by
    rw [map_smul, vact_onSite_onSet ha, onSite_withVertex, h₂, withVertex_smul_left, map_smul, smul_smul]
  have hcomm : ∀ c ∈ M, Commute (if c ∈ nbrs G a then yCorr s else 1) P0 := fun c _ => by
    split_ifs
    · exact (commute_P0_expZ _).symm
    · exact Commute.one_left _
  have hangle : -yAngle s + (if s = 0 then -(Real.pi / 4) else Real.pi / 4) = 0 := by
    unfold yAngle
    split_ifs <;> ring
  have e3 : vact (siteProd fun b => if b ∈ nbrs G a then yCorr s else 1)
      (vact (onSet M P0) (withVertex a (zKet 0) (vact (uY G a s) χ))) =
        vact (onSet M P0) (withVertex a (zKet 0) χ) := by
    rw [vact_siteProd_onSet _ M _ hcomm, corr_withVertex, ← vact_mul_apply, uY, PAULIYZ.onSet_mul_onSet, yCorr,
      expPauli_mul, hangle, expPauli_zero, onSet_one', vact_one_apply]
  have e4 : vact (onSet M P0) (withVertex a (zKet 0) χ) =
      ((Real.sqrt 2 : ℝ) : ℂ) • zstate (localComp G a) (insert a M) := by
    rw [withVertex_zero, map_smul, onSet_pauliMeas _ ha]
  refine ⟨c₁ * c₂ * ((Real.sqrt 2 : ℝ) : ℂ), ?_⟩
  rw [e1, e2, map_smul, e3, e4, smul_smul]

/-- **The state after a `σ_z` step** at `a ∉ M`, outcome `s`: `zstate G (M ∪ {a})` up to a scalar. -/
theorem zStep_state (G : SimpleGraph V) {a : V} {M : Finset V} (ha : a ∉ M) (s : Fin 2) :
    ∃ c : ℂ, vact (siteProd fun b => if b ∈ nbrs G a then zCorr s else 1)
        (vact (onSite a (zReset s)) (vact (onSite a (pauliProj 3 s)) (zstate G M))) =
      c • zstate G (insert a M) := by
  classical
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ), ?_⟩
  have hZ : onSet (nbhdDel G a a) (zCorr s) * uZ G a s = 1 := by
    unfold zCorr uZ
    split_ifs
    · rw [onSet_one', Matrix.one_mul]
    · rw [PAULIYZ.onSet_mul_onSet, pauliMat_mul_self, onSet_one']
  set χ := graphState (deleteVertex G a)
  have e1 : vact (onSite a (pauliProj 3 s)) (zstate G M) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • vact (onSet M P0) (withVertex a (zKet s) (vact (uZ G a s) χ)) := by
    rw [zstate_eq G M, vact_onSite_onSet ha, ← pauliMeas, zRule_apply, map_smul]
  have e2 : vact (onSite a (zReset s))
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • vact (onSet M P0) (withVertex a (zKet s) (vact (uZ G a s) χ))) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • vact (onSet M P0) (withVertex a (zKet 0) (vact (uZ G a s) χ)) := by
    rw [map_smul, vact_onSite_onSet ha, onSite_withVertex, zReset_zKet]
  have hcomm : ∀ c ∈ M, Commute (if c ∈ nbrs G a then zCorr s else 1) P0 := fun c _ => by
    split_ifs
    · exact (commute_P0_zCorr _).symm
    · exact Commute.one_left _
  have e3 : vact (siteProd fun b => if b ∈ nbrs G a then zCorr s else 1)
      (vact (onSet M P0) (withVertex a (zKet 0) (vact (uZ G a s) χ))) =
        vact (onSet M P0) (withVertex a (zKet 0) χ) := by
    rw [vact_siteProd_onSet _ M _ hcomm, corr_withVertex, ← vact_mul_apply, hZ, vact_one_apply]
  have e4 : vact (onSet M P0) (withVertex a (zKet 0) χ) = ((Real.sqrt 2 : ℝ) : ℂ) • zstate G (insert a M) := by
    rw [withVertex_zero, map_smul, onSet_pauliMeas _ ha]
  rw [e1, e2, map_smul, e3, e4, smul_smul]

/-! ## Running a list of steps -/

/-- The kind of a measurement: `σ_y` or `σ_z`. -/
inductive Kind
  | y
  | z

/-- **The protocol of a list of steps**, one after another; the graph is updated by local complementation at each
`σ_y` step. -/
def run (G : SimpleGraph V) : List (Kind × V) → Protocol V
  | [] => .done
  | (.y, a) :: L => yStep G a (run (localComp G a) L)
  | (.z, a) :: L => zStep G a (run G L)

/-- The graph after the steps (only the edges among unmeasured qubits matter). -/
def finalG (G : SimpleGraph V) : List (Kind × V) → SimpleGraph V
  | [] => G
  | (.y, a) :: L => finalG (localComp G a) L
  | (.z, _) :: L => finalG G L

lemma isMeasurement_pauliProj (j : Fin 4) : LOCC.IsMeasurement (fun s : Fin 2 => pauliProj j s) := by
  unfold LOCC.IsMeasurement
  rw [Fin.sum_univ_two, pauliProj_conjTranspose, pauliProj_conjTranspose, pauliProj_mul_self,
    pauliProj_mul_self, pauliProj_add']

omit [DecidableEq V] in
theorem valid_run : ∀ (G : SimpleGraph V) (L : List (Kind × V)), (run G L).Valid
  | _, [] => trivial
  | _, (.y, _) :: L => ⟨isMeasurement_pauliProj 2, fun s => ⟨isMeasurement_unitary (yReset_mem s),
      fun _ => valid_uchain _ (fun _ => yCorr_mem s) _ _ (valid_run _ L)⟩⟩
  | _, (.z, _) :: L => ⟨isMeasurement_pauliProj 3, fun s => ⟨isMeasurement_unitary (zReset_mem s),
      fun _ => valid_uchain _ (fun _ => zCorr_mem s) _ _ (valid_run _ L)⟩⟩

omit [DecidableEq V] in
theorem pauli_run : ∀ (G : SimpleGraph V) (L : List (Kind × V)), IsPauliYZ (run G L)
  | _, [] => trivial
  | _, (.y, _) :: L => ⟨Or.inl ⟨rfl, 2, Or.inl rfl, fun _ => rfl⟩, fun s =>
      ⟨Or.inr ⟨rfl, fun _ => yReset_mem s⟩, fun _ => pauli_uchain _ (fun _ => yCorr_mem s) _ _ (pauli_run _ L)⟩⟩
  | _, (.z, _) :: L => ⟨Or.inl ⟨rfl, 3, Or.inr rfl, fun _ => rfl⟩, fun s =>
      ⟨Or.inr ⟨rfl, fun _ => zReset_mem s⟩, fun _ => pauli_uchain _ (fun _ => zCorr_mem s) _ _ (pauli_run _ L)⟩⟩

omit [DecidableEq V] in
theorem depth_run : ∀ (G : SimpleGraph V) (L : List (Kind × V)),
    pdepth (run G L) ≤ L.length * (Fintype.card V + 2)
  | _, [] => by simp [run, pdepth]
  | G, (k, a) :: L => by
      have hrest : ∀ G', pdepth (run G' L) ≤ L.length * (Fintype.card V + 2) := fun G' => depth_run G' L
      have hn := length_nbrs_le G a
      cases k
      · simp only [run, yStep, unode, pdepth, Finset.univ_unique, Finset.sup_singleton, depth_uchain]
        have : (Finset.univ.sup fun s : Fin 2 => (nbrs G a).length + pdepth (run (localComp G a) L) + 1) ≤
            Fintype.card V + L.length * (Fintype.card V + 2) + 1 :=
          Finset.sup_le fun s _ => by have := hrest (localComp G a); omega
        simp only [List.length_cons, add_mul, one_mul]
        omega
      · simp only [run, zStep, unode, pdepth, Finset.univ_unique, Finset.sup_singleton, depth_uchain]
        have : (Finset.univ.sup fun s : Fin 2 => (nbrs G a).length + pdepth (run G L) + 1) ≤
            Fintype.card V + L.length * (Fintype.card V + 2) + 1 :=
          Finset.sup_le fun s _ => by have := hrest G; omega
        simp only [List.length_cons, add_mul, one_mul]
        omega

/-- **The run ends in the final state**: started at `zstate G M`, the steps of `L` (on distinct qubits outside `M`)
end on every branch in `zstate (finalG G L) (M ∪ sites of L)`, up to a scalar. -/
theorem ends_run : ∀ (G : SimpleGraph V) (L : List (Kind × V)) (M : Finset V),
    (L.map Prod.snd).Nodup → (∀ p ∈ L, p.2 ∉ M) →
      (run G L).Ends (zstate G M) (zstate (finalG G L) (M ∪ (L.map Prod.snd).toFinset))
  | G, [], M, _, _ => ⟨1, by simp [finalG]⟩
  | G, (k, a) :: L, M, hnd, hM => by
      have ha : a ∉ M := hM (k, a) List.mem_cons_self
      rw [List.map_cons, List.nodup_cons] at hnd
      have hM' : ∀ p ∈ L, p.2 ∉ insert a M := by
        intro p hp hpa
        rcases Finset.mem_insert.1 hpa with h | h
        · exact hnd.1 (by rw [← h]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
        · exact hM p (List.mem_cons_of_mem _ hp) h
      have hset : M ∪ ((a :: L.map Prod.snd).toFinset) = insert a M ∪ (L.map Prod.snd).toFinset := by
        ext b
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      cases k
      · intro s
        refine fun _ => ends_uchain _ (nbrs G a) (nodup_nbrs G a) _ _ _ ?_
        obtain ⟨c, hc⟩ := yStep_state G ha s
        rw [hc, List.map_cons, hset]
        exact ends_smul _ _ _ (ends_run (localComp G a) L (insert a M) hnd.2 hM') c
      · intro s
        refine fun _ => ends_uchain _ (nbrs G a) (nodup_nbrs G a) _ _ _ ?_
        obtain ⟨c, hc⟩ := zStep_state G ha s
        rw [hc, List.map_cons, hset]
        exact ends_smul _ _ _ (ends_run G L (insert a M) hnd.2 hM') c

end

end QCertBench.LATTICEUNIV
