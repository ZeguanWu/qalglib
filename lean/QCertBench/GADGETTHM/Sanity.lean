import QCertBench.GADGETTHM.Statement
import QCertBench.CLUSTER.Main
import QCertBench.GRAPHSTATE.Main
import QCertBench.GADGETTHM.Main

/-!
# GADGETTHM: sanity checks

Not part of the proof. They check the definitions against the source and show that the hypotheses
of `Theorem1` can hold together:

* **The `σ_x`-measurement.** `x̂·σ⃗ = σ_x`, so the projector of outcome `s` on `C_I` is
  `(1 + (−1)^s σ_x)/2` (RBB03 Theorem 1: "the measurements of the qubits in `C_I(g)` being
  `σ_x`-measurements").
* **The hypotheses hold together for `n = 0`**: one site, no inputs or outputs, the body measured
  along `ẑ` with outcome `0`. Then `P^{(C_M)}|φ⟩ ≠ 0` and the eigenvalue equations are vacuous.
* **The hypotheses hold together for `n = 1`** (added after the proof): the wire `0 – 1` in `ℤ` with
  `U = H` and an empty body; the correlation operators are the cluster stabilizers, so `λ = 0`, and
  Theorem 1 gives the output `H σ_z^{s_0} |ψ_in⟩` up to an input-independent factor.
-/

namespace QCertBench.GADGETTHM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER

noncomputable section

/-- `x̂·σ⃗ = σ_x`. -/
theorem blochOp_xDir : blochOp xDir = pauliXMat := by
  simp [blochOp, xDir]

/-- The projector of the `σ_x`-measurement: `(1 + (−1)^s σ_x)/2`. -/
theorem blochProj_xDir (s : Fin 2) :
    blochProj xDir s = (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ (s : ℕ) • pauliXMat) := by
  rw [blochProj, blochOp_xDir]

/-! ## `n = 0` -/

section Zero

/-- The direction `ẑ = (0, 0, 1)`. -/
def zDir : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1

lemma norm_zDir : ‖zDir‖ = 1 := by
  simp [zDir]

/-- One lattice site in `ℤ^1`. -/
abbrev C1 : Finset (Site 1) := {![0]}

/-- The gate cluster with no logical qubits on `C1`: everything is body. -/
def g0 : GateCluster C1 0 :=
  ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, ⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun i => Fin.elim0 i⟩

lemma g0_CM : g0.CM = Finset.univ := by
  ext a
  simp [GateCluster.CM, GateCluster.CI, GateCluster.CO]

lemma czProd_C1 : czProd (clusterGraph C1) = 1 := by
  rw [czProd_eq_diag]
  have he : (clusterGraph C1).edgeFinset = ∅ := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.notMem_empty,
        iff_false]
      intro hab
      exact hab.ne (Subsingleton.elim a b)
  rw [he]
  simp

lemma clusterState_C1 : clusterState C1 = prodState fun _ => plus := by
  rw [clusterState, graphState, czProd_C1, vact_one_apply]

/-- **The hypotheses of `Theorem1` hold together for `n = 0`.** -/
theorem hypotheses_zero :
    (1 : Op 0) ∈ Matrix.unitaryGroup (Qubits 0) ℂ ∧
      (∀ a ∈ g0.CM, ‖(fun _ => zDir) a‖ = 1) ∧
      vact (measProj g0.CM (fun _ => zDir) 0) (clusterState C1) ≠ 0 := by
  refine ⟨Submonoid.one_mem _, fun _ _ => norm_zDir, fun h0 => ?_⟩
  have h := congrFun (congrArg WithLp.ofLp h0) (fun _ => 0)
  rw [clusterState_C1] at h
  change vact _ _ (fun _ => 0) = 0 at h
  rw [vact_apply, Finset.sum_eq_single (fun _ => 0)] at h
  · rw [measProj, siteProd_apply, VLocal.prodState_plus_apply] at h
    simp [g0_CM, blochProj, blochOp, zDir, pauliXMat, pauliYMat, pauliZMat] at h
  · intro y _ hy
    rw [measProj, siteProd_apply]
    have : ∃ a, y a ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hy (funext hc)
    obtain ⟨a, ha⟩ := this
    have ha1 : y a = 1 := by omega
    rw [Finset.prod_eq_zero (Finset.mem_univ a)]
    · simp
    · simp only [g0_CM, Finset.mem_univ, ite_true, ha1]
      simp [blochProj, blochOp, zDir, pauliXMat, pauliYMat, pauliZMat]
  · simp

end Zero

/-! ## `n = 1`: a two-qubit wire realizing `H`

The cluster `{0, 1} ⊆ ℤ`, input `0`, output `1`, no body, and `U = H`. The correlation operators of
Eq. (82) are the cluster stabilizers `K^{(0)} = σ_x^{(0)}σ_z^{(1)}` (since `Hσ_xH = σ_z`) and
`K^{(1)} = σ_z^{(0)}σ_x^{(1)}` (since `Hσ_zH = σ_x`), so the hypotheses hold with `λ = 0`, and
Theorem 1 gives the output `H σ_z^{s_0} |ψ_in⟩` up to a factor. -/

section One

/-- Two neighbouring sites of `ℤ^1`. -/
abbrev C2 : Finset (Site 1) := {![0], ![1]}

/-- The site `0`. -/
def c0 : C2 := ⟨![0], by simp⟩

/-- The site `1`. -/
def c1 : C2 := ⟨![1], by simp⟩

lemma c0_ne_c1 : c0 ≠ c1 := by
  intro h
  have := congrArg (fun a : C2 => (a : Site 1) 0) h
  simp [c0, c1] at this

lemma C2_cases (a : C2) : a = c0 ∨ a = c1 := by
  obtain ⟨v, hv⟩ := a
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The gate cluster: input `0`, output `1`. -/
def g1 : GateCluster C2 1 :=
  ⟨site c0, site c1, fun _ _ => c0_ne_c1⟩

lemma g1_CM : g1.CM = ∅ := by
  ext a
  simp only [GateCluster.CM, GateCluster.CI, GateCluster.CO, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_union, Finset.mem_map, true_and, Finset.notMem_empty, iff_false, not_not]
  rcases C2_cases a with rfl | rfl
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨0, rfl⟩

/-- `U = H` on one qubit. -/
abbrev Uh : Op 1 := op1 hadamardMat

lemma onSite_fin_one (A : Matrix (Fin 2) (Fin 2) ℂ) : onSite (0 : Fin 1) A = op1 A := by
  ext x y
  rw [onSite_apply, ite_eq_left fun b hb => absurd (Subsingleton.elim b 0) hb]
  rfl

lemma hadamard_X_hadamard : hadamardMat * pauliXMat * hadamardMatᴴ = pauliZMat := by
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  rw [hadamardMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, hr2] <;> norm_num

lemma hadamard_Z_hadamard : hadamardMat * pauliZMat * hadamardMatᴴ = pauliXMat := by
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  rw [hadamardMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, hr2] <;> norm_num

lemma neighbors_c0 : (clusterGraph C2).neighborFinset c0 = {c1} := by
  ext b
  rw [SimpleGraph.mem_neighborFinset, clusterGraph_adj, lattice_adj_iff, Finset.mem_singleton]
  rcases C2_cases b with rfl | rfl
  · exact iff_of_false (by simp [c0]) c0_ne_c1
  · exact iff_of_true (by simp [c0, c1]) rfl

lemma neighbors_c1 : (clusterGraph C2).neighborFinset c1 = {c0} := by
  ext b
  rw [SimpleGraph.mem_neighborFinset, clusterGraph_adj, lattice_adj_iff, Finset.mem_singleton]
  rcases C2_cases b with rfl | rfl
  · exact iff_of_true (by simp [c0, c1]) rfl
  · exact iff_of_false (by simp [c1]) c0_ne_c1.symm

/-- **The hypotheses of `Theorem1` hold together for `n = 1`**: the wire `0 – 1` with `U = H`,
any measurement pattern (the body is empty) and any outcomes, with `λ_x = λ_z = 0`. -/
theorem hypotheses_one (r : C2 → EuclideanSpace ℝ (Fin 3)) (s : C2 → Fin 2) :
    Uh ∈ Matrix.unitaryGroup (Qubits 1) ℂ ∧
      (∀ a ∈ g1.CM, ‖r a‖ = 1) ∧
      vact (measProj g1.CM r s) (clusterState C2) ≠ 0 ∧
      (∀ i, vact (corrX g1 Uh i) (vact (measProj g1.CM r s) (clusterState C2)) =
        (-1 : ℂ) ^ ((0 : Fin 2) : ℕ) • vact (measProj g1.CM r s) (clusterState C2)) ∧
      (∀ i, vact (corrZ g1 Uh i) (vact (measProj g1.CM r s) (clusterState C2)) =
        (-1 : ℂ) ^ ((0 : Fin 2) : ℕ) • vact (measProj g1.CM r s) (clusterState C2)) := by
  obtain ⟨hK, -, -, -, hnorm, heqs⟩ := (QCertBench.CLUSTER.statement.{0}).2.2.2.1 1 C2
  have hP : measProj g1.CM r s = 1 := by
    rw [measProj, g1_CM]
    simpa using siteProd_one
  have hφ : ∀ a, vact (corrOp (clusterGraph C2) a) (clusterState C2) = clusterState C2 := fun a => by
    rw [heqs a]
    simp [kSign]
  have hHX : Uh * onSite (0 : Fin 1) pauliXMat * Uhᴴ = op1 pauliZMat := by
    rw [onSite_fin_one, ← op1_conjTranspose, ← op1_mul, ← op1_mul, hadamard_X_hadamard]
  have hHZ : Uh * onSite (0 : Fin 1) pauliZMat * Uhᴴ = op1 pauliXMat := by
    rw [onSite_fin_one, ← op1_conjTranspose, ← op1_mul, ← op1_mul, hadamard_Z_hadamard]
  refine ⟨op1_mem_unitaryGroup (by rw [hadamardMat_conjTranspose, hadamardMat_mul_self]),
    fun a ha => by rw [g1_CM] at ha; exact absurd ha (Finset.notMem_empty a), ?_, ?_, ?_⟩
  · rw [hP, vact_one_apply]
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · intro i
    rw [Fin.fin_one_eq_zero i, hP, vact_one_apply, Fin.val_zero, pow_zero, one_smul, corrX, hHX]
    show vact (onSite c0 pauliXMat * onSite c1 pauliZMat) (clusterState C2) = _
    rw [← onSet_singleton c1, ← neighbors_c0, ← hK c0, hφ]
  · intro i
    rw [Fin.fin_one_eq_zero i, hP, vact_one_apply, Fin.val_zero, pow_zero, one_smul, corrZ, hHZ]
    show vact (onSite c0 pauliZMat * onSite c1 pauliXMat) (clusterState C2) = _
    rw [← (onSite_commute c0_ne_c1.symm _ _).eq, ← onSet_singleton c0, ← neighbors_c1, ← hK c1, hφ]

/-- **Theorem 1 on the wire**: the output qubit holds `H U_Σ |ψ_in⟩`, `U_Σ = σ_z^{s_0}`, up to a
nonzero factor that does not depend on the input. -/
theorem wire_output (r : C2 → EuclideanSpace ℝ (Fin 3)) (s : C2 → Fin 2) :
    ∃ μ : ({a // a ∉ g1.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
      ∀ (ψ : State 1) (x : VQubits C2),
        gadgetOut C2 g1 r s ψ x =
          μ (fun a => x a.1) * act (Uh * byproduct g1 s 0 0) ψ (fun i => x (g1.out i)) := by
  obtain ⟨hU, hr, hψ, hx, hz⟩ := hypotheses_one r s
  obtain ⟨μ, hμ, hout, -⟩ := theorem1 1 1 C2 g1 Uh r s 0 0 hU hr hψ hx hz
  exact ⟨μ, hμ, hout⟩

end One

end

end QCertBench.GADGETTHM
