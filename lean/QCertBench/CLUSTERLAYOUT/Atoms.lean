import QCertBench.CLUSTERLAYOUT.Lift
import QCertBench.GADGETTHM.Sanity
import QCertBench.CLUSTERGATES.Statement
import QCertBench.CLUSTER2DUNIV.Statement
import QCertBench.JGADGET.Identities

/-!
# CLUSTERLAYOUT: the atomic gadgets as steps

The gadgets the layout is built from, each realizing one step of item CLUSTER2DUNIV's `stepsOp`,
`U_Σ · U_{g'}` with `g'` the gate adapted to the byproduct `b` before it (only rotations are adapted):

* `had_atom`: item GADGETTHM's two-qubit wire (`C2`, `g1`), `H σ_z^{s_0} = σ_x^{s_0} H`;
* `rot_atom`: item CLUSTERGATES's rotation 5-chain with the adapted angles of RBB03 Eq. (78);
* `cnot_atom`: item CLUSTERGATES's 15-qubit CNOT, control on its first logical wire;
* `cnotRev_atom`: the same cluster with its two logical wires listed the other way round
  (`swapGC`), which realizes the CNOT with its control on the second logical wire.

The byproducts are explicit functions of the gadget's own outcomes (`hadB`, `rotB`, `cnotB`). Items
CLUSTERGATES and CLUSTER2DUNIV are not yet accepted: their gadgets enter as the hypotheses
`RotationGadget` and `CNOTGadget` (reading choice R7).
-/

namespace QCertBench.CLUSTERLAYOUT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PAULI QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.CLUSTER2DUNIV

noncomputable section

/-! ## One and two logical qubits -/

lemma embed_site_zero (U : Op 1) : embed (site (0 : Fin 1)) U = U := by
  have : site (0 : Fin 1) = Function.Embedding.refl (Fin 1) := by
    ext i
    exact congrArg Fin.val (Subsingleton.elim (0 : Fin 1) i)
  rw [this, embed_refl]

lemma embed_sitePair_zero_one (h : (0 : Fin 2) ≠ 1) (U : Op 2) :
    embed (sitePair 0 1 h) U = U := by
  have : sitePair 0 1 h = Function.Embedding.refl (Fin 2) := by
    ext i
    fin_cases i <;> rfl
  rw [this, embed_refl]

lemma siteProd_fin_one (B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) : siteProd B = op1 (B 0) := by
  ext x y
  simp [siteProd, op1]

lemma byp_fin_one (b : Byp 1) :
    byp b = op1 (pauliXMat ^ (b.1 0 : ℕ) * pauliZMat ^ (b.2 0 : ℕ)) :=
  siteProd_fin_one _

@[simp] lemma adapt_had {n : ℕ} (i : Fin n) (b : Byp n) : adapt (.had i) b = .had i :=
  rfl

@[simp] lemma adapt_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) (b : Byp n) :
    adapt (.cnot c t h) b = .cnot c t h :=
  rfl

/-- `H σ_z^a = σ_x^a H`. -/
lemma had_pow_z (a : Fin 2) :
    hadamardMat * pauliZMat ^ (a : ℕ) = pauliXMat ^ (a : ℕ) * hadamardMat := by
  fin_cases a
  · simp
  · simp only [pow_one]
    rw [← JGADGET.hadamard_pauliZ_hadamard, Matrix.mul_assoc (hadamardMat * pauliZMat),
      CIRCUIT.hadamardMat_mul_self, Matrix.mul_one]

/-! ## The two-qubit wire: `H` -/

/-- The byproduct of the two-qubit wire: `σ_x^{s_0}`. -/
def hadB (s : C2 → Fin 2) : Byp 1 :=
  (fun _ => s c0, 0)

/-- **The two-qubit wire realizes `σ_x^{s_0} H`** (item GADGETTHM's `wire_output`), for every
pattern and every adaptation. -/
theorem had_atom (r : C2 → EuclideanSpace ℝ (Fin 3)) (s : C2 → Fin 2) (b : Byp 1) :
    Realizes C2 g1 r s (byp (hadB s) * symOp (adapt (.had 0) b)) := by
  obtain ⟨μ, hμ, h⟩ := wire_output r s
  have hU : Uh * byproduct g1 s 0 0 = byp (hadB s) * symOp (adapt (.had 0) b) := by
    rw [byp_fin_one, adapt_had, symOp, embed_site_zero, byproduct, siteProd_fin_one, ← op1_mul,
      ← op1_mul]
    simp only [hadB, Pi.zero_apply, add_zero, Fin.val_zero, pow_zero, Matrix.mul_one]
    rw [had_pow_z]
    rfl
  exact ⟨μ, hμ, fun ψ x => by rw [← hU]; exact h ψ x⟩

/-! ## The rotation -/

/-- The byproduct of the rotation gadget: `σ_x^{s_2+s_4} σ_z^{s_1+s_3}` (RBB03 Eq. (30)). -/
def rotB (s : chain5 → Fin 2) : Byp 1 :=
  (fun _ => s (chainQ 1) + s (chainQ 3), fun _ => s (chainQ 0) + s (chainQ 2))

/-- The adapted angles of a rotation after the byproduct `b` (RBB03 Eq. (78)). -/
def rotDir (ξ η ζ : ℝ) (b : Byp 1) (s : chain5 → Fin 2) : chain5 → EuclideanSpace ℝ (Fin 3) :=
  rRot ((-1) ^ (b.2 0 : ℕ) * ξ) ((-1) ^ (b.1 0 : ℕ) * η) ((-1) ^ (b.2 0 : ℕ) * ζ) s

/-- **The rotation gadget realizes the adapted rotation** with its byproduct. -/
theorem rot_atom (hR : RotationGadget) (ξ η ζ : ℝ) (b : Byp 1) (s : chain5 → Fin 2) :
    Realizes chain5 gChain (rotDir ξ η ζ b s) s
      (byp (rotB s) * symOp (adapt (.rot 0 ξ η ζ) b)) := by
  obtain ⟨μ, hμ, h, -⟩ := hR ((-1) ^ (b.2 0 : ℕ) * ξ) ((-1) ^ (b.1 0 : ℕ) * η)
    ((-1) ^ (b.2 0 : ℕ) * ζ) s
  have hU : byprodRot s * op1 (uRot ((-1) ^ (b.2 0 : ℕ) * ξ) ((-1) ^ (b.1 0 : ℕ) * η)
      ((-1) ^ (b.2 0 : ℕ) * ζ)) = byp (rotB s) * symOp (adapt (.rot 0 ξ η ζ) b) := by
    rw [byp_fin_one, adapt, symOp, embed_site_zero]
    rfl
  exact ⟨μ, hμ, fun ψ x => by rw [← hU]; exact h ψ x⟩

/-! ## The CNOT -/

/-- The byproduct of the CNOT gadget (RBB03 Eq. (24)). -/
def cnotB (s : cnot15 → Fin 2) : Byp 2 :=
  (![sq s 2 + sq s 3 + sq s 5 + sq s 6, sq s 2 + sq s 3 + sq s 8 + sq s 10 + sq s 12 + sq s 14],
    ![sq s 1 + sq s 3 + sq s 4 + sq s 5 + sq s 8 + sq s 9 + sq s 11 + 1, sq s 9 + sq s 11 + sq s 13])

lemma zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 := by decide

/-- **The CNOT gadget realizes CNOT** (control on the first logical wire) with its byproduct. -/
theorem cnot_atom (hC : CNOTGadget) (s : cnot15 → Fin 2) (b : Byp 2) :
    Realizes cnot15 gCNOT rCNOT s
      (byp (cnotB s) * symOp (adapt (.cnot 0 1 zero_ne_one_fin2) b)) := by
  obtain ⟨μ, hμ, h, -⟩ := hC s
  have hU : byprodCNOT s * Gate.mat Gate.CNOT =
      byp (cnotB s) * symOp (adapt (.cnot 0 1 zero_ne_one_fin2) b) := by
    rw [adapt_cnot, symOp, embed_sitePair_zero_one]
    rfl
  exact ⟨μ, hμ, fun ψ x => by rw [← hU]; exact h ψ x⟩

/-! ## Listing the two logical wires the other way round -/

/-- A gate cluster on two logical qubits with them listed the other way round. -/
def swapGC {V : Type*} (g : GateCluster V 2) : GateCluster V 2 :=
  ⟨(Equiv.swap (0 : Fin 2) 1).toEmbedding.trans g.inp,
    (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans g.out, fun _ _ h => g.disj _ _ h⟩

lemma swapGC_CI {V : Type*} [Fintype V] [DecidableEq V] (g : GateCluster V 2) :
    (swapGC g).CI = g.CI := by
  ext a
  simp only [GateCluster.CI, Finset.mem_map, Finset.mem_univ, true_and, swapGC,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Equiv.swap 0 1 i, by rw [Equiv.swap_apply_self]⟩

lemma swapGC_CO {V : Type*} [Fintype V] [DecidableEq V] (g : GateCluster V 2) :
    (swapGC g).CO = g.CO := by
  ext a
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, swapGC,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Equiv.swap 0 1 i, by rw [Equiv.swap_apply_self]⟩

lemma swapGC_CM {V : Type*} [Fintype V] [DecidableEq V] (g : GateCluster V 2) :
    (swapGC g).CM = g.CM := by
  rw [GateCluster.CM, GateCluster.CM, swapGC_CI, swapGC_CO]

lemma act_swapMat_apply (ψ : State 2) (x : Qubits 2) : act swapMat ψ x = ψ (swapLabel x) := by
  rw [act_apply, Finset.sum_eq_single (swapLabel x)]
  · rw [swapMat_apply, swapLabel_swapLabel, ite_eq_left rfl, one_mul]
  · intro y _ hy
    rw [swapMat_apply, ite_eq_right (fun h => hy (by rw [h, swapLabel_swapLabel])), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma swapLabel_comp {V : Type*} (x : V → Fin 2) (f : Fin 2 → V) :
    swapLabel (fun i => x (f i)) = fun i => x (f (Equiv.swap 0 1 i)) := by
  funext i
  fin_cases i <;> rfl

lemma readIn_swapGC {d : ℕ} {C : Finset (Site d)} (g : GateCluster C 2) (ψ : State 2) :
    readIn (swapGC g) ψ = readIn g (act swapMat ψ) := by
  ext x
  simp only [readIn, PiLp.toLp_apply, act_swapMat_apply, swapLabel_comp]
  rfl

/-- **Listing the two logical wires the other way round** conjugates the realized gate by SWAP. -/
theorem realizes_swapGC {d : ℕ} {C : Finset (Site d)} {g : GateCluster C 2}
    {r : C → EuclideanSpace ℝ (Fin 3)} {s : C → Fin 2} {U : Op 2} (h : Realizes C g r s U) :
    Realizes C (swapGC g) r s (swapMat * U * swapMat) := by
  obtain ⟨μ, hμ, hout⟩ := h
  have hco : ∀ a, a ∉ (swapGC g).CO ↔ a ∉ g.CO := fun a => by rw [swapGC_CO]
  refine ⟨fun y => μ fun a => y ⟨a.1, (hco a.1).2 a.2⟩, ?_, fun ψ x => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hμ
    exact Function.ne_iff.2 ⟨fun a => y₀ ⟨a.1, (hco a.1).1 a.2⟩, by simpa using hy₀⟩
  · have hg : gadgetOut C (swapGC g) r s ψ = gadgetOut C g r s (act swapMat ψ) := by
      rw [gadgetOut, gadgetOut, swapGC_CI, swapGC_CM, readIn_swapGC]
    rw [hg, hout, act_mul, act_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      act_swapMat_apply, swapLabel_comp]
    have hx : (fun i => x ((swapGC g).out (Equiv.swap 0 1 i))) = fun i => x (g.out i) := by
      funext i
      simp [swapGC]
    rw [hx]

lemma swap_conj_apply (A : Op 2) (x y : Qubits 2) :
    (swapMat * A * swapMat) x y = A (swapLabel x) (swapLabel y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapLabel y)]
  · rw [swapMat_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (swapLabel x)]
    · rw [swapMat_apply, swapLabel_swapLabel, ite_eq_left rfl, one_mul]
    · intro w _ hw
      rw [swapMat_apply, ite_eq_right (fun h => hw (by rw [h, swapLabel_swapLabel])), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [swapMat_apply, ite_eq_right hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The exponents with the two qubits exchanged. -/
def swapB (b : Byp 2) : Byp 2 :=
  (fun i => b.1 (Equiv.swap 0 1 i), fun i => b.2 (Equiv.swap 0 1 i))

lemma swap_byp (b : Byp 2) : swapMat * byp b * swapMat = byp (swapB b) := by
  ext x y
  rw [swap_conj_apply]
  simp only [byp, siteProd, Matrix.of_apply, Fin.prod_univ_two, swapB, swapLabel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

lemma one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

lemma swap_cnot :
    swapMat * symOp (.cnot 0 1 zero_ne_one_fin2) * swapMat = symOp (.cnot 1 0 one_ne_zero_fin2) := by
  ext x y
  have hag : Agree (sitePair 1 0 one_ne_zero_fin2) x y := by
    intro j hj
    fin_cases j
    · exact absurd rfl (hj 1)
    · exact absurd rfl (hj 0)
  rw [swap_conj_apply, symOp, symOp, embed_sitePair_zero_one, embed_apply, ite_eq_left hag]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- **The CNOT gadget with its logical wires listed the other way round realizes CNOT with its
control on the second logical wire.** -/
theorem cnotRev_atom (hC : CNOTGadget) (s : cnot15 → Fin 2) (b : Byp 2) :
    Realizes cnot15 (swapGC gCNOT) rCNOT s
      (byp (swapB (cnotB s)) * symOp (adapt (.cnot 1 0 one_ne_zero_fin2) b)) := by
  have h := realizes_swapGC (cnot_atom hC s b)
  have hU : swapMat * (byp (cnotB s) * symOp (adapt (.cnot 0 1 zero_ne_one_fin2) b)) * swapMat =
      byp (swapB (cnotB s)) * symOp (adapt (.cnot 1 0 one_ne_zero_fin2) b) := by
    rw [adapt_cnot, adapt_cnot, ← swap_byp, ← swap_cnot]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc swapMat swapMat, swapMat_mul_self, Matrix.one_mul]
  rwa [hU] at h

end

end QCertBench.CLUSTERLAYOUT
