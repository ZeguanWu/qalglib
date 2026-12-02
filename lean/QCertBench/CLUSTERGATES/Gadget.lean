import QCertBench.CLUSTERGATES.Corr

/-!
# CLUSTERGATES: item GADGETTHM's Theorem 1 applied to a gadget

The glue between the correlations (`QCertBench.CLUSTERGATES.Corr`) and item GADGETTHM's Theorem 1, for
any gate cluster (RBB03 §II G 3–7):

* **The correlation operators as Pauli strings** (`corr_eq_vPauli`): if `U σ_p U† = c W_t`, then
  `σ_p^{(C_I,i)} (U σ_p^{(i)} U†)^{(C_O)} = c W_o` for the label `o` with `p` on the input qubit and `t` on
  the outputs.
* **Their eigenvalues from label computations** (`corr_of_labels`): Eq. (82)'s eigenvalue equations,
  from a stabilizer product `L` with `o · K_L = ` measured observables (decidable label checks).
* **Theorem 1 with the byproduct moved past `U`** (`gadget_of_theorem1`): RBB03 Eqs. (128)–(136) move
  `U_Σ` of Eq. (84) past the gate, `U U_Σ = U'_Σ U` up to a phase.
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.GADGETTHM QCertBench.CLUSTER

noncomputable section

/-! ## Signs and powers of `i` -/

lemma I_pow_mod (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

lemma prod_neg_one_pow {V : Type*} (S : Finset V) (s : V → Fin 2) :
    ∏ a ∈ S, (-1 : ℂ) ^ (s a : ℕ) = (-1 : ℂ) ^ ((∑ a ∈ S, s a : Fin 2) : ℕ) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, neg_one_pow_add]

/-- The signs of the outcomes of the observables in `m`: `∏ (−1)^{s_a} = (−1)^{Σ s_a}`. -/
lemma prod_sign {V : Type*} [Fintype V] (m : V → Fin 4) (s : V → Fin 2) :
    (∏ a, if m a = 0 then (1 : ℂ) else (-1 : ℂ) ^ (s a : ℕ)) =
      (-1 : ℂ) ^ ((∑ a ∈ Finset.univ.filter (fun a => m a ≠ 0), s a : Fin 2) : ℕ) := by
  rw [← prod_neg_one_pow, Finset.prod_filter]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases h : m a = 0
  · rw [ite_of_pos h, ite_of_neg (not_not.2 h)]
  · rw [ite_of_neg h, ite_of_pos h]

/-! ## One-qubit operators -/

lemma onSite_fin1 (A : Matrix (Fin 2) (Fin 2) ℂ) : onSite (0 : Fin 1) A = op1 A := by
  ext x y
  rw [onSite_apply, ite_of_pos fun b hb => absurd (Subsingleton.elim b 0) hb]
  rfl

lemma siteProd_fin1 (B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) : siteProd B = op1 (B 0) := by
  ext x y
  rw [siteProd_apply, Fin.prod_univ_one]
  rfl

lemma op1_pauliMat (p : Fin 4) : op1 (pauliMat p) = vPauli fun _ : Fin 1 => p := by
  rw [vPauli, siteProd_fin1]

/-- `U σ_p U† = c σ_q` for a one-qubit gate, in the form `corr_eq_vPauli` uses. -/
lemma conj_op1 (M : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 4) (c : ℂ)
    (h : M * pauliMat p * Mᴴ = c • pauliMat q) :
    op1 M * onSite (0 : Fin 1) (pauliMat p) * (op1 M)ᴴ = c • vPauli fun _ : Fin 1 => q := by
  rw [onSite_fin1, ← op1_conjTranspose, ← op1_mul, ← op1_mul, h, ← op1_smul, op1_pauliMat]

/-! ## The correlation operators -/

section Corr

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- **The correlation operator as a Pauli string**: if `U σ_p U† = c W_t`, then
`σ_p^{(C_I,i)} (U σ_p^{(i)} U†)^{(C_O)} = c W_o`, `o` being `p` on the input qubit `i` and `t` on the
outputs (they are disjoint, so no phase appears). -/
lemma corr_eq_vPauli (g : GateCluster V n) (U : Op n) (i : Fin n) (p : Fin 4) (c : ℂ)
    (t : Fin n → Fin 4) (hU : U * onSite i (pauliMat p) * Uᴴ = c • vPauli t) :
    onSite (g.inp i) (pauliMat p) * place g.out (U * onSite i (pauliMat p) * Uᴴ) =
      c • vPauli (fun a => pauliXor (if a = g.inp i then p else 0) (extendLabel g.out t a)) := by
  rw [hU, place_smul, place_vPauli, onSite_pauliMat, Matrix.mul_smul, vPauli_mul]
  have h0 : ∑ a, (pauliPhase (if a = g.inp i then p else 0) (extendLabel g.out t a) : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = g.inp i
    · subst ha
      rw [ite_of_pos rfl, extendLabel_of_not g.out t fun j h => g.disj i j h.symm]
      generalize p = q
      revert q
      decide
    · rw [ite_of_neg ha]
      generalize extendLabel g.out t a = q
      revert q
      decide
  rw [h0, pow_zero, one_smul]

end Corr

variable {d n : ℕ} {C : Finset (Site d)}

/-- **The eigenvalue of a correlation operator** (RBB03 Eq. (82), as §II G 3–7 derive it): if
`o · K_L = W_m` with `m` a product of measured observables (the label checks `ho`–`hsub`, decidable on
a given cluster), then the operator has the eigenvalue `(−1)^l` on `P^{(C_M)}_{{s}}|φ⟩`, `l` the bit of
`c · i^k · ∏_{a∈S} (−1)^{s_a}`. -/
lemma corr_of_labels (g : GateCluster C n) (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2)
    (mfull : C → Fin 4) (hfull : ∀ a ∈ g.CM, blochOp (r a) = pauliMat (mfull a))
    (U : Op n) (i : Fin n) (p : Fin 4) (c : ℂ) (t : Fin n → Fin 4)
    (hU : U * onSite i (pauliMat p) * Uᴴ = c • vPauli t)
    (o m : C → Fin 4) (L : List C)
    (ho : ∀ a, pauliXor (if a = g.inp i then p else 0) (extendLabel g.out t a) = o a)
    (hoT : ∀ a ∈ g.CM, o a = 0)
    (hm : ∀ a, pauliXor (o a) (stabLabel (clusterGraph C) L a) = m a)
    (hsub : ∀ a, m a ≠ 0 → a ∈ g.CM ∧ m a = mfull a)
    (k : ℕ) (hk : (stabPhase (clusterGraph C) L +
      ∑ a, (pauliPhase (o a) (stabLabel (clusterGraph C) L a) : ℕ)) % 4 = k)
    (S : Finset C) (hS : Finset.univ.filter (fun a => m a ≠ 0) = S)
    (l : Fin 2) (hl : c * Complex.I ^ k * (-1 : ℂ) ^ ((∑ a ∈ S, s a : Fin 2) : ℕ) =
      (-1 : ℂ) ^ (l : ℕ)) :
    vact (onSite (g.inp i) (pauliMat p) * place g.out (U * onSite i (pauliMat p) * Uᴴ))
        (vact (measProj g.CM r s) (clusterState C)) =
      (-1 : ℂ) ^ (l : ℕ) • vact (measProj g.CM r s) (clusterState C) := by
  have hT : ∀ a, m a ≠ 0 → a ∈ g.CM := fun a h => (hsub a h).1
  have hr : ∀ a ∈ g.CM, m a ≠ 0 → blochOp (r a) = pauliMat (m a) := fun a ha h => by
    rw [hfull a ha, (hsub a h).2]
  rw [corr_eq_vPauli g U i p c t hU, funext ho, vact_smul_apply, clusterState,
    corr_eigen (clusterGraph C) g.CM r s o m L hoT hm hT hr, smul_smul, I_pow_mod, hk, prod_sign,
    hS, ← mul_assoc, hl]

/-- **Theorem 1 with the byproduct moved past the gate**: if `U U_Σ = c B` with `c ≠ 0`, Theorem 1's
conclusion holds with `B` in place of `U U_Σ` (RBB03 Eqs. (128)–(136): `U_Σ U = U U'_Σ`). -/
lemma gadget_of_theorem1 (g : GateCluster C n) (U : Op n) (r : C → EuclideanSpace ℝ (Fin 3))
    (s : C → Fin 2) (lx lz : Fin n → Fin 2) (B : Op n) (c : ℂ)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hr : ∀ a ∈ g.CM, ‖r a‖ = 1)
    (hψ : vact (measProj g.CM r s) (clusterState C) ≠ 0)
    (hx : ∀ i, vact (corrX g U i) (vact (measProj g.CM r s) (clusterState C)) =
      (-1 : ℂ) ^ (lx i : ℕ) • vact (measProj g.CM r s) (clusterState C))
    (hz : ∀ i, vact (corrZ g U i) (vact (measProj g.CM r s) (clusterState C)) =
      (-1 : ℂ) ^ (lz i : ℕ) • vact (measProj g.CM r s) (clusterState C))
    (hc : c ≠ 0) (hB : U * byproduct g s lx lz = c • B) :
    ∃ μ : ({a // a ∉ g.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
      (∀ (ψ : State n) (x : VQubits C),
        gadgetOut C g r s ψ x = μ (fun a => x a.1) * act B ψ (fun i => x (g.out i))) ∧
      ∀ ψ : State n, ψ ≠ 0 → gadgetOut C g r s ψ ≠ 0 := by
  obtain ⟨μ, hμ, hout, hne⟩ := theorem1 d n C g U r s lx lz hU hr hψ hx hz
  refine ⟨fun y => μ y * c, fun h => hμ (funext fun y => ?_), fun ψ x => ?_, hne⟩
  · have hy := congrFun h y
    simp only [Pi.zero_apply, mul_eq_zero, hc, or_false] at hy
    exact hy
  · rw [hout, hB, act_smul, _root_.smul_apply, PiLp.smul_apply, smul_eq_mul]
    ring

end

end QCertBench.CLUSTERGATES
