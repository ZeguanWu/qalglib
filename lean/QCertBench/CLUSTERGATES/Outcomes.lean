import QCertBench.CLUSTERGATES.CNOT

/-!
# CLUSTERGATES: all outcomes are equally likely (helpers, not claims)

The helper facts of `ITEM.md` R9, added after the review (its note N2), as the scope answer of
2026-11-12 asked: "Keep `‖P|φ⟩‖² = 2^{−|C_M|}` and 'all outcomes equally likely' as helper lemmas, not
claims." They are not part of `Statement` and RBB03 does not state them for these gadgets.

For Pauli measurements on a graph state with one flipping stabilizer product per measured qubit (the
hypotheses of `measProj_graphState_ne_zero`):
* **every outcome string has the same norm** (`norm_measProj_graphState_eq`): a flipping product is a
  unitary that fixes `|G⟩` up to a phase and conjugates `P_s` into the projector with one bit flipped;
* **`‖P_s|G⟩‖² = 2^{−|T|}`** (`norm_sq_measProj_graphState`): the projectors are Hermitian and
  idempotent, so `∑_s ‖P_s|G⟩‖² = ⟨G|∑_s P_s|G⟩`, and `∑_s P_s` is `2^{|V|−|T|}` times the identity.

`cnot_outcomes`, `hadamard_outcomes` and `phase_outcomes` apply them to the gadgets: `2^{−11}` and
`2^{−3}`.
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.GADGETTHM QCertBench.CLUSTER
open scoped InnerProductSpace

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Pauli strings and the measured projectors -/

/-- A vertex Pauli string preserves norms. -/
lemma norm_vact_vPauli (w : V → Fin 4) (v : VState V) : ‖vact (vPauli w) v‖ = ‖v‖ := by
  have h : ⟪vact (vPauli w) v, vact (vPauli w) v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [inner_vact_of_hermitian (vPauli_conjTranspose w), ← vact_mul_apply, vPauli_mul_self,
      vact_one_apply]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h]

omit [Fintype V] [DecidableEq V] in
lemma blochProj_conjTranspose (r : EuclideanSpace ℝ (Fin 3)) (s : Fin 2) (p : Fin 4)
    (hr : blochOp r = pauliMat p) : (blochProj r s)ᴴ = blochProj r s := by
  rw [blochProj, hr, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    pauliMat_conjTranspose]
  simp

omit [Fintype V] [DecidableEq V] in
lemma blochProj_mul_self (r : EuclideanSpace ℝ (Fin 3)) (s : Fin 2) (p : Fin 4)
    (hr : blochOp r = pauliMat p) : blochProj r s * blochProj r s = blochProj r s := by
  have hB : blochOp r * blochOp r = 1 := by rw [hr, pauliMat_mul_self]
  have h1 := blochProj_mul_blochOp r s hB
  have hσ := neg_one_pow_mul_self s
  have hdef : blochProj r s = (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ (s : ℕ) • blochOp r) := rfl
  calc blochProj r s * blochProj r s
      = blochProj r s * ((1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ (s : ℕ) • blochOp r)) := by rw [← hdef]
    _ = (1 / 2 : ℂ) • (blochProj r s + ((-1 : ℂ) ^ (s : ℕ) * (-1 : ℂ) ^ (s : ℕ)) • blochProj r s) := by
        rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h1, smul_smul]
    _ = blochProj r s := by
        rw [hσ, one_smul, ← two_smul ℂ (blochProj r s), smul_smul]
        norm_num

lemma measProj_conjTranspose (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    (m : V → Fin 4) (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a)) :
    (measProj T r s)ᴴ = measProj T r s := by
  rw [GADGETTHM.measProj, VREG.siteProd_conjTranspose]
  refine siteProd_congr fun a => ?_
  by_cases ha : a ∈ T
  · rw [ite_of_pos ha, blochProj_conjTranspose _ _ _ (hr a ha)]
  · rw [ite_of_neg ha, conjTranspose_one]

lemma measProj_mul_self (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    (m : V → Fin 4) (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a)) :
    measProj T r s * measProj T r s = measProj T r s := by
  rw [GADGETTHM.measProj, siteProd_mul]
  refine siteProd_congr fun a => ?_
  by_cases ha : a ∈ T
  · rw [ite_of_pos ha, blochProj_mul_self _ _ _ (hr a ha)]
  · rw [ite_of_neg ha, Matrix.mul_one]

/-- `‖P_s v‖² = ⟨v, P_s v⟩`. -/
lemma norm_sq_measProj (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    (m : V → Fin 4) (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a)) (v : VState V) :
    ((‖vact (measProj T r s) v‖ : ℝ) : ℂ) ^ 2 = ⟪v, vact (measProj T r s) v⟫_ℂ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vact (measProj T r s) v)
  rw [inner_vact_of_hermitian (measProj_conjTranspose T r s m hr), ← vact_mul_apply,
    measProj_mul_self T r s m hr] at h
  exact h.symm

/-- `∑_s ‖P_s v‖² = 2^{|V|−|T|} ‖v‖²` (the bits off `T` are not read). -/
lemma sum_norm_sq_measProj (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (m : V → Fin 4)
    (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a)) (v : VState V) :
    ∑ s : V → Fin 2, ‖vact (measProj T r s) v‖ ^ 2 =
      (∏ a : V, if a ∈ T then (1 : ℝ) else 2) * ‖v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [norm_sq_measProj T r _ m hr v]
  have hv := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [← inner_sum, ← vact_sum_apply, sum_measProj, vact_smul_apply, vact_one_apply, inner_smul_right,
    hv]
  have hp : (∏ a : V, if a ∈ T then (1 : ℂ) else 2) =
      ∏ a : V, (((if a ∈ T then (1 : ℝ) else 2 : ℝ)) : ℂ) :=
    Finset.prod_congr rfl fun a _ => by split_ifs <;> simp
  rw [hp]
  rfl

/-! ## The graph state -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Flipping one outcome keeps the norm. -/
lemma norm_measProj_flip (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (m : V → Fin 4)
    (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a))
    (hflip : ∀ k ∈ T, ∃ L : List V, Anticommuting (stabLabel G L k) (m k) ∧
      ∀ j ∈ T, j ≠ k → ¬ Anticommuting (stabLabel G L j) (m j))
    (t : V → Fin 2) (k : V) (hk : k ∈ T) :
    ‖vact (measProj T r (Function.update t k (t k + 1))) (graphState G)‖ =
      ‖vact (measProj T r t) (graphState G)‖ := by
  obtain ⟨L, hak, hcom⟩ := hflip k hk
  have hW := stab_graphState G L
  have hc : Complex.I ^ stabPhase G L ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hWG : vact (vPauli (stabLabel G L)) (graphState G) =
      (Complex.I ^ stabPhase G L)⁻¹ • graphState G := by
    calc vact (vPauli (stabLabel G L)) (graphState G)
        = (Complex.I ^ stabPhase G L)⁻¹ • (Complex.I ^ stabPhase G L •
            vact (vPauli (stabLabel G L)) (graphState G)) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = _ := by rw [hW]
  rw [← vPauli_measProj_conj T r t m (stabLabel G L) hr k hk hak hcom, vact_mul_apply, vact_mul_apply,
    hWG, map_smul, map_smul, norm_smul, norm_vact_vPauli, norm_inv, norm_pow, Complex.norm_I, one_pow,
    inv_one, one_mul]

/-- **All outcomes are equally likely**: for Pauli measurements on a graph state with one flipping
stabilizer product per measured qubit, `‖P_t|G⟩‖ = ‖P_s|G⟩‖` for all outcome strings. -/
theorem norm_measProj_graphState_eq (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3))
    (m : V → Fin 4) (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a))
    (hflip : ∀ k ∈ T, ∃ L : List V, Anticommuting (stabLabel G L k) (m k) ∧
      ∀ j ∈ T, j ≠ k → ¬ Anticommuting (stabLabel G L j) (m j))
    (s t : V → Fin 2) :
    ‖vact (measProj T r t) (graphState G)‖ = ‖vact (measProj T r s) (graphState G)‖ := by
  have hall : ∀ n : ℕ, ∀ t : V → Fin 2, (T.filter fun a => t a ≠ s a).card = n →
      ‖vact (measProj T r t) (graphState G)‖ = ‖vact (measProj T r s) (graphState G)‖ := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have heq : measProj T r t = measProj T r s := by
        rw [GADGETTHM.measProj, GADGETTHM.measProj]
        refine siteProd_congr fun a => ?_
        by_cases ha : a ∈ T
        · have hts : t a = s a := by
            by_contra hne
            have hmem : a ∈ T.filter fun a => t a ≠ s a := Finset.mem_filter.2 ⟨ha, hne⟩
            rw [Finset.card_eq_zero.1 ht] at hmem
            exact Finset.notMem_empty a hmem
          rw [ite_of_pos ha, ite_of_pos ha, hts]
        · rw [ite_of_neg ha, ite_of_neg ha]
      rw [heq]
    | succ n ih =>
      intro t ht
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (by rw [ht]; exact Nat.succ_pos n)
      obtain ⟨hkT, hkne⟩ := Finset.mem_filter.1 hk
      set t' := Function.update t k (t k + 1) with ht'
      have hk' : t' k = s k := by
        rw [ht', Function.update_self]
        generalize t k = u at hkne ⊢
        generalize s k = v at hkne ⊢
        revert u v
        decide
      have hfilter : (T.filter fun a => t' a ≠ s a) = (T.filter fun a => t a ≠ s a).erase k := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hak : a = k
        · subst hak
          simp [hk']
        · simp [ht', hak]
      have h' := ih t' (by rw [hfilter, Finset.card_erase_of_mem hk, ht, Nat.add_sub_cancel])
      have ht'' : Function.update t' k (t' k + 1) = t := by
        funext a
        by_cases hak : a = k
        · subst hak
          rw [Function.update_self, ht', Function.update_self]
          generalize t a = u
          revert u
          decide
        · rw [Function.update_of_ne hak, ht', Function.update_of_ne hak]
      rw [← h', ← norm_measProj_flip G T r m hr hflip t' k hkT, ht'']
  exact hall _ t rfl

/-- **`‖P_s|G⟩‖² = 2^{−|T|}`** for every outcome string, under the same hypotheses. -/
theorem norm_sq_measProj_graphState (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3))
    (m : V → Fin 4) (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a))
    (hflip : ∀ k ∈ T, ∃ L : List V, Anticommuting (stabLabel G L k) (m k) ∧
      ∀ j ∈ T, j ≠ k → ¬ Anticommuting (stabLabel G L j) (m j))
    (s : V → Fin 2) :
    ‖vact (measProj T r s) (graphState G)‖ ^ 2 = (1 / 2 : ℝ) ^ T.card := by
  have hsum := sum_norm_sq_measProj T r m hr (graphState G)
  rw [norm_graphState, one_pow, mul_one] at hsum
  simp only [norm_measProj_graphState_eq G T r m hr hflip s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const] at hsum
  have hT : (Finset.univ.filter fun a : V => a ∈ T).card = T.card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard : T.card + (Finset.univ.filter fun a : V => a ∉ T).card = Fintype.card V := by
    rw [← hT, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (fun a => a ∈ T)
  rw [← hcard, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have h2a : (2 : ℝ) ^ T.card ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2b : (2 : ℝ) ^ (Finset.univ.filter fun a : V => ¬ a ∈ T).card ≠ 0 :=
    pow_ne_zero _ two_ne_zero
  have hx : (2 : ℝ) ^ T.card * ‖vact (measProj T r s) (graphState G)‖ ^ 2 = 1 := by
    have := hsum
    rw [mul_comm ((2 : ℝ) ^ T.card), mul_assoc] at this
    exact mul_left_cancel₀ h2b (this.trans (mul_one _).symm)
  rw [_root_.one_div_pow, eq_div_iff h2a, mul_comm]
  exact hx

/-! ## The gadgets -/

/-- Procedure 1: every outcome of the eleven measured qubits has `‖P|φ⟩‖² = 2^{−11}`. -/
theorem cnot_outcomes (s : cnot15 → Fin 2) :
    ‖vact (measProj gCNOT.CM rCNOT s) (clusterState cnot15)‖ ^ 2 = (1 / 2 : ℝ) ^ gCNOT.CM.card :=
  norm_sq_measProj_graphState (clusterGraph cnot15) gCNOT.CM rCNOT mC (fun a _ => blochOp_rC a)
    flipC s

/-- Procedure 3 for `H`: every outcome of qubits `2, 3, 4` has `‖P|φ⟩‖² = 2^{−3}`. -/
theorem hadamard_outcomes (s : chain5 → Fin 2) :
    ‖vact (measProj gChain.CM rH s) (clusterState chain5)‖ ^ 2 = (1 / 2 : ℝ) ^ gChain.CM.card :=
  norm_sq_measProj_graphState (clusterGraph chain5) gChain.CM rH mH (fun a _ => blochOp_rH a)
    flipH s

/-- Procedure 3 for `U_z[π/2]`: every outcome of qubits `2, 3, 4` has `‖P|φ⟩‖² = 2^{−3}`. -/
theorem phase_outcomes (s : chain5 → Fin 2) :
    ‖vact (measProj gChain.CM rS s) (clusterState chain5)‖ ^ 2 = (1 / 2 : ℝ) ^ gChain.CM.card :=
  norm_sq_measProj_graphState (clusterGraph chain5) gChain.CM rS mS (fun a _ => blochOp_rS a)
    flipS s

end

end QCertBench.CLUSTERGATES
