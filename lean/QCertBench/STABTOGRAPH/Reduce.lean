import QCertBench.STABTOGRAPH.Labels
import QCertBench.GRAPHSTATE.Stabilizer
import QCertBench.GRAPHBASIS.Basis
import QCertBench.LOCALCOMP.Rule

/-!
# STABTOGRAPH: from the binary picture to states (proof)

`Theorem1`, `GraphBasisStates` and `Proposition4`. For a stabilizer state `ψ` with generators
`M_i = i^{k_i} σ_{s_i}` (PAULI's `mem_pauliGroup_iff`):

1. The generator matrix `S = [Z; X]` of the `M_i` (columns indexed by the vertices through `e`) has
   `SᵀPS = 0` because the `M_i` commute (PAULI's `pauliString_commute_iff`: the number of
   anticommuting sites is even), and full rank because the `M_i` are independent: a non-trivial
   vanishing sum of columns makes a product of the other generators equal to `M_{i_0}` (both fix
   `ψ`, so the phases agree).
2. `Binary.lean` gives `K`, `δ` and a graph `G` with `QSR = [θ_G; I]`, `R = X'⁻¹`.
3. For each vertex `w`, the product `h_w` of the generators in column `w` of `R` fixes `ψ` and has
   the bits of column `w` of `SR`; the tensor product `U` of the gates of `Labels.lean` maps it to
   `c_w K_w` (`Labels.gate_conj`, `gate_label`), so `K_w Uψ = c_w⁻¹ Uψ`.
4. GRAPHBASIS's joint eigenvectors: `Uψ = c σ_z^W |G⟩` with `|c| = 1`. Hence
   `ψ = c U† σ_z^W |G⟩`, a tensor product of one-qubit Clifford matrices applied to `|G⟩`.

VDD04 Eq. (1) is not used (issue GS-4).
-/

namespace QCertBench.STABTOGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.LOCALCOMP

noncomputable section

universe u

variable {n : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-! ## The generator matrix of a set of Pauli strings -/

/-- `Z`: entry `(v, w)` is the `σ_z` bit of generator `e w` at the vertex `v` (wire `e v`). -/
def zMat (e : V ≃ Fin n) (s : Fin n → PauliIndex n) : Matrix V V (ZMod 2) :=
  Matrix.of fun v w => zBit (s (e w) (e v))

/-- `X`: entry `(v, w)` is the `σ_x` bit of generator `e w` at the vertex `v`. -/
def xMat (e : V ≃ Fin n) (s : Fin n → PauliIndex n) : Matrix V V (ZMod 2) :=
  Matrix.of fun v w => xBit (s (e w) (e v))

omit [DecidableEq V] in
/-- **Commuting generators give `SᵀPS = 0`** (VDD04 p. 2). -/
lemma iso_of_commute (e : V ≃ Fin n) (s : Fin n → PauliIndex n)
    (hc : ∀ i j, Commute (pauliString (s i)) (pauliString (s j))) :
    Matrix.transpose (xMat e s) * zMat e s + Matrix.transpose (zMat e s) * xMat e s = 0 := by
  ext w w'
  have heven := (pauliString_commute_iff _ _).1 (hc (e w) (e w'))
  have h0 := (ZMod.natCast_eq_zero_iff_even).2 heven
  rw [anticommCount, Finset.card_filter, Nat.cast_sum] at h0
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, zMat, xMat, of_apply,
    Matrix.zero_apply, ← Finset.sum_add_distrib]
  rw [← h0]
  refine (Equiv.sum_comp e (fun j => xBit (s (e w) j) * zBit (s (e w') j) +
    zBit (s (e w) j) * xBit (s (e w') j))).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, anticomm_bits]
  ring

omit [DecidableEq V] in
lemma sum_mul_eq_filter (f d : V → ZMod 2) :
    ∑ w, f w * d w = ∑ w ∈ Finset.univ.filter (fun w => d w = 1), f w := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases zmod2_cases (d w) with h | h <;> simp [h]

/-- A vanishing combination: the columns other than `w₀` sum to column `w₀` (over `ℤ₂`). -/
lemma sum_erase_eq (A : Matrix V V (ZMod 2)) (d : V → ZMod 2) (hA : A *ᵥ d = 0) {w0 : V}
    (hw0 : d w0 = 1) (v : V) :
    ∑ w ∈ (Finset.univ.filter fun w => d w = 1).erase w0, A v w = A v w0 := by
  have h := congrFun hA v
  simp only [mulVec, dotProduct, Pi.zero_apply] at h
  rw [sum_mul_eq_filter (fun w => A v w) d,
    ← Finset.add_sum_erase _ _ (show w0 ∈ Finset.univ.filter fun w => d w = 1 from
      Finset.mem_filter.2 ⟨Finset.mem_univ w0, hw0⟩)] at h
  exact (zmod2_eq_of_add_eq_zero h).symm

lemma act_smul_apply (c : ℂ) (A : Op n) (ψ : State n) : act (c • A) ψ = c • act A ψ := by
  rw [act_smul, _root_.smul_apply]

/-- **Independent generators give a full-rank `S`** (VDD04 p. 2, "a full rank `2n × n`-matrix"). -/
theorem rank_of_independent (e : V ≃ Fin n) (M : Fin n → UOp n) (k : Fin n → ℕ)
    (s : Fin n → PauliIndex n) (hM : ∀ i, (M i : Op n) = Complex.I ^ k i • pauliString (s i))
    (hind : IsIndependent M) {ψ : State n} (hψ : ψ ≠ 0) (hfix : ∀ i, act (M i : Op n) ψ = ψ) :
    Function.Injective (fromRows (zMat e s) (xMat e s)).mulVec := by
  classical
  have hker : ∀ d : V → ZMod 2, zMat e s *ᵥ d = 0 → xMat e s *ᵥ d = 0 → d = 0 := by
    intro d hz hx
    by_contra hd
    obtain ⟨w0, hw0⟩ := Function.ne_iff.1 hd
    have hw1 : d w0 = 1 := (zmod2_cases (d w0)).resolve_left hw0
    obtain ⟨h, hmem, m, hm⟩ :=
      prod_gens M k s hM (((Finset.univ.filter fun w => d w = 1).erase w0).map e.toEmbedding)
    have hlab : sumLabel s (((Finset.univ.filter fun w => d w = 1).erase w0).map e.toEmbedding) =
        s (e w0) := by
      funext j
      have hz' := sum_erase_eq _ d hz hw1 (e.symm j)
      have hx' := sum_erase_eq _ d hx hw1 (e.symm j)
      simp only [zMat, xMat, of_apply, Equiv.apply_symm_apply] at hz' hx'
      rw [sumLabel, Finset.sum_map, Finset.sum_map]
      simp only [Equiv.coe_toEmbedding]
      rw [hz', hx', lab_bits]
    have hsub : Subgroup.closure (M '' ((((Finset.univ.filter fun w => d w = 1).erase w0).map
        e.toEmbedding : Finset (Fin n)) : Set (Fin n))) ≤
        Subgroup.closure (M '' {i | i ≠ e w0}) := by
      refine Subgroup.closure_mono (Set.image_mono fun i hi => ?_)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hi)
      exact fun h' => (Finset.mem_erase.1 hw).1 (e.injective h')
    have hstab : Subgroup.closure (M '' ((((Finset.univ.filter fun w => d w = 1).erase w0).map
        e.toEmbedding : Finset (Fin n)) : Set (Fin n))) ≤ stabGroup ψ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, _, rfl⟩
      exact hfix i
    have hfixh : act (h : Op n) ψ = ψ := hstab hmem
    rw [hm, hlab, act_smul_apply] at hfixh
    have hfix0 := hfix (e w0)
    rw [hM, act_smul_apply] at hfix0
    have hne : act (pauliString (s (e w0))) ψ ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hfix0
      exact hψ hfix0.symm
    have hpow : Complex.I ^ m = Complex.I ^ k (e w0) :=
      smul_left_injective ℂ hne (hfixh.trans hfix0.symm)
    have heq : h = M (e w0) := uOp_ext (by rw [hm, hlab, hM, hpow])
    exact hind (e w0) (heq ▸ hsub hmem)
  intro c c' hcc
  have hz : zMat e s *ᵥ (c - c') = 0 := by
    have h1 : zMat e s *ᵥ c = zMat e s *ᵥ c' :=
      funext fun v => by simpa [fromRows_mulVec] using congrFun hcc (Sum.inl v)
    rw [mulVec_sub, h1, sub_self]
  have hx : xMat e s *ᵥ (c - c') = 0 := by
    have h1 : xMat e s *ᵥ c = xMat e s *ᵥ c' :=
      funext fun v => by simpa [fromRows_mulVec] using congrFun hcc (Sum.inr v)
    rw [mulVec_sub, h1, sub_self]
  exact sub_eq_zero.1 (hker _ hz hx)

/-! ## The graph and the correlation operators -/

omit [Fintype V] in
lemma lab_corr (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    lab (G.adjMatrix (ZMod 2) v w) ((1 : Matrix V V (ZMod 2)) v w) = corrLabel G w v := by
  rw [SimpleGraph.adjMatrix_apply, corrLabel]
  by_cases hvw : v = w
  · subst hvw
    rw [one_apply_eq, ite_eq_right (G.irrefl (v := v)), ite_eq_left rfl]
    decide
  · rw [one_apply_ne hvw, ite_eq_right hvw]
    by_cases hadj : G.Adj v w
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
      decide
    · rw [ite_eq_right hadj, ite_eq_right fun h => hadj h.symm]
      decide

/-- **Absorbing a phase** into one factor of a tensor product. -/
lemma absorb_phase (v0 : V) (B : V → Matrix (Fin 2) (Fin 2) ℂ) (hB : ∀ v, C1 (B v)) {c : ℂ}
    (hc : ‖c‖ = 1) :
    ∃ B' : V → Matrix (Fin 2) (Fin 2) ℂ, (∀ v, C1 (B' v)) ∧ siteProd B' = c • siteProd B := by
  refine ⟨fun v => (if v = v0 then c else 1) • B v, fun v => ?_, ?_⟩
  · by_cases hv : v = v0
    · simp only [hv, ↓reduceIte]
      exact (hB v0).smul hc
    · simp only [hv, ↓reduceIte, one_smul]
      exact hB v
  · rw [siteProd_smul_factor', Finset.prod_ite_eq' Finset.univ v0, ite_eq_left (Finset.mem_univ v0)]

/-! ## VDD04 Theorem 1 -/

/-- **VDD04 Theorem 1, with the phase**: `ψ = c (⊗_v B_v)|G⟩` with `|c| = 1` and one-qubit
Clifford matrices `B_v`. -/
theorem theorem1_core {ψ : State n} (hψ : ‖ψ‖ = 1) (hst : IsStabilizerState ψ) (e : V ≃ Fin n) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (B : V → Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
      (∀ v, C1 (B v)) ∧ ‖c‖ = 1 ∧ ψ = c • relabel e (vact (siteProd B) (graphState G)) := by
  classical
  obtain ⟨M, hMp, hMc, hind, hfix⟩ := hst
  have hψ0 : ψ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hψ
    exact zero_ne_one hψ
  choose k s hM using fun i => (mem_pauliGroup_iff (M i)).1 (hMp i)
  have hcomm : ∀ i j, Commute (pauliString (s i)) (pauliString (s j)) := by
    intro i j
    have h := congrArg (fun U : UOp n => (U : Op n)) (hMc i j)
    simp only [Submonoid.coe_mul, hM, smul_mul_smul_comm] at h
    rw [mul_comm (Complex.I ^ ((k j : Fin 4) : ℕ))] at h
    exact smul_right_injective _ (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      (pow_ne_zero _ Complex.I_ne_zero)) h
  have hiso := iso_of_commute e s hcomm
  have hrank := rank_of_independent e M (fun i => ((k i : Fin 4) : ℕ)) s hM hind hψ0 hfix
  obtain ⟨K, δ, G, hG, hX, hθ⟩ := binary_core hiso hrank
  set X' := diagonal (qc K) * zMat e s + diagonal (qd K) * xMat e s with hX'
  set R := X'⁻¹ with hR
  have hR1 : X' * R = 1 := Matrix.mul_nonsing_inv X' ((Matrix.isUnit_iff_isUnit_det X').1 hX)
  have hZR : ∀ v w, qa K δ v * (zMat e s * R) v w + qb K δ v * (xMat e s * R) v w =
      G.adjMatrix (ZMod 2) v w := by
    intro v w
    rw [← hθ]
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.add_apply, diagonal_mul]
  have hXR : ∀ v w, qc K v * (zMat e s * R) v w + qd K v * (xMat e s * R) v w =
      (1 : Matrix V V (ZMod 2)) v w := by
    intro v w
    rw [← hR1, hX']
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.add_apply, diagonal_mul]
  -- the local gates and the unitary `U` on the wires
  let B : V → Matrix (Fin 2) (Fin 2) ℂ := fun v => gate (decide (v ∉ K)) (δ v)
  have hBu : siteProd B ∈ unitaryGroup (VQubits V) ℂ :=
    siteProd_mem_unitaryGroup fun v => gate_mul_conjTranspose _ _
  have hUU : (relabelOp e (siteProd B))ᴴ * relabelOp e (siteProd B) = 1 := by
    rw [← relabelOp_conjTranspose, ← relabelOp_mul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hBu, relabelOp_one]
  -- the state on the vertex register
  let φ : VState V := vact (siteProd B) (relabel e.symm ψ)
  have hφU : relabel e φ = act (relabelOp e (siteProd B)) ψ := by
    rw [relabel_vact_fin, relabel_relabel_symm]
  have hφn : ‖φ‖ = 1 := by
    rw [norm_vact_of_mem hBu, LinearIsometryEquiv.norm_map, hψ]
  have hφ0 : φ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hφn
    exact zero_ne_one hφn
  -- each `K_w` has `φ` as an eigenvector
  have heig : ∀ w : V, ∃ cw : ℂ, cw ≠ 0 ∧ vact (corrOp G w) φ = cw⁻¹ • φ := by
    intro w
    obtain ⟨h, hmem, m, hm⟩ :=
      prod_gens M (fun i => ((k i : Fin 4) : ℕ)) s hM
        ((Finset.univ.filter fun u => R u w = 1).map e.toEmbedding)
    have hstab : Subgroup.closure (M '' (((Finset.univ.filter fun u => R u w = 1).map
        e.toEmbedding : Finset (Fin n)) : Set (Fin n))) ≤ stabGroup ψ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, _, rfl⟩
      exact hfix i
    have hfixh : act (h : Op n) ψ = ψ := hstab hmem
    set t := sumLabel s ((Finset.univ.filter fun u => R u w = 1).map e.toEmbedding) with ht
    have hbits : ∀ j, zBit (t j) = (zMat e s * R) (e.symm j) w ∧
        xBit (t j) = (xMat e s * R) (e.symm j) w := by
      intro j
      simp only [ht, sumLabel, zBit_lab, xBit_lab, Finset.sum_map, Equiv.coe_toEmbedding,
        Matrix.mul_apply, zMat, xMat, of_apply, Equiv.apply_symm_apply]
      exact ⟨(sum_mul_eq_filter _ (fun u => R u w)).symm,
        (sum_mul_eq_filter _ (fun u => R u w)).symm⟩
    let sg : Fin n → ℂ := fun j =>
      hSign' (decide (e.symm j ∉ K)) (t j) *
        pSign' (δ (e.symm j)) (hIdx' (decide (e.symm j ∉ K)) (t j))
    have hconj : relabelOp e (siteProd B) * pauliString t * (relabelOp e (siteProd B))ᴴ =
        (∏ j, sg j) • pauliString fun j => corrLabel G w (e.symm j) := by
      rw [relabelOp_siteProd]
      refine siteProd_conj _ _ _ _ fun j => ?_
      rw [gate_conj, gate_label, (hbits j).1, (hbits j).2, hZR, hXR, lab_corr]
    have hsg : (∏ j, sg j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => gateSign_ne _ _ _
    refine ⟨Complex.I ^ m * ∏ j, sg j, mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hsg, ?_⟩
    have hU : act (relabelOp e (siteProd B) * (h : Op n) * (relabelOp e (siteProd B))ᴴ)
        (act (relabelOp e (siteProd B)) ψ) = act (relabelOp e (siteProd B)) ψ := by
      rw [← mul_apply_eq_comp, ← act_mul, Matrix.mul_assoc, hUU, Matrix.mul_one,
        act_mul, mul_apply_eq_comp, hfixh]
    rw [hm, Matrix.mul_smul, Matrix.smul_mul, hconj, smul_smul, ← hφU, act_smul_apply,
      ← relabelOp_vPauli_fin, ← corrOp, ← relabel_vact_fin, ← relabel_smul] at hU
    have hU' := (relabel e).injective hU
    conv_rhs => rw [← hU']
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hsg), one_smul]
  choose cw hcw0 hcw using heig
  obtain ⟨W, -, c, hc⟩ := exists_eq_wSign (norm_graphState G) (corrOp_graphState G) hφ0 hcw
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_smul, norm_graphBasis (norm_graphState G) (corrOp_graphState G), mul_one] at hφn
    exact hφn
  -- `ψ = c U† σ_z^W |G⟩`
  let B' : V → Matrix (Fin 2) (Fin 2) ℂ := fun v => (B v)ᴴ * (if v ∈ W then pauliZMat else 1)
  have hB' : ∀ v, C1 (B' v) := by
    intro v
    refine (C1_gate _ _).conjTranspose.mul ?_
    by_cases hv : v ∈ W
    · simp only [hv, ↓reduceIte]
      exact C1_pauliZ
    · simp only [hv, ↓reduceIte]
      exact C1_one
  refine ⟨G, hG, B', c, hB', hc1, ?_⟩
  have hBB : (siteProd B)ᴴ * siteProd B = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hBu
  have hψv : relabel e.symm ψ = vact (siteProd B)ᴴ φ := by
    rw [← vact_mul_apply, hBB, vact_one_apply]
  have hprod : (siteProd B)ᴴ * onSet W pauliZMat = siteProd B' := by
    rw [siteProd_conjTranspose, onSet, siteProd_mul]
  calc ψ = relabel e (relabel e.symm ψ) := (relabel_relabel_symm e ψ).symm
    _ = relabel e (vact (siteProd B)ᴴ (c • graphBasis G W)) := by rw [hψv, hc]
    _ = c • relabel e (vact (siteProd B') (graphState G)) := by
      rw [ContinuousLinearMap.map_smul, relabel_smul, graphBasis, ← vact_mul_apply, hprod]

/-- **VDD04 Theorem 1** (§III, p. 3). -/
theorem theorem1 : Theorem1.{u} := by
  intro n ψ hψ hst V _ _ e
  obtain ⟨G, hG, B, c, hB, hc, h⟩ := theorem1_core hψ hst e
  refine ⟨⟨G, hG, B, hB, c, hc, h⟩, fun hn => ?_⟩
  obtain ⟨B', hB', hs⟩ := absorb_phase (e.symm ⟨0, hn⟩) B hB hc
  refine ⟨G, hG, B', hB', ?_⟩
  rw [h, hs, vact_smul, _root_.smul_apply, relabel_smul]

/-- **The graph states `|ψ_μ(G)⟩` are LC-equivalent to `|G⟩`** (VDD04 p. 2 and the Remark,
p. 3; HDERVB06 Proposition 3 through item GRAPHBASIS). -/
theorem graphBasisStates : GraphBasisStates.{u} := by
  intro V _ _ G _ μ φ hφ hμ
  have hφ0 : φ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hφ
    exact zero_ne_one hφ
  have hK : ∀ j, vact (corrOp G j) φ = ((-1 : ℂ) ^ (μ j : ℕ)) • φ := by
    intro j
    calc vact (corrOp G j) φ
        = ((-1 : ℂ) ^ (μ j : ℕ) * (-1 : ℂ) ^ (μ j : ℕ)) • vact (corrOp G j) φ := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      _ = ((-1 : ℂ) ^ (μ j : ℕ)) • φ := by rw [mul_smul, hμ j]
  obtain ⟨W, -, c, hc⟩ := exists_eq_wSign (norm_graphState G) (corrOp_graphState G) hφ0 hK
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_smul, norm_graphBasis (norm_graphState G) (corrOp_graphState G), mul_one] at hφ
    exact hφ
  let B : V → Matrix (Fin 2) (Fin 2) ℂ := fun v => if v ∈ W then pauliZMat else 1
  have hB : ∀ v, C1 (B v) := by
    intro v
    by_cases hv : v ∈ W
    · simp only [B, hv, ↓reduceIte]
      exact C1_pauliZ
    · simp only [B, hv, ↓reduceIte]
      exact C1_one
  have hgb : graphBasis G W = vact (siteProd B) (graphState G) := rfl
  refine ⟨⟨B, hB, c, hc1, by rw [hc, hgb]⟩, fun ⟨v0⟩ => ?_⟩
  obtain ⟨B', hB', hs⟩ := absorb_phase v0 B hB hc1
  exact ⟨B', hB', by rw [hc, hgb, hs, vact_smul, _root_.smul_apply]⟩

/-- **HDERVB06 Proposition 4** (p. 20), first sentence. -/
theorem proposition4 : Proposition4.{u} := by
  intro n S hSP hScomm _ ⟨g, hgi, hgS⟩ ψ hψ hfix V _ _ e
  have hmem : ∀ i, g i ∈ S := fun i => hgS ▸ Subgroup.subset_closure ⟨i, rfl⟩
  exact theorem1 n ψ hψ ⟨g, fun i => hSP (hmem i), fun i j => hScomm _ (hmem i) _ (hmem j), hgi,
    fun i => hfix _ (hmem i)⟩ V e

end

end QCertBench.STABTOGRAPH
