import QCertBench.LCUCW.Terms

/-!
# LCUCW: Theorem 3

* `theorem3_data`: for Theorem 3's hypotheses, the chains `W_A` (positive terms) and `W_B` (negative
  terms over `W_A`'s register) are unitary with blocks `A = ∑_{C_q>0} C_q U_q / ∑_{C_q>0} C_q` and
  `I ⊗ B`, `B = ∑_{C_q<0} |C_q| U_q / ∑_{C_q<0} |C_q|`; `(κA − B)/(κ+1) = V/‖C‖₁`; `‖A‖, ‖B‖ ≤ 1`;
  the additions number `aLen + bLen = k − 1`; and the chain bounds `1 − ‖Aψ‖² ≤ aLen·Δ²/4`,
  `1 − ‖Bψ‖² ≤ bLen·Δ²/4`.
* `theorem3 : Theorem3`, from `twoChainMain`.
* `oneSign`, `allPositive : AllPositive`, `allNegative : AllNegative`: the chain of all terms.
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCU2
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n k : ℕ} (C : Fin (k + 1) → ℝ) (U : Fin (k + 1) → Op n)

/-- Pairwise within `Δ`, the diagonal included. -/
lemma pair_le {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ Δ) (q q' : Fin (k + 1)) :
    ‖U q - U q'‖ ≤ Δ := by
  by_cases h : q = q'
  · rw [h, sub_self, norm_zero]
    exact hΔ0
  · exact hΔ q q' h

/-- `(negLift C U).reverse`, typed on `layers n (aLen C U)` (definitionally the same list). -/
def negLiftL : List (ℝ × Op (layers n (aLen C U))) :=
  ((negTerms C U).map fun t => (t.1, lift n (aLen C U) t.2)).reverse

theorem theorem3_data
 (Δ : ℝ) (hC : ∀ q, C q ≠ 0) (hU : ∀ q, U q ∈ unitaryGroup (Qubits n) ℂ)
    (hΔ : ∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ Δ) (hpos : ∃ q, 0 < C q) (hneg : ∃ q, C q < 0) :
    0 ≤ kappa C ∧
    chainA C U ∈ unitaryGroup (Qubits (layers n (aLen C U))) ℂ ∧
    chainB C U ∈ unitaryGroup (Qubits (layers (layers n (aLen C U)) (bLen C U))) ℂ ∧
    blockAll n (aLen C U) (chainA C U) = aOp C U ∧
    blockAll (layers n (aLen C U)) (bLen C U) (chainB C U) = lift n (aLen C U) (bOp C U) ∧
    0 < cNorm C ∧
    ((kappa C / (kappa C + 1) : ℝ) : ℂ) • aOp C U - ((1 / (kappa C + 1) : ℝ) : ℂ) • bOp C U =
      ((cNorm C : ℝ) : ℂ)⁻¹ • vOp C U ∧
    ‖aOp C U‖ ≤ 1 ∧ ‖bOp C U‖ ≤ 1 ∧ aLen C U + bLen C U + 1 = k ∧
    (∀ ψ : State n, ‖ψ‖ = 1 → 1 - ‖act (aOp C U) ψ‖ ^ 2 ≤ (aLen C U : ℝ) * Δ ^ 2 / 4) ∧
    (∀ ψ : State n, ‖ψ‖ = 1 → 1 - ‖act (bOp C U) ψ‖ ^ 2 ≤ (bLen C U : ℝ) * Δ ^ 2 / 4) := by
  obtain ⟨qp, hqp⟩ := hpos
  obtain ⟨qn, hqn⟩ := hneg
  have hqq : qp ≠ qn := fun h => by rw [h] at hqp; linarith
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ qp qn hqq)
  have hpair := pair_le U hΔ0 hΔ
  have hsP := sP_pos C ⟨qp, hqp⟩
  have hsN := sN_pos C ⟨qn, hqn⟩
  -- the positive terms, chain `W_A`
  have memp : ∀ t ∈ (posTerms C U).reverse, ∃ q, 0 < C q ∧ t = (C q, U q) := fun t ht =>
    mem_posTerms C U (List.mem_reverse.1 ht)
  have hLp0 : (posTerms C U).reverse ≠ [] :=
    List.ne_nil_of_mem (List.mem_reverse.2 (self_mem_posTerms C U hqp))
  have hpp : ∀ t ∈ (posTerms C U).reverse, 0 < t.1 := fun t ht => by
    obtain ⟨q, hq, rfl⟩ := memp t ht
    exact hq
  have hup : ∀ t ∈ (posTerms C U).reverse, t.2 ∈ unitaryGroup (Qubits n) ℂ := fun t ht => by
    obtain ⟨q, _, rfl⟩ := memp t ht
    exact hU q
  have hΔp : ∀ t ∈ (posTerms C U).reverse, ∀ t' ∈ (posTerms C U).reverse, ‖t.2 - t'.2‖ ≤ Δ :=
    fun t ht t' ht' => by
      obtain ⟨q, _, rfl⟩ := memp t ht
      obtain ⟨q', _, rfl⟩ := memp t' ht'
      exact hpair q q'
  have hAeq : ((wsum (posTerms C U).reverse : ℝ) : ℂ)⁻¹ • lcomb (posTerms C U).reverse = aOp C U := by
    rw [wsum_reverse, lcomb_reverse, wsum_posTerms, lcomb_posTerms]
    rfl
  obtain ⟨hWA, hlenA, hbA⟩ := sums n (posTerms C U).reverse hLp0 hpp hup
  -- the negative terms on the system
  have memn : ∀ t ∈ (negTerms C U).reverse, ∃ q, C q < 0 ∧ t = (|C q|, U q) := fun t ht =>
    mem_negTerms C U (List.mem_reverse.1 ht)
  have hLn0 : (negTerms C U).reverse ≠ [] :=
    List.ne_nil_of_mem (List.mem_reverse.2 (self_mem_negTerms C U hqn))
  have hpn : ∀ t ∈ (negTerms C U).reverse, 0 < t.1 := fun t ht => by
    obtain ⟨q, hq, rfl⟩ := memn t ht
    exact abs_pos.2 hq.ne
  have hun : ∀ t ∈ (negTerms C U).reverse, t.2 ∈ unitaryGroup (Qubits n) ℂ := fun t ht => by
    obtain ⟨q, _, rfl⟩ := memn t ht
    exact hU q
  have hΔn : ∀ t ∈ (negTerms C U).reverse, ∀ t' ∈ (negTerms C U).reverse, ‖t.2 - t'.2‖ ≤ Δ :=
    fun t ht t' ht' => by
      obtain ⟨q, _, rfl⟩ := memn t ht
      obtain ⟨q', _, rfl⟩ := memn t' ht'
      exact hpair q q'
  have hBeq : ((wsum (negTerms C U).reverse : ℝ) : ℂ)⁻¹ • lcomb (negTerms C U).reverse = bOp C U := by
    rw [wsum_reverse, lcomb_reverse, wsum_negTerms, lcomb_negTerms]
    rfl
  -- the negative terms over `W_A`'s register, chain `W_B`
  have memb : ∀ t ∈ negLiftL C U, ∃ s ∈ (negTerms C U).reverse,
      t = (s.1, lift n (aLen C U) s.2) := by
    intro t ht
    rw [negLiftL, List.mem_reverse, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, List.mem_reverse.2 hs, rfl⟩
  have hLb0 : negLiftL C U ≠ [] := by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hLn0
    rw [negLiftL]
    exact List.ne_nil_of_mem (List.mem_reverse.2 (List.mem_map_of_mem (List.mem_reverse.1 ht)))
  have hpb : ∀ t ∈ negLiftL C U, 0 < t.1 := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := memb t ht
    exact hpn s hs
  have hub : ∀ t ∈ negLiftL C U, t.2 ∈ unitaryGroup (Qubits (layers n (aLen C U))) ℂ :=
    fun t ht => by
      obtain ⟨s, hs, rfl⟩ := memb t ht
      exact lift_mem_unitaryGroup _ (hun s hs)
  obtain ⟨hWB, hlenB, hbB⟩ := sums (layers n (aLen C U)) (negLiftL C U) hLb0 hpb hub
  have hBlift : ((wsum (negLiftL C U) : ℝ) : ℂ)⁻¹ • lcomb (negLiftL C U) =
      lift n (aLen C U) (bOp C U) := by
    rw [negLiftL, wsum_reverse, lcomb_reverse, wsum_map_lift, lcomb_map_lift, ← lift_smul,
      wsum_negTerms, lcomb_negTerms]
    rfl
  have hlenL : (negLiftL C U).length = (negTerms C U).length := by
    rw [negLiftL, List.length_reverse, List.length_map]
  -- the number of additions
  have e1 : aLen C U + 1 = (posTerms C U).length := by
    rw [← List.length_reverse]
    exact hlenA
  have e2 : bLen C U + 1 = (negTerms C U).length := by
    rw [← hlenL]
    exact hlenB
  have hl := length_terms C U hC
  have hlen : aLen C U + bLen C U + 1 = k := by omega
  -- `(κA − B)/(κ+1) = V/‖C‖₁`
  have hsN' : ((sN C : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsN.ne'
  have hV : ((kappa C / (kappa C + 1) : ℝ) : ℂ) • aOp C U - ((1 / (kappa C + 1) : ℝ) : ℂ) • bOp C U =
      ((cNorm C : ℝ) : ℂ)⁻¹ • vOp C U := by
    rw [aOp, bOp, smul_smul, smul_smul, kappa_eq, coeff_one hsN hsP, coeff_two hsN hsP, mul_assoc,
      mul_inv_cancel₀ hsN', mul_one, ← smul_sub, vOp_eq, cNorm_eq, add_comm (sN C)]
  refine ⟨div_nonneg hsP.le hsN.le, hWA, hWB, hbA.trans hAeq, hbB.trans hBlift,
    by rw [cNorm_eq]; exact add_pos hsP hsN, hV, ?_, ?_, hlen, fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · rw [← hAeq]
    exact norm_block_le_one _ (wsum_pos' _ hLp0 hpp) (fun t ht => (hpp t ht).le) hup
  · rw [← hBeq]
    exact norm_block_le_one _ (wsum_pos' _ hLn0 hpn) (fun t ht => (hpn t ht).le) hun
  · rw [← hAeq]
    exact convex_bound' Δ ψ hψ _ hLp0 hpp hup hΔp
  · rw [← hBeq]
    have h := convex_bound' Δ ψ hψ _ hLn0 hpn hun hΔn
    have hnb : nAdd (negTerms C U).reverse = bLen C U := by
      show _ = nAdd (negLiftL C U)
      rw [nAdd_eq, nAdd_eq, hlenL, List.length_reverse]
    rwa [hnb] at h

/-- **CW12 Theorem 3** (both signs). -/
theorem theorem3 : Theorem3 := by
  intro n k C U Δ _ hC hU hΔ hpos hneg
  obtain ⟨hκ, hWA, hWB, hbA, hbB, hc, hV, hAn, hBn, hlen, hbndA, hbndB⟩ :=
    theorem3_data C U Δ hC hU hΔ hpos hneg
  have hkk : (aLen C U : ℝ) + bLen C U + 1 = k := by exact_mod_cast hlen
  obtain ⟨h1, h2, h3, h4⟩ := twoChainMain (m := n) (jA := aLen C U) (jB := bLen C U) hκ hWA hWB hbA
    hbB hc hV hAn hBn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hkk hbndA hbndB
  exact ⟨h1, hlen, h2, h3, h4⟩

/-! ## One sign -/

theorem oneSign (Δ : ℝ) (hk : 1 ≤ k) (hC : ∀ q, C q ≠ 0) (hU : ∀ q, U q ∈ unitaryGroup (Qubits n) ℂ)
    (hΔ : ∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ Δ) {B : Op n}
    (hB : ((cNorm C : ℝ) : ℂ)⁻¹ • lcomb (absTerms C U) = B) :
    chainAbs C U ∈ unitaryGroup (Qubits (layers n (nAdd (absTerms C U).reverse))) ℂ ∧
    nAdd (absTerms C U).reverse = k ∧ IsProjMeas (meas2 C U) ∧
    blockAll n _ (chainAbs C U) = B ∧
    ∀ ψ : State n, ‖ψ‖ = 1 →
      meas2 C U 0 (act (chainAbs C U) (zeros n _ ψ)) = zeros n _ (act B ψ) ∧
      prob (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 1 = 1 - ‖act B ψ‖ ^ 2 ∧
      prob (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 1 ≤ k * Δ ^ 2 / 4 := by
  have h01 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp)
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ _ _ h01)
  have hpair := pair_le U hΔ0 hΔ
  have mem : ∀ t ∈ (absTerms C U).reverse, ∃ q, t = (|C q|, U q) := fun t ht =>
    mem_absTerms C U (List.mem_reverse.1 ht)
  have hL0 : (absTerms C U).reverse ≠ [] :=
    List.ne_nil_of_mem (List.mem_reverse.2 (self_mem_absTerms C U ⟨0, by omega⟩))
  have hp : ∀ t ∈ (absTerms C U).reverse, 0 < t.1 := fun t ht => by
    obtain ⟨q, rfl⟩ := mem t ht
    exact abs_pos.2 (hC q)
  have hu : ∀ t ∈ (absTerms C U).reverse, t.2 ∈ unitaryGroup (Qubits n) ℂ := fun t ht => by
    obtain ⟨q, rfl⟩ := mem t ht
    exact hU q
  have hΔL : ∀ t ∈ (absTerms C U).reverse, ∀ t' ∈ (absTerms C U).reverse, ‖t.2 - t'.2‖ ≤ Δ :=
    fun t ht t' ht' => by
      obtain ⟨q, rfl⟩ := mem t ht
      obtain ⟨q', rfl⟩ := mem t' ht'
      exact hpair q q'
  obtain ⟨hW, hlen, hb⟩ := sums n (absTerms C U).reverse hL0 hp hu
  have hBeq : ((wsum (absTerms C U).reverse : ℝ) : ℂ)⁻¹ • lcomb (absTerms C U).reverse = B := by
    rw [wsum_reverse, lcomb_reverse, wsum_absTerms, hB]
  have hlenk : nAdd (absTerms C U).reverse = k := by
    rw [List.length_reverse, length_absTerms] at hlen
    omega
  obtain ⟨hP, hφ⟩ := oneChain hW (hb.trans hBeq)
  refine ⟨hW, hlenk, hP, hb.trans hBeq, fun ψ hψ => ?_⟩
  obtain ⟨e0, e1⟩ := hφ ψ hψ
  have e1' : prob (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 1 = 1 - ‖act B ψ‖ ^ 2 := e1
  refine ⟨e0, e1', ?_⟩
  rw [e1', ← hBeq]
  have h := convex_bound' Δ ψ hψ _ hL0 hp hu hΔL
  rwa [hlenk] at h

lemma norm_inv_smul_sq {c : ℝ} (hc : 0 < c) (V : Op n) (ψ : State n) :
    ‖act (((c : ℝ) : ℂ)⁻¹ • V) ψ‖ ^ 2 = ‖act V ψ‖ ^ 2 / c ^ 2 := by
  rw [act_smul, ContinuousLinearMap.smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hc.le, mul_pow, inv_pow, inv_mul_eq_div]

/-- **Theorem 3, all `C_q > 0`.** -/
theorem allPositive : AllPositive := by
  intro n k C U Δ hk hC hU hΔ
  have hB : ((cNorm C : ℝ) : ℂ)⁻¹ • lcomb (absTerms C U) = ((cNorm C : ℝ) : ℂ)⁻¹ • vOp C U := by
    rw [lcomb_absTerms, vOp]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [abs_of_pos (hC q)]
  obtain ⟨hW, hlen, hP, hb, hψ⟩ := oneSign C U Δ hk (fun q => (hC q).ne') hU hΔ hB
  have hc : 0 < cNorm C := cNorm_pos_of C ⟨0, by omega⟩ (hC _).ne'
  have hc' : ((cNorm C : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨hW, hlen, hP, hb, fun ψ hψ1 => ?_⟩
  obtain ⟨e0, e1, e2⟩ := hψ ψ hψ1
  refine ⟨by rw [e1, norm_inv_smul_sq hc], e2, fun _ => ?_⟩
  rw [post, e0, act_smul, ContinuousLinearMap.smul_apply, zeros_smul, norm_smul, norm_zeros,
    smul_smul, zeros_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
  congr 1
  push_cast
  rw [mul_inv, inv_inv, mul_comm ((cNorm C : ℝ) : ℂ), mul_assoc, mul_inv_cancel₀ hc', mul_one]

/-- **Theorem 3, all `C_q < 0`.** -/
theorem allNegative : AllNegative := by
  intro n k C U Δ hk hC hU hΔ
  have hB : ((cNorm C : ℝ) : ℂ)⁻¹ • lcomb (absTerms C U) = -(((cNorm C : ℝ) : ℂ)⁻¹ • vOp C U) := by
    rw [lcomb_absTerms, vOp, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [abs_of_neg (hC q), Complex.ofReal_neg, neg_smul]
  obtain ⟨-, -, -, hb, hψ⟩ := oneSign C U Δ hk (fun q => (hC q).ne) hU hΔ hB
  have hc : 0 < cNorm C := cNorm_pos_of C ⟨0, by omega⟩ (hC _).ne
  refine ⟨hb, fun ψ hψ1 => ?_⟩
  obtain ⟨-, e1, e2⟩ := hψ ψ hψ1
  refine ⟨?_, e2⟩
  rw [e1, act_neg', ContinuousLinearMap.neg_apply, norm_neg, norm_inv_smul_sq hc]

end

end QCertBench.LCUCW
