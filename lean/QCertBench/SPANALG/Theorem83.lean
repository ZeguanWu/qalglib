import QCertBench.SPANALG.Canonical
import QCertBench.SPANALG.Graph
import QCertBench.SPANALG.Spectral

/-!
# SPANALG: Theorem 8.3

Proof module, the source's proof (p. 42): `P̂` of Theorem 5.2 with costs `1⃗`, and `P'` with the target
scaled by `1/√wsize(P, 𝒟)` (`scaleTarget`).

* For `f_P(x) = 1`: an optimal witness `|ŵ⟩` of `P̂` scaled to `|ŵ⟩/√W` has `‖·‖² ≤ 1`, and
  `(0, −1, Π(x)|ŵ⟩/√W)` is the eigenvector of (8.7).
* For `f_P(x) = 0`: `√W|x⟩` is a witness for `P'`, and `(√W|x⟩, −√W Â†|x⟩, 0)` is an eigenvalue-zero
  eigenvector of `G_{P'}(x)` without `μ₀`, with `δ = 1/(W(W + 1))` ((8.36)); Theorem 8.7 with
  `Υ = c/W` gives (8.8).
-/

namespace QCertBench.SPANALG

open Matrix Finset

noncomputable section

namespace SpanProgram

variable {n : ℕ} {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (P : SpanProgram n ι I)

/-- The span program with the target scaled by `c`. -/
def scaleTarget (c : ℂ) : SpanProgram n ι I where
  target := c • P.target
  vec := P.vec
  label := P.label

lemma eval_scaleTarget {c : ℂ} (hc : c ≠ 0) (x : Fin n → Fin 2) :
    (P.scaleTarget c).eval x = P.eval x := by
  unfold eval
  have : (P.scaleTarget c).target ∈ Submodule.span ℂ ((P.scaleTarget c).vec ''
      {i | (P.scaleTarget c).Avail x i}) ↔ P.target ∈ Submodule.span ℂ (P.vec '' {i | P.Avail x i}) :=
    Submodule.smul_mem_iff _ hc
  by_cases h : P.target ∈ Submodule.span ℂ (P.vec '' {i | P.Avail x i})
  · rw [ite_eq_left h, ite_eq_left (this.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.1 h'))]

lemma sqNorm_proj_le (x : Fin n → Fin 2) (w : I → ℂ) : sqNorm (P.Proj x *ᵥ w) ≤ sqNorm w := by
  unfold sqNorm
  refine Finset.sum_le_sum fun i _ => ?_
  rw [proj_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- On a strict span program, `S = 1` for the costs `1⃗`. -/
lemma Smat_one_of_strict (h : P.IsStrict) (v : I → ℂ) : P.Smat 1 *ᵥ v = v := by
  funext i
  simp only [Smat, mulVec_diagonal, costW]
  cases hl : P.label i with
  | none => exact absurd hl (h i)
  | some p => simp

end SpanProgram

lemma ip_single_left {m : Type*} [Fintype m] [DecidableEq m] (v : m) (ψ : m → ℂ) :
    ip (Pi.single v 1) ψ = ψ v := by
  rw [ip_apply, Finset.sum_eq_single v (fun u _ hu => by simp [Pi.single_apply, hu])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

theorem theorem83_claim : Theorem83 := by
  intro n ι I _ _ _ _ P D hW
  set W := P.wsizeOn 1 D with hWdef
  obtain ⟨Q, hcan, heval, hle, hzero, -, -⟩ := theorem52_claim n ι I P 1 (fun _ => zero_le_one)
  have hstrict : Q.IsStrict := hcan.1
  have hsqW : 0 < Real.sqrt W := Real.sqrt_pos.2 hW
  set c : ℂ := Complex.ofReal (Real.sqrt W)⁻¹ with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast (inv_pos.2 hsqW).ne'
  set P' := Q.scaleTarget c
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, P', fun x => ?_,
    fun x hx => ⟨fun h1 => ?_, fun h0 => ?_⟩⟩
  · rw [Q.eval_scaleTarget hc0, heval]
  · -- (8.7)
    obtain ⟨w, hw, hcost⟩ := Q.exists_opt_one 1 (by rw [heval]; exact h1)
    rw [Q.Smat_one_of_strict hstrict] at hcost
    have hwW : sqNorm w ≤ W := by
      rw [hcost]
      exact (hle x).trans (P.wsize_le_wsizeOn 1 hx)
    have hw' : P'.IsWitness1 x (c • w) := by
      show Q.A *ᵥ (Q.Proj x *ᵥ (c • w)) = c • Q.target
      rw [mulVec_smul, mulVec_smul, hw]
    refine ⟨P'.eigvecOne x (c • w), fun h => ?_, P'.graphAdj_eigvecOne hw', ?_⟩
    · have := congrFun h outVertex
      rw [P'.eigvecOne_out] at this
      norm_num at this
    · rw [ip_single_left, P'.eigvecOne_out, P'.sqNorm_eigvecOne, norm_neg, norm_one, one_pow]
      have h1 : sqNorm (P'.Proj x *ᵥ (c • w)) ≤ 1 := by
        refine (P'.sqNorm_proj_le x _).trans ?_
        rw [sqNorm_smul, hc, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos hsqW, inv_pow, Real.sq_sqrt hW.le]
        rw [inv_mul_le_iff₀ hW, mul_one]
        exact hwW
      have h0 := sqNorm_nonneg (P'.Proj x *ᵥ (c • w))
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
  · -- (8.8)
    intro κ _ _ β ρ hβ c₀ hc₀
    have hx0 : P.eval x = 0 := h0
    obtain ⟨hzw, hwit, hcost⟩ := hzero x hx0
    set e : {x // P.eval x = 0} → ℂ := Pi.single ⟨x, hx0⟩ 1
    rw [Q.Smat_one_of_strict hstrict, hzw] at hcost
    have hcW : sqNorm (Q.Aᴴ *ᵥ e) ≤ W := hcost ▸ P.wsize_le_wsizeOn 1 hx
    set s : ℂ := Complex.ofReal (Real.sqrt W)
    set w' := s • e
    set B := Matrix.fromRows Q.A (1 - Q.Proj x)
    set t : ({x // P.eval x = 0} ⊕ {i : I // P.label i ≠ none}) → ℂ := Sum.elim (c • Q.target) 0
    set ψ : ({x // P.eval x = 0} ⊕ {i : I // P.label i ≠ none}) ⊕ {i : I // P.label i ≠ none} → ℂ :=
      Sum.elim (Sum.elim w' (-(Q.Aᴴ *ᵥ w'))) 0
    have hG : P'.graphAdj x = adjacency (addOutput t B) := P'.graphAdj_eq x
    rw [hG] at hβ
    have hsc : star c * s = 1 := by
      rw [hc]
      simp only [Complex.star_def, Complex.conj_ofReal, s]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hsqW.ne', Complex.ofReal_one]
    have hip : ip t (fun i => ψ (Sum.inl i)) = 1 := by
      rw [ip_sum_type]
      simp only [t, ψ, Sum.elim_inl, Sum.elim_inr, ip_zero_left, add_zero]
      rw [show (fun a => w' a) = w' from rfl, ip_smul_left, ip_smul_right, hwit.1, mul_one, hsc]
    have hnorm : sqNorm ψ ≤ W * (W + 1) := by
      rw [sqNorm_sum_type, sqNorm_sum_type]
      show sqNorm w' + sqNorm (-(Q.Aᴴ *ᵥ w')) + sqNorm (0 : {i : I // P.label i ≠ none} → ℂ) ≤
        W * (W + 1)
      have hs2 : ‖s‖ ^ 2 = W := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqW, Real.sq_sqrt hW.le]
      have he : sqNorm e = 1 := by
        unfold sqNorm
        rw [Finset.sum_eq_single ⟨x, hx0⟩ (fun y _ hy => by simp [e, Pi.single_apply, hy])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [e]
      rw [sqNorm_zero, sqNorm_neg, mulVec_smul, sqNorm_smul, sqNorm_smul, hs2, he]
      nlinarith
    have hA : adjacency B *ᵥ ψ = 0 := by
      funext v
      rcases v with v | j
      · rw [adjacency_mulVec_inl]
        simp [ψ]
      · rw [adjacency_mulVec_inr, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mulVec,
          Q.one_sub_proj_conjTranspose]
        show ((Q.Aᴴ *ᵥ w' + (1 - Q.Proj x) *ᵥ (-(Q.Aᴴ *ᵥ w')) : {i : I // P.label i ≠ none} → ℂ)) j = 0
        rw [Pi.add_apply, Q.one_sub_proj_apply]
        have h2 := congrFun hwit.2 j
        rw [Q.proj_apply] at h2
        simp only [w', mulVec_smul, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        split_ifs with hj
        · rw [ite_eq_left hj] at h2
          rw [h2]
          simp
        · ring
    have hψ0 : ψ ≠ 0 := by
      intro h
      have := congrFun h (Sum.inl (Sum.inl ⟨x, hx0⟩))
      simp only [ψ, Sum.elim_inl, w', Pi.smul_apply, e, Pi.single_eq_same, smul_eq_mul, mul_one,
        Pi.zero_apply] at this
      exact (Complex.ofReal_ne_zero.2 hsqW.ne') this
    have hδ : 0 < (W * (W + 1))⁻¹ := by positivity
    have hδψ : (W * (W + 1))⁻¹ * sqNorm ψ ≤ ‖ip t (fun i => ψ (Sum.inl i))‖ ^ 2 := by
      rw [hip, norm_one, one_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hnorm
    have h87 := theorem87_claim _ _ B t _ ψ hδ hψ0 hA hδψ κ β ρ hβ (c₀ / W) (by positivity)
    have hval : 8 * (c₀ / W) ^ 2 / (W * (W + 1))⁻¹ = 8 * c₀ ^ 2 * (1 + 1 / W) := by
      field_simp
    rw [hval] at h87
    refine ⟨h87, fun h1 => h87.trans ?_⟩
    have : 1 / W ≤ 1 := by rw [div_le_one hW]; exact h1
    nlinarith [sq_nonneg c₀]

end

end QCertBench.SPANALG
