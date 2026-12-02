import QCertBench.GRAPHCERT.Tensor

/-!
# GRAPHCERT: the proofs

* The stabilizer: every `S ∈ 𝒮` satisfies `S² = I` (closure induction over the commuting generators
  `K_a`, `K_a² = I`), hence `S† = S`; `S|G⟩ = |G⟩` (item GRAPHBASIS); `∑_{S∈𝒮} S = |𝒮| |G⟩⟨G|`
  (item GRAPHBASIS's Eq. (30), MK18's `(1/|S|) ∑ Sᵢ = |G⟩⟨G|`).
* `MeasProjector`, `Completeness`: direct.
* `FailTrace`: `P_fail` keeps the accept branch; `Tr(X Tr_{r^c} Y) = Tr((X at r) Y)`; the average over
  the keys factorizes over the copies.
* `Spectrum`: expand each factor in `P_G` and `I − P_G`; the coefficient of `E_b` is
  `∑_r [b_r] ∏_{i≠r} (b_i ? 1/2 : 1) = k_b · 2^{1−k_b}`.
* `Soundness`: `Tr(E_b ρ) = Tr(E_b† ρ E_b) ≥ 0`, so `Tr(Qρ) = ∑_b λ_b Tr(E_b ρ) ∈ [0, Tr ρ]`.
-/

namespace QCertBench.GRAPHCERT

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY
open scoped Kronecker ComplexOrder

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n : ℕ} {e : V ≃ Fin n}

/-! ## The graph state and its stabilizer -/

lemma gState_norm (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) : ‖gState G e‖ = 1 :=
  norm_relabel_graphState G e

lemma gProj_isHermitian : (gProj G e).IsHermitian := ketbra_isHermitian _

lemma gProj_mul_self : gProj G e * gProj G e = gProj G e := ketbra_mul_self (gState_norm G e)

lemma trace_gProj : trace (gProj G e) = 1 := by
  rw [gProj, trace_ketbra, gState_norm]
  norm_num

lemma compl_mul_self : (1 - gProj G e) * (1 - gProj G e) = 1 - gProj G e := by
  rw [sub_mul, mul_sub, mul_sub, gProj_mul_self, one_mul, mul_one, one_mul]
  abel

lemma gProj_mul_compl : gProj G e * (1 - gProj G e) = 0 := by
  rw [mul_sub, gProj_mul_self, mul_one, sub_self]

lemma compl_mul_gProj : (1 - gProj G e) * gProj G e = 0 := by
  rw [sub_mul, gProj_mul_self, one_mul, sub_self]

lemma mem_stabFin {S : UOp n} : S ∈ stabFin G e ↔ S ∈ graphStabilizer G e := by
  rw [stabFin, Set.Finite.mem_toFinset]
  rfl

lemma stab_mul_self {S : UOp n} (hS : S ∈ graphStabilizer G e) : S * S = 1 := by
  refine Subgroup.closure_induction (p := fun x _ => x * x = 1) ?_ ?_ ?_ ?_ hS
  · rintro _ ⟨a, rfl⟩
    exact Subtype.ext (by simp [corrPauli, pauliString_mul_self])
  · exact mul_one 1
  · intro x y hx hy ihx ihy
    have hxy := graphStabilizer_comm G e x hx y hy
    calc x * y * (x * y) = x * (y * x) * y := by group
      _ = x * (x * y) * y := by rw [hxy]
      _ = (x * x) * (y * y) := by group
      _ = 1 := by rw [ihx, ihy, one_mul]
  · intro x _ ihx
    rw [← _root_.mul_inv_rev, ihx, inv_one]

lemma stab_coe_mul_self {S : UOp n} (hS : S ∈ graphStabilizer G e) : (S : Op n) * S = 1 := by
  have h := congrArg (fun U : UOp n => (U : Op n)) (stab_mul_self hS)
  simpa using h

lemma stab_conjTranspose {S : UOp n} (hS : S ∈ graphStabilizer G e) : (S : Op n)ᴴ = S := by
  have h1 : (S : Op n)ᴴ * S = 1 := by
    rw [← star_eq_conjTranspose, ← Unitary.coe_star]
    exact Unitary.coe_star_mul_self S
  calc (S : Op n)ᴴ = (S : Op n)ᴴ * ((S : Op n) * S) := by rw [stab_coe_mul_self hS, mul_one]
    _ = ((S : Op n)ᴴ * S) * S := by rw [mul_assoc]
    _ = S := by rw [h1, one_mul]

lemma stab_act {S : UOp n} (hS : S ∈ graphStabilizer G e) : act (S : Op n) (gState G e) = gState G e :=
  act_mem_graphStabilizer e (graphState_stab G) hS

lemma mul_ketbra_of_act {A : Op n} {ψ : State n} (h : act A ψ = ψ) : A * ketbra ψ = ketbra ψ := by
  ext x y
  have hx := congrArg (fun φ : State n => φ x) h
  simp only [act_apply] at hx
  simp only [mul_apply, ketbra, of_apply]
  rw [← hx, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

lemma stab_mul_gProj {S : UOp n} (hS : S ∈ graphStabilizer G e) : (S : Op n) * gProj G e = gProj G e :=
  mul_ketbra_of_act (stab_act hS)

lemma card_stabFin (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    (stabFin G e).card = 2 ^ Fintype.card V := by
  rw [stabFin, ← Nat.card_eq_card_finite_toFinset, Nat.card_coe_set_eq, ← graphStabilizer_card G e]
  rfl

/-- MK18 p. 2, "`1/|S| ∑ᵢ Sᵢ = |G⟩⟨G|`" (item GRAPHBASIS's Eq. (30)), as a sum over `stabFin`. -/
lemma sum_stab (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    ∑ s : stabFin G e, ((s : UOp n) : Op n) = ((stabFin G e).card : ℂ) • gProj G e := by
  have h := ketbra_eq_sum e (graphState_norm G) (graphState_stab G) (graphStabilizer_card G e)
  rw [finsum_mem_eq_finite_toFinset_sum _ (graphStabilizer_finite e (graphStabilizer_card G e))]
    at h
  rw [gProj, gState, h, smul_smul, card_stabFin]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), one_smul]
  exact (Finset.sum_coe_sort _ _)

/-! ## `MeasProjector` and `Completeness` -/

/-- **The claim `MeasProjector`.** -/
theorem measProjector : MeasProjector.{u} := by
  intro V _ _ G _ n e S hS
  rw [mem_stabFin] at hS
  have h1 := stab_conjTranspose hS
  have h2 := stab_coe_mul_self hS
  refine ⟨?_, ?_, stab_act hS⟩
  · unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_add, h1, conjTranspose_one]
    congr 1
    simp
  · rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h2, mul_one, one_mul, one_mul]
    module

lemma half_mul_gProj {S : UOp n} (hS : S ∈ graphStabilizer G e) :
    (1 / 2 : ℂ) • ((S : Op n) + 1) * gProj G e = gProj G e := by
  rw [smul_mul_assoc, add_mul, stab_mul_gProj hS, one_mul]
  module

/-- **The claim `Completeness`** (Eq. (2)). -/
theorem completeness : Completeness.{u} := by
  intro V _ _ G _ n e M r t
  have hA : acceptOp G e r t * piTensor (fun _ => gProj G e) = piTensor fun _ => gProj G e := by
    rw [acceptOp, piTensor_mul]
    congr 1
    funext i
    split_ifs with h
    · exact one_mul _
    · exact half_mul_gProj (mem_stabFin.1 (t ⟨i, h⟩).2)
  rw [outKey, hA, sub_mul, one_mul, hA, sub_self, keepTrace_zero, zero_kronecker, add_zero,
    keepTrace_piTensor]
  simp [trace_gProj]

/-! ## `FailTrace` -/

lemma accProj_mul_self : accProj * accProj = accProj :=
  ketbra_mul_self (by simp)

lemma accProj_mul_rejProj : accProj * rejProj = 0 := by
  ext x y
  simp only [accProj, rejProj, ketbra, mul_apply, of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hne : (fun _ => (0 : Fin 2) : Qubits 1) ≠ fun _ => 1 := by
    intro h
    have := congrFun h 0
    exact absurd this (by decide)
  by_cases h0 : z = fun _ => 0
  · subst h0
    simp [PiLp.single_apply, hne]
  · simp [PiLp.single_apply, h0]

lemma trace_accProj : trace accProj = 1 := by
  rw [accProj, trace_ketbra]
  simp

/-- `Tr(P_fail ρ^k) = Tr((I − P_G) Tr_{r^c}(Mρ))`: `P_fail` keeps only the accept branch. -/
lemma trace_pFail_outKey {M : ℕ} (ρ : ROp n M) (r : Fin M) (t : {i // i ≠ r} → stabFin G e) :
    trace (pFail G e * outKey G e ρ r t) =
      trace ((1 - gProj G e) * keepTrace r (acceptOp G e r t * ρ)) := by
  rw [pFail, outKey, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, accProj_mul_self,
    accProj_mul_rejProj, kronecker_zero, add_zero, trace_kronecker, trace_accProj, mul_one]

/-- `∏ᵢ (i = r ? 1 : c) = c^{M−1}`. -/
lemma prod_ite_const {M : ℕ} (r : Fin M) (c : ℂ) :
    ∏ i : Fin M, (if i = r then 1 else c) = c ^ (M - 1) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ r, ite_eq_left rfl, one_mul]
  rw [Finset.prod_congr rfl fun i _ => ite_eq_right i.2, Finset.prod_const, Finset.card_univ,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

lemma piTensor_ite_smul {M : ℕ} (r : Fin M) (X Y : Op n) (c : ℂ) :
    piTensor (fun i => if i = r then X else c • Y) =
      c ^ (M - 1) • piTensor fun i => if i = r then X else Y := by
  rw [← prod_ite_const r c, ← piTensor_smul]
  congr 1
  funext i
  split_ifs <;> simp

/-- The average over the keys for a fixed `r`. -/
lemma sum_t_piTensor {M : ℕ} (r : Fin M) (X : Op n) :
    ∑ t : {i // i ≠ r} → stabFin G e,
        piTensor (fun i => if h : i = r then X else
          (1 / 2 : ℂ) • (((t ⟨i, h⟩ : UOp n) : Op n) + 1)) =
      ((stabFin G e).card : ℂ) ^ (M - 1) •
        piTensor fun i => if i = r then X else (1 / 2 : ℂ) • (1 + gProj G e) := by
  rw [sum_dite_piTensor r X fun s : stabFin G e => (1 / 2 : ℂ) • (((s : UOp n) : Op n) + 1)]
  have hs : ∑ s : stabFin G e, (1 / 2 : ℂ) • (((s : UOp n) : Op n) + 1) =
      ((stabFin G e).card : ℂ) • ((1 / 2 : ℂ) • (1 + gProj G e)) := by
    rw [← Finset.smul_sum, Finset.sum_add_distrib, sum_stab, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ]
    module
  rw [hs, piTensor_ite_smul]

/-- **The claim `FailTrace`** (Eqs. (7)–(8)). -/
theorem failTrace : FailTrace.{u} := by
  intro V _ _ G _ n e M ρ
  have hc : ((stabFin G e).card : ℂ) ≠ 0 := by
    rw [card_stabFin]
    positivity
  have hprod : ∀ (r : Fin M) (t : {i // i ≠ r} → stabFin G e),
      piTensor (fun i => if i = r then 1 - gProj G e else 1) * acceptOp G e r t =
        piTensor fun i => if h : i = r then 1 - gProj G e else
          (1 / 2 : ℂ) • (((t ⟨i, h⟩ : UOp n) : Op n) + 1) := by
    intro r t
    rw [acceptOp, piTensor_mul]
    congr 1
    funext i
    by_cases h : i = r
    · simp [h]
    · simp [h]
  refine ⟨?_, ?_⟩
  · rw [outAvg, Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum, smul_eq_mul]
    have hr : ∀ r : Fin M, trace (pFail G e * ∑ t, outKey G e ρ r t) =
        ((stabFin G e).card : ℂ) ^ (M - 1) *
          trace ((piTensor fun i => if i = r then 1 - gProj G e else
            (1 / 2 : ℂ) • (1 + gProj G e)) * ρ) := by
      intro r
      rw [Matrix.mul_sum, trace_sum]
      simp only [trace_pFail_outKey, trace_mul_keepTrace, ← Matrix.mul_assoc, hprod]
      rw [← trace_sum, ← Finset.sum_mul, sum_t_piTensor, Matrix.smul_mul, trace_smul, smul_eq_mul]
    simp only [hr]
    rw [qOp, Finset.sum_mul, trace_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hc)]
  · rw [qOp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.smul_sum, sum_t_piTensor, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc), one_smul]

/-! ## `Spectrum` -/

lemma eigProj_isHermitian {M : ℕ} (b : Fin M → Bool) : (eigProj G e b).IsHermitian := by
  unfold IsHermitian
  rw [eigProj, piTensor_conjTranspose]
  congr 1
  funext i
  split_ifs
  · rw [conjTranspose_sub, conjTranspose_one, gProj_isHermitian.eq]
  · exact gProj_isHermitian.eq

lemma eigProj_mul_self {M : ℕ} (b : Fin M → Bool) :
    eigProj G e b * eigProj G e b = eigProj G e b := by
  rw [eigProj, piTensor_mul]
  congr 1
  funext i
  split_ifs
  · exact compl_mul_self
  · exact gProj_mul_self

lemma eigProj_mul_ne {M : ℕ} {b b' : Fin M → Bool} (h : b ≠ b') :
    eigProj G e b * eigProj G e b' = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  rw [eigProj, eigProj, piTensor_mul]
  apply piTensor_eq_zero (j := j)
  cases hb : b j <;> cases hb' : b' j <;> simp_all [gProj_mul_compl, compl_mul_gProj]

lemma sum_eigProj {M : ℕ} : ∑ b : Fin M → Bool, eigProj G e b = 1 := by
  have h := piTensor_expand (M := M) (fun _ => (1 : ℂ)) (fun _ => 1) (gProj G e) (1 - gProj G e)
  simp only [one_smul, add_sub_cancel, piTensor_one, ite_self, Finset.prod_const_one] at h
  exact h.symm

lemma eigVal_bounds (k : ℕ) : 0 ≤ eigVal k ∧ eigVal k ≤ 1 := by
  refine ⟨by unfold eigVal; positivity, ?_⟩
  unfold eigVal
  rcases k with _ | k
  · simp
  · rw [div_le_one (by positivity), Nat.add_sub_cancel]
    exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self

lemma coeff_eq {M : ℕ} (b : Fin M → Bool) :
    ∑ r : Fin M, ∏ i, (if b i then (if i = r then (1 : ℂ) else 1 / 2) else (if i = r then 0 else 1)) =
      ((eigVal (Finset.univ.filter fun i => b i = true).card : ℝ) : ℂ) := by
  have hW : ∏ i, (if b i then (1 / 2 : ℂ) else 1) =
      (1 / 2 : ℂ) ^ (Finset.univ.filter fun i => b i = true).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hterm : ∀ r : Fin M,
      ∏ i, (if b i then (if i = r then (1 : ℂ) else 1 / 2) else (if i = r then 0 else 1)) =
        if b r then 2 * (1 / 2 : ℂ) ^ (Finset.univ.filter fun i => b i = true).card else 0 := by
    intro r
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ r]
    have hrest : ∏ i : {i // i ≠ r},
        (if b i then (if (i : Fin M) = r then (1 : ℂ) else 1 / 2) else
          (if (i : Fin M) = r then 0 else 1)) =
        ∏ i : {i // i ≠ r}, (if b i then (1 / 2 : ℂ) else 1) :=
      Finset.prod_congr rfl fun i _ => by simp only [ite_eq_right i.2]
    rw [hrest]
    have hW' := hW
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ r] at hW'
    cases hb : b r
    · simp
    · rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, ite_eq_left rfl]
      rw [ite_eq_left hb] at hW'
      linear_combination 2 * hW'
  simp only [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  generalize (Finset.univ.filter fun i => b i = true).card = k
  unfold eigVal
  push_cast
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, _root_.one_div_pow]
    field_simp
    ring

lemma qOp_eq {M : ℕ} : qOp G e M = ∑ b : Fin M → Bool,
    ((eigVal (Finset.univ.filter fun i => b i = true).card : ℝ) : ℂ) • eigProj G e b := by
  simp only [qOp, eigProj]
  have hr : ∀ r : Fin M,
      (piTensor fun i => if i = r then 1 - gProj G e else (1 / 2 : ℂ) • (1 + gProj G e)) =
        piTensor (fun i => (if i = r then (0 : ℂ) else 1) • gProj G e +
          (if i = r then (1 : ℂ) else 1 / 2) • (1 - gProj G e)) := by
    intro r
    congr 1
    funext i
    split_ifs <;> module
  simp only [hr, piTensor_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, coeff_eq]

/-- **The claim `Spectrum`** (the Appendix). -/
theorem spectrum : Spectrum.{u} := by
  intro V _ _ G _ n e M
  exact ⟨qOp_eq, fun b => ⟨eigProj_isHermitian b, eigProj_mul_self b⟩,
    fun _ _ h => eigProj_mul_ne h, sum_eigProj, eigVal_bounds⟩

/-! ## `Soundness` -/

lemma trace_eigProj_mul_nonneg {M : ℕ} {ρ : ROp n M} (hρ : ρ.PosSemidef) (b : Fin M → Bool) :
    0 ≤ trace (eigProj G e b * ρ) := by
  have h : trace (eigProj G e b * ρ) = trace ((eigProj G e b)ᴴ * ρ * eigProj G e b) := by
    calc trace (eigProj G e b * ρ) = trace ((eigProj G e b * eigProj G e b) * ρ) := by
          rw [eigProj_mul_self]
      _ = trace (eigProj G e b * (eigProj G e b * ρ)) := by rw [mul_assoc]
      _ = trace ((eigProj G e b * ρ) * eigProj G e b) := trace_mul_comm _ _
      _ = trace ((eigProj G e b)ᴴ * ρ * eigProj G e b) := by rw [(eigProj_isHermitian b).eq]
  rw [h]
  exact (hρ.conjTranspose_mul_mul_same _).trace_nonneg

/-- **The claim `Soundness`** (Eq. (9)). -/
theorem soundness : Soundness.{u} := by
  intro V _ _ G _ n e M ρ hM hρ
  have h7 := (failTrace V G n e M ρ).1
  have ht : ∀ b : Fin M → Bool, 0 ≤ (trace (eigProj G e b * ρ)).re ∧
      (trace (eigProj G e b * ρ)).im = 0 := fun b => by
    have := Complex.nonneg_iff.1 (trace_eigProj_mul_nonneg (G := G) (e := e) hρ.1 b)
    exact ⟨this.1, this.2.symm⟩
  have hre : ∑ b : Fin M → Bool, (trace (eigProj G e b * ρ)).re = 1 := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sum_eigProj, Matrix.one_mul, hρ.2,
      Complex.one_re]
  have hM' : ((M : ℂ))⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h7, qOp_eq, Finset.sum_mul, trace_sum, hM']
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_⟩
  · simp [ht]
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ =>
      mul_nonneg (eigVal_bounds _).1 (ht b).1)
  · calc (M : ℝ)⁻¹ * ∑ b : Fin M → Bool,
          eigVal (Finset.univ.filter fun i => b i = true).card * (trace (eigProj G e b * ρ)).re
        ≤ (M : ℝ)⁻¹ * ∑ b : Fin M → Bool, (trace (eigProj G e b * ρ)).re :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
            mul_le_of_le_one_left (ht b).1 (eigVal_bounds _).2) (by positivity)
      _ = 1 / M := by rw [hre, mul_one, one_div]

end

end QCertBench.GRAPHCERT
