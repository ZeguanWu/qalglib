import QCertBench.GRAPHCERT.Core

/-!
# GRAPHCERT: sanity checks

* **The hypotheses can hold.** `I ∈ 𝒮` (`one_mem_stabFin`), so keys exist for every `M ≥ 1`
  (`key_exists`); the maximally mixed state `I/2^{nM}` is a density operator on the `M` systems
  (`maxMixed_isDensity`), so `Soundness` applies to at least one state for every `M ≥ 1`.
* **The Appendix's "always below one" is false** (`appendix_below_one_false`, issue GS-10): the
  eigenvalue `k/2^{k−1}` equals `1` at `k = 1` (and at `k = 2`), so `Spectrum` states "at most one".
-/

namespace QCertBench.GRAPHCERT

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem one_mem_stabFin (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n) :
    (1 : UOp n) ∈ stabFin G e := by
  rw [stabFin, Set.Finite.mem_toFinset]
  exact (graphStabilizer G e).one_mem

/-- A key `{r, t}` exists for every kept copy `r` (take `t i = I`). -/
theorem key_exists (G : SimpleGraph V) [DecidableRel G.Adj] {n M : ℕ} (e : V ≃ Fin n)
    (r : Fin M) : Nonempty ({i // i ≠ r} → stabFin G e) :=
  ⟨fun _ => ⟨1, one_mem_stabFin G e⟩⟩

/-- The maximally mixed state on the `M` systems is a density operator. -/
theorem maxMixed_isDensity (n M : ℕ) :
    IsDensity (((Fintype.card (Reg n M) : ℂ)⁻¹) • (1 : ROp n M)) := by
  have hpos : (0 : ℝ) < Fintype.card (Reg n M) := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_⟩
  · have h0 : (0 : ℂ) ≤ (Fintype.card (Reg n M) : ℂ)⁻¹ := by
      rw [show (Fintype.card (Reg n M) : ℂ)⁻¹ = (((Fintype.card (Reg n M) : ℝ)⁻¹ : ℝ) : ℂ) by
        push_cast; rfl]
      exact Complex.zero_le_real.2 (by positivity)
    exact PosSemidef.one.smul h0
  · rw [trace_smul, trace_one, smul_eq_mul]
    have : (Fintype.card (Reg n M) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

/-- **The printed "always below one" is false** (MK18 p. 6; issue GS-10): `k/2^{k−1} = 1` at
`k = 1`. -/
theorem appendix_below_one_false : ¬ ∀ k : ℕ, 1 ≤ k → eigVal k < 1 := by
  intro h
  have := h 1 le_rfl
  norm_num [eigVal] at this

/-- `k/2^{k−1} = 1` at `k = 2` as well. -/
theorem eigVal_two : eigVal 2 = 1 := by
  norm_num [eigVal]

/-! ## GS-10: the printed Eqs. (5)–(6) are not the output conditioned on accept

MK18 p. 2: "In order to bound (3) we only need to consider the output state conditioned on accept,
let us denote it by `ρ_ACC`", with (5) `ρ_ACC = ∑_r ∑_t (1/M)(1/|S|^{M−1}) ρ_{r,t}` and (6)
`ρ_{r,t} = Tr_{r^c}(M^{r,t}_accept ρ)/Tr(M^{r,t}_accept ρ)` (`rhoAccPrinted`). The output conditioned
on accept is the accept branch of `ρ_out` divided by its trace (`rhoAccCond`), which weights each key
by its acceptance probability. **They differ** (`printedConditional_false`): one vertex, `M = 2`,
`ρ = |G⟩⟨G| ⊗ I/2`. The printed `ρ_ACC` is `½|G⟩⟨G| + ¼I` and gives the kept copy weight `1/4`
outside `|G⟩`; the conditional state is `(3/7)|G⟩⟨G| + (2/7)I`, with weight `2/7`. (GS-10's own
example, `ρ(1/4) ⊗ ρ(3/4)`, gives `1/2` against `13/24`.) -/

section Printed

variable {n M : ℕ}

/-- Eq. (6): the accepted output of the key `(r, t)`, normalized. -/
def rhoKeyPrinted (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (ρ : ROp n M)
    (r : Fin M) (t : {i // i ≠ r} → stabFin G e) : Op n :=
  (trace (acceptOp G e r t * ρ))⁻¹ • keepTrace r (acceptOp G e r t * ρ)

/-- Eq. (5): `ρ_ACC`, the uniform average of the normalized accepted outputs. -/
def rhoAccPrinted (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (ρ : ROp n M) : Op n :=
  ∑ r : Fin M, ∑ t : {i // i ≠ r} → stabFin G e,
    ((M : ℂ)⁻¹ * (((stabFin G e).card : ℂ) ^ (M - 1))⁻¹) • rhoKeyPrinted G e ρ r t

/-- The accept branch of `ρ_out` (Eq. (3)): `(1/|K|) ∑_k Tr_{r^c}(M^k ρ)`. -/
def accBranch (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (ρ : ROp n M) : Op n :=
  ((M : ℂ) * ((stabFin G e).card : ℂ) ^ (M - 1))⁻¹ •
    ∑ r : Fin M, ∑ t : {i // i ≠ r} → stabFin G e, keepTrace r (acceptOp G e r t * ρ)

/-- The output conditioned on accept: the accept branch divided by its trace. -/
def rhoAccCond (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (ρ : ROp n M) : Op n :=
  (trace (accBranch G e ρ))⁻¹ • accBranch G e ρ

lemma keepTrace_sum {T : Type*} [Fintype T] (r : Fin M) (X : T → ROp n M) :
    keepTrace r (∑ t, X t) = ∑ t, keepTrace r (X t) := by
  ext a b
  simp only [keepTrace, of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

lemma keepTrace_smul (r : Fin M) (c : ℂ) (X : ROp n M) :
    keepTrace r (c • X) = c • keepTrace r X := by
  ext a b
  simp [keepTrace, Finset.mul_sum]

/-- `(Tr ⊗ᵢ Bᵢ)⁻¹ Tr_{r^c}(⊗ᵢ Bᵢ) = B_r` when `Tr B_r = 1` and the other traces do not vanish. -/
lemma normalize_piTensor (r : Fin M) (B : Fin M → Op n)
    (hc : ∏ i : {i // i ≠ r}, trace (B i) ≠ 0) (htr : trace (B r) = 1) :
    (trace (piTensor B))⁻¹ • keepTrace r (piTensor B) = B r := by
  rw [keepTrace_piTensor, trace_piTensor, Fintype.prod_eq_mul_prod_subtype_ne _ r, htr, one_mul,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

end Printed

/-- `Tr((S + I)/2) ≥ 1` for `S ∈ 𝒮`: the projector contains `|G⟩⟨G|`. -/
lemma one_le_re_trace_half (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n)
    {S : UOp n} (hS : S ∈ graphStabilizer G e) :
    1 ≤ (trace ((1 / 2 : ℂ) • ((S : Op n) + 1))).re := by
  set Pr : Op n := (1 / 2 : ℂ) • ((S : Op n) + 1) with hPr
  have hm := measProjector V G n e S (mem_stabFin.2 hS)
  have hherm : Pr.IsHermitian := hm.1
  have hidem : Pr * Pr = Pr := hm.2.1
  have h1 : Pr * gProj G e = gProj G e := half_mul_gProj hS
  have hsplit : trace Pr = trace (Pr * gProj G e) + trace (Pr * (1 - gProj G e)) := by
    rw [← trace_add, ← mul_add, add_sub_cancel, mul_one]
  have hpsd : (1 - gProj G e).PosSemidef := by
    have h : 1 - gProj G e = (1 - gProj G e)ᴴ * (1 - gProj G e) := by
      rw [conjTranspose_sub, conjTranspose_one, gProj_isHermitian.eq, compl_mul_self]
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  have h2 : 0 ≤ trace (Pr * (1 - gProj G e)) := by
    have h : trace (Pr * (1 - gProj G e)) = trace (Prᴴ * (1 - gProj G e) * Pr) := by
      calc trace (Pr * (1 - gProj G e)) = trace (Pr * Pr * (1 - gProj G e)) := by rw [hidem]
        _ = trace (Pr * (Pr * (1 - gProj G e))) := by rw [mul_assoc]
        _ = trace (Pr * (1 - gProj G e) * Pr) := trace_mul_comm _ _
        _ = trace (Prᴴ * (1 - gProj G e) * Pr) := by rw [hherm.eq]
    rw [h]
    exact (hpsd.conjTranspose_mul_mul_same Pr).trace_nonneg
  rw [hsplit, h1, trace_gProj, Complex.add_re, Complex.one_re]
  linarith [(Complex.nonneg_iff.1 h2).1]

/-- **Eqs. (5)–(6) as printed**: `ρ_ACC` is the output conditioned on accept. -/
def PrintedConditional : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (e : V ≃ Fin n) (M : ℕ) (ρ : ROp n M),
    IsDensity ρ → trace (accBranch G e ρ) ≠ 0 → rhoAccPrinted G e ρ = rhoAccCond G e ρ

section Example

/-- The graph with one vertex. -/
abbrev G1 : SimpleGraph (Fin 1) := ⊥

instance decG1 : DecidableRel G1.Adj := fun _ _ => isFalse (by simp [G1])

/-- `|G⟩⟨G|` for one vertex, on one wire. -/
abbrev P1 : Op 1 := gProj G1 (Equiv.refl (Fin 1))

/-- `ρ = |G⟩⟨G| ⊗ I/2` on `M = 2` systems. -/
abbrev ρ0 : ROp 1 2 := piTensor ![P1, (1 / 2 : ℂ) • 1]

lemma trace_one1 : trace (1 : Op 1) = 2 := by
  simp [trace_one]

lemma card_stabFin1 : (stabFin G1 (Equiv.refl (Fin 1))).card = 2 := by
  rw [card_stabFin]
  simp

lemma prod_ne0 (f : Fin 2 → ℂ) : ∏ i : {i : Fin 2 // i ≠ 0}, f i = f 1 := by
  rw [← Finset.prod_subtype ({1} : Finset (Fin 2)) (fun x => by fin_cases x <;> simp) f,
    Finset.prod_singleton]

lemma prod_ne1 (f : Fin 2 → ℂ) : ∏ i : {i : Fin 2 // i ≠ 1}, f i = f 0 := by
  rw [← Finset.prod_subtype ({0} : Finset (Fin 2)) (fun x => by fin_cases x <;> simp) f,
    Finset.prod_singleton]

lemma card_keys (r : Fin 2) :
    Fintype.card ({i // i ≠ r} → stabFin G1 (Equiv.refl (Fin 1))) = 2 := by
  rw [Fintype.card_fun, Fintype.card_coe, card_stabFin1]
  fin_cases r <;> rfl

lemma keepTrace_two0 (B : Fin 2 → Op 1) : keepTrace 0 (piTensor B) = trace (B 1) • B 0 := by
  rw [keepTrace_piTensor, prod_ne0 (fun i => trace (B i))]

lemma keepTrace_two1 (B : Fin 2 → Op 1) : keepTrace 1 (piTensor B) = trace (B 0) • B 1 := by
  rw [keepTrace_piTensor, prod_ne1 (fun i => trace (B i))]

lemma normalize_two0 (B : Fin 2 → Op 1) (hc : trace (B 1) ≠ 0) (htr : trace (B 0) = 1) :
    (trace (piTensor B))⁻¹ • keepTrace 0 (piTensor B) = B 0 := by
  rw [keepTrace_two0, trace_piTensor, Fin.prod_univ_two, htr, one_mul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

lemma normalize_two1 (B : Fin 2 → Op 1) (hc : trace (B 0) ≠ 0) (htr : trace (B 1) = 1) :
    (trace (piTensor B))⁻¹ • keepTrace 1 (piTensor B) = B 1 := by
  rw [keepTrace_two1, trace_piTensor, Fin.prod_univ_two, htr, mul_one, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

lemma rho0_isDensity : IsDensity ρ0 := by
  have hsplit : ρ0 = (1 / 2 : ℂ) • piTensor ![P1, 1] := by
    have h := piTensor_smul ![(1 : ℂ), 1 / 2] ![P1, (1 : Op 1)]
    rw [Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h
    rw [← h]
    show piTensor ![P1, (1 / 2 : ℂ) • 1] = _
    congr 1
    funext i
    fin_cases i <;> simp
  have hE : (piTensor ![P1, (1 : Op 1)]) =
      (piTensor ![P1, (1 : Op 1)])ᴴ * piTensor ![P1, (1 : Op 1)] := by
    rw [piTensor_conjTranspose, piTensor_mul]
    congr 1
    funext i
    fin_cases i
    · simp [gProj_isHermitian.eq, gProj_mul_self]
    · simp
  refine ⟨?_, ?_⟩
  · rw [hsplit, hE]
    have h0 : (0 : ℂ) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.2 (by norm_num)
    exact (posSemidef_conjTranspose_mul_self _).smul h0
  · rw [trace_piTensor, Fin.prod_univ_two]
    simp [trace_gProj, trace_smul]

lemma trace_half_ne_zero {S : UOp 1} (hS : S ∈ graphStabilizer G1 (Equiv.refl (Fin 1))) :
    trace ((1 / 2 : ℂ) • ((S : Op 1) + 1)) ≠ 0 := by
  intro h0
  have h := one_le_re_trace_half G1 (Equiv.refl (Fin 1)) hS
  rw [h0, Complex.zero_re] at h
  norm_num at h

/-- The normalized accepted output of a key with `r = 0` is `|G⟩⟨G|`. -/
lemma rhoKey_zero (t : {i // i ≠ (0 : Fin 2)} → stabFin G1 (Equiv.refl (Fin 1))) :
    rhoKeyPrinted G1 (Equiv.refl (Fin 1)) ρ0 0 t = P1 := by
  rw [rhoKeyPrinted, acceptOp, piTensor_mul]
  refine (normalize_two0 _ ?_ ?_).trans (by simp)
  · simp only [Fin.isValue, one_ne_zero, ↓reduceDIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Matrix.mul_smul, mul_one, trace_smul, smul_eq_mul]
    exact mul_ne_zero (by norm_num) (trace_half_ne_zero (mem_stabFin.1 (t ⟨1, by decide⟩).2))
  · simp [trace_gProj]

/-- The normalized accepted output of a key with `r = 1` is `I/2`. -/
lemma rhoKey_one (t : {i // i ≠ (1 : Fin 2)} → stabFin G1 (Equiv.refl (Fin 1))) :
    rhoKeyPrinted G1 (Equiv.refl (Fin 1)) ρ0 1 t = (1 / 2 : ℂ) • 1 := by
  rw [rhoKeyPrinted, acceptOp, piTensor_mul]
  refine (normalize_two1 _ ?_ ?_).trans (by simp)
  · simp only [Fin.isValue, zero_ne_one, ↓reduceDIte, Matrix.cons_val_zero]
    rw [half_mul_gProj (mem_stabFin.1 (t ⟨0, by decide⟩).2), trace_gProj]
    exact one_ne_zero
  · simp [trace_smul]

lemma rhoAccPrinted0 :
    rhoAccPrinted G1 (Equiv.refl (Fin 1)) ρ0 = (1 / 2 : ℂ) • P1 + (1 / 4 : ℂ) • (1 : Op 1) := by
  rw [rhoAccPrinted, Fin.sum_univ_two]
  simp only [rhoKey_zero, rhoKey_one, Finset.sum_const, Finset.card_univ, card_keys,
    card_stabFin1]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

lemma accBranch0 :
    accBranch G1 (Equiv.refl (Fin 1)) ρ0 = (3 / 8 : ℂ) • P1 + (1 / 4 : ℂ) • (1 : Op 1) := by
  have hr : ∀ r : Fin 2, ∑ t : {i // i ≠ r} → stabFin G1 (Equiv.refl (Fin 1)),
      keepTrace r (acceptOp G1 (Equiv.refl (Fin 1)) r t * ρ0) =
        (2 : ℂ) • keepTrace r (piTensor fun i =>
          (if i = r then 1 else (1 / 2 : ℂ) • (1 + P1)) * ![P1, (1 / 2 : ℂ) • 1] i) := by
    intro r
    rw [← keepTrace_sum, ← Finset.sum_mul]
    simp only [acceptOp]
    rw [sum_t_piTensor, card_stabFin1, Matrix.smul_mul, keepTrace_smul, piTensor_mul]
    norm_num
  rw [accBranch, Fin.sum_univ_two, hr, hr, keepTrace_two0, keepTrace_two1, card_stabFin1]
  simp only [Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
    zero_ne_one, one_mul]
  have e1 : (1 / 2 : ℂ) • (1 + P1) * ((1 / 2 : ℂ) • (1 : Op 1)) = (1 / 4 : ℂ) • (1 + P1) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
    norm_num
  have e2 : (1 / 2 : ℂ) • (1 + P1) * P1 = P1 := by
    rw [Matrix.smul_mul, add_mul, one_mul, gProj_mul_self]
    module
  rw [e1, e2, trace_smul, trace_add, trace_one1, trace_gProj]
  norm_num
  module

lemma trace_bad (a b : ℂ) : trace ((1 - P1) * (a • P1 + b • (1 : Op 1))) = b := by
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, compl_mul_gProj, mul_one, smul_zero, zero_add,
    trace_smul, trace_sub, trace_one1, trace_gProj, smul_eq_mul]
  ring

/-- **The printed Eqs. (5)–(6) are not the output conditioned on accept** (issue GS-10). -/
theorem printedConditional_false : ¬ PrintedConditional := by
  intro h
  have htr : trace (accBranch G1 (Equiv.refl (Fin 1)) ρ0) = 7 / 8 := by
    rw [accBranch0, trace_add, trace_smul, trace_smul, trace_gProj, trace_one1]
    norm_num
  have heq := h (Fin 1) G1 1 (Equiv.refl (Fin 1)) 2 ρ0 rho0_isDensity (by rw [htr]; norm_num)
  rw [rhoAccCond, htr, rhoAccPrinted0, accBranch0, smul_add, smul_smul, smul_smul] at heq
  have hb := congrArg (fun X => trace ((1 - P1) * X)) heq
  simp only [trace_bad] at hb
  norm_num at hb

end Example

end

end QCertBench.GRAPHCERT
