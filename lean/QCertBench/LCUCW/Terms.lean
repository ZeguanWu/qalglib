import QCertBench.LCUCW.Generic

/-!
# LCUCW: the terms of `V`

Bookkeeping for `posTerms`, `negTerms`, `absTerms`: their weights and combinations as sums over `q`
(`∑_{C_q>0} C_q`, `∑_{C_q>0} C_q U_q`, …), `‖C‖₁ = ∑_{C_q>0} C_q + ∑_{C_q<0} |C_q|`,
`V = ∑_{C_q>0} C_q U_q − ∑_{C_q<0} |C_q| U_q`, membership, and lengths.
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCU2
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Lists -/

lemma sum_filter_map {α β : Type*} [AddCommMonoid β] (l : List α) (p : α → Bool) (g : α → β) :
    ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih]

lemma length_filter_add_of {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, (p a = true ∧ q a = false) ∨ (p a = false ∧ q a = true)) :
    (l.filter p).length + (l.filter q).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rcases h a (by simp) with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

lemma lift_zero' {m : ℕ} (j : ℕ) : lift m j (0 : Op m) = 0 := by
  have h := lift_smul (m := m) j 0 0
  rwa [zero_smul, zero_smul] at h

lemma wsum_map_lift {m : ℕ} (j : ℕ) (L : List (ℝ × Op m)) :
    wsum (L.map fun t => (t.1, lift m j t.2)) = wsum L := by
  simp [wsum, List.map_map, Function.comp_def]

lemma lcomb_map_lift {m : ℕ} (j : ℕ) (L : List (ℝ × Op m)) :
    lcomb (L.map fun t => (t.1, lift m j t.2)) = lift m j (lcomb L) := by
  induction L with
  | nil => simp [lcomb, lift_zero']
  | cons t L ih => rw [List.map_cons, lcomb_cons, lcomb_cons, ih, lift_add, lift_smul]

lemma nAdd_eq {m : ℕ} : ∀ L : List (ℝ × Op m), nAdd L = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: y :: L => by
    show nAdd (y :: L) + 1 = _
    rw [nAdd_eq (y :: L)]
    simp

lemma wsum_pos' {m : ℕ} (L : List (ℝ × Op m)) (hL : L ≠ []) (h : ∀ t ∈ L, 0 < t.1) :
    0 < wsum L := by
  obtain ⟨t, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  exact wsum_pos t L h

theorem convex_bound' {m : ℕ} (Δ : ℝ) (ψ : State m) (hψ : ‖ψ‖ = 1) (L : List (ℝ × Op m))
    (hL : L ≠ []) (hp : ∀ u ∈ L, 0 < u.1) (hu : ∀ u ∈ L, u.2 ∈ unitaryGroup (Qubits m) ℂ)
    (hΔ : ∀ u ∈ L, ∀ u' ∈ L, ‖u.2 - u'.2‖ ≤ Δ) :
    1 - ‖act (((wsum L : ℝ) : ℂ)⁻¹ • lcomb L) ψ‖ ^ 2 ≤ nAdd L * Δ ^ 2 / 4 := by
  obtain ⟨t, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  exact convex_bound Δ ψ hψ t L hp hu hΔ

/-! ## The terms -/

section Terms

variable {n K : ℕ} (C : Fin K → ℝ) (U : Fin K → Op n)

/-- `∑_{C_q>0} C_q`. -/
def sP : ℝ :=
  ∑ q, if 0 < C q then C q else 0

/-- `∑_{C_q<0} |C_q|`. -/
def sN : ℝ :=
  ∑ q, if C q < 0 then |C q| else 0

/-- `∑_{C_q>0} C_q U_q`. -/
def vP : Op n :=
  ∑ q, if 0 < C q then ((C q : ℝ) : ℂ) • U q else 0

/-- `∑_{C_q<0} |C_q| U_q`. -/
def vN : Op n :=
  ∑ q, if C q < 0 then ((|C q| : ℝ) : ℂ) • U q else 0

/-- `A`, the normalized positive part: the block of `W_A`. -/
def aOp : Op n :=
  ((sP C : ℝ) : ℂ)⁻¹ • vP C U

/-- `B`, the normalized negative part: the block of `W_B`. -/
def bOp : Op n :=
  ((sN C : ℝ) : ℂ)⁻¹ • vN C U

lemma kappa_eq : kappa C = sP C / sN C :=
  rfl

lemma wsum_posTerms : wsum (posTerms C U) = sP C := by
  rw [wsum, posTerms, List.map_map, sum_filter_map, sP, Fin.sum_univ_def]
  simp [Function.comp_def]

lemma lcomb_posTerms : lcomb (posTerms C U) = vP C U := by
  rw [lcomb, posTerms, List.map_map, sum_filter_map, vP, Fin.sum_univ_def]
  simp [Function.comp_def]

lemma wsum_negTerms : wsum (negTerms C U) = sN C := by
  rw [wsum, negTerms, List.map_map, sum_filter_map, sN, Fin.sum_univ_def]
  simp [Function.comp_def]

lemma lcomb_negTerms : lcomb (negTerms C U) = vN C U := by
  rw [lcomb, negTerms, List.map_map, sum_filter_map, vN, Fin.sum_univ_def]
  simp [Function.comp_def]

lemma wsum_absTerms : wsum (absTerms C U) = cNorm C := by
  rw [wsum, absTerms, List.map_map, cNorm, Fin.sum_univ_def]
  rfl

lemma lcomb_absTerms : lcomb (absTerms C U) = ∑ q, ((|C q| : ℝ) : ℂ) • U q := by
  rw [lcomb, absTerms, List.map_map, Fin.sum_univ_def]
  rfl

lemma cNorm_eq : cNorm C = sP C + sN C := by
  rw [cNorm, sP, sN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy (C q) 0 with h | h | h
  · simp [h, not_lt.2 h.le]
  · simp [h]
  · simp [h, not_lt.2 h.le, abs_of_pos h]

lemma vOp_eq : vOp C U = vP C U - vN C U := by
  rw [vOp, vP, vN, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy (C q) 0 with h | h | h
  · simp [h, not_lt.2 h.le, abs_of_neg h]
  · simp [h]
  · simp [h, not_lt.2 h.le]

lemma sP_pos (h : ∃ q, 0 < C q) : 0 < sP C := by
  obtain ⟨q, hq⟩ := h
  have hle : (if 0 < C q then C q else 0) ≤ sP C :=
    Finset.single_le_sum (f := fun q => if 0 < C q then C q else 0)
      (fun i _ => by split_ifs with hi; exacts [hi.le, le_rfl]) (Finset.mem_univ q)
  rw [if_pos hq] at hle
  linarith

lemma sN_pos (h : ∃ q, C q < 0) : 0 < sN C := by
  obtain ⟨q, hq⟩ := h
  have hle : (if C q < 0 then |C q| else 0) ≤ sN C :=
    Finset.single_le_sum (f := fun q => if C q < 0 then |C q| else 0)
      (fun i _ => by split_ifs; exacts [abs_nonneg _, le_rfl]) (Finset.mem_univ q)
  rw [if_pos hq] at hle
  have : 0 < |C q| := abs_pos.2 hq.ne
  linarith

lemma cNorm_pos_of (q : Fin K) (hq : C q ≠ 0) : 0 < cNorm C := by
  have hle : |C q| ≤ cNorm C :=
    Finset.single_le_sum (f := fun q => |C q|) (fun i _ => abs_nonneg _) (Finset.mem_univ q)
  have : 0 < |C q| := abs_pos.2 hq
  linarith

lemma mem_posTerms {t : ℝ × Op n} (ht : t ∈ posTerms C U) : ∃ q, 0 < C q ∧ t = (C q, U q) := by
  simp only [posTerms, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  exact ⟨q, hq, rfl⟩

lemma mem_negTerms {t : ℝ × Op n} (ht : t ∈ negTerms C U) : ∃ q, C q < 0 ∧ t = (|C q|, U q) := by
  simp only [negTerms, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  exact ⟨q, hq, rfl⟩

lemma mem_absTerms {t : ℝ × Op n} (ht : t ∈ absTerms C U) : ∃ q, t = (|C q|, U q) := by
  simp only [absTerms, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨q, rfl⟩ := ht
  exact ⟨q, rfl⟩

lemma self_mem_posTerms {q : Fin K} (hq : 0 < C q) : (C q, U q) ∈ posTerms C U := by
  simp only [posTerms, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨q, hq, rfl⟩

lemma self_mem_negTerms {q : Fin K} (hq : C q < 0) : (|C q|, U q) ∈ negTerms C U := by
  simp only [negTerms, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨q, hq, rfl⟩

lemma self_mem_absTerms (q : Fin K) : (|C q|, U q) ∈ absTerms C U := by
  simp only [absTerms, List.mem_map, List.mem_finRange, true_and]
  exact ⟨q, rfl⟩

lemma length_terms (hC : ∀ q, C q ≠ 0) :
    (posTerms C U).length + (negTerms C U).length = K := by
  simp only [posTerms, negTerms, List.length_map]
  rw [length_filter_add_of, List.length_finRange]
  intro q _
  rcases lt_or_gt_of_ne (hC q) with h | h
  · right
    simp [h, not_lt.2 h.le]
  · left
    simp [h, not_lt.2 h.le]

lemma length_absTerms : (absTerms C U).length = K := by
  simp [absTerms]

end Terms

end

end QCertBench.LCUCW
