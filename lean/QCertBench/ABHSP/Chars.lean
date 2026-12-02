import QCertBench.ABHSP.Statement
import QCertBench.CONV.Basic

/-!
# ABHSP: characters, `F_G` and the orthogonal subgroup (Lomont §3.5.1–3.5.2)

Proofs of `CharacterLaws`, `TensorQFT`, `Theorem39`, `Theorem310`, `Theorem311` and `ShiftLaw`.
-/

namespace QCertBench.ABHSP

open Matrix Finset QCertBench.DFT
open scoped Classical

noncomputable section

variable {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]

/-! ## Characters: (46), (49), (50) -/

lemma chi_add_right (g h h' : Grp N) : chi N g (h + h') = chi N g h * chi N g h' := by
  simp only [chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact CONV.root_pow_mul_val_add (N j) (g j) (h j) (h' j)

omit [∀ j, NeZero (N j)] in
lemma chi_comm (g h : Grp N) : chi N g h = chi N h g := by
  simp only [chi]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_comm]

lemma chi_add_left (g g' h : Grp N) : chi N (g + g') h = chi N g h * chi N g' h := by
  rw [chi_comm, chi_add_right, chi_comm N h, chi_comm N h]

lemma chi_zero_right (g : Grp N) : chi N g 0 = 1 := by
  simp [chi]

lemma chi_zero_left (h : Grp N) : chi N 0 h = 1 := by
  rw [chi_comm, chi_zero_right]

omit [∀ j, NeZero (N j)] in
lemma chi_ne_zero (g h : Grp N) : chi N g h ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (root_ne_zero _)

omit [∀ j, NeZero (N j)] in
lemma norm_chi (g h : Grp N) : ‖chi N g h‖ = 1 := by
  simp [chi, norm_root]

lemma chi_neg_right (g h : Grp N) : chi N g (-h) = (chi N g h)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← chi_add_right, neg_add_cancel, chi_zero_right]

lemma chi_neg_left (g h : Grp N) : chi N (-g) h = (chi N g h)⁻¹ := by
  rw [chi_comm, chi_neg_right, chi_comm]

lemma chi_sub_right (g h h' : Grp N) : chi N g (h - h') = chi N g h * (chi N g h')⁻¹ := by
  rw [sub_eq_add_neg, chi_add_right, chi_neg_right]

theorem characterLaws : CharacterLaws := by
  intro k N _ g h h'
  exact ⟨chi_add_right N g h h', chi_comm N g h, chi_neg_right N g h⟩

/-! ## Theorem 3.9 -/

/-- One factor of (54): `∑_{x ∈ ℤ_n} ω_n^{ax}` is `n` if `a = 0` and `0` otherwise. -/
lemma sum_root_pow (n : ℕ) [NeZero n] (a : Fin n) :
    ∑ x : Fin n, root n ^ ((a : ℕ) * (x : ℕ)) = if a = 0 then (n : ℂ) else 0 := by
  have h := sum_star_root_pow_mul_root_pow n 0 a
  simp only [Fin.val_zero, mul_zero, pow_zero, star_one, one_mul] at h
  simp_rw [mul_comm (a : ℕ)]
  rw [h]
  simp only [eq_comm]

omit [∀ j, NeZero (N j)] in
lemma prod_ite_eq (a : Grp N) [∀ j, NeZero (N j)] :
    (∏ j, if a j = 0 then (N j : ℂ) else 0) = if a = 0 then ((∏ j, N j : ℕ) : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [if_neg ha]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    have hj' : a j ≠ 0 := by simpa using hj
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj')

/-- **Lomont Theorem 3.9, (52)–(54)**, for `χ = χ_h`. -/
lemma sum_chi (h : Grp N) :
    ∑ g, chi N h g = if h = 0 then (Fintype.card (Grp N) : ℂ) else 0 := by
  simp only [chi]
  rw [← Fintype.prod_sum (fun j (x : Fin (N j)) => root (N j) ^ ((h j : ℕ) * (x : ℕ)))]
  simp_rw [sum_root_pow]
  rw [prod_ite_eq, card_grp]

theorem theorem39 : Theorem39 := by
  intro k N _ h
  exact sum_chi N h

/-! ## `F_G = ⊗ F_{N_j}` -/

omit [∀ j, NeZero (N j)] in
lemma scale_card_eq_prod :
    ((Real.sqrt (Fintype.card (Grp N)) : ℝ) : ℂ)⁻¹ = ∏ j, ((Real.sqrt (N j) : ℝ) : ℂ)⁻¹ := by
  rw [card_grp, Nat.cast_prod, Real.sqrt_prod _ (fun j _ => Nat.cast_nonneg (N j))]
  push_cast
  rw [Finset.prod_inv_distrib]

theorem tensorQFT : TensorQFT := by
  intro k N _
  refine ⟨?_, fourier_mem_unitaryGroup N⟩
  ext g h
  simp only [fourier, piKron, of_apply, chi, dft_apply, scale, Finset.prod_mul_distrib]
  rw [scale_card_eq_prod]

/-! ## The orthogonal subgroup and Theorem 3.10 -/

/-- `S^⊥` as a subgroup (Lomont, after (51)). -/
def orthSub (S : Set (Grp N)) : AddSubgroup (Grp N) where
  carrier := orth N S
  zero_mem' := fun h _ => chi_zero_left N h
  add_mem' := fun {a b} ha hb h hh => by
    rw [chi_add_left, ha h hh, hb h hh, one_mul]
  neg_mem' := fun {a} ha h hh => by
    rw [chi_neg_left, ha h hh, inv_one]

@[simp]
lemma coe_orthSub (S : Set (Grp N)) : (orthSub N S : Set (Grp N)) = orth N S :=
  rfl

lemma mem_orth {S : Set (Grp N)} {g : Grp N} : g ∈ orth N S ↔ ∀ h ∈ S, chi N g h = 1 :=
  Iff.rfl

/-- The character sum over a subgroup (used in Lomont's proof of Theorem 3.11 through Theorem 3.9,
ABHSP-3): `∑_{h∈H} χ_g(h)` is `|H|` if `g ∈ H^⊥` and `0` otherwise, by the translation argument. -/
lemma sum_indicator_chi (H : AddSubgroup (Grp N)) (g : Grp N) :
    ∑ h, (H : Set (Grp N)).indicator (chi N g) h =
      if g ∈ orth N H then (Nat.card H : ℂ) else 0 := by
  classical
  split_ifs with hg
  · have : ∀ h, (H : Set (Grp N)).indicator (chi N g) h =
        if h ∈ H then (1 : ℂ) else 0 := by
      intro h
      by_cases hh : h ∈ H
      · rw [Set.indicator_of_mem (SetLike.mem_coe.2 hh), if_pos hh, hg h hh]
      · rw [Set.indicator_of_notMem (fun h' => hh (SetLike.mem_coe.1 h')), if_neg hh]
    simp_rw [this]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · obtain ⟨h0, hh0, hc⟩ : ∃ h0 ∈ (H : Set (Grp N)), chi N g h0 ≠ 1 := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      exact hg hcon
    set ind := (H : Set (Grp N)).indicator (chi N g) with hind
    have key : ∀ h, ind (h0 + h) = chi N g h0 * ind h := by
      intro h
      by_cases hh : h ∈ (H : Set (Grp N))
      · have hmem : h0 + h ∈ (H : Set (Grp N)) := H.add_mem hh0 hh
        rw [hind, Set.indicator_of_mem hmem, Set.indicator_of_mem hh, chi_add_right]
      · have hmem : h0 + h ∉ (H : Set (Grp N)) := fun h' => hh (by
          have := H.sub_mem h' hh0
          rwa [add_sub_cancel_left] at this)
        rw [hind, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hh, mul_zero]
    have hS : ∑ h, ind h = chi N g h0 * ∑ h, ind h := by
      calc ∑ h, ind h = ∑ h, ind (h0 + h) :=
            (Fintype.sum_equiv (Equiv.addLeft h0) (fun h => ind (h0 + h)) ind (fun _ => rfl)).symm
        _ = ∑ h, chi N g h0 * ind h := Finset.sum_congr rfl fun h _ => key h
        _ = chi N g h0 * ∑ h, ind h := (Finset.mul_sum _ _ _).symm
    have h1 : (1 - chi N g h0) * ∑ h, ind h = 0 := by
      rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hc
    · exact h

lemma card_filter_mem (s : Set (Grp N)) [DecidablePred (· ∈ s)] :
    #(Finset.univ.filter (· ∈ s)) = Nat.card s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Lomont Theorem 3.10 (55)**, in the cardinality form: `|H| · |H^⊥| = |G|`. -/
lemma card_mul_card_orth (H : AddSubgroup (Grp N)) :
    Nat.card H * Nat.card (orth N H) = Fintype.card (Grp N) := by
  classical
  have hsum : ∑ g, ∑ h, (H : Set (Grp N)).indicator (chi N g) h =
      ((Nat.card H * Nat.card (orth N H) : ℕ) : ℂ) := by
    simp_rw [sum_indicator_chi]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_mem]
    push_cast
    ring
  have hswap : ∑ g, ∑ h, (H : Set (Grp N)).indicator (chi N g) h =
      (Fintype.card (Grp N) : ℂ) := by
    rw [Finset.sum_comm]
    have : ∀ h, ∑ g, (H : Set (Grp N)).indicator (chi N g) h =
        if h = 0 then (Fintype.card (Grp N) : ℂ) else 0 := by
      intro h
      by_cases hh : h ∈ (H : Set (Grp N))
      · simp_rw [Set.indicator_of_mem hh]
        simp_rw [chi_comm N _ h]
        exact sum_chi N h
      · have h0 : h ≠ 0 := fun e => hh (e ▸ H.zero_mem)
        simp_rw [Set.indicator_of_notMem hh]
        simp [h0]
    simp_rw [this]
    simp
  exact_mod_cast hsum.symm.trans hswap

lemma card_orth_eq (H : AddSubgroup (Grp N)) :
    Nat.card (orth N H) = Nat.card (Grp N ⧸ H) := by
  have h1 := card_mul_card_orth N H
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  rw [Nat.card_eq_fintype_card (α := Grp N)] at h2
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [h2, mul_comm (Nat.card (Grp N ⧸ H))] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

lemma subset_orth_orth (S : Set (Grp N)) : S ⊆ orth N (orth N S) :=
  fun h hh g hg => by rw [chi_comm]; exact hg h hh

lemma orth_orth (H : AddSubgroup (Grp N)) : orth N (orth N H) = H := by
  have hO : Nat.card (orth N H) * Nat.card (orth N (orth N H)) = Fintype.card (Grp N) :=
    card_mul_card_orth N (orthSub N H)
  have hH := card_mul_card_orth N H
  have : Nonempty (orth N H) := ⟨⟨0, fun h _ => chi_zero_left N h⟩⟩
  have hpos : 0 < Nat.card (orth N H) := Nat.card_pos
  have hcard : Nat.card (orth N (orth N H)) = Nat.card H := by
    have : Nat.card (orth N H) * Nat.card (orth N (orth N H)) =
        Nat.card (orth N H) * Nat.card H := by
      rw [hO, ← hH, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  symm
  refine Set.eq_of_subset_of_ncard_le (subset_orth_orth N H) ?_
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard]
  rfl

theorem theorem310 : Theorem310 := by
  intro k N _ H
  exact ⟨⟨orthSub N H, rfl⟩, card_orth_eq N H, orth_orth N H⟩

/-! ## Theorem 3.11 -/

lemma real_scale_identity {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (Real.sqrt (a * b))⁻¹ * (Real.sqrt a)⁻¹ * a = (Real.sqrt b)⁻¹ := by
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  rw [Real.sqrt_mul ha.le, mul_inv]
  calc (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ * (Real.sqrt a)⁻¹ * a
      = (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ * (Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a) := by
        rw [hsq]
    _ = (Real.sqrt b)⁻¹ * ((Real.sqrt a)⁻¹ * Real.sqrt a) * ((Real.sqrt a)⁻¹ * Real.sqrt a) := by
        ring
    _ = (Real.sqrt b)⁻¹ := by rw [inv_mul_cancel₀ hsa, mul_one, mul_one]

/-- **Lomont Theorem 3.11, (60)**: `F_G |H⟩ = |H^⊥⟩`. -/
lemma fourier_setKet (H : AddSubgroup (Grp N)) :
    fourier N *ᵥ setKet N H = setKet N (orth N H) := by
  funext g
  have hterm : ∀ h, fourier N g h * setKet N H h =
      (((Real.sqrt (Fintype.card (Grp N)) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Nat.card H) : ℝ) : ℂ)⁻¹) *
        (H : Set (Grp N)).indicator (chi N g) h := by
    intro h
    by_cases hh : h ∈ (H : Set (Grp N))
    · simp only [setKet, fourier, of_apply, Set.indicator_of_mem hh]
      have : Nat.card (H : Set (Grp N)) = Nat.card H := rfl
      rw [this]
      ring
    · simp only [setKet, Set.indicator_of_notMem hh, mul_zero]
  simp only [mulVec, dotProduct]
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_indicator_chi]
  simp only [setKet]
  by_cases hg : g ∈ orth N H
  · rw [if_pos hg, Set.indicator_of_mem hg]
    have hpos : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
    have hcard : (Fintype.card (Grp N) : ℝ) = (Nat.card H : ℝ) * (Nat.card (orth N H) : ℝ) := by
      rw [← card_mul_card_orth N H]
      push_cast
      ring
    rw [hcard]
    have := real_scale_identity hpos (Nat.cast_nonneg (Nat.card (orth N H)))
    have hc : (((Real.sqrt ((Nat.card H : ℝ) * (Nat.card (orth N H) : ℝ)))⁻¹ *
        (Real.sqrt (Nat.card H))⁻¹ * (Nat.card H : ℝ) : ℝ) : ℂ) =
        (((Real.sqrt (Nat.card (orth N H)))⁻¹ : ℝ) : ℂ) := by rw [this]
    push_cast at hc
    rw [← hc]
  · rw [if_neg hg, Set.indicator_of_notMem hg, mul_zero]

theorem theorem311 : Theorem311 := by
  intro k N _ H
  exact fourier_setKet N H

/-! ## Theorem 3.12 (69) -/

/-- **Lomont Theorem 3.12, (69)**: `F_G τ_t = φ_t F_G`, by Lomont's chain read entrywise. -/
lemma fourier_mul_transl (t : Grp N) : fourier N * transl N t = phaseOp N t * fourier N := by
  ext g x
  rw [mul_apply, phaseOp, diagonal_mul]
  simp only [transl, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  simp only [fourier, of_apply, chi_add_right]
  ring

theorem shiftLaw : ShiftLaw := by
  intro k N _ t
  exact fourier_mul_transl N t

end

end QCertBench.ABHSP
