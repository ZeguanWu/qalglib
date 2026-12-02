import QCertBench.ABHSP.Chars
import QCertBench.ADVPOS.Sanity

/-!
# ABHSP: one run of the algorithm (Lomont §3.5.2, steps (1)–(4))

Proof of `FourierSampling`, by Lomont's route: the state after the query is
`(1/√|T|) ∑_{t∈T} τ_t|H⟩|f(t)⟩`; Theorems 3.12 (69) and 3.11 turn it into
`(1/√|H^⊥|) ∑_{t∈T} φ_t|H^⊥⟩|f(t)⟩`; the values `f(t)`, `t ∈ T`, are distinct, so the first
register is uniform on `H^⊥`.
-/

namespace QCertBench.ABHSP

open Matrix Finset QCertBench.DFT QCertBench.ADVPOS QCertBench.HELSTROM QCertBench.DENSITY
open scoped Classical Kronecker

noncomputable section

variable {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]

/-! ## The operators on vectors -/

lemma transl_mulVec (t : Grp N) (v : Grp N → ℂ) (g : Grp N) :
    (transl N t *ᵥ v) g = v (g - t) := by
  simp only [mulVec, dotProduct, transl, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (g - t)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    rw [h]
    abel
  · simp

lemma phaseOp_mulVec (t : Grp N) (v : Grp N → ℂ) (g : Grp N) :
    (phaseOp N t *ᵥ v) g = chi N g t * v g := by
  simp [phaseOp, mulVec_diagonal]

lemma setKet_apply_mem {S : Set (Grp N)} {g : Grp N} (hg : g ∈ S) :
    setKet N S g = ((Real.sqrt (Nat.card S) : ℝ) : ℂ)⁻¹ := by
  simp [setKet, Set.indicator_of_mem hg]

omit [∀ j, NeZero (N j)] in
lemma setKet_apply_notMem {S : Set (Grp N)} {g : Grp N} (hg : g ∉ S) : setKet N S g = 0 := by
  simp [setKet, Set.indicator_of_notMem hg]

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]

omit [∀ j, NeZero (N j)] in
lemma xorQuery_mulVec (f : Grp N → Y) (φ : Grp N × Y × Unit → ℂ) (w : Grp N × Y × Unit) :
    (xorQuery Unit f *ᵥ φ) w = φ (w.1, w.2.1 - f w.1, w.2.2) := by
  simp only [mulVec, dotProduct, xorQuery, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (w.1, w.2.1 - f w.1, w.2.2)]
  · rw [if_pos]
    obtain ⟨g, y, u⟩ := w
    simp
  · rintro ⟨g', y', u'⟩ _ hne
    rw [if_neg]
    intro h
    apply hne
    obtain ⟨g, y, u⟩ := w
    have h1 : g = g' := congrArg Prod.fst h
    have h2 : y = y' + f g' := congrArg (fun p => p.2.1) h
    subst h1
    subst h2
    simp
  · simp

lemma opAct_fourierFirst (φ : EuclideanSpace ℂ (Grp N × Y × Unit)) (w : Grp N × Y × Unit) :
    opAct (fourierFirst N Y) φ w = ∑ g', fourier N w.1 g' * φ (g', w.2) := by
  rw [opAct_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ => ?_
  have : ∀ p : Y × Unit, fourierFirst N Y w (g', p) * φ (g', p) =
      if w.2 = p then fourier N w.1 g' * φ (g', w.2) else 0 := by
    intro p
    change fourier N w.1 g' * (1 : Matrix (Y × Unit) (Y × Unit) ℂ) w.2 p * φ (g', p) = _
    rw [one_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero, zero_mul]
  simp_rw [this]
  rw [Finset.sum_ite_eq]
  simp

/-! ## Transversals -/

section Transversal

variable {N}

lemma IsTransversal.card {H : AddSubgroup (Grp N)} {T : Finset (Grp N)}
    (hT : IsTransversal N H T) : T.card = Nat.card (Grp N ⧸ H) := by
  have hbij : Function.Bijective fun t : T => ((t : Grp N) : Grp N ⧸ H) := by
    constructor
    · intro a b hab
      obtain ⟨t, -, hu⟩ := hT ((a : Grp N) : Grp N ⧸ H)
      have ha := hu a ⟨a.2, rfl⟩
      have hb := hu b ⟨b.2, hab.symm⟩
      exact Subtype.ext (ha.trans hb.symm)
    · intro c
      obtain ⟨t, ⟨ht, htc⟩, -⟩ := hT c
      exact ⟨⟨t, ht⟩, htc⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma IsTransversal.eq_of_mk_eq {H : AddSubgroup (Grp N)} {T : Finset (Grp N)}
    (hT : IsTransversal N H T) {t t' : Grp N} (ht : t ∈ T) (ht' : t' ∈ T)
    (h : (t : Grp N ⧸ H) = (t' : Grp N ⧸ H)) : t = t' := by
  obtain ⟨s, -, hu⟩ := hT (t : Grp N ⧸ H)
  exact (hu t ⟨ht, rfl⟩).trans (hu t' ⟨ht', h.symm⟩).symm

lemma exists_transversal (H : AddSubgroup (Grp N)) : ∃ T, IsTransversal N H T := by
  refine ⟨Finset.univ.image fun c : Grp N ⧸ H => c.out, fun c => ⟨c.out, ⟨?_, ?_⟩, ?_⟩⟩
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
  · exact QuotientAddGroup.out_eq' c
  · rintro t ⟨ht, htc⟩
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 ht
    rw [QuotientAddGroup.out_eq'] at htc
    rw [htc]

end Transversal

/-! ## Steps (1)–(3) -/

/-- `(√(ab))⁻¹ = (√a)⁻¹ (√b)⁻¹` in `ℂ`, for natural numbers. -/
lemma csqrt_inv_mul (a b : ℕ) :
    ((Real.sqrt ((a * b : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (a : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (b : ℝ) : ℝ) : ℂ)⁻¹ := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), Complex.ofReal_mul, mul_inv]

/-- **Step (1)**: `(F_G ⊗ I)|0⟩|0⟩ = (1/√|G|) ∑_g |g⟩|0⟩`. -/
lemma state0_apply (f : Grp N → Y) (w : Grp N × Y × Unit) :
    (run N Y).stateAfter (xorQuery Unit f) 0 w =
      if w.2.1 = 0 then ((Real.sqrt (Fintype.card (Grp N)) : ℝ) : ℂ)⁻¹ else 0 := by
  rw [Algorithm.stateAfter_zero]
  change opAct (fourierFirst N Y) (EuclideanSpace.single ((0 : Grp N), (0 : Y), ()) 1) w = _
  rw [opAct_single]
  change fourier N w.1 0 * (1 : Matrix (Y × Unit) (Y × Unit) ℂ) w.2 ((0 : Y), ()) = _
  rw [one_apply]
  simp only [fourier, of_apply, chi_zero_right, mul_one]
  obtain ⟨g, y, u⟩ := w
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy]

variable {N}

/-- **Step (2)**: after the query, `(1/√|T|) ∑_{t∈T} τ_t|H⟩|f(t)⟩`. -/
lemma query_state0 {H : AddSubgroup (Grp N)} {f : Grp N → Y} (hf : SeparatesCosets N f H)
    {T : Finset (Grp N)} (hT : IsTransversal N H T) (w : Grp N × Y × Unit) :
    (xorQuery Unit f *ᵥ WithLp.ofLp ((run N Y).stateAfter (xorQuery Unit f) 0)) w =
      ∑ t ∈ T, ((Real.sqrt T.card : ℝ) : ℂ)⁻¹ *
        ((transl N t *ᵥ setKet N H) w.1 * if w.2.1 = f t then 1 else 0) := by
  rw [xorQuery_mulVec]
  change (run N Y).stateAfter (xorQuery Unit f) 0 (w.1, w.2.1 - f w.1, w.2.2) = _
  rw [state0_apply]
  simp only [sub_eq_zero]
  obtain ⟨t0, ⟨ht0, ht0c⟩, hu⟩ := hT ((w.1 : Grp N) : Grp N ⧸ H)
  have hmem : w.1 - t0 ∈ (H : Set (Grp N)) := by
    have := QuotientAddGroup.eq.1 ht0c
    rwa [neg_add_eq_sub] at this
  have hft : f t0 = f w.1 := (hf t0 w.1).2 ht0c
  rw [Finset.sum_eq_single_of_mem t0 ht0]
  · rw [transl_mulVec, setKet_apply_mem N hmem, hft]
    have hcard : Fintype.card (Grp N) = T.card * Nat.card H := by
      rw [hT.card, ← Nat.card_eq_fintype_card]
      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    have hH : Nat.card (H : Set (Grp N)) = Nat.card H := rfl
    rw [hH, hcard, csqrt_inv_mul]
    split_ifs <;> ring
  · intro t ht hne
    have hnot : w.1 - t ∉ (H : Set (Grp N)) := by
      intro hm
      apply hne
      refine hT.eq_of_mk_eq ht ht0 ?_
      rw [ht0c]
      refine QuotientAddGroup.eq.2 ?_
      rwa [neg_add_eq_sub]
    rw [transl_mulVec, setKet_apply_notMem N hnot]
    ring

/-- **Step (3)**: after `F_G` again, `(1/√|H^⊥|) ∑_{t∈T} φ_t|H^⊥⟩|f(t)⟩`. -/
lemma finalState_apply {H : AddSubgroup (Grp N)} {f : Grp N → Y} (hf : SeparatesCosets N f H)
    {T : Finset (Grp N)} (hT : IsTransversal N H T) (w : Grp N × Y × Unit) :
    (run N Y).finalState (xorQuery Unit f) w =
      ∑ t ∈ T, ((Real.sqrt (Nat.card (orth N H)) : ℝ) : ℂ)⁻¹ *
        ((phaseOp N t *ᵥ setKet N (orth N H)) w.1 * if w.2.1 = f t then 1 else 0) := by
  have hfin : (run N Y).finalState (xorQuery Unit f) =
      opAct (fourierFirst N Y) (opAct (xorQuery Unit f) ((run N Y).stateAfter (xorQuery Unit f) 0)) :=
    rfl
  rw [hfin, opAct_fourierFirst]
  have h2 : ∀ g', opAct (xorQuery Unit f) ((run N Y).stateAfter (xorQuery Unit f) 0) (g', w.2) =
      ∑ t ∈ T, ((Real.sqrt T.card : ℝ) : ℂ)⁻¹ *
        ((transl N t *ᵥ setKet N H) g' * if w.2.1 = f t then 1 else 0) := by
    intro g'
    rw [opAct_eq]
    exact query_state0 hf hT (g', w.2)
  simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hTc : T.card = Nat.card (orth N H) := by rw [hT.card, card_orth_eq]
  rw [hTc]
  have hF : ∑ g', fourier N w.1 g' * (transl N t *ᵥ setKet N H) g' =
      (phaseOp N t *ᵥ setKet N (orth N H)) w.1 := by
    have := congrFun (congrArg (fun M => M *ᵥ setKet N H) (fourier_mul_transl N t)) w.1
    simp only [← mulVec_mulVec, fourier_setKet] at this
    rw [← this]
    rfl
  rw [← hF, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  ring

/-! ## Step (4) -/

omit [Fintype Y] in
/-- A sum over `y` of `|∑_{t∈T} [f t = y] a_t|²` is `∑_{t∈T} |a_t|²` when `f` is injective on `T`. -/
lemma sum_norm_sq_sum_ite [Fintype Y] {T : Finset (Grp N)} {f : Grp N → Y}
    (hinj : ∀ t ∈ T, ∀ t' ∈ T, f t = f t' → t = t') (a : Grp N → ℂ) :
    ∑ y, ‖∑ t ∈ T, if y = f t then a t else 0‖ ^ 2 = ∑ t ∈ T, ‖a t‖ ^ 2 := by
  have hzero : ∀ y ∉ T.image f, ‖∑ t ∈ T, if y = f t then a t else 0‖ ^ 2 = 0 := by
    intro y hy
    rw [Finset.sum_eq_zero]
    · simp
    · intro t ht
      rw [if_neg]
      rintro rfl
      exact hy (Finset.mem_image_of_mem f ht)
  rw [← Finset.sum_subset (Finset.subset_univ (T.image f)) (fun y _ hy => hzero y hy),
    Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_eq_single_of_mem t ht]
  · simp
  · intro t' ht' hne
    rw [if_neg]
    intro h
    exact hne (hinj t' ht' t ht h.symm)

lemma norm_csqrt_inv_sq (n : ℕ) : ‖((Real.sqrt n : ℝ) : ℂ)⁻¹‖ ^ 2 = (n : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Step (4)**: the first register is uniform on `H^⊥`. -/
lemma runProb_eq {H : AddSubgroup (Grp N)} {f : Grp N → Y} (hf : SeparatesCosets N f H)
    (g : Grp N) :
    outcomeProb (labelMeasurement fun w : Grp N × Y × Unit => w.1)
        (ketbra ((run N Y).finalState (xorQuery Unit f))) g =
      (orth N H).indicator (fun _ => 1 / (Nat.card (orth N H) : ℝ)) g := by
  obtain ⟨T, hT⟩ := exists_transversal H
  rw [outcomeProb_labelMeasurement]
  set ψ := (run N Y).finalState (xorQuery Unit f)
  have hsplit : ∑ w with w.1 = g, ‖ψ w‖ ^ 2 = ∑ y : Y, ‖ψ (g, y, ())‖ ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only
    rw [Finset.sum_eq_single g]
    · simp only [if_true]
      rw [Fintype.sum_prod_type]
      simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hsplit]
  set cO : ℂ := ((Real.sqrt (Nat.card (orth N H)) : ℝ) : ℂ)⁻¹ with hcO
  have hψ : ∀ y : Y, ψ (g, y, ()) =
      ∑ t ∈ T, if y = f t then cO * (chi N g t * setKet N (orth N H) g) else 0 := by
    intro y
    rw [finalState_apply hf hT]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [phaseOp_mulVec]
    split_ifs <;> simp [hcO]
  simp_rw [hψ]
  have hinj : ∀ t ∈ T, ∀ t' ∈ T, f t = f t' → t = t' := fun t ht t' ht' h =>
    hT.eq_of_mk_eq ht ht' ((hf t t').1 h)
  rw [sum_norm_sq_sum_ite hinj]
  have hTc : T.card = Nat.card (orth N H) := by rw [hT.card, card_orth_eq]
  by_cases hg : g ∈ orth N H
  · rw [Set.indicator_of_mem hg, setKet_apply_mem N hg, ← hcO]
    have hpos : (0 : ℝ) < Nat.card (orth N H) := by
      have : Nonempty (orth N H) := ⟨⟨0, fun h _ => chi_zero_left N h⟩⟩
      exact_mod_cast Nat.card_pos
    have hterm : ∀ t, ‖cO * (chi N g t * cO)‖ ^ 2 = ((Nat.card (orth N H) : ℝ)⁻¹) ^ 2 := by
      intro t
      rw [norm_mul, norm_mul, norm_chi, one_mul, mul_pow, norm_csqrt_inv_sq, sq]
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul, hTc, sq, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul,
      one_div]
  · rw [Set.indicator_of_notMem hg, setKet_apply_notMem N hg]
    simp

/-! ## The claim -/

theorem fourierSampling : FourierSampling := by
  intro k N _ Y _ _ _ H f hf
  refine ⟨state0_apply N f, fun T hT => ⟨query_state0 hf hT, finalState_apply hf hT⟩,
    runProb_eq hf⟩

end

end QCertBench.ABHSP
