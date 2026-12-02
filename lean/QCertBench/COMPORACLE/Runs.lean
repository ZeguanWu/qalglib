import QCertBench.COMPORACLE.Query
import QCertBench.DENSITY.Model

/-!
# COMPORACLE: the purified and the compressed runs (proofs)

* `purRun_eq`: the purified run is `∑_H |ψ_H⟩ ⊗ |H⟩ / √|𝔥|` (`CFHL20` §4.1), so the algorithm's reduced
  state is the random-oracle mixture (`trOracle_purRun`).
* `compRun_eq`: the compressed run is `Comp` applied to the purified run (§4.3).
* `compRun_support`: after `t` queries the compressed run lives on databases with at most `k t`
  entries (§4.1, Remark 5.8).
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS QCertBench.DENSITY
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

/-- A fold commutes with a map that intertwines the steps. -/
lemma foldl_map_comm {α β γ : Type*} (Φ : α → β) (f : β → γ → β) (g : α → γ → α)
    (h : ∀ a c, Φ (g a c) = f (Φ a) c) (l : List γ) (a : α) :
    Φ (l.foldl g a) = l.foldl f (Φ a) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, ih, h]

lemma opAct_mul_apply {W : Type*} [Fintype W] [DecidableEq W] (A B : Matrix W W ℂ)
    (ψ : EuclideanSpace ℂ W) : opAct (A * B) ψ = opAct A (opAct B ψ) := by
  rw [opAct, map_mul]
  rfl

section Runs

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {k : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- `U ⊗ I` acts on the workspace only. -/
lemma opAct_kron_one_apply (U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ)
    (ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) (v : Work X Y k Z) (D : X → Option Y) :
    opAct (U ⊗ₖ (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) ψ (v, D) = ∑ v', U v v' * ψ (v', D) := by
  rw [opAct_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.sum_eq_single D]
  · simp [Matrix.kroneckerMap_apply]
  · intro D2 _ hD2
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hD2]
  · simp

/-- `I ⊗ Comp` acts on the database only. -/
lemma opAct_compOn_apply (ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)))
    (v : Work X Y k Z) (D : X → Option Y) :
    opAct (compOn k Z) ψ (v, D) =
      ∑ D', (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D D' * ψ (v, D') := by
  rw [opAct_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · simp [compOn_apply]
  · intro v2 _ hv2
    simp [compOn_apply, Ne.symm hv2]
  · simp

lemma kron_one_mul_compOn (U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) :
    (U ⊗ₖ (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) * compOn k Z =
      compOn k Z * (U ⊗ₖ (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) := by
  rw [compOn, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

lemma compOn_mul_compOn :
    (compOn k Z * compOn k Z : Matrix (Work X Y k Z × (X → Option Y)) _ ℂ) = 1 := by
  rw [compOn, ← Matrix.mul_kronecker_mul, Matrix.one_mul, comp_mul_comp, Matrix.one_kronecker_one]

lemma cO_mul_compOn :
    (cO k Z * compOn k Z : Matrix (Work X Y k Z × (X → Option Y)) _ ℂ) =
      compOn k Z * oracleQuery k Z := by
  rw [cO, compOn_conjTranspose, Matrix.mul_assoc, compOn_mul_compOn, Matrix.mul_one]

lemma kron_one_mem_unitaryGroup {U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Work X Y k Z) ℂ) :
    U ⊗ₖ (1 : Matrix (X → Option Y) (X → Option Y) ℂ) ∈
      Matrix.unitaryGroup (Work X Y k Z × (X → Option Y)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 hU,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]

lemma compOn_mem_unitaryGroup :
    compOn k Z ∈ Matrix.unitaryGroup (Work X Y k Z × (X → Option Y)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, compOn_conjTranspose,
    compOn_mul_compOn]

/-! ## Steps of a joint run -/

lemma jointRun_zero (A : Algorithm (Work X Y k Z))
    (Q : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ)
    (psi0 : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    jointRun A Q psi0 0 =
      opAct ((A.first : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ
        (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) psi0 := by
  simp [jointRun]

lemma jointRun_succ (A : Algorithm (Work X Y k Z))
    (Q : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ)
    (psi0 : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) {t : ℕ} (ht : t < A.queries) :
    jointRun A Q psi0 (t + 1) =
      opAct ((A.rest[t]'ht : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ
        (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) (opAct Q (jointRun A Q psi0 t)) := by
  have ht' : t < A.rest.length := ht
  rw [jointRun, jointRun, List.take_add_one, List.getElem?_eq_getElem ht', Option.toList_some,
    List.foldl_append]
  rfl

lemma jointRun_of_le (A : Algorithm (Work X Y k Z))
    (Q : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ)
    (psi0 : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) {t : ℕ} (ht : A.queries ≤ t) :
    jointRun A Q psi0 t = jointRun A Q psi0 A.queries := by
  have ht' : A.rest.length ≤ t := ht
  rw [jointRun, jointRun, List.take_of_length_le ht',
    List.take_of_length_le (show A.rest.length ≤ A.queries from le_rfl)]

/-! ## The compressed run is `Comp` applied to the purified run -/

lemma compOn_purInit (A : Algorithm (Work X Y k Z)) :
    opAct (compOn k Z)
        (WithLp.toLp 2 fun p : Work X Y k Z × (X → Option Y) =>
          (if p.1 = A.zero then 1 else 0) * purStart p.2) =
      EuclideanSpace.single (A.zero, emptyDB) 1 := by
  ext ⟨v, D⟩
  rw [opAct_compOn_apply]
  have h := congrArg (fun ψ : EuclideanSpace ℂ (X → Option Y) => ψ D) comp_purStart
  simp only [opAct_apply] at h
  simp only [PiLp.single_apply, Prod.mk.injEq]
  by_cases hv : v = A.zero
  · simp only [hv, if_true, one_mul, true_and]
    exact h.trans (PiLp.single_apply _ _ _ _ _)
  · simp [hv]

/-- **`CFHL20` §4.3**: the compressed run is `Comp` applied to the purified run. -/
lemma compRun_eq (A : Algorithm (Work X Y k Z)) (t : ℕ) :
    compRun A t = opAct (compOn k Z) (purRun A t) := by
  rw [compRun, purRun, jointRun, jointRun]
  rw [foldl_map_comm (opAct (compOn k Z))
      (fun ψ (U : Matrix.unitaryGroup (Work X Y k Z) ℂ) =>
        opAct ((U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ
          (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) (opAct (cO k Z) ψ))
      (fun ψ (U : Matrix.unitaryGroup (Work X Y k Z) ℂ) =>
        opAct ((U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ
          (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) (opAct (oracleQuery k Z) ψ))]
  · congr 1
    rw [← opAct_mul_apply, ← kron_one_mul_compOn, opAct_mul_apply, compOn_purInit]
  · intro ψ U
    rw [← opAct_mul_apply, ← kron_one_mul_compOn, opAct_mul_apply, ← opAct_mul_apply (compOn k Z),
      ← cO_mul_compOn, opAct_mul_apply]

/-! ## The purified run -/

/-- `∑_H |φ_H⟩ ⊗ |H⟩ / √|𝔥|` for a family `φ` of workspace states. -/
def purMix (fam : (X → Y) → EuclideanSpace ℂ (Work X Y k Z)) :
    EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)) :=
  WithLp.toLp 2 fun p =>
    ((Real.sqrt (Fintype.card (X → Y)) : ℂ))⁻¹ *
      ∑ H : X → Y, if p.2 = tableDB H then fam H p.1 else 0

lemma purMix_apply (fam : (X → Y) → EuclideanSpace ℂ (Work X Y k Z)) (v : Work X Y k Z)
    (D : X → Option Y) :
    purMix fam (v, D) = ((Real.sqrt (Fintype.card (X → Y)) : ℂ))⁻¹ *
      ∑ H : X → Y, if D = tableDB H then fam H v else 0 :=
  rfl

lemma purMix_table (fam : (X → Y) → EuclideanSpace ℂ (Work X Y k Z)) (v : Work X Y k Z)
    (H : X → Y) :
    purMix fam (v, tableDB H) = ((Real.sqrt (Fintype.card (X → Y)) : ℂ))⁻¹ * fam H v := by
  rw [purMix_apply, Finset.sum_eq_single H]
  · simp
  · intro H' _ hH'
    rw [if_neg]
    intro h
    exact hH' (tableDB_injective h).symm
  · simp

lemma purMix_bot (fam : (X → Y) → EuclideanSpace ℂ (Work X Y k Z)) (v : Work X Y k Z)
    {D : X → Option Y} (hD : ∃ x, D x = none) : purMix fam (v, D) = 0 := by
  rw [purMix_apply, Finset.sum_eq_zero, mul_zero]
  intro H _
  rw [if_neg]
  rintro rfl
  obtain ⟨x, hx⟩ := hD
  simp [tableDB] at hx

lemma purMix_kron (U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ)
    (fam : (X → Y) → EuclideanSpace ℂ (Work X Y k Z)) :
    opAct (U ⊗ₖ (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) (purMix fam) =
      purMix fun H => opAct U (fam H) := by
  ext ⟨v, D⟩
  rw [opAct_kron_one_apply]
  simp only [purMix_apply, opAct_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

lemma resp_tableDB (xs : Fin k → X) (H : X → Y) : resp xs (tableDB H) = fun i => H (xs i) := by
  funext i
  simp [resp, tableDB]

lemma exists_table_or_bot (D : X → Option Y) : (∃ H, D = tableDB H) ∨ ∃ x, D x = none := by
  by_cases h : ∃ x, D x = none
  · exact Or.inr h
  · left
    simp only [not_exists] at h
    refine ⟨fun x => (D x).get (Option.isSome_iff_ne_none.2 (h x)), ?_⟩
    funext x
    simp [tableDB]

lemma purMix_query (fam : (X → Y) → EuclideanSpace ℂ (Work X Y k Z)) :
    opAct (oracleQuery k Z) (purMix fam) = purMix fun H => opAct (stdQuery k Z H) (fam H) := by
  ext ⟨w', D'⟩
  have hL : opAct (oracleQuery k Z) (purMix fam) (w', D') =
      ∑ w : Work X Y k Z, (if w' = (w.1, w.2.1 + resp w.1 D', w.2.2) then (1 : ℂ) else 0) *
        purMix fam (w, D') := by
    rw [opAct_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single D']
    · rw [oracleQuery_apply]
      simp
    · intro D _ hD
      rw [oracleQuery_apply]
      simp [Ne.symm hD]
    · simp
  rw [hL]
  rcases exists_table_or_bot D' with ⟨H, rfl⟩ | hbot
  · simp only [purMix_table, opAct_apply, stdQuery, xorQuery, Matrix.of_apply, resp_tableDB,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  · simp [purMix_bot _ _ hbot]
lemma purInit_eq (A : Algorithm (Work X Y k Z)) :
    (WithLp.toLp 2 fun p : Work X Y k Z × (X → Option Y) =>
        (if p.1 = A.zero then 1 else 0) * purStart p.2) =
      purMix fun _ => EuclideanSpace.single A.zero 1 := by
  ext ⟨v, D⟩
  simp only [purMix_apply, purStart, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.single_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  split_ifs <;> ring

/-- The purified run is `∑_H |ψ_H⟩ ⊗ |H⟩ / √|𝔥|`, `ψ_H` the run with the standard oracle `H`. -/
lemma purRun_eq (A : Algorithm (Work X Y k Z)) (t : ℕ) :
    purRun A t = purMix fun H => A.stateAfter (stdQuery k Z H) t := by
  have hfold : ∀ (l : List (Matrix.unitaryGroup (Work X Y k Z) ℂ))
      (fam : (X → Y) → EuclideanSpace ℂ (Work X Y k Z)),
      l.foldl (fun ψ (U : Matrix.unitaryGroup (Work X Y k Z) ℂ) =>
          opAct ((U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ
            (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) (opAct (oracleQuery k Z) ψ))
        (purMix fam) =
      purMix fun H => l.foldl (fun φ (U : Matrix.unitaryGroup (Work X Y k Z) ℂ) =>
          opAct (U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) (opAct (stdQuery k Z H) φ)) (fam H) := by
    intro l
    induction l with
    | nil => intro fam; rfl
    | cons U l ih =>
      intro fam
      rw [List.foldl_cons, purMix_query, purMix_kron, ih]
      rfl
  rw [purRun, jointRun, purInit_eq, purMix_kron, hfold]
  congr 1
  funext H
  rw [Algorithm.stateAfter_eq]

/-- **`CFHL20` §4.1**: the reduced state of the purified run is the random-oracle mixture. -/
lemma trOracle_purRun (A : Algorithm (Work X Y k Z)) (t : ℕ) :
    trOracle (ketbra (purRun A t)) =
      ((Fintype.card (X → Y) : ℂ))⁻¹ • ∑ H : X → Y, ketbra (A.stateAfter (stdQuery k Z H) t) := by
  ext v' v
  rw [purRun_eq]
  simp only [trOracle, Matrix.of_apply, ketbra, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  set fam := fun H => A.stateAfter (stdQuery k Z H) t
  have hzero : ∀ D ∈ (Finset.univ : Finset (X → Option Y)), D ∉ Finset.univ.image tableDB →
      purMix fam (v', D) * star (purMix fam (v, D)) = 0 := by
    intro D _ hD
    have : ∃ x, D x = none := by
      by_contra hc
      simp only [not_exists] at hc
      apply hD
      rw [Finset.mem_image]
      refine ⟨fun x => (D x).get (Option.isSome_iff_ne_none.2 (hc x)), Finset.mem_univ _, ?_⟩
      funext x
      simp [tableDB]
    rw [purMix_bot fam v' this, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_image
    (fun H _ H' _ h => tableDB_injective h)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [purMix_table, purMix_table, star_mul', star_inv₀]
  have hs : star ((Real.sqrt (Fintype.card (X → Y)) : ℂ)) = (Real.sqrt (Fintype.card (X → Y)) : ℂ) :=
    Complex.conj_ofReal _
  rw [hs]
  have hsq : ((Real.sqrt (Fintype.card (X → Y)) : ℂ))⁻¹ * ((Real.sqrt (Fintype.card (X → Y)) : ℂ))⁻¹ =
      ((Fintype.card (X → Y) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  linear_combination (fam H v' * star (fam H v)) * hsq

/-! ## The size of the compressed database -/

/-- `ψ` vanishes outside the databases of size at most `n`. -/
def SizeLE (n : ℕ) (ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) : Prop :=
  ∀ p, ψ p ≠ 0 → dbSize p.2 ≤ n

lemma SizeLE.kron {n : ℕ} {ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))} (h : SizeLE n ψ)
    (U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) :
    SizeLE n (opAct (U ⊗ₖ (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) ψ) := by
  rintro ⟨v, D⟩ hp
  rw [opAct_kron_one_apply] at hp
  obtain ⟨v', -, hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact h (v', D) (right_ne_zero_of_mul hv')

lemma Tm_ne_zero_agree {xs : Fin k → X} {yh : Fin k → AddChar Y ℂ} {D' D : X → Option Y}
    (h : Tm xs yh D' D ≠ 0) {x : X} (hx : ∀ i, xs i ≠ x) : D' x = D x := by
  rw [Tm, tensorOp_apply] at h
  have hx' := (Finset.prod_ne_zero_iff.1 h) x (Finset.mem_univ x)
  rw [chi_of_not_mem xs yh hx, cOreg_zero, Matrix.one_apply] at hx'
  by_contra hne
  exact hx' (if_neg hne)

lemma dbSize_le_of_agree {xs : Fin k → X} {D' D : X → Option Y}
    (h : ∀ x, (∀ i, xs i ≠ x) → D' x = D x) : dbSize D' ≤ dbSize D + k := by
  unfold dbSize
  calc #(univ.filter fun x => D' x ≠ none)
      ≤ #((univ.filter fun x => D x ≠ none) ∪ univ.image xs) := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        by_cases hq : ∃ i, xs i = x
        · obtain ⟨i, hi⟩ := hq
          exact Or.inr ⟨i, Finset.mem_univ _, hi⟩
        · simp only [not_exists] at hq
          left
          exact ⟨Finset.mem_univ _, by rw [← h x hq]; exact hx.2⟩
    _ ≤ #(univ.filter fun x => D x ≠ none) + #(univ.image xs) := Finset.card_union_le _ _
    _ ≤ #(univ.filter fun x => D x ≠ none) + k := by
        gcongr
        calc #(univ.image xs) ≤ #(univ : Finset (Fin k)) := Finset.card_image_le
          _ = k := by simp

lemma SizeLE.cO {n : ℕ} {ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))} (h : SizeLE n ψ) :
    SizeLE (n + k) (opAct (cO k Z) ψ) := by
  rintro ⟨w', D'⟩ hp
  rw [opAct_apply] at hp
  obtain ⟨⟨w, D⟩, -, hwD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hc := left_ne_zero_of_mul hwD
  have hψ := h (w, D) (right_ne_zero_of_mul hwD)
  rw [cO_apply] at hc
  split_ifs at hc with hw
  · have hs := right_ne_zero_of_mul hc
    obtain ⟨yh, -, hyh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have hT := right_ne_zero_of_mul hyh
    calc dbSize D' ≤ dbSize D + k := dbSize_le_of_agree fun x hx => Tm_ne_zero_agree hT hx
      _ ≤ n + k := by simpa using hψ
  · exact absurd rfl hc

/-- **`CFHL20` §4.1, Remark 5.8**: after `t` queries the compressed run lives on databases of size at
most `k t`. -/
lemma compRun_sizeLE (A : Algorithm (Work X Y k Z)) {t : ℕ} (ht : t ≤ A.queries) :
    SizeLE (k * t) (compRun A t) := by
  induction t with
  | zero =>
    rw [compRun, jointRun_zero]
    apply SizeLE.kron
    rintro ⟨v, D⟩ hp
    simp only [PiLp.single_apply, ne_eq, ite_eq_right_iff, Prod.mk.injEq] at hp
    push Not at hp
    rw [hp.1.2]
    simp [dbSize, emptyDB]
  | succ t ih =>
    have ht' : t < A.queries := ht
    rw [compRun, jointRun_succ _ _ _ ht', Nat.mul_succ]
    exact (ih ht'.le).cO.kron _

end Runs

end

end QCertBench.COMPORACLE
