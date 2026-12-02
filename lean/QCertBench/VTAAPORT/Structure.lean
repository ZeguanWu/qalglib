import QCertBench.VTAAPORT.Basic

/-!
# Structure of variable-time algorithms

Stages never touch branches that halted earlier.  Consequences: the
support invariant (at most one clock qubit set), conservation of halting
weights, absorbing failure, and the bound `q(e) ≤ p_succ + ∑_{j ≥ e} p_j`.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-- Stage `j` as a matrix, or the identity if `j ≥ m`. -/
def stageAt (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : ℕ) :
    Matrix (Idx m W) (Idx m W) ℂ :=
  if h : j < m then stageOp (U ⟨j, h⟩) ⟨j, h⟩ else 1

lemma prefixOp_succ (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : ℕ) :
    prefixOp U (j + 1) = stageAt U j * prefixOp U j := rfl

/-- Stages `e, …, e+n-1`, i.e. `A_{e+n-1} ⋯ A_e`. -/
def segOp (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e : ℕ) :
    ℕ → Matrix (Idx m W) (Idx m W) ℂ
  | 0 => 1
  | n + 1 => stageAt U (e + n) * segOp U e n

lemma prefixOp_add (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e : ℕ) :
    ∀ n, prefixOp U (e + n) = segOp U e n * prefixOp U e
  | 0 => by simp [segOp]
  | n + 1 => by
    rw [← Nat.add_assoc, prefixOp_succ, prefixOp_add U e n, segOp, Matrix.mul_assoc]

/-! ### Label sets -/

/-- Labels that halted before stage `e`: some clock qubit `j < e` is set. -/
def haltSet (e : ℕ) : Set (Idx m W) := {i | ∃ j : Fin m, j.val < e ∧ i.1 j = 1}

/-- Labels that halted before stage `e` with flag `0` (failed). -/
def badSet (e : ℕ) : Set (Idx m W) := {i | i ∈ haltSet e ∧ i.2.1 = 0}

/-- "Maybe good" after `e` stages: not failed. -/
def mgSet (e : ℕ) : Set (Idx m W) := (badSet e)ᶜ

/-- Flag qubit is `1`. -/
def flagSet : Set (Idx m W) := {i | i.2.1 = 1}

/-- Clock qubit `j` is set. -/
def bitSet (j : Fin m) : Set (Idx m W) := {i | i.1 j = 1}

/-- All clock qubits are `0`. -/
def zeroClockSet : Set (Idx m W) := {i | ∀ j, i.1 j = 0}

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma flagSet_subset_mgSet (e : ℕ) : (flagSet : Set (Idx m W)) ⊆ mgSet e := by
  intro i hi hb
  simp only [flagSet, Set.mem_ofPred_eq] at hi
  rw [hb.2] at hi
  exact absurd hi (by decide)

lemma badSet_subset_haltSet (e : ℕ) : (badSet e : Set (Idx m W)) ⊆ haltSet e :=
  fun _ hi => hi.1

lemma haltSet_mono {e e' : ℕ} (h : e ≤ e') : (haltSet e : Set (Idx m W)) ⊆ haltSet e' :=
  fun _ ⟨j, hj, hj1⟩ => ⟨j, lt_of_lt_of_le hj h, hj1⟩

lemma badSet_mono {e e' : ℕ} (h : e ≤ e') : (badSet e : Set (Idx m W)) ⊆ badSet e' :=
  fun _ hi => ⟨haltSet_mono h hi.1, hi.2⟩

lemma bitSet_subset_haltSet {j : Fin m} {e : ℕ} (h : j.val < e) :
    (bitSet j : Set (Idx m W)) ⊆ haltSet e := fun _ hi => ⟨j, h, hi⟩

/-! ### Stages fix halted labels -/

/-- A matrix acts as the identity on rows and columns indexed by `X`. -/
def FixesSet (M : Matrix (Idx m W) (Idx m W) ℂ) (X : Set (Idx m W)) : Prop :=
  ∀ r s, (r ∈ X ∨ s ∈ X) → M r s = if r = s then 1 else 0

lemma fixesSet_one (X : Set (Idx m W)) : FixesSet (1 : Matrix (Idx m W) (Idx m W) ℂ) X :=
  fun r s _ => by simp [one_apply]

lemma FixesSet.mul {M N : Matrix (Idx m W) (Idx m W) ℂ} {X : Set (Idx m W)}
    (hM : FixesSet M X) (hN : FixesSet N X) : FixesSet (M * N) X := by
  intro r s hrs
  rw [mul_apply]
  rcases hrs with hr | hs
  · rw [Finset.sum_eq_single r]
    · rw [hM r r (Or.inl hr), ite_eq_left rfl, one_mul, hN r s (Or.inl hr)]
    · intro b _ hb; rw [hM r b (Or.inl hr), ite_eq_right (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single s]
    · rw [hN s s (Or.inr hs), ite_eq_left rfl, mul_one, hM r s (Or.inr hs)]
    · intro b _ hb; rw [hN b s (Or.inr hs), ite_eq_right hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma FixesSet.subset {M : Matrix (Idx m W) (Idx m W) ℂ} {X Y : Set (Idx m W)}
    (hM : FixesSet M X) (h : Y ⊆ X) : FixesSet M Y :=
  fun r s hrs => hM r s (hrs.imp (fun hr => h hr) (fun hs => h hs))

lemma stageOp_fixes (U : Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : Fin m) {e : ℕ}
    (hj : e ≤ j.val) : FixesSet (stageOp U j) (haltSet e) := by
  intro r s hrs
  rw [stageOp_apply]
  rcases hrs with ⟨i, hi, hr1⟩ | ⟨i, hi, hs1⟩
  · have hij : i < j := Fin.lt_def.2 (lt_of_lt_of_le hi hj)
    by_cases hc : ctrl j s.1
    · rw [ite_eq_left hc]
      have hne : r ≠ s := by
        rintro rfl; rw [hc i hij] at hr1; exact absurd hr1 (by decide)
      rw [ite_eq_right hne]
      by_cases ha : agree j r.1 s.1
      · rw [ha i (ne_of_lt hij), hc i hij] at hr1; exact absurd hr1 (by decide)
      · rw [ite_eq_right ha]
    · rw [ite_eq_right hc]
  · have hij : i < j := Fin.lt_def.2 (lt_of_lt_of_le hi hj)
    have hc : ¬ ctrl j s.1 := fun hc => by rw [hc i hij] at hs1; exact absurd hs1 (by decide)
    rw [ite_eq_right hc]

lemma stageAt_fixes (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {e j : ℕ} (hj : e ≤ j) :
    FixesSet (stageAt U j) (haltSet e) := by
  unfold stageAt
  split_ifs with h
  · exact stageOp_fixes _ _ hj
  · exact fixesSet_one _

lemma segOp_fixes (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e : ℕ) :
    ∀ n, FixesSet (segOp U e n) (haltSet e)
  | 0 => fixesSet_one _
  | n + 1 => (stageAt_fixes U (Nat.le_add_right e n)).mul (segOp_fixes U e n)

/-- Rows in `X` are unchanged. -/
lemma FixesSet.mulVec_apply {M : Matrix (Idx m W) (Idx m W) ℂ} {X : Set (Idx m W)}
    (hM : FixesSet M X) (v : State m W) {r : Idx m W} (hr : r ∈ X) : (M *ᵥ v) r = v r := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single r]
  · rw [hM r r (Or.inl hr), ite_eq_left rfl, one_mul]
  · intro b _ hb; rw [hM r b (Or.inl hr), ite_eq_right (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma FixesSet.proj_mulVec {M : Matrix (Idx m W) (Idx m W) ℂ} {X Y : Set (Idx m W)}
    (hM : FixesSet M X) (hY : Y ⊆ X) (v : State m W) : proj Y (M *ᵥ v) = proj Y v := by
  funext r; unfold proj
  split_ifs with h
  · exact hM.mulVec_apply v (hY h)
  · rfl

lemma FixesSet.weight_mulVec {M : Matrix (Idx m W) (Idx m W) ℂ} {X Y : Set (Idx m W)}
    (hM : FixesSet M X) (hY : Y ⊆ X) (v : State m W) : weight Y (M *ᵥ v) = weight Y v := by
  rw [weight_eq_nsq_proj, weight_eq_nsq_proj, hM.proj_mulVec hY]

/-- Vectors supported in `X` are fixed. -/
lemma FixesSet.mulVec_proj {M : Matrix (Idx m W) (Idx m W) ℂ} {X Y : Set (Idx m W)}
    (hM : FixesSet M X) (hY : Y ⊆ X) (v : State m W) : M *ᵥ proj Y v = proj Y v := by
  funext r
  simp only [mulVec, dotProduct]
  by_cases hr : r ∈ X
  · rw [Finset.sum_eq_single r]
    · rw [hM r r (Or.inl hr), ite_eq_left rfl, one_mul]
    · intro b _ hb; rw [hM r b (Or.inl hr), ite_eq_right (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hr' : r ∉ Y := fun h => hr (hY h)
    unfold proj
    rw [ite_eq_right hr']
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b ∈ Y
    · rw [hM r b (Or.inr (hY hb)), ite_eq_right (fun h : r = b => hr' (h ▸ hb)), zero_mul]
    · rw [ite_eq_right hb, mul_zero]

/-! ### Absorbing failure -/

/-- Failed branches stay failed: the maybe-good part after the next segment
only depends on the maybe-good part now. -/
theorem proj_mg_segOp (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e n : ℕ)
    (v : State m W) :
    proj (mgSet (e + n)) (segOp U e n *ᵥ proj (mgSet e) v) =
      proj (mgSet (e + n)) (segOp U e n *ᵥ v) := by
  have hsplit : v = proj (mgSet e) v + proj (badSet e) v := by
    have := proj_add (mgSet e) v
    simpa [mgSet, compl_compl] using this.symm
  conv_rhs => rw [hsplit]
  rw [mulVec_add, (segOp_fixes U e n).mulVec_proj (badSet_subset_haltSet e)]
  funext r
  unfold proj
  split_ifs with hr
  · have : r ∉ badSet e := fun hb => hr (badSet_mono (Nat.le_add_right e n) hb)
    simp [this]
  · rfl

/-! ### Support invariant -/

/-- After `e` stages, every label in the support has no clock qubit `≥ e`
set and at most one clock qubit set. -/
theorem prefix_support (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) :
    ∀ (e : ℕ) (i : Idx m W), (prefixOp U e *ᵥ ket0) i ≠ 0 →
      (∀ j : Fin m, e ≤ j.val → i.1 j = 0) ∧ (∀ j j' : Fin m, i.1 j = 1 → i.1 j' = 1 → j = j')
  | 0, i, hi => by
    have : i = zeroIdx := by
      by_contra h
      apply hi
      simp [prefixOp, ket0, h]
    subst this
    refine ⟨fun j _ => rfl, fun j j' hj _ => ?_⟩
    exact absurd hj (by simp [zeroIdx])
  | e + 1, r, hr => by
    rw [prefixOp_succ, ← mulVec_mulVec] at hr
    simp only [mulVec, dotProduct] at hr
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have hM : stageAt U e r s ≠ 0 := left_ne_zero_of_mul hs
    have hv : (prefixOp U e *ᵥ ket0) s ≠ 0 := right_ne_zero_of_mul hs
    obtain ⟨ih1, ih2⟩ := prefix_support U e s hv
    unfold stageAt at hM
    split_ifs at hM with hem
    · rw [stageOp_apply] at hM
      split_ifs at hM with hc ha hrs
      · -- active branch: `s` has an all-zero clock
        have hs0 : ∀ i : Fin m, s.1 i = 0 := by
          intro i
          rcases lt_trichotomy i.val e with h | h | h
          · exact hc i (Fin.lt_def.2 h)
          · exact ih1 i h.ge
          · exact ih1 i h.le
        have hro : ∀ i : Fin m, i ≠ ⟨e, hem⟩ → r.1 i = 0 := fun i hi => (ha i hi).trans (hs0 i)
        refine ⟨fun j hj => hro j ?_, fun j j' hj hj' => ?_⟩
        · intro h; rw [h] at hj; exact absurd hj (by simp)
        · have h1 : j = ⟨e, hem⟩ := by
            by_contra h; rw [hro j h] at hj; exact absurd hj (by decide)
          have h2 : j' = ⟨e, hem⟩ := by
            by_contra h; rw [hro j' h] at hj'; exact absurd hj' (by decide)
          rw [h1, h2]
      · exact absurd rfl hM
      · subst hrs
        exact ⟨fun j hj => ih1 j (Nat.le_of_succ_le hj), ih2⟩
      · exact absurd rfl hM
    · have hrs : r = s := by
        by_contra h; apply hM; simp [one_apply, h]
      subst hrs
      exact ⟨fun j hj => ih1 j (Nat.le_of_succ_le hj), ih2⟩

/-! ### Halting weights -/

lemma weight_bitSet_prefix (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : Fin m) :
    ∀ n, weight (bitSet j) (prefixOp U (j.val + 1 + n) *ᵥ ket0) = haltProb U j
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, prefixOp_succ, ← mulVec_mulVec,
      (stageAt_fixes U (Nat.le_add_right (j.val + 1) n)).weight_mulVec
        (bitSet_subset_haltSet (Nat.lt_succ_self _)),
      weight_bitSet_prefix U j n]

lemma weight_bitSet_final (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : Fin m) :
    weight (bitSet j) (finalState U) = haltProb U j := by
  have h : m = j.val + 1 + (m - (j.val + 1)) := by omega
  unfold finalState
  rw [show prefixOp U m = prefixOp U (j.val + 1 + (m - (j.val + 1))) from by congr 1, weight_bitSet_prefix]

lemma weight_union_le (S : Set (Idx m W)) {ι : Type} (J : Finset ι) (T : ι → Set (Idx m W))
    (hS : S ⊆ ⋃ j ∈ J, T j) (v : State m W) : weight S v ≤ ∑ j ∈ J, weight (T j) v := by
  unfold weight
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    obtain ⟨j, hj, hij⟩ := Set.mem_iUnion₂.1 (hS hi)
    calc Complex.normSq (v i) = (if i ∈ T j then Complex.normSq (v i) else 0) := by rw [ite_eq_left hij]
      _ ≤ ∑ j ∈ J, (if i ∈ T j then Complex.normSq (v i) else 0) :=
        Finset.single_le_sum (f := fun j => if i ∈ T j then Complex.normSq (v i) else 0)
          (fun j _ => by split_ifs <;> simp [Complex.normSq_nonneg]) hj
  · rw [ite_eq_right hi]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [Complex.normSq_nonneg]

lemma weight_union2_le (S A B : Set (Idx m W)) (hS : S ⊆ A ∪ B) (v : State m W) :
    weight S v ≤ weight A v + weight B v := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    rcases hS hi with h | h
    · rw [ite_eq_left h]; have : 0 ≤ (if i ∈ B then Complex.normSq (v i) else 0) := by
        split_ifs <;> simp [Complex.normSq_nonneg]
      linarith
    · rw [ite_eq_left h (c := i ∈ B)]; have : 0 ≤ (if i ∈ A then Complex.normSq (v i) else 0) := by
        split_ifs <;> simp [Complex.normSq_nonneg]
      linarith
  · rw [ite_eq_right hi]
    have h1 : 0 ≤ (if i ∈ A then Complex.normSq (v i) else 0) := by
      split_ifs <;> simp [Complex.normSq_nonneg]
    have h2 : 0 ≤ (if i ∈ B then Complex.normSq (v i) else 0) := by
      split_ifs <;> simp [Complex.normSq_nonneg]
    linarith

lemma stageAt_mem_unitary {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (j : ℕ) : stageAt U j ∈ unitaryGroup (Idx m W) ℂ := by
  unfold stageAt; split_ifs with h
  · exact stageOp_mem_unitary (hU _) _
  · exact Submonoid.one_mem _

lemma prefixOp_mem_unitary {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U) :
    ∀ e, prefixOp U e ∈ unitaryGroup (Idx m W) ℂ
  | 0 => Submonoid.one_mem _
  | e + 1 => Submonoid.mul_mem _ (stageAt_mem_unitary hU e) (prefixOp_mem_unitary hU e)

lemma segOp_mem_unitary {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (e : ℕ) : ∀ n, segOp U e n ∈ unitaryGroup (Idx m W) ℂ
  | 0 => Submonoid.one_mem _
  | n + 1 => Submonoid.mul_mem _ (stageAt_mem_unitary hU _) (segOp_mem_unitary hU e n)

lemma nsq_prefix {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U) (e : ℕ) :
    nsq (prefixOp U e *ᵥ ket0) = 1 := by
  rw [nsq_mulVec_unitary (prefixOp_mem_unitary hU e), nsq_ket0]

/-- Total halting weight: `∑ p_j + ‖(clock = 0) A|0⟩‖² = 1`. -/
theorem sum_haltProb_add_zero (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (hU : Unitaries U) :
    ∑ j, haltProb U j + weight zeroClockSet (finalState U) = 1 := by
  have hpt : ∀ i, Complex.normSq (finalState U i) =
      (if i ∈ zeroClockSet then Complex.normSq (finalState U i) else 0) +
        ∑ j, (if i ∈ bitSet j then Complex.normSq (finalState U i) else 0) := by
    intro i
    by_cases h0 : finalState U i = 0
    · simp [h0]
    · obtain ⟨_, h2⟩ := prefix_support U m i h0
      by_cases hz : i ∈ zeroClockSet
      · have : ∀ j, i ∉ bitSet j := fun j hj => by
          simp only [bitSet, Set.mem_ofPred_eq] at hj
          rw [hz j] at hj; exact absurd hj (by decide)
        simp [hz, this]
      · simp only [zeroClockSet, Set.mem_ofPred_eq, not_forall] at hz
        obtain ⟨j, hj⟩ := hz
        have hj1 : i.1 j = 1 := (fin2_eq_zero_or_one _).resolve_left hj
        rw [ite_eq_right (fun h => hj (h j)), zero_add, Finset.sum_eq_single j]
        · rw [ite_eq_left (show i ∈ bitSet j from hj1)]
        · intro b _ hb; rw [ite_eq_right (show i ∉ bitSet b from fun h => hb (h2 b j h hj1))]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hn : nsq (finalState U) = 1 := nsq_prefix hU m
  unfold nsq at hn
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_comm] at hn
  have e1 : weight zeroClockSet (finalState U) =
      ∑ i, (if i ∈ zeroClockSet then Complex.normSq (finalState U i) else 0) := rfl
  have e2 : ∑ j, haltProb U j =
      ∑ j, ∑ i, (if i ∈ bitSet j then Complex.normSq (finalState U i) else 0) :=
    Finset.sum_congr rfl fun j _ => (weight_bitSet_final U j).symm
  linarith

lemma weight_zeroClock_final {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (hhalt : ∑ j, haltProb U j = 1) : weight zeroClockSet (finalState U) = 0 := by
  have := sum_haltProb_add_zero U hU
  linarith

/-! ### Maybe-good mass -/

/-- `q(e) = ‖Π_mg(e) A_{e-1} ⋯ A_0 |0⟩‖²`. -/
def qMass (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e : ℕ) : ℝ :=
  weight (mgSet e) (prefixOp U e *ᵥ ket0)

lemma finalState_eq_segOp (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {e : ℕ} (he : e ≤ m) :
    finalState U = segOp U e (m - e) *ᵥ (prefixOp U e *ᵥ ket0) := by
  unfold finalState
  rw [mulVec_mulVec, ← prefixOp_add, Nat.add_sub_cancel' he]

lemma qMass_eq_final {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    {e : ℕ} (he : e ≤ m) : qMass U e = weight (mgSet e) (finalState U) := by
  have h1 := weight_add_compl (badSet e) (prefixOp U e *ᵥ ket0)
  have h2 := weight_add_compl (badSet e) (finalState U)
  have hb : weight (badSet e) (finalState U) = weight (badSet e) (prefixOp U e *ᵥ ket0) := by
    rw [finalState_eq_segOp U he, (segOp_fixes U e _).weight_mulVec (badSet_subset_haltSet e)]
  rw [nsq_prefix hU] at h1
  have hn : nsq (finalState U) = 1 := nsq_prefix hU m
  rw [hn] at h2
  unfold qMass mgSet
  linarith

theorem qMass_le {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (hhalt : ∑ j, haltProb U j = 1) {e : ℕ} (he : e ≤ m) :
    qMass U e ≤ pSucc U + ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ≤ j.val), haltProb U j := by
  rw [qMass_eq_final hU he]
  have hsub : (mgSet e : Set (Idx m W)) ⊆ flagSet ∪ (zeroClockSet ∪
      ⋃ j ∈ Finset.univ.filter (fun j : Fin m => e ≤ j.val), bitSet j) := by
    intro i hi
    by_cases hf : i.2.1 = 1
    · exact Or.inl hf
    · have hf0 : i.2.1 = 0 := (fin2_eq_zero_or_one _).resolve_right hf
      have hnh : i ∉ haltSet e := fun h => hi ⟨h, hf0⟩
      right
      by_cases hz : ∀ j, i.1 j = 0
      · exact Or.inl hz
      · right
        push Not at hz
        obtain ⟨j, hj⟩ := hz
        have hj1 : i.1 j = 1 := (fin2_eq_zero_or_one _).resolve_left hj
        have hje : e ≤ j.val := by
          by_contra h; exact hnh ⟨j, by omega, hj1⟩
        exact Set.mem_iUnion₂.2 ⟨j, by simp [hje], hj1⟩
  calc weight (mgSet e) (finalState U)
      ≤ weight flagSet (finalState U) + weight (zeroClockSet ∪
          ⋃ j ∈ Finset.univ.filter (fun j : Fin m => e ≤ j.val), bitSet j) (finalState U) :=
        weight_union2_le _ _ _ hsub _
    _ ≤ weight flagSet (finalState U) + (weight zeroClockSet (finalState U) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ≤ j.val), weight (bitSet j) (finalState U)) := by
        gcongr
        refine (weight_union2_le _ _ _ subset_rfl _).trans ?_
        gcongr
        exact weight_union_le _ _ _ subset_rfl _
    _ = pSucc U + ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ≤ j.val), haltProb U j := by
        rw [weight_zeroClock_final hU hhalt, zero_add]
        congr 1
        exact Finset.sum_congr rfl fun j _ => weight_bitSet_final U j

theorem qMass_m {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (hhalt : ∑ j, haltProb U j = 1) : qMass U m = pSucc U := by
  rw [qMass_eq_final hU le_rfl]
  apply le_antisymm
  · have hsub : (mgSet m : Set (Idx m W)) ⊆ flagSet ∪ zeroClockSet := by
      intro i hi
      by_cases hf : i.2.1 = 1
      · exact Or.inl hf
      · have hf0 : i.2.1 = 0 := (fin2_eq_zero_or_one _).resolve_right hf
        right
        intro j
        by_contra hj
        exact hi ⟨⟨j, j.isLt, (fin2_eq_zero_or_one _).resolve_left hj⟩, hf0⟩
    have := weight_union2_le _ _ _ hsub (finalState U)
    rw [weight_zeroClock_final hU hhalt, add_zero] at this
    exact this
  · exact weight_mono (flagSet_subset_mgSet m) _

/-- The ideal maybe-good vector `g_e = Π_mg(e) A_{e-1} ⋯ A_0 |0⟩`. -/
def gVec (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e : ℕ) : State m W :=
  proj (mgSet e) (prefixOp U e *ᵥ ket0)

lemma nsq_gVec (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e : ℕ) :
    nsq (gVec U e) = qMass U e := by
  rw [qMass, weight_eq_nsq_proj]; rfl

lemma gVec_step (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e n : ℕ) :
    proj (mgSet (e + n)) (segOp U e n *ᵥ gVec U e) = gVec U (e + n) := by
  rw [gVec, proj_mg_segOp, gVec, prefixOp_add, mulVec_mulVec]

/-- Under `∑ p_j = 1`, the final maybe-good vector is the flagged part `F A|0⟩`. -/
lemma gVec_m {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (hhalt : ∑ j, haltProb U j = 1) : gVec U m = flagProj (finalState U) := by
  have hz := weight_zeroClock_final hU hhalt
  have hzero : ∀ i, i ∈ zeroClockSet → finalState U i = 0 := by
    intro i hi
    have h0 : ∀ i ∈ Finset.univ,
        0 ≤ (if i ∈ zeroClockSet then Complex.normSq (finalState U i) else 0) :=
      fun i _ => by split_ifs <;> simp [Complex.normSq_nonneg]
    have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 hz i (Finset.mem_univ _)
    rw [ite_eq_left hi] at this
    exact Complex.normSq_eq_zero.1 this
  funext i
  unfold gVec proj flagProj
  by_cases hf : i.2.1 = 1
  · rw [ite_eq_left hf, ite_eq_left (flagSet_subset_mgSet m hf)]; rfl
  · rw [ite_eq_right hf]
    split_ifs with hi
    · have hf0 : i.2.1 = 0 := (fin2_eq_zero_or_one _).resolve_right hf
      apply hzero
      intro j
      by_contra hj
      exact hi ⟨⟨j, j.isLt, (fin2_eq_zero_or_one _).resolve_left hj⟩, hf0⟩
    · rfl

end

end QCertBench.VTAAPORT
