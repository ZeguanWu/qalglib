import QCertBench.COMPORACLE.Local

/-!
# COMPORACLE: the collision transition on one block (proofs)

`CFHL20` Example 5.28 with the argument of Theorem 5.26 (and of Theorem 5.17, which it recycles).
For a block `cO_{xŷ} = ⊗_x cO_{x,χ_x}` of a `k`-parallel query, acting on the queried points `S`, and a
vector `f` on databases without a collision and with at most `n` entries,
`‖CL · cO_{xŷ} f‖² ≤ 10(4k² + kn)/M · ‖f‖²` (`block_bound`). A new collision lies inside `S` (the
2-local properties `CL_{i,j}`) or between `S` and an entry outside `S` (the 1-local `CL_i`; issue
COMPORACLE-5 on the count `n` of those entries). Each property is handled by `frob_reg`, the 2-local
ones through the decomposition of Theorem 5.26's proof.
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

section Block

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- **`CFHL20` Definition 5.1, Example 5.28**: `CL`, the databases with a collision. -/
def coll (D : X → Option Y) : Prop :=
  ∃ x x', x ≠ x' ∧ D x ≠ none ∧ D x = D x'

instance : DecidablePred (coll : (X → Option Y) → Prop) := by
  unfold coll
  infer_instance

/-! ## Projections and operators that act on different registers commute -/

lemma rst_add_rst_not (P : (X → Option Y) → Prop) [DecidablePred P] (f : (X → Option Y) → ℂ) :
    rst P f + rst (fun D => ¬ P D) f = f := by
  funext D
  simp only [Pi.add_apply, rst]
  split_ifs <;> simp_all

lemma rst_add (P : (X → Option Y) → Prop) [DecidablePred P] (f g : (X → Option Y) → ℂ) :
    rst P (f + g) = rst P f + rst P g := by
  funext D
  simp only [Pi.add_apply, rst]
  split_ifs <;> simp

lemma rst_of_support {P : (X → Option Y) → Prop} [DecidablePred P] {f : (X → Option Y) → ℂ}
    (h : ∀ D, f D ≠ 0 → P D) : rst P f = f := by
  funext D
  simp only [rst]
  split_ifs with hP
  · rfl
  · by_contra hne
    exact hP (h D (Ne.symm hne))

lemma tensorOp_mulVec_rst (R : X → Matrix (Option Y) (Option Y) ℂ) (A : Finset X)
    (hR : ∀ x ∈ A, R x = 1) (P : (X → Option Y) → Prop) [DecidablePred P]
    (hP : ∀ D D', (∀ x ∈ A, D x = D' x) → (P D ↔ P D')) (f : (X → Option Y) → ℂ) :
    tensorOp R *ᵥ rst P f = rst P (tensorOp R *ᵥ f) := by
  funext D'
  simp only [Matrix.mulVec, dotProduct, rst]
  have key : ∀ D, tensorOp R D' D * (if P D then f D else 0) =
      if P D' then tensorOp R D' D * f D else 0 := by
    intro D
    by_cases hT : tensorOp R D' D = 0
    · simp [hT]
    · have hag : ∀ x ∈ A, D' x = D x := by
        intro x hx
        rw [tensorOp_apply] at hT
        have := (Finset.prod_ne_zero_iff.1 hT) x (Finset.mem_univ x)
        rw [hR x hx, Matrix.one_apply] at this
        by_contra h
        exact this (if_neg h)
      have hiff := hP D' D hag
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.2 h1) h2
      · exact absurd (hiff.1 h2) h1
      · simp
  simp only [key]
  by_cases hP' : P D' <;> simp [hP']

/-! ## The bound for one local property, from (8) -/

lemma frob_hyp (ψ : AddChar Y ℂ) (V : Finset Y) :
    ∑ u : Option Y, ∑ r : Option Y,
      (if (∃ y ∈ V, u = some y) ∧ ¬ (∃ y ∈ V, r = some y) then ‖cOreg ψ u r‖ ^ 2 else 0) ≤
        10 * #V / Fintype.card Y := by
  calc _ = ∑ u : Y, if u ∈ V then ∑ r : Option Y,
          (if ¬ (∃ y ∈ V, r = some y) then ‖cOreg ψ (some u) r‖ ^ 2 else 0) else 0 := by
        rw [Fintype.sum_option]
        simp only [reduceCtorEq, and_false, exists_false, false_and, if_false,
          Finset.sum_const_zero, zero_add, Option.some.injEq, exists_eq_right]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hu
        · refine Finset.sum_congr rfl fun r _ => ?_
          simp [hu]
        · refine Finset.sum_eq_zero fun r _ => ?_
          simp [hu]
    _ = ∑ u ∈ V, ∑ r : Option Y,
          (if ¬ (∃ y ∈ V, r = some y) then ‖cOreg ψ (some u) r‖ ^ 2 else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ u ∈ V, ∑ r : Option Y, (if some u ≠ r then ‖cOreg ψ (some u) r‖ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun r _ => ?_
        by_cases h1 : ∃ y ∈ V, r = some y
        · rw [if_neg (not_not.2 h1)]
          positivity
        · have hne : some u ≠ r := fun e => h1 ⟨u, hu, e.symm⟩
          rw [if_pos h1, if_pos hne]
    _ = ∑ r : Option Y, ∑ u ∈ V, (if some u ≠ r then ‖cOreg ψ (some u) r‖ ^ 2 else 0) :=
        Finset.sum_comm
    _ ≤ _ := ineq8 ψ V

lemma frob_cOreg (a : X) (ψ : AddChar Y ℂ) (V : (X → Option Y) → Finset Y)
    (hV : ∀ D u, V (Function.update D a u) = V D) (m : ℕ) (hm : ∀ D, #(V D) ≤ m)
    (g : (X → Option Y) → ℂ) :
    nrm (rst (LV a V) (regOp a (cOreg ψ) *ᵥ rst (fun D => ¬ LV a V D) g)) ≤
      Real.sqrt (10 * m / Fintype.card Y) * nrm g := by
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  apply frob_reg a (cOreg ψ) V hV _ (by positivity)
  intro D
  refine (frob_hyp ψ (V D)).trans ?_
  gcongr
  exact_mod_cast hm D

/-! ## The local properties of a collision -/

/-- The values of `D` outside `S`, if `D` has at most `n` entries there. -/
def outVals (S : Finset X) (n : ℕ) (D : X → Option Y) : Finset Y :=
  if #(univ.filter fun x => x ∉ S ∧ D x ≠ none) ≤ n then
    (univ.filter fun x => x ∉ S ∧ D x ≠ none).image fun x => (D x).getD 0
  else ∅

lemma card_outVals_le (S : Finset X) (n : ℕ) (D : X → Option Y) : #(outVals S n D) ≤ n := by
  unfold outVals
  split_ifs with h
  · exact Finset.card_image_le.trans h
  · simp

lemma outVals_update (S : Finset X) (n : ℕ) {a : X} (ha : a ∈ S) (D : X → Option Y)
    (u : Option Y) : outVals S n (Function.update D a u) = outVals S n D := by
  have hfil : (univ.filter fun x => x ∉ S ∧ Function.update D a u x ≠ none) =
      univ.filter fun x => x ∉ S ∧ D x ≠ none := by
    refine Finset.filter_congr fun x _ => ?_
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      rwa [Function.update_of_ne (fun e => hx (by rw [e]; exact ha))] at h
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      rwa [Function.update_of_ne (fun e => hx (by rw [e]; exact ha))]
  unfold outVals
  rw [hfil]
  split_ifs
  · refine Finset.image_congr fun x hx => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Function.update_of_ne (fun e => hx.2.1 (by rw [e]; exact ha))]
  · rfl

lemma LV_pair_symm (a b : X) (D : X → Option Y) :
    LV a (fun D => (D b).toFinset) D ↔ LV b (fun D => (D a).toFinset) D := by
  simp only [LV, Option.mem_toFinset, Option.mem_def]
  constructor
  · rintro ⟨y, h1, h2⟩; exact ⟨y, h2, h1⟩
  · rintro ⟨y, h1, h2⟩; exact ⟨y, h2, h1⟩

lemma coll_of_LV_pair {a b : X} (hab : a ≠ b) {D : X → Option Y}
    (h : LV a (fun D => (D b).toFinset) D) : coll D := by
  obtain ⟨y, hy, hD⟩ := h
  rw [Option.mem_toFinset, Option.mem_def] at hy
  exact ⟨a, b, hab, by rw [hD]; simp, by rw [hD, hy]⟩

lemma coll_of_LV_out {S : Finset X} {n : ℕ} {a : X} (ha : a ∈ S) {D : X → Option Y}
    (h : LV a (outVals S n) D) : coll D := by
  obtain ⟨y, hy, hD⟩ := h
  unfold outVals at hy
  split_ifs at hy with hc
  · rw [Finset.mem_image] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [Finset.mem_filter] at hx
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hx.2.2
    refine ⟨a, x, fun e => hx.2.1 (by rw [← e]; exact ha), by rw [hD]; simp, ?_⟩
    rw [hD, hz]
    rw [hz] at hxy
    simp only [Option.getD_some] at hxy
    rw [hxy]
  · simp at hy

/-! ## Factoring a block -/

lemma rst_congr {P Q : (X → Option Y) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ D, P D ↔ Q D) (f : (X → Option Y) → ℂ) : rst P f = rst Q f := by
  funext D
  simp only [rst, h]

lemma tensorOp_ne_zero_agree {R : X → Matrix (Option Y) (Option Y) ℂ} {A : Finset X}
    (hR : ∀ x ∈ A, R x = 1) {D' D : X → Option Y} (hT : tensorOp R D' D ≠ 0) :
    ∀ x ∈ A, D' x = D x := by
  intro x hx
  rw [tensorOp_apply] at hT
  have := (Finset.prod_ne_zero_iff.1 hT) x (Finset.mem_univ x)
  rw [hR x hx, Matrix.one_apply] at this
  by_contra h
  exact this (if_neg h)

lemma cOtensor_mem (χ : X → AddChar Y ℂ) :
    tensorOp (fun x => cOreg (χ x)) ∈ Matrix.unitaryGroup (X → Option Y) ℂ :=
  tensorOp_mem_unitaryGroup fun x => cOreg_mem _

lemma regOp_cOreg_mem (a : X) (ψ : AddChar Y ℂ) :
    regOp a (cOreg ψ) ∈ Matrix.unitaryGroup (X → Option Y) ℂ := by
  apply tensorOp_mem_unitaryGroup
  intro x
  by_cases hx : x = a
  · subst hx
    simp only [Function.update_self]
    exact cOreg_mem ψ
  · rw [Function.update_of_ne hx]
    exact one_mem _

/-- `⊗_x cO_{x,χ_x} = cO_{a,χ_a} · ⊗_x cO_{x,χ'_x}` with `χ'_a = 0̂`. -/
lemma cOtensor_split (χ : X → AddChar Y ℂ) (a : X) :
    tensorOp (fun x => cOreg (χ x)) =
      regOp a (cOreg (χ a)) * tensorOp (fun x => cOreg (Function.update χ a 0 x)) := by
  rw [regOp, tensorOp_mul]
  congr 1
  funext x
  by_cases hx : x = a
  · subst hx
    simp [cOreg_zero]
  · simp [Function.update_of_ne hx]

/-- **A 2-local property** `CL_{a,b}` (`CFHL20` Example 5.28, Theorem 5.26's decomposition). -/
lemma pair_bound (χ : X → AddChar Y ℂ) {a b : X} (hab : a ≠ b) (f : (X → Option Y) → ℂ)
    (hf : ∀ D, f D ≠ 0 → ¬ coll D) :
    nrm (rst (LV a fun D => (D b).toFinset) (tensorOp (fun x => cOreg (χ x)) *ᵥ f)) ≤
      2 * Real.sqrt (10 * 1 / Fintype.card Y) * nrm f := by
  have hfac : tensorOp (fun x => cOreg (χ x)) = regOp a (cOreg (χ a)) *
      (regOp b (cOreg (χ b)) *
        tensorOp (fun x => cOreg (Function.update (Function.update χ a 0) b 0 x))) := by
    rw [cOtensor_split χ a, cOtensor_split (Function.update χ a 0) b,
      Function.update_of_ne (Ne.symm hab)]
  have hfL : rst (fun D => ¬ LV a (fun D => (D b).toFinset) D) f = f :=
    rst_of_support fun D hD hLD => hf D hD (coll_of_LV_pair hab hLD)
  obtain ⟨g, hg⟩ : ∃ g, g = tensorOp (fun x => cOreg (Function.update
      (Function.update χ a 0) b 0 x)) *ᵥ f := ⟨_, rfl⟩
  have hcomm : tensorOp (fun x => cOreg (Function.update (Function.update χ a 0) b 0 x)) *ᵥ f =
      rst (fun D => ¬ LV a (fun D => (D b).toFinset) D) g := by
    conv_lhs => rw [← hfL]
    rw [hg]
    refine tensorOp_mulVec_rst _ {a, b} ?_ _ ?_ f
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [Function.update_of_ne hab, Function.update_self, cOreg_zero]
      · rw [Function.update_self, cOreg_zero]
    · intro D D' hDD'
      have ha : D a = D' a := hDD' a (by simp)
      have hb : D b = D' b := hDD' b (by simp)
      simp only [LV, ha, hb]
  have hng : nrm g = nrm f := by
    rw [hg]
    exact nrm_mulVec_unitary (cOtensor_mem _) f
  obtain ⟨h', hh'⟩ : ∃ h', h' = regOp b (cOreg (χ b)) *ᵥ
      rst (fun D => ¬ LV a (fun D => (D b).toFinset) D) g := ⟨_, rfl⟩
  have hv : tensorOp (fun x => cOreg (χ x)) *ᵥ f = regOp a (cOreg (χ a)) *ᵥ h' := by
    rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcomm, hh']
  have hsplit : rst (LV a fun D => (D b).toFinset) (tensorOp (fun x => cOreg (χ x)) *ᵥ f) =
      rst (LV a fun D => (D b).toFinset) (regOp a (cOreg (χ a)) *ᵥ
          rst (LV a fun D => (D b).toFinset) h') +
        rst (LV a fun D => (D b).toFinset) (regOp a (cOreg (χ a)) *ᵥ
          rst (fun D => ¬ LV a (fun D => (D b).toFinset) D) h') := by
    rw [← rst_add, ← Matrix.mulVec_add, rst_add_rst_not, hv]
  have hVa : ∀ D u, (fun D : X → Option Y => (D b).toFinset) (Function.update D a u) =
      (D b).toFinset := by
    intro D u
    simp [Function.update_of_ne (Ne.symm hab)]
  have hVb : ∀ D u, (fun D : X → Option Y => (D a).toFinset) (Function.update D b u) =
      (D a).toFinset := by
    intro D u
    simp [Function.update_of_ne hab]
  have hcard : ∀ o : Option Y, #o.toFinset ≤ 1 := by
    intro o
    cases o <;> simp
  have hsym := LV_pair_symm (Y := Y) a b
  have h1 : nrm (rst (LV a fun D => (D b).toFinset) (regOp a (cOreg (χ a)) *ᵥ
      rst (LV a fun D => (D b).toFinset) h')) ≤ Real.sqrt (10 * 1 / Fintype.card Y) * nrm f := by
    calc _ ≤ nrm (regOp a (cOreg (χ a)) *ᵥ rst (LV a fun D => (D b).toFinset) h') :=
          nrm_rst_le _ _
      _ = nrm (rst (LV a fun D => (D b).toFinset) h') := nrm_mulVec_unitary (regOp_cOreg_mem _ _) _
      _ = nrm (rst (LV b fun D => (D a).toFinset) (regOp b (cOreg (χ b)) *ᵥ
            rst (fun D => ¬ LV b (fun D => (D a).toFinset) D) g)) := by
          rw [hh', rst_congr hsym, rst_congr (fun D => not_congr (hsym D)) g]
      _ ≤ Real.sqrt (10 * ((1 : ℕ) : ℝ) / Fintype.card Y) * nrm g :=
          frob_cOreg b (χ b) (fun D => (D a).toFinset) hVb 1 (fun D => hcard _) g
      _ = _ := by rw [hng, Nat.cast_one]
  have h2 : nrm (rst (LV a fun D => (D b).toFinset) (regOp a (cOreg (χ a)) *ᵥ
      rst (fun D => ¬ LV a (fun D => (D b).toFinset) D) h')) ≤
        Real.sqrt (10 * 1 / Fintype.card Y) * nrm f := by
    calc _ ≤ Real.sqrt (10 * ((1 : ℕ) : ℝ) / Fintype.card Y) * nrm h' :=
          frob_cOreg a (χ a) (fun D => (D b).toFinset) hVa 1 (fun D => hcard _) h'
      _ ≤ Real.sqrt (10 * ((1 : ℕ) : ℝ) / Fintype.card Y) * nrm g := by
          gcongr
          rw [hh', nrm_mulVec_unitary (regOp_cOreg_mem _ _)]
          exact nrm_rst_le _ _
      _ = _ := by rw [hng, Nat.cast_one]
  rw [hsplit]
  calc _ ≤ _ := nrm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

lemma outVals_congr (S : Finset X) (n : ℕ) {D D' : X → Option Y}
    (h : ∀ x, x ∉ S → D x = D' x) : outVals S n D = outVals S n D' := by
  have hfil : (univ.filter fun x => x ∉ S ∧ D x ≠ none) =
      univ.filter fun x => x ∉ S ∧ D' x ≠ none := by
    refine Finset.filter_congr fun x _ => ?_
    constructor
    · rintro ⟨hx, hD⟩
      exact ⟨hx, by rwa [← h x hx]⟩
    · rintro ⟨hx, hD⟩
      exact ⟨hx, by rwa [h x hx]⟩
  unfold outVals
  rw [hfil]
  split_ifs
  · refine Finset.image_congr fun x hx => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [h x hx.2.1]
  · rfl

/-- **A 1-local property** `CL_a` (`CFHL20` Example 5.28): a collision of `a ∈ S` with an entry outside
`S`, of which there are at most `n`. -/
lemma single_bound (χ : X → AddChar Y ℂ) (S : Finset X) (hχ : ∀ x, x ∉ S → χ x = 0) {a : X}
    (ha : a ∈ S) (n : ℕ) (f : (X → Option Y) → ℂ) (hf : ∀ D, f D ≠ 0 → ¬ coll D) :
    nrm (rst (LV a (outVals S n)) (tensorOp (fun x => cOreg (χ x)) *ᵥ f)) ≤
      Real.sqrt (10 * n / Fintype.card Y) * nrm f := by
  have hfL : rst (fun D => ¬ LV a (outVals S n) D) f = f :=
    rst_of_support fun D hD hLD => hf D hD (coll_of_LV_out ha hLD)
  obtain ⟨g, hg⟩ : ∃ g, g = tensorOp (fun x => cOreg (Function.update χ a 0 x)) *ᵥ f :=
    ⟨_, rfl⟩
  have hcomm : tensorOp (fun x => cOreg (Function.update χ a 0 x)) *ᵥ f =
      rst (fun D => ¬ LV a (outVals S n) D) g := by
    conv_lhs => rw [← hfL]
    rw [hg]
    refine tensorOp_mulVec_rst _ (insert a (univ.filter fun x => x ∉ S)) ?_ _ ?_ f
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | hx
      · rw [Function.update_self, cOreg_zero]
      · rw [Function.update_of_ne (fun e => hx (by rw [e]; exact ha)), hχ x hx, cOreg_zero]
    · intro D D' hDD'
      have ha' : D a = D' a := hDD' a (by simp)
      have hout : outVals S n D = outVals S n D' :=
        outVals_congr S n fun x hx => hDD' x (by simp [hx])
      simp only [LV, ha', hout]
  rw [cOtensor_split χ a, ← Matrix.mulVec_mulVec, hcomm, ← nrm_mulVec_unitary
    (cOtensor_mem (Function.update χ a 0)) f, ← hg]
  exact frob_cOreg a (χ a) _ (outVals_update S n ha) n (card_outVals_le S n) g

/-- **The covering** of a new collision by the local properties. -/
lemma cover (χ : X → AddChar Y ℂ) (S : Finset X) (hχ : ∀ x, x ∉ S → χ x = 0) (n : ℕ)
    (f : (X → Option Y) → ℂ) (hf : ∀ D, f D ≠ 0 → ¬ coll D ∧ dbSize D ≤ n)
    (D' : X → Option Y) (hc : coll D') (hv : (tensorOp (fun x => cOreg (χ x)) *ᵥ f) D' ≠ 0) :
    (∃ p ∈ S.offDiag, LV p.1 (fun D => (D p.2).toFinset) D') ∨
      ∃ a ∈ S, LV a (outVals S n) D' := by
  obtain ⟨D, -, hDD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hT := left_ne_zero_of_mul hDD
  have hfD := (hf D (right_ne_zero_of_mul hDD))
  have hag : ∀ x, x ∉ S → D' x = D x := fun x hx =>
    tensorOp_ne_zero_agree (A := univ.filter fun x => x ∉ S)
      (fun x hx => by
        rw [Finset.mem_filter] at hx
        rw [hχ x hx.2, cOreg_zero]) hT x (by simp [hx])
  have hcount : #(univ.filter fun x => x ∉ S ∧ D' x ≠ none) ≤ n := by
    calc #(univ.filter fun x => x ∉ S ∧ D' x ≠ none)
        = #(univ.filter fun x => x ∉ S ∧ D x ≠ none) := by
          congr 1
          refine Finset.filter_congr fun x _ => ?_
          constructor
          · rintro ⟨hx, h⟩; exact ⟨hx, by rwa [← hag x hx]⟩
          · rintro ⟨hx, h⟩; exact ⟨hx, by rwa [hag x hx]⟩
      _ ≤ dbSize D := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2
      _ ≤ n := hfD.2
  have hmem_out : ∀ x, x ∉ S → D' x ≠ none → (D' x).getD 0 ∈ outVals S n D' := by
    intro x hx hne
    unfold outVals
    rw [if_pos hcount, Finset.mem_image]
    exact ⟨x, by simp [hx, hne], rfl⟩
  obtain ⟨x, x', hxx', hxn, hxe⟩ := hc
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hxn
  by_cases hx : x ∈ S
  · by_cases hx' : x' ∈ S
    · left
      refine ⟨(x, x'), Finset.mem_offDiag.2 ⟨hx, hx', hxx'⟩, y, ?_, hy⟩
      simp only [Option.mem_toFinset, Option.mem_def]
      rw [← hxe, hy]
    · right
      refine ⟨x, hx, y, ?_, hy⟩
      have := hmem_out x' hx' (by rw [← hxe]; exact hxn)
      rwa [← hxe, hy, Option.getD_some] at this
  · by_cases hx' : x' ∈ S
    · right
      refine ⟨x', hx', y, ?_, by rw [← hxe, hy]⟩
      have := hmem_out x hx hxn
      rwa [hy, Option.getD_some] at this
    · exfalso
      apply hfD.1
      refine ⟨x, x', hxx', by rw [← hag x hx]; exact hxn, ?_⟩
      rw [← hag x hx, ← hag x' hx', hxe]

lemma block_arith (k n s o : ℕ) (hs : s ≤ k) (ho : o ≤ k ^ 2) (M : ℝ) (hM : 0 < M) (N : ℝ)
    (hN : 0 ≤ N) :
    (o * (40 / M) + s * (10 * n / M)) * N ≤ (10 * (4 * k ^ 2 + k * n) / M) * N := by
  apply mul_le_mul_of_nonneg_right _ hN
  have h1 : (o : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast ho
  have h2 : (s : ℝ) ≤ k := by exact_mod_cast hs
  have e : (10 * (4 * (k : ℝ) ^ 2 + k * n) / M) = (k : ℝ) ^ 2 * (40 / M) + k * (10 * n / M) := by
    field_simp
    ring
  rw [e]
  gcongr

/-- Pointwise covering of a property by two families of properties. -/
lemma sq_le_cover {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (Pp : ι → (X → Option Y) → Prop) [∀ p, DecidablePred (Pp p)]
    (Ps : κ → (X → Option Y) → Prop) [∀ a, DecidablePred (Ps a)]
    (P : (X → Option Y) → Prop) [DecidablePred P] (v : (X → Option Y) → ℂ) (D' : X → Option Y)
    (h : P D' → v D' ≠ 0 → (∃ p ∈ s, Pp p D') ∨ ∃ a ∈ t, Ps a D') :
    ‖if P D' then v D' else 0‖ ^ 2 ≤
      (∑ p ∈ s, ‖rst (Pp p) v D'‖ ^ 2) + ∑ a ∈ t, ‖rst (Ps a) v D'‖ ^ 2 := by
  have h0 : 0 ≤ (∑ p ∈ s, ‖rst (Pp p) v D'‖ ^ 2) + ∑ a ∈ t, ‖rst (Ps a) v D'‖ ^ 2 := by
    positivity
  by_cases hP : P D'
  · by_cases hz : v D' = 0
    · rw [if_pos hP, hz, norm_zero, zero_pow two_ne_zero]
      exact h0
    · rw [if_pos hP]
      rcases h hP hz with ⟨p, hp, hL⟩ | ⟨a, ha, hL⟩
      · have : ‖rst (Pp p) v D'‖ ^ 2 = ‖v D'‖ ^ 2 := by simp only [rst, if_pos hL]
        rw [← this]
        exact (Finset.single_le_sum (f := fun p => ‖rst (Pp p) v D'‖ ^ 2)
          (fun _ _ => by positivity) hp).trans (le_add_of_nonneg_right (by positivity))
      · have : ‖rst (Ps a) v D'‖ ^ 2 = ‖v D'‖ ^ 2 := by simp only [rst, if_pos hL]
        rw [← this]
        exact (Finset.single_le_sum (f := fun a => ‖rst (Ps a) v D'‖ ^ 2)
          (fun _ _ => by positivity) ha).trans (le_add_of_nonneg_left (by positivity))
  · rw [if_neg hP, norm_zero, zero_pow two_ne_zero]
    exact h0

/-- Summing the covering bounds. -/
lemma sum_cover_le {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (Pp : ι → (X → Option Y) → Prop) [∀ p, DecidablePred (Pp p)]
    (Ps : κ → (X → Option Y) → Prop) [∀ a, DecidablePred (Ps a)]
    (P : (X → Option Y) → Prop) [DecidablePred P] (v : (X → Option Y) → ℂ)
    (h : ∀ D', P D' → v D' ≠ 0 → (∃ p ∈ s, Pp p D') ∨ ∃ a ∈ t, Ps a D')
    (cp cs N : ℝ) (hp : ∀ p ∈ s, ∑ D', ‖rst (Pp p) v D'‖ ^ 2 ≤ cp * N)
    (hs : ∀ a ∈ t, ∑ D', ‖rst (Ps a) v D'‖ ^ 2 ≤ cs * N) :
    ∑ D', ‖if P D' then v D' else 0‖ ^ 2 ≤ (#s * cp + #t * cs) * N := by
  calc ∑ D', ‖if P D' then v D' else 0‖ ^ 2
      ≤ ∑ D', ((∑ p ∈ s, ‖rst (Pp p) v D'‖ ^ 2) + ∑ a ∈ t, ‖rst (Ps a) v D'‖ ^ 2) :=
        Finset.sum_le_sum fun D' _ => sq_le_cover s t Pp Ps P v D' (h D')
    _ = (∑ p ∈ s, ∑ D', ‖rst (Pp p) v D'‖ ^ 2) + ∑ a ∈ t, ∑ D', ‖rst (Ps a) v D'‖ ^ 2 := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_comm
    _ ≤ (∑ _p ∈ s, cp * N) + ∑ _a ∈ t, cs * N :=
        add_le_add (Finset.sum_le_sum hp) (Finset.sum_le_sum hs)
    _ = (#s * cp + #t * cs) * N := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring

lemma nrm_bound_sq {f g : (X → Option Y) → ℂ} {c : ℝ} (h : nrm g ≤ Real.sqrt c * nrm f)
    (hc : 0 ≤ c) : ∑ D, ‖g D‖ ^ 2 ≤ c * ∑ D, ‖f D‖ ^ 2 := by
  rw [← nrm_sq, ← nrm_sq]
  calc nrm g ^ 2 ≤ (Real.sqrt c * nrm f) ^ 2 := by
        gcongr
        exact nrm_nonneg _
    _ = c * nrm f ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]

/-- **`CFHL20` Example 5.28 with Theorems 5.17 and 5.26**: the collision transition on one block. -/
lemma block_bound {k : ℕ} (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (n : ℕ)
    (f : (X → Option Y) → ℂ) (hf : ∀ D, ¬ (¬ coll D ∧ dbSize D ≤ n) → f D = 0) :
    ∑ D', ‖if coll D' then ∑ D, Tm xs yh D' D * f D else 0‖ ^ 2 ≤
      (10 * (4 * k ^ 2 + k * n) / Fintype.card Y) * ∑ D, ‖f D‖ ^ 2 := by
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  have hf' : ∀ D, f D ≠ 0 → ¬ coll D ∧ dbSize D ≤ n := fun D hD => by
    by_contra hc
    exact hD (hf D hc)
  have hfc : ∀ D, f D ≠ 0 → ¬ coll D := fun D hD => (hf' D hD).1
  have hχ : ∀ x, x ∉ univ.image xs → chi xs yh x = 0 := fun x hx =>
    chi_of_not_mem xs yh fun i hi => hx (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hvD : ∀ D', ∑ D, Tm xs yh D' D * f D =
      (tensorOp (fun x => cOreg (chi xs yh x)) *ᵥ f) D' := fun D' => rfl
  simp only [hvD]
  have hS_card : #(univ.image xs) ≤ k := by
    calc #(univ.image xs) ≤ #(univ : Finset (Fin k)) := Finset.card_image_le
      _ = k := by simp
  have hoff_card : #(univ.image xs).offDiag ≤ k ^ 2 := by
    rw [Finset.offDiag_card]
    calc #(univ.image xs) * #(univ.image xs) - #(univ.image xs)
        ≤ #(univ.image xs) * #(univ.image xs) := Nat.sub_le _ _
      _ ≤ k * k := Nat.mul_le_mul hS_card hS_card
      _ = k ^ 2 := by ring
  refine (sum_cover_le (univ.image xs).offDiag (univ.image xs)
    (fun p => LV p.1 fun D => (D p.2).toFinset) (fun a => LV a (outVals (univ.image xs) n))
    coll _ (fun D' hc hv => cover (chi xs yh) (univ.image xs) hχ n f hf' D' hc hv)
    (40 / Fintype.card Y) (10 * n / Fintype.card Y) (∑ D, ‖f D‖ ^ 2) ?_ ?_).trans
    (block_arith k n _ _ hS_card hoff_card _ hM _ (by positivity))
  · intro p hp
    rw [Finset.mem_offDiag] at hp
    refine nrm_bound_sq ?_ (by positivity)
    have h := pair_bound (chi xs yh) hp.2.2 f hfc
    have e : Real.sqrt (40 / Fintype.card Y) = 2 * Real.sqrt (10 * 1 / Fintype.card Y) := by
      rw [show (40 : ℝ) / Fintype.card Y = 2 ^ 2 * (10 * 1 / Fintype.card Y) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [e]
    exact h
  · intro a ha
    exact nrm_bound_sq (single_bound (chi xs yh) (univ.image xs) hχ ha n f hfc) (by positivity)

end Block

end

end QCertBench.COMPORACLE
