import QCertBench.STABSIM.Rows

/-!
# STABSIM: the invariant of the tableau algorithm

`Good T ψ`: `ψ` is a unit vector, the stabilizer rows of `T` fix it, and the symplectic Gram matrix of
the `2n` rows is AG04's: `R_h · R_{h+n} = 1` and every other pair commutes. From it:
* the `2n` bit vectors of the rows are a basis of `(ZMod 2)^{2n}` (`linIndep`, `eq_zero_of_form`);
* Proposition 3 (i): the stabilizer rows generate `S(|ψ⟩)` (`closure_stab_eq`), and the rows with
  `i·I` generate `𝒫ₙ` (`closure_rows_eq`);
* the stabilizer rows determine `ψ` up to a phase (`unique_of_good`).
-/

namespace QCertBench.STABSIM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

variable {n : ℕ}

/-! ## Bit vectors and the symplectic form -/

/-- The bits `(x, z)` of a row as a vector over `ZMod 2`. -/
abbrev BV (n : ℕ) : Type := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- The bit vector of a row. -/
def Row.vec (R : Row n) : BV n := (R.x, R.z)

/-- The symplectic form on bit vectors. -/
def form (u v : BV n) : ZMod 2 := ∑ j, u.1 j * v.2 j + ∑ j, v.1 j * u.2 j

lemma symp_eq_form (R S : Row n) : symp R S = form R.vec S.vec := rfl

lemma form_comm (u v : BV n) : form u v = form v u := by
  rw [form, form, add_comm]

lemma form_add_left (u u' v : BV n) : form (u + u') v = form u v + form u' v := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
  ring

lemma form_smul_left (c : ZMod 2) (u v : BV n) : form (c • u) v = c * form u v := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> ring

lemma form_zero_left (v : BV n) : form 0 v = 0 := by
  simp [form]

lemma form_sum_left {ι : Type*} (s : Finset ι) (c : ι → ZMod 2) (u : ι → BV n) (v : BV n) :
    form (∑ i ∈ s, c i • u i) v = ∑ i ∈ s, c i * form (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, form_add_left, form_smul_left, ih]

lemma form_self (u : BV n) : form u u = 0 := by
  rw [form, zmod2_add_self]

/-! ## The invariant -/

/-- The partner of a row: `R_h ↔ R_{h+n}`. -/
abbrev partner (k : RowIdx n) : RowIdx n := k.swap

/-- **The invariant of the tableau algorithm** for the tableau `T` and the state `ψ`. -/
structure Good (T : Tableau n) (ψ : State n) : Prop where
  norm : ‖ψ‖ = 1
  fix : ∀ h, act (T (.inr h)).op ψ = ψ
  gram : ∀ k l, symp (T k) (T l) = if l = partner k then 1 else 0

variable {T : Tableau n} {ψ : State n}

lemma Good.form_partner (hG : Good T ψ) (c : RowIdx n → ZMod 2) (k : RowIdx n) :
    form (∑ l, c l • (T l).vec) (T (partner k)).vec = c k := by
  rw [form_sum_left]
  have h : ∀ l, form (T l).vec (T (partner k)).vec = if l = k then 1 else 0 := by
    intro l
    rw [← symp_eq_form, hG.gram]
    by_cases hl : l = k
    · subst hl
      simp
    · have hne : ¬ partner k = partner l := fun h => hl (by simpa using (congrArg Sum.swap h).symm)
      simp only [hl, hne, ↓reduceIte]
  simp [h]

lemma Good.linIndep (hG : Good T ψ) : LinearIndependent (ZMod 2) fun k => (T k).vec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have := hG.form_partner c k
  rw [hc, form_zero_left] at this
  exact this.symm

lemma Good.span_eq_top (hG : Good T ψ) :
    Submodule.span (ZMod 2) (Set.range fun k => (T k).vec) = ⊤ := by
  refine hG.linIndep.span_eq_top_of_card_eq_finrank' ?_
  rw [Fintype.card_sum, Fintype.card_fin, Module.finrank_prod, Module.finrank_fin_fun]

/-- A vector with zero form against every row is zero. -/
lemma Good.eq_zero_of_form (hG : Good T ψ) (u : BV n) (hu : ∀ k, form u (T k).vec = 0) :
    u = 0 := by
  have hmem : u ∈ Submodule.span (ZMod 2) (Set.range fun k => (T k).vec) := by
    rw [hG.span_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hmem
  have hc0 : ∀ k, c k = 0 := by
    intro k
    have := hG.form_partner c k
    rw [hc, hu] at this
    exact this.symm
  rw [← hc]
  simp [hc0]

/-! ## The stabilizer rows -/

/-- The stabilizer rows as unitaries. -/
noncomputable def stabU (T : Tableau n) (h : Fin n) : UOp n := (T (.inr h)).uop

lemma stab_set_eq (T : Tableau n) :
    {U : UOp n | ∃ h, (U : Op n) = (T (.inr h)).op} = Set.range (stabU T) := by
  ext U
  constructor
  · rintro ⟨h, hU⟩
    exact ⟨h, uOp_ext hU.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, rfl⟩

lemma Good.symp_dd (hG : Good T ψ) (h k : Fin n) : symp (T (.inl h)) (T (.inl k)) = 0 := by
  rw [hG.gram]
  simp

lemma Good.symp_ss (hG : Good T ψ) (h k : Fin n) : symp (T (.inr h)) (T (.inr k)) = 0 := by
  rw [hG.gram]
  simp

lemma Good.symp_ds (hG : Good T ψ) (h k : Fin n) :
    symp (T (.inl h)) (T (.inr k)) = if h = k then 1 else 0 := by
  rw [hG.gram]
  by_cases hk : h = k
  · subst hk
    simp
  · simp [hk, Ne.symm hk]

lemma Good.stab_commute (hG : Good T ψ) (h k : Fin n) :
    stabU T h * stabU T k = stabU T k * stabU T h := by
  apply uOp_ext
  rw [coe_uMul, coe_uMul]
  exact (op_commute_iff _ _).2 (hG.symp_ss h k)

lemma Good.stab_indep (hG : Good T ψ) : IsIndependent (stabU T) := by
  intro i hi
  have hle : Subgroup.closure (stabU T '' {j | j ≠ i}) ≤
      Subgroup.centralizer {(T (.inl i)).uop} := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    apply uOp_ext
    rw [coe_uMul, coe_uMul]
    refine (op_commute_iff _ _).2 ?_
    rw [hG.symp_ds]
    exact ite_eq_right (Ne.symm hj)
  have hc := Subgroup.mem_centralizer_iff.1 (hle hi) _ rfl
  have hc' := congrArg (fun U : UOp n => (U : Op n)) hc
  simp only [coe_uMul] at hc'
  have := (op_commute_iff _ _).1 hc'
  rw [hG.symp_ds, ite_eq_left rfl] at this
  exact one_ne_zero this

lemma Good.stab_fixed (hG : Good T ψ) :
    ∀ U ∈ Subgroup.closure (Set.range (stabU T)), act (U : Op n) ψ = ψ :=
  fixed_closure fun h => hG.fix h

lemma Good.stab_le_pauli (T : Tableau n) :
    Subgroup.closure (Set.range (stabU T)) ≤ pauliGroup n :=
  (Subgroup.closure_le _).2 (by rintro _ ⟨h, rfl⟩; exact (T (.inr h)).uop_mem)

lemma Good.stab_neg (hG : Good T ψ) :
    ∀ U ∈ Subgroup.closure (Set.range (stabU T)), (U : Op n) ≠ -1 := by
  intro U hU hneg
  have h1 := hG.stab_fixed U hU
  rw [hneg, act_neg_apply, act_one_apply] at h1
  have h2 : (2 : ℂ) • ψ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    simp
  exact ne_zero_of_norm hG.norm ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

lemma Good.card_stab (hG : Good T ψ) :
    Nat.card (Subgroup.closure (Set.range (stabU T))) = 2 ^ n :=
  le_antisymm (nat_card_le (Good.stab_le_pauli T) hG.stab_neg hG.norm hG.stab_fixed)
    (card_closure_range_ge (fun h => (T (.inr h)).uop_mem) hG.stab_indep)

/-- **Proposition 3 (i), first clause.** -/
lemma Good.closure_stab_eq (hG : Good T ψ) :
    Subgroup.closure {U : UOp n | ∃ h, (U : Op n) = (T (.inr h)).op} = pauliStabilizer ψ := by
  rw [stab_set_eq]
  have hle : Subgroup.closure (Set.range (stabU T)) ≤ pauliStabilizer ψ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨h, rfl⟩
    exact mem_pauliStabilizer.2 ⟨(T (.inr h)).uop_mem, hG.fix h⟩
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [hG.card_stab]
  exact card_stab_le hG.norm

/-- **The stabilizer rows determine the state** up to a global phase. -/
lemma Good.unique (hG : Good T ψ) (φ : State n) (hφ : ‖φ‖ = 1)
    (hfix : ∀ h, act (T (.inr h)).op φ = φ) : EqUpToPhase φ ψ :=
  unique_of_nat_card (Good.stab_le_pauli T) hG.stab_neg hG.norm hφ hG.stab_fixed
    (fixed_closure fun h => hfix h) hG.card_stab

/-! ## Products of rows, and Proposition 3 (i), second clause -/

/-- `i·I` as a unitary. -/
noncomputable def iU (n : ℕ) : UOp n :=
  ⟨Complex.I • 1, smul_mem_unitaryGroup (by simp) (one_mem _)⟩

lemma iU_mem (n : ℕ) : iU n ∈ pauliGroup n := by
  rw [mem_pauliGroup_iff]
  refine ⟨1, fun _ => 0, ?_⟩
  show Complex.I • (1 : Op n) = Complex.I ^ ((1 : Fin 4) : ℕ) • pauliString fun _ => 0
  rw [pauliString_zero']
  simp

lemma coe_iU_pow (n e : ℕ) : (((iU n) ^ e : UOp n) : Op n) = Complex.I ^ e • (1 : Op n) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, coe_uMul, ih]
    show (Complex.I ^ e • (1 : Op n)) * (Complex.I • 1) = _
    rw [smul_mul_smul_comm, one_mul, pow_succ]

/-- The bits of a Pauli label. -/
def labelX (p : Fin 4) : ZMod 2 := if p = 1 ∨ p = 2 then 1 else 0

/-- The bits of a Pauli label. -/
def labelZ (p : Fin 4) : ZMod 2 := if p = 2 ∨ p = 3 then 1 else 0

lemma pauliLabel_labelXZ (p : Fin 4) : pauliLabel (labelX p) (labelZ p) = p := by
  revert p
  decide

/-- The product of the rows listed in `L`, as a phase times a Pauli string. -/
lemma prod_rows (T : Tableau n) (L : List (RowIdx n)) :
    ∃ m : ℕ, (((L.map fun k => (T k).uop).prod : UOp n) : Op n) =
      Complex.I ^ m • pauliString (fun j => pauliLabel ((L.map fun k => (T k).vec).sum.1 j)
        ((L.map fun k => (T k).vec).sum.2 j)) := by
  induction L with
  | nil =>
    refine ⟨0, ?_⟩
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    rw [pow_zero, one_smul]
    show (1 : Op n) = _
    rw [show (fun j : Fin n => pauliLabel ((0 : BV n).1 j) ((0 : BV n).2 j)) = fun _ => 0 from
      funext fun j => rfl, pauliString_zero']
  | cons k L ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨2 * (T k).r.val + (∑ j, (pauliPhase ((T k).label j)
      (pauliLabel ((L.map fun k => (T k).vec).sum.1 j) ((L.map fun k => (T k).vec).sum.2 j)) : ℕ))
        + m, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [coe_uMul, hm, Row.coe_uop, Row.op_eq, smul_mul_smul_comm, pauliString_mul, smul_smul,
      neg_one_pow_eq_I_pow, ← pow_add, ← pow_add]
    congr 1
    · ring_nf
    · congr 1
      funext j
      show pauliXor (pauliLabel ((T k).x j) ((T k).z j)) _ = _
      rw [← pauliLabel_add]
      rfl

lemma iU_pow_mul_mem {H : Subgroup (UOp n)} (hI : iU n ∈ H) {P : UOp n} (hP : P ∈ H) (e : ℕ) :
    iU n ^ e * P ∈ H :=
  mul_mem (pow_mem hI e) hP

/-- **Proposition 3 (i), second clause**, with `i·I`. -/
lemma Good.closure_rows_eq (hG : Good T ψ) :
    Subgroup.closure ({U : UOp n | ∃ k, (U : Op n) = (T k).op} ∪
      {U : UOp n | (U : Op n) = Complex.I • 1}) = pauliGroup n := by
  classical
  set H := Subgroup.closure ({U : UOp n | ∃ k, (U : Op n) = (T k).op} ∪
      {U : UOp n | (U : Op n) = Complex.I • 1}) with hH
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro U (⟨k, hk⟩ | hU)
    · rw [SetLike.mem_coe, mem_pauliGroup_iff, hk]
      exact (T k).isPauliOp
    · have : U = iU n := uOp_ext hU
      rw [this]
      exact iU_mem n
  · intro U hU
    have hIH : iU n ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have hrow : ∀ k, (T k).uop ∈ H := fun k => Subgroup.subset_closure (Or.inl ⟨k, rfl⟩)
    obtain ⟨k, s, hks⟩ := (mem_pauliGroup_iff U).1 hU
    -- the bits of `s` are a combination of the rows
    set u : BV n := (fun j => labelX (s j), fun j => labelZ (s j)) with hu
    have hmem : u ∈ Submodule.span (ZMod 2) (Set.range fun k => (T k).vec) := by
      rw [hG.span_eq_top]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hmem
    set S := Finset.univ.filter fun l => c l = 1 with hS
    obtain ⟨m, hm⟩ := prod_rows T S.toList
    have hsum : (S.toList.map fun k => (T k).vec).sum = u := by
      rw [Finset.sum_map_toList, ← hc, hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases zmod2_cases (c l) with h | h <;> simp [h]
    rw [hsum] at hm
    have hlab : (fun j => pauliLabel (u.1 j) (u.2 j)) = s := funext fun j => pauliLabel_labelXZ _
    rw [hlab] at hm
    have hP : (S.toList.map fun k => (T k).uop).prod ∈ H :=
      H.list_prod_mem (fun x hx => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        exact hrow l)
    have hU' : U = iU n ^ ((k : ℕ) + 3 * m) * (S.toList.map fun k => (T k).uop).prod := by
      apply uOp_ext
      rw [coe_uMul, coe_iU_pow, hm, hks, smul_mul_smul_comm, one_mul, ← pow_add]
      congr 1
      rw [show (k : ℕ) + 3 * m + m = (k : ℕ) + 4 * m by ring, pow_add, pow_mul,
        Complex.I_pow_four, one_pow, mul_one]
    rw [hU']
    exact iU_pow_mul_mem hIH hP _

end QCertBench.STABSIM
