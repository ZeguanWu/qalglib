import QAlgLib.GKWCOUNT.FactA3

/-!
# GKWCOUNT, part 2: Lemma A.4

GKW24 (arXiv:2411.04790v3) Lemma A.4 (p. 33) with its proof (p. 34).

* (85)–(86): `C_{r+1} M_r C_r ⋯ M_1 C_1 = C A_r ⋯ A_1` with `A_j = I + Q_j` and `Q_j` a Hermitian
  Pauli (`altProd_eq`, by `merge`).
* The clean-up for `j = 1, 2, …` (`cleanup`), in the printed cases:
  - `Q_j` anticommutes with some `R ∈ G`, or with a kept `Q_{j*}`: `I + Q_j` acts on
    `A_{j−1} ⋯ A_1 |ρ_λ⟩` as `I + Q_j R` (or `I + Q_j Q_{j*}`), which is `√2` times a Clifford by
    Fact A.3, and that Clifford is merged into `C` as in (85);
  - `Q_j ∈ ⟨Q_1, …, Q_{j−1}, G⟩`: `Q_j` fixes `A_{j−1} ⋯ A_1 |ρ_λ⟩` ((87)) and `A_j` is dropped;
  - otherwise `Q_j` is kept.
  The step "without loss of generality `j* = j − 1`" is filled in by `genGroup_fixes`: every
  element of `⟨Q_1, …, Q_{j−1}, G⟩` fixes `A_{j−1} ⋯ A_1 |ρ_λ⟩`, because `Q_{j*}` commutes with the
  later kept `Q`'s (Item 2) and `Q_{j*} A_{j*} = A_{j*}`.
* Item 3 by (88)–(89): `⟨Q_1, …, Q_{r'}, G⟩` lies in the stabilizer group of the states
  `A_{r'} ⋯ A_1 |ρ_λ⟩` and has at least `2^{r'} |G|` elements (`card_genGroup`: the group doubles at
  each step, by Item 2).
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI QAlgLib.CTADAPTIVE

noncomputable section

variable {K : ℕ} {ι : Type}

/-! ## Groups -/

lemma stabFam_eq (Φ : ι → State K) : stabFam Φ = famStab Φ := rfl

instance (Φ : ι → State K) : Finite (stabFam Φ) := finite_of_le (famStab_le_pauliGroup Φ)

/-- A Hermitian Pauli operator as a unitary. -/
def uHerm (P : HermPauli K) : UOp K :=
  ⟨P.op, smul_mem_unitaryGroup (by simp) (pauliString_mem_unitaryGroup _)⟩

@[simp] lemma coe_uHerm (P : HermPauli K) : ((uHerm P : UOp K) : Op K) = P.op := rfl

lemma isPauliOp_herm (P : HermPauli K) : IsPauliOp P.op :=
  isPauliOp_sign_smul (neg_one_pow_eq_or ℂ (P.sign : ℕ)) P.string

lemma herm_comm_or (A B : HermPauli K) :
    A.op * B.op = B.op * A.op ∨ A.op * B.op = -(B.op * A.op) := by
  have h : A.op * B.op = (-1 : ℂ) ^ anticommCount A.string B.string • (B.op * A.op) := by
    rw [HermPauli.op, HermPauli.op, smul_mul_smul_comm, smul_mul_smul_comm,
      pauliString_comm A.string B.string, smul_smul, smul_smul]
    congr 1
    ring
  rcases neg_one_pow_eq_or ℂ (anticommCount A.string B.string) with h1 | h1
  · left
    rw [h, h1, one_smul]
  · right
    rw [h, h1, neg_one_smul]

lemma mem_centralizer_herm {x : HermPauli K} {U : UOp K}
    (h : x.op * (U : Op K) = (U : Op K) * x.op) : U ∈ Subgroup.centralizer {uHerm x} := by
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  exact uOp_ext (by rw [coe_uMul, coe_uMul, coe_uHerm, h])

lemma comm_of_mem_centralizer {x : HermPauli K} {U : UOp K}
    (h : U ∈ Subgroup.centralizer {uHerm x}) : x.op * (U : Op K) = (U : Op K) * x.op := by
  rw [Subgroup.mem_centralizer_iff] at h
  have h1 := congrArg Subtype.val (h (uHerm x) (Set.mem_singleton _))
  rwa [coe_uMul, coe_uMul, coe_uHerm] at h1

lemma genGroup_le_pauli {G : Subgroup (UOp K)} (hG : G ≤ pauliGroup K) {r : ℕ}
    (Q : Fin r → HermPauli K) (j : ℕ) : genGroup G Q j ≤ pauliGroup K := by
  refine sup_le hG ((Subgroup.closure_le _).2 ?_)
  rintro U ⟨l, -, hl⟩
  rw [SetLike.mem_coe, mem_pauliGroup_iff, hl]
  exact isPauliOp_herm (Q l)

lemma genGroup_zero_eq (G : Subgroup (UOp K)) {r : ℕ} (Q : Fin r → HermPauli K) :
    genGroup G Q 0 = G := by
  have h : {U : UOp K | ∃ l : Fin r, (l : ℕ) < 0 ∧ (U : Op K) = (Q l).op} = ∅ := by
    ext U
    simp
  rw [genGroup, h, Subgroup.closure_empty, sup_bot_eq]

lemma genGroup_mono (G : Subgroup (UOp K)) {r : ℕ} (Q : Fin r → HermPauli K) {j j' : ℕ}
    (h : j ≤ j') : genGroup G Q j ≤ genGroup G Q j' := by
  refine sup_le_sup_left (Subgroup.closure_mono ?_) G
  rintro U ⟨l, hl, hU⟩
  exact ⟨l, lt_of_lt_of_le hl h, hU⟩

lemma mem_genGroup_of_lt (G : Subgroup (UOp K)) {r : ℕ} (Q : Fin r → HermPauli K) {l : Fin r}
    {j : ℕ} (hl : (l : ℕ) < j) : uHerm (Q l) ∈ genGroup G Q j :=
  Subgroup.mem_sup_right (Subgroup.subset_closure ⟨l, hl, rfl⟩)

lemma genGroup_castSucc (G : Subgroup (UOp K)) {r : ℕ} (Q : Fin (r + 1) → HermPauli K) {j : ℕ}
    (hj : j ≤ r) : genGroup G Q j = genGroup G (fun k : Fin r => Q k.castSucc) j := by
  have h : {U : UOp K | ∃ l : Fin (r + 1), (l : ℕ) < j ∧ (U : Op K) = (Q l).op} =
      {U : UOp K | ∃ l : Fin r, (l : ℕ) < j ∧ (U : Op K) = (Q l.castSucc).op} := by
    ext U
    constructor
    · rintro ⟨l, hl, hU⟩
      exact ⟨⟨l, by omega⟩, hl, hU⟩
    · rintro ⟨l, hl, hU⟩
      exact ⟨l.castSucc, hl, hU⟩
  unfold genGroup
  rw [h]

lemma genGroup_snoc (G : Subgroup (UOp K)) {r : ℕ} (Q : Fin r → HermPauli K) (x : HermPauli K)
    {j : ℕ} (hj : j ≤ r) :
    genGroup G (Fin.snoc Q x : Fin (r + 1) → HermPauli K) j = genGroup G Q j := by
  rw [genGroup_castSucc G _ hj]
  congr 1
  funext k
  simp

lemma mProd_snoc {r : ℕ} (Q : Fin r → HermPauli K) (x : HermPauli K) :
    mProd (r + 1) (Fin.snoc Q x : Fin (r + 1) → HermPauli K) = (1 + x.op) * mProd r Q := by
  simp only [mProd, Fin.snoc_last, Fin.snoc_castSucc]

/-! ## Item 2 -/

/-- Item 2 of Lemma A.4 for `Q_1, …, Q_r` and the group `G`. -/
def Item2 (G : Subgroup (UOp K)) {r : ℕ} (Q : Fin r → HermPauli K) : Prop :=
  ∀ j : Fin r, (∀ U ∈ genGroup G Q j, (U : Op K) ≠ (Q j).op) ∧
    ∀ U ∈ genGroup G Q j, (Q j).op * (U : Op K) = (U : Op K) * (Q j).op

lemma Item2.castSucc {G : Subgroup (UOp K)} {r : ℕ} {Q : Fin (r + 1) → HermPauli K}
    (h : Item2 G Q) : Item2 G (fun k : Fin r => Q k.castSucc) := by
  intro j
  rw [← genGroup_castSucc G Q (Nat.le_of_lt j.isLt)]
  exact h j.castSucc

lemma Item2.snoc {G : Subgroup (UOp K)} {r : ℕ} {Q : Fin r → HermPauli K} (h : Item2 G Q)
    {x : HermPauli K} (hx1 : ∀ U ∈ genGroup G Q r, (U : Op K) ≠ x.op)
    (hx2 : ∀ U ∈ genGroup G Q r, x.op * (U : Op K) = (U : Op K) * x.op) :
    Item2 G (Fin.snoc Q x : Fin (r + 1) → HermPauli K) := by
  intro j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.val_last, genGroup_snoc G Q x le_rfl, Fin.snoc_last]
    exact ⟨hx1, hx2⟩
  | cast k =>
    rw [Fin.val_castSucc, genGroup_snoc G Q x (Nat.le_of_lt k.isLt), Fin.snoc_castSucc]
    exact h k

/-! ## (85)–(86) -/

/-- (85): `M D = D (D† M D)` for a Clifford `D` and `M = I + P`, where `D† P D` is a Hermitian
Pauli. -/
lemma merge {D : UOp K} (hD : D ∈ cliffordGroup K) (P : HermPauli K) :
    ∃ Q : HermPauli K, (1 + P.op) * (D : Op K) = (D : Op K) * (1 + Q.op) := by
  obtain ⟨Q, hQ⟩ := conj_herm (inv_mem hD) P
  rw [coe_uInv, conjTranspose_conjTranspose] at hQ
  refine ⟨Q, ?_⟩
  rw [← hQ, mul_add, add_mul, mul_one, one_mul, ← mul_assoc, ← mul_assoc, uOp_mul_conjTranspose,
    one_mul]

/-- **(85)–(86)**: `C_{r+1} M_r C_r ⋯ M_1 C_1 = C A_r ⋯ A_1` with `C` Clifford and
`A_j = I + Q_j`, `Q_j` a Hermitian Pauli. -/
lemma altProd_eq : ∀ (r : ℕ) (C : Fin (r + 1) → cliffordGroup K) (P : Fin r → HermPauli K),
    ∃ (D : UOp K) (Q : Fin r → HermPauli K), D ∈ cliffordGroup K ∧
      altProd r (fun j => ((C j : UOp K) : Op K)) (fun j => 1 + (P j).op) = (D : Op K) * mProd r Q
  | 0, C, P => ⟨C 0, Fin.elim0, (C 0).2, by rw [altProd, mProd, mul_one]⟩
  | r + 1, C, P => by
    obtain ⟨D, Q, hD, h⟩ := altProd_eq r (fun j => C j.castSucc) (fun j => P j.castSucc)
    obtain ⟨Q', hQ'⟩ := merge hD (P (Fin.last r))
    refine ⟨(C (Fin.last (r + 1)) : UOp K) * D, Fin.snoc Q Q', mul_mem (C _).2 hD, ?_⟩
    rw [mProd_snoc, coe_uMul]
    show ((C (Fin.last (r + 1)) : UOp K) : Op K) * (1 + (P (Fin.last r)).op) *
      altProd r (fun j => ((C j.castSucc : UOp K) : Op K)) (fun j => 1 + (P j.castSucc).op) = _
    rw [h]
    calc ((C (Fin.last (r + 1)) : UOp K) : Op K) * (1 + (P (Fin.last r)).op) *
          ((D : Op K) * mProd r Q)
        = ((C (Fin.last (r + 1)) : UOp K) : Op K) * ((1 + (P (Fin.last r)).op) * (D : Op K)) *
            mProd r Q := by simp only [mul_assoc]
      _ = _ := by
        rw [hQ']
        simp only [mul_assoc]

/-! ## Fixed states and the size of `⟨Q_1, …, Q_r, G⟩` -/

lemma comm_fix {V A : Op K} (hc : V * A = A * V) {w : State K} (hw : act V w = w) :
    act V (act A w) = act A w := by
  rw [← act_mul_apply, hc, act_mul_apply, hw]

lemma herm_fix (q : HermPauli K) (w : State K) :
    act q.op (act (1 + q.op) w) = act (1 + q.op) w := by
  rw [← act_mul_apply, mul_add, mul_one, herm_mul_self, add_comm]

/-- Every element of `⟨Q_1, …, Q_r, G⟩` fixes `A_r ⋯ A_1 |ρ⟩` when `G` fixes `|ρ⟩` and Item 2 holds:
the observation behind (87), which also gives "without loss of generality `j* = j − 1`". -/
lemma genGroup_fixes {G : Subgroup (UOp K)} {ρ : State K} (hG : ∀ U ∈ G, act (U : Op K) ρ = ρ) :
    ∀ (r : ℕ) (Q : Fin r → HermPauli K), Item2 G Q →
      ∀ U ∈ genGroup G Q r, act (U : Op K) (act (mProd r Q) ρ) = act (mProd r Q) ρ
  | 0, Q, _ => by
    intro U hU
    rw [genGroup_zero_eq] at hU
    rw [mProd, act_one_apply]
    exact hG U hU
  | r + 1, Q, hQ => by
    have ih := genGroup_fixes hG r (fun k : Fin r => Q k.castSucc) hQ.castSucc
    rw [← genGroup_castSucc G Q le_rfl] at ih
    have hv : act (mProd (r + 1) Q) ρ =
        act (1 + (Q (Fin.last r)).op) (act (mProd r fun k : Fin r => Q k.castSucc) ρ) :=
      act_mul_apply _ _ _
    rw [hv]
    generalize act (mProd r fun k : Fin r => Q k.castSucc) ρ = w at ih ⊢
    have hold : ∀ V ∈ genGroup G Q r,
        act (V : Op K) (act (1 + (Q (Fin.last r)).op) w) = act (1 + (Q (Fin.last r)).op) w := by
      intro V hV
      have hc := (hQ (Fin.last r)).2 V (by rwa [Fin.val_last])
      refine comm_fix ?_ (ih V hV)
      rw [mul_add, add_mul, mul_one, one_mul, hc]
    have hle : genGroup G Q (r + 1) ≤ stabGroup (act (1 + (Q (Fin.last r)).op) w) := by
      refine sup_le (fun V hV => hold V (Subgroup.mem_sup_left hV))
        ((Subgroup.closure_le _).2 ?_)
      rintro V ⟨l, hl, hVl⟩
      by_cases hlr : (l : ℕ) < r
      · exact hold V (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨l, hlr, hVl⟩))
      · have hl' : l = Fin.last r := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hl'] at hVl
        show act (V : Op K) (act (1 + (Q (Fin.last r)).op) w) = act (1 + (Q (Fin.last r)).op) w
        rw [hVl]
        exact herm_fix _ w
    exact fun U hU => hle hU

/-- `⟨Q_1, …, Q_r, G⟩` has at least `2^r |G|` elements when Item 2 holds. -/
lemma card_genGroup {G : Subgroup (UOp K)} (hG : G ≤ pauliGroup K) (r : ℕ) :
    ∀ (Q : Fin r → HermPauli K), Item2 G Q → Nat.card G * 2 ^ r ≤ Nat.card (genGroup G Q r) := by
  induction r with
  | zero =>
    intro Q _
    simp [genGroup_zero_eq]
  | succ r ihr =>
    intro Q hQ
    have ih := ihr (fun k : Fin r => Q k.castSucc) hQ.castSucc
    rw [← genGroup_castSucc G Q le_rfl] at ih
    have hqH : ∀ x ∈ genGroup G Q r, x ≠ uHerm (Q (Fin.last r)) := by
      intro x hx hxq
      exact (hQ (Fin.last r)).1 x (by rwa [Fin.val_last]) (by rw [hxq, coe_uHerm])
    have hHle : genGroup G Q r ≤ genGroup G Q (r + 1) := genGroup_mono G Q (Nat.le_succ r)
    have hq : uHerm (Q (Fin.last r)) ∈ genGroup G Q (r + 1) :=
      mem_genGroup_of_lt G Q (by rw [Fin.val_last]; exact Nat.lt_succ_self r)
    have : Finite (genGroup G Q r) := finite_of_le (genGroup_le_pauli hG Q r)
    have : Finite (genGroup G Q (r + 1)) := finite_of_le (genGroup_le_pauli hG Q (r + 1))
    -- `Subgroup.inclusion` rather than `⟨h, hHle h.2⟩`: with the latter the kernel compares the
    -- two subtypes `genGroup G Q r` and `genGroup G Q (r + 1)` by unfolding, and times out
    have hf : Function.Injective (Sum.elim (Subgroup.inclusion hHle)
        (fun h : genGroup G Q r =>
          (⟨uHerm (Q (Fin.last r)) * h, mul_mem hq (hHle h.2)⟩ : genGroup G Q (r + 1)))) := by
      rintro (h | h) (h' | h') e
      · simp only [Sum.elim_inl] at e
        exact congrArg Sum.inl (Subgroup.inclusion_injective hHle e)
      · have e' := congrArg Subtype.val e
        simp only [Sum.elim_inl, Sum.elim_inr, Subgroup.coe_inclusion] at e'
        exact (hqH _ (mul_mem h.2 (inv_mem h'.2)) (eq_mul_inv_of_mul_eq e'.symm).symm).elim
      · have e' := congrArg Subtype.val e
        simp only [Sum.elim_inl, Sum.elim_inr, Subgroup.coe_inclusion] at e'
        exact (hqH _ (mul_mem h'.2 (inv_mem h.2)) (eq_mul_inv_of_mul_eq e').symm).elim
      · have e' := congrArg Subtype.val e
        simp only [Sum.elim_inr] at e'
        exact congrArg Sum.inr (Subtype.ext (mul_left_cancel e'))
    have h2 := Nat.card_le_card_of_injective _ hf
    rw [Nat.card_sum] at h2
    calc Nat.card G * 2 ^ (r + 1) = Nat.card G * 2 ^ r * 2 := by ring
      _ ≤ Nat.card (genGroup G Q r) * 2 := Nat.mul_le_mul_right 2 ih
      _ = Nat.card (genGroup G Q r) + Nat.card (genGroup G Q r) := by ring
      _ ≤ _ := h2

/-- Scaling the states by non-zero numbers does not change `Stab`. -/
lemma stabFam_smul {Φ Ψ : ι → State K} {z : ι → ℂ} (hz : ∀ i, z i ≠ 0)
    (h : ∀ i, Φ i = z i • Ψ i) : stabFam Φ = stabFam Ψ := by
  ext U
  rw [stabFam_eq, stabFam_eq, mem_famStab, mem_famStab]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [h i, map_smul, smul_right_inj (hz i)]

/-! ## The clean-up -/

/-- Cases (i) and (ii) of the clean-up: if `S` fixes `|v⟩` and `E = (I + xS)/√2`, then
`(I + x)|v⟩ = √2 E|v⟩`. -/
lemma act_one_add_eq {x S E : Op K} (hE : E = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + x * S))
    {v : State K} (hS : act S v = v) : act (1 + x) v = ((Real.sqrt 2 : ℝ) : ℂ) • act E v := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  rw [hE, act_smul_apply, smul_smul, mul_inv_cancel₀ h2, one_smul, act_add, act_add,
    _root_.add_apply, _root_.add_apply, act_mul_apply, hS]

/-- **The clean-up of the printed proof of Lemma A.4**, for the factors `A_m ⋯ A_1` with
`A_j = I + P_j`: a Clifford `D` and kept Hermitian Paulis `Q_1, …, Q_{r'}` with Item 2 such that
`A_m ⋯ A_1 |ρ_λ⟩ ∝ D (I + Q_{r'}) ⋯ (I + Q_1) |ρ_λ⟩`. -/
lemma cleanup {ρ : ι → State K} {i₀ : ι} (h₀ : ‖ρ i₀‖ = 1) :
    ∀ (m : ℕ) (P : Fin m → HermPauli K), ∃ (r' : ℕ) (D : UOp K) (Q : Fin r' → HermPauli K),
      r' ≤ m ∧ D ∈ cliffordGroup K ∧ Item2 (stabFam ρ) Q ∧
      ∀ i, ∃ z : ℂ, act (mProd m P) (ρ i) = z • act ((D : Op K) * mProd r' Q) (ρ i)
  | 0, P => ⟨0, 1, Fin.elim0, le_rfl, one_mem _, fun j => j.elim0, fun i => ⟨1, by
      simp only [mProd, coe_uOne, one_mul, one_smul]⟩⟩
  | m + 1, P => by
    obtain ⟨r', D, Q, hr', hD, hQ, hz⟩ := cleanup h₀ m (fun j => P j.castSucc)
    obtain ⟨x, hx⟩ := merge hD (P (Fin.last m))
    -- `A_{m+1} A_m ⋯ A_1 |ρ_λ⟩ ∝ D (I + x) (I + Q_{r'}) ⋯ (I + Q_1) |ρ_λ⟩`, by (85)
    have hstep : ∀ i, ∃ z : ℂ, act (mProd (m + 1) P) (ρ i) =
        z • act ((D : Op K) * ((1 + x.op) * mProd r' Q)) (ρ i) := by
      intro i
      obtain ⟨z, hzi⟩ := hz i
      refine ⟨z, ?_⟩
      have hm : mProd (m + 1) P =
          (1 + (P (Fin.last m)).op) * mProd m (fun j => P j.castSucc) := rfl
      have he : (1 + (P (Fin.last m)).op) * ((D : Op K) * mProd r' Q) =
          (D : Op K) * ((1 + x.op) * mProd r' Q) := by
        rw [← mul_assoc, hx, mul_assoc]
      rw [hm, act_mul_apply, hzi, map_smul, ← act_mul_apply, he]
    have hfix : ∀ i, ∀ U ∈ genGroup (stabFam ρ) Q r',
        act (U : Op K) (act (mProd r' Q) (ρ i)) = act (mProd r' Q) (ρ i) := fun i =>
      genGroup_fixes (G := stabFam ρ) (ρ := ρ i) (fun V hV => (mem_famStab.1 hV).2 i) r' Q hQ
    by_cases h1 : (∃ U ∈ stabFam ρ, ∃ R : HermPauli K, (U : Op K) = R.op ∧
        x.op * R.op = -(R.op * x.op)) ∨ ∃ k : Fin r', x.op * (Q k).op = -((Q k).op * x.op)
    · -- cases (i) and (ii): `I + x` is replaced by the Clifford `(I + x S)/√2` (Fact A.3)
      obtain ⟨S, ⟨U, hU, hUS⟩, hSx⟩ : ∃ S : HermPauli K,
          (∃ U ∈ genGroup (stabFam ρ) Q r', (U : Op K) = S.op) ∧ x.op * S.op = -(S.op * x.op) := by
        rcases h1 with ⟨U, hU, R, hUR, hxR⟩ | ⟨k, hk⟩
        · exact ⟨R, ⟨U, Subgroup.mem_sup_left hU, hUR⟩, hxR⟩
        · exact ⟨Q k, ⟨uHerm (Q k), mem_genGroup_of_lt _ Q k.isLt, rfl⟩, hk⟩
      obtain ⟨-, E, hE, hEop⟩ := factA3 K x S hSx
      refine ⟨r', D * E, Q, Nat.le_succ_of_le hr', mul_mem hD hE, hQ, fun i => ?_⟩
      obtain ⟨z, hzi⟩ := hstep i
      have hS : act S.op (act (mProd r' Q) (ρ i)) = act (mProd r' Q) (ρ i) := by
        rw [← hUS]
        exact hfix i U hU
      refine ⟨z * ((Real.sqrt 2 : ℝ) : ℂ), ?_⟩
      rw [hzi, act_mul_apply, act_mul_apply, act_one_add_eq hEop hS, map_smul, smul_smul, coe_uMul,
        act_mul_apply, act_mul_apply]
    · by_cases h2 : ∃ U ∈ genGroup (stabFam ρ) Q r', (U : Op K) = x.op
      · -- case (iii) with `Q_j ∈ ⟨Q_1, …, Q_{j−1}, G⟩`: `A_j` is dropped ((87))
        obtain ⟨U, hU, hUx⟩ := h2
        refine ⟨r', D, Q, Nat.le_succ_of_le hr', hD, hQ, fun i => ?_⟩
        obtain ⟨z, hzi⟩ := hstep i
        have hx' : act x.op (act (mProd r' Q) (ρ i)) = act (mProd r' Q) (ρ i) := by
          rw [← hUx]
          exact hfix i U hU
        refine ⟨z * 2, ?_⟩
        rw [hzi, act_mul_apply, act_mul_apply, act_add, _root_.add_apply, act_one_apply,
          hx', ← two_smul ℂ, map_smul, smul_smul, act_mul_apply]
      · -- case (iii) otherwise: `Q_j` is kept
        have hcomm : ∀ U ∈ genGroup (stabFam ρ) Q r', x.op * (U : Op K) = (U : Op K) * x.op := by
          have hle : genGroup (stabFam ρ) Q r' ≤ Subgroup.centralizer {uHerm x} := by
            refine sup_le (fun U hU => mem_centralizer_herm ?_) ((Subgroup.closure_le _).2 ?_)
            · obtain ⟨b, s, hbs⟩ := famStab_phase h₀ hU
              rcases herm_comm_or x ⟨b, s⟩ with hc | hc
              · rw [hbs]
                exact hc
              · exact (h1 (Or.inl ⟨U, hU, ⟨b, s⟩, hbs, hc⟩)).elim
            · rintro U ⟨l, -, hUl⟩
              refine mem_centralizer_herm ?_
              rcases herm_comm_or x (Q l) with hc | hc
              · rw [hUl]
                exact hc
              · exact (h1 (Or.inr ⟨l, hc⟩)).elim
          exact fun U hU => comm_of_mem_centralizer (hle hU)
        have hnot : ∀ U ∈ genGroup (stabFam ρ) Q r', (U : Op K) ≠ x.op :=
          fun U hU hUx => h2 ⟨U, hU, hUx⟩
        refine ⟨r' + 1, D, Fin.snoc Q x, Nat.succ_le_succ hr', hD, hQ.snoc hnot hcomm, fun i => ?_⟩
        obtain ⟨z, hzi⟩ := hstep i
        exact ⟨z, by rw [hzi, mProd_snoc]⟩

/-! ## Lemma A.4 -/

/-- **GKW24 Lemma A.4** (p. 33), Items 1–3. -/
theorem lemmaA4 : LemmaA4 := by
  intro K r ι ρ τ C P hρ hτ h84
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · -- the empty family: nothing to clean up
    have hst : stabFam ρ = stabFam τ := by
      rw [stabFam, stabFam, iInf_of_empty, iInf_of_empty]
    refine ⟨0, 1, Fin.elim0, Nat.zero_le _, one_mem _, fun i => isEmptyElim i, fun j => j.elim0, ?_⟩
    simp [hst]
  · obtain ⟨D₀, Q₀, hD₀, hD₀eq⟩ := altProd_eq r C P
    obtain ⟨r', D, Q, hr', hD, hQ, hz⟩ := cleanup (hρ i₀) r Q₀
    have hw : ∀ i, ∃ z : ℂ, z ≠ 0 ∧
        τ i = z • act ((D₀ * D : UOp K) : Op K) (act (mProd r' Q) (ρ i)) := by
      intro i
      obtain ⟨z₁, h₁⟩ := h84 i
      obtain ⟨z₂, h₂⟩ := hz i
      have he : τ i = (z₁ * z₂) • act ((D₀ * D : UOp K) : Op K) (act (mProd r' Q) (ρ i)) := by
        rw [h₁, hD₀eq, act_mul_apply, h₂, map_smul, smul_smul, coe_uMul, act_mul_apply,
          act_mul_apply]
      refine ⟨z₁ * z₂, fun h0 => ?_, he⟩
      have h1 := hτ i
      rw [he, h0, zero_smul, norm_zero] at h1
      exact zero_ne_one h1
    choose z hz0 hzτ using hw
    refine ⟨r', D₀ * D, Q, hr', mul_mem hD₀ hD, fun i => ⟨z i, ?_⟩, hQ, ?_⟩
    · -- Item 1
      rw [hzτ i, act_mul_apply]
    · -- Item 3, by (88)–(89)
      rw [stabFam_smul hz0 hzτ, stabFam_eq, stabFam_eq, card_famStab_conj (mul_mem hD₀ hD)]
      calc Nat.card (famStab ρ) * 2 ^ r' ≤ Nat.card (genGroup (stabFam ρ) Q r') :=
            card_genGroup (famStab_le_pauliGroup ρ) r' Q hQ
        _ ≤ Nat.card (famStab fun i => act (mProd r' Q) (ρ i)) := by
            refine Subgroup.card_le_of_le fun U hU => ?_
            refine mem_famStab.2 ⟨genGroup_le_pauli (famStab_le_pauliGroup ρ) Q r' hU, fun i => ?_⟩
            exact genGroup_fixes (G := stabFam ρ) (ρ := ρ i) (fun V hV => (mem_famStab.1 hV).2 i)
              r' Q hQ U hU

end

end QAlgLib.GKWCOUNT
