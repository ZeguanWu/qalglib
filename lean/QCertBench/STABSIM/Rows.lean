import QCertBench.STABSIM.Statement
import QCertBench.PAULI.Main

/-!
# STABSIM: loops, rows and their operators, `rowsum`, the gate procedures

* The semantics of `Costed` loops (`forEach_val`, `forEach_cost_le`) and of the loops of
  `Model.lean`.
* The dictionary between AG04's bits and PAULI's labels: bit addition is `pauliXor`, `g` is
  `pauliPhase` mod 4, and the symplectic product is the parity of `anticommCount`.
* `symplecticCommutation`, `rowsum_op` (`Rowsum`), `gateUpdates` (`GateUpdates`).
-/

namespace QCertBench.STABSIM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

/-! ## `Costed` -/

section CostedLemmas

variable {α β σ ι : Type}

@[simp] lemma Costed.val_pure (a : α) : (pure a : Costed α).val = a := rfl
@[simp] lemma Costed.cost_pure (a : α) : (pure a : Costed α).cost = 0 := rfl
@[simp] lemma Costed.val_bind (x : Costed α) (f : α → Costed β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] lemma Costed.cost_bind (x : Costed α) (f : α → Costed β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] lemma tick_val : tick.val = () := rfl
@[simp] lemma tick_cost : tick.cost = 1 := rfl

lemma forEach_cons (i : ι) (l : List ι) (body : σ → ι → Costed σ) (s : σ) :
    forEach (i :: l) body s =
      (tick >>= fun _ => body s i) >>= fun s' => forEach l body s' := rfl

lemma forEach_val (l : List ι) (body : σ → ι → Costed σ) (s : σ) :
    (forEach l body s).val = l.foldl (fun s i => (body s i).val) s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [forEach_cons, Costed.val_bind, ih]
    rfl

lemma forEach_cost_le (l : List ι) (body : σ → ι → Costed σ) (c : ℕ)
    (h : ∀ s i, (body s i).cost ≤ c) (s : σ) :
    (forEach l body s).cost ≤ l.length * (c + 1) := by
  induction l generalizing s with
  | nil => simp [forEach]
  | cons i l ih =>
    rw [forEach_cons, Costed.cost_bind, Costed.cost_bind, tick_cost, List.length_cons]
    have h1 := h s i
    have h2 := ih ((tick >>= fun _ => body s i).val)
    nlinarith

lemma forEach_pure_cost (l : List ι) (f : σ → ι → σ) (s : σ) :
    (forEach l (fun s i => pure (f s i)) s).cost = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [forEach_cons, Costed.cost_bind, Costed.cost_bind, tick_cost, Costed.cost_pure, ih,
      List.length_cons]
    ring

end CostedLemmas

/-! ## Loops that update one entry per pass -/

lemma foldl_update {ι α : Type} [DecidableEq ι] (F : ι → α → α) :
    ∀ (l : List ι), l.Nodup → ∀ f : ι → α,
      l.foldl (fun g i => Function.update g i (F i (g i))) f =
        fun k => if k ∈ l then F k (f k) else f k := by
  intro l
  induction l with
  | nil => intro _ f; funext k; simp
  | cons i l ih =>
    intro hl f
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    funext k
    by_cases hk : k ∈ l
    · have hki : k ≠ i := fun h => hl.1 (h ▸ hk)
      simp [hk, Function.update_of_ne hki]
    · by_cases hki : k = i
      · subst hki
        simp [hk]
      · simp [hk, hki]

lemma mem_allRows {n : ℕ} (k : RowIdx n) : k ∈ allRows n := by
  rcases k with k | k <;> simp [allRows]

lemma nodup_allRows (n : ℕ) : (allRows n).Nodup := by
  rw [allRows, List.nodup_append]
  refine ⟨(List.nodup_finRange n).map Sum.inl_injective,
    (List.nodup_finRange n).map Sum.inr_injective, ?_⟩
  simp

lemma length_allRows (n : ℕ) : (allRows n).length = 2 * n := by
  simp [allRows]
  ring

variable {n : ℕ}

lemma foldl_rowUpdate (Fx Fz : Fin n → ZMod 2 → ZMod 2) :
    ∀ (l : List (Fin n)) (R : Row n),
      l.foldl (fun S j => (⟨Function.update S.x j (Fx j (S.x j)),
          Function.update S.z j (Fz j (S.z j)), S.r⟩ : Row n)) R =
        ⟨l.foldl (fun g j => Function.update g j (Fx j (g j))) R.x,
          l.foldl (fun g j => Function.update g j (Fz j (g j))) R.z, R.r⟩ := by
  intro l
  induction l with
  | nil => intro R; rfl
  | cons j l ih => intro R; exact ih _

lemma foldl_rowUpdate_all (Fx Fz : Fin n → ZMod 2 → ZMod 2) (R : Row n) :
    (List.finRange n).foldl (fun S j => (⟨Function.update S.x j (Fx j (S.x j)),
        Function.update S.z j (Fz j (S.z j)), S.r⟩ : Row n)) R =
      ⟨fun j => Fx j (R.x j), fun j => Fz j (R.z j), R.r⟩ := by
  rw [foldl_rowUpdate, foldl_update _ _ (List.nodup_finRange n),
    foldl_update _ _ (List.nodup_finRange n)]
  simp

lemma writeBits_val (R S : Row n) : (writeBits R S).val = R := by
  simp only [writeBits, Costed.val_bind, forEach_val, Costed.val_pure]
  have h := foldl_rowUpdate_all (fun j _ => R.x j) (fun j _ => R.z j) S
  rw [h]

lemma writeBits_cost (R S : Row n) : (writeBits R S).cost = n + 1 := by
  simp only [writeBits, Costed.cost_bind, tick_cost, Costed.cost_pure]
  rw [forEach_pure_cost, List.length_finRange]

lemma writeRow_val (i : RowIdx n) (R : Row n) (T : Tableau n) :
    (writeRow i R T).val = Function.update T i R := by
  simp [writeRow, writeBits_val]

lemma writeRow_cost (i : RowIdx n) (R : Row n) (T : Tableau n) :
    (writeRow i R T).cost = n + 1 := by
  simp [writeRow, writeBits_cost]

lemma forAllRows_val (f : Row n → Row n) (T : Tableau n) :
    (forAllRows f T).val = fun k => f (T k) := by
  simp only [forAllRows, forEach_val, Costed.val_pure]
  rw [foldl_update (fun _ R => f R) _ (nodup_allRows n)]
  funext k
  simp [mem_allRows]

lemma forAllRows_cost (f : Row n → Row n) (T : Tableau n) :
    (forAllRows f T).cost = 2 * n := by
  rw [forAllRows, forEach_pure_cost, length_allRows]

/-! ## `findP` -/

/-- The body of `findP`'s loop. -/
def findStep (P : Fin n → Prop) [DecidablePred P] (p : Option (Fin n)) (q : Fin n) :
    Option (Fin n) :=
  match p with
  | some p => some p
  | none => if P q then some q else none

lemma foldl_findStep_some (P : Fin n → Prop) [DecidablePred P] (p : Fin n) :
    ∀ l : List (Fin n), l.foldl (findStep P) (some p) = some p := by
  intro l
  induction l with
  | nil => rfl
  | cons q l ih => exact ih

lemma foldl_findStep_none (P : Fin n → Prop) [DecidablePred P] :
    ∀ l : List (Fin n), (l.foldl (findStep P) none = none ↔ ∀ q ∈ l, ¬ P q) ∧
      ∀ q, l.foldl (findStep P) none = some q → P q := by
  intro l
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons]
    by_cases hq : P q
    · have h1 : findStep P none q = some q := by simp [findStep, hq]
      rw [h1, foldl_findStep_some]
      refine ⟨by simp [hq], fun q' h => ?_⟩
      cases h
      exact hq
    · have h1 : findStep P none q = none := by simp [findStep, hq]
      rw [h1]
      refine ⟨?_, ih.2⟩
      rw [ih.1]
      simp [hq]

lemma findP_val (a : Fin n) (T : Tableau n) :
    (findP a T).val = (List.finRange n).foldl (findStep fun q => (T (.inr q)).x a = 1) none := by
  rw [findP, forEach_val]
  rfl

lemma findP_none_iff (a : Fin n) (T : Tableau n) :
    (findP a T).val = none ↔ ∀ q, (T (.inr q)).x a ≠ 1 := by
  rw [findP_val, (foldl_findStep_none _ _).1]
  simp

lemma findP_some (a : Fin n) (T : Tableau n) {q : Fin n} (h : (findP a T).val = some q) :
    (T (.inr q)).x a = 1 := by
  rw [findP_val] at h
  exact (foldl_findStep_none _ _).2 q h

lemma findP_cost (a : Fin n) (T : Tableau n) : (findP a T).cost = n := by
  rw [findP, forEach_pure_cost, List.length_finRange]

/-! ## Bits and Pauli labels -/

lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

lemma pauliLabel_add (x₁ z₁ x₂ z₂ : ZMod 2) :
    pauliLabel (x₁ + x₂) (z₁ + z₂) = pauliXor (pauliLabel x₁ z₁) (pauliLabel x₂ z₂) := by
  revert x₁ z₁ x₂ z₂
  decide

lemma gExp_emod (x₁ z₁ x₂ z₂ : ZMod 2) :
    gExp x₁ z₁ x₂ z₂ % 4 = ((pauliPhase (pauliLabel x₁ z₁) (pauliLabel x₂ z₂) : ℕ) : ℤ) % 4 := by
  revert x₁ z₁ x₂ z₂
  decide

lemma anticomm_bits (x₁ z₁ x₂ z₂ : ZMod 2) :
    (if Anticommuting (pauliLabel x₁ z₁) (pauliLabel x₂ z₂) then (1 : ZMod 2) else 0) =
      x₁ * z₂ + x₂ * z₁ := by
  revert x₁ z₁ x₂ z₂
  decide

lemma pauliPhase_mod_two (p q : Fin 4) :
    (pauliPhase p q : ℕ) % 2 = if Anticommuting p q then 1 else 0 := by
  revert p q
  decide

lemma anticommuting_comm (p q : Fin 4) : Anticommuting p q ↔ Anticommuting q p := by
  revert p q
  decide

lemma pauliLabel_inj {x z x' z' : ZMod 2} (h : pauliLabel x z = pauliLabel x' z') :
    x = x' ∧ z = z' := by
  revert x z x' z'
  decide

lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma neg_one_pow_val_inj {a b : ZMod 2} (h : (-1 : ℂ) ^ a.val = (-1) ^ b.val) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · norm_num [show (1 : ZMod 2).val = 1 from rfl] at h
  · norm_num [show (1 : ZMod 2).val = 1 from rfl] at h
  · rfl

lemma neg_one_pow_val_sq (a : ZMod 2) : (-1 : ℂ) ^ a.val * (-1) ^ a.val = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-! ## The operator of a row -/

lemma Row.op_eq (R : Row n) : R.op = ((-1 : ℂ) ^ R.r.val) • pauliString R.label := rfl

lemma Row.op_mem (R : Row n) : R.op ∈ unitaryGroup (Qubits n) ℂ :=
  smul_mem_unitaryGroup (by simp) (pauliString_mem_unitaryGroup _)

/-- A row as a unitary. -/
noncomputable def Row.uop (R : Row n) : UOp n := ⟨R.op, R.op_mem⟩

@[simp] lemma Row.coe_uop (R : Row n) : ((R.uop : UOp n) : Op n) = R.op := rfl

lemma Row.isPauliOp (R : Row n) : IsPauliOp R.op := by
  rw [Row.op_eq]
  rcases zmod2_cases R.r with h | h <;> rw [h]
  · simpa using isPauliOp_pauliString R.label
  · simpa [show (1 : ZMod 2).val = 1 from rfl] using
      isPauliOp_neg_iff.2 (isPauliOp_pauliString R.label)

lemma Row.uop_mem (R : Row n) : R.uop ∈ pauliGroup n := by
  rw [mem_pauliGroup_iff]
  exact R.isPauliOp

lemma Row.op_conjTranspose (R : Row n) : R.opᴴ = R.op := by
  rw [Row.op_eq, conjTranspose_smul, pauliString_conjTranspose]
  congr 1
  rcases zmod2_cases R.r with h | h <;> rw [h] <;> simp [show (1 : ZMod 2).val = 1 from rfl]

lemma Row.op_mul_self (R : Row n) : R.op * R.op = 1 := by
  rw [Row.op_eq, smul_mul_smul_comm, pauliString_mul_self, neg_one_pow_val_sq, one_smul]

lemma Row.op_ne_zero (R : Row n) : R.op ≠ 0 := by
  intro h
  have := R.op_mul_self
  rw [h, zero_mul] at this
  exact zero_ne_one this

lemma Row.op_mul_op_ne_zero (R S : Row n) : R.op * S.op ≠ 0 := by
  rw [Row.op_eq, Row.op_eq, smul_mul_smul_comm]
  exact smul_ne_zero (by simp) (pauliString_mul_ne_zero _ _)

/-- The symplectic product is the parity of the number of anticommuting wires. -/
lemma symp_eq_anticommCount (R S : Row n) :
    symp R S = (anticommCount R.label S.label : ZMod 2) := by
  rw [symp, ← Finset.sum_add_distrib, anticommCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb := anticomm_bits (R.x j) (R.z j) (S.x j) (S.z j)
  change (if Anticommuting (R.label j) (S.label j) then (1 : ZMod 2) else 0) = _ at hb
  rw [← hb]
  split_ifs <;> simp

lemma symp_comm (R S : Row n) : symp R S = symp S R := by
  rw [symp, symp, add_comm]

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

lemma symp_self (R : Row n) : symp R R = 0 := by
  rw [symp, zmod2_add_self]

/-- **AG04 §III's fact**: `R_h R_i = (-1)^{R_h · R_i} R_i R_h`. -/
theorem symplecticCommutation : SymplecticCommutation := by
  intro n Rh Ri
  rw [Row.op_eq, Row.op_eq, smul_mul_smul_comm, smul_mul_smul_comm, pauliString_comm, smul_smul,
    mul_comm ((-1 : ℂ) ^ Ri.r.val), symp_eq_anticommCount, ZMod.val_natCast,
    ← neg_one_pow_eq_pow_mod_two, smul_smul]
  congr 1
  ring

lemma op_commute_iff (R S : Row n) : R.op * S.op = S.op * R.op ↔ symp R S = 0 := by
  rw [symplecticCommutation]
  constructor
  · intro h
    rcases zmod2_cases (symp R S) with h0 | h1
    · exact h0
    · exfalso
      rw [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul] at h
      have h2 : (2 : ℂ) • (S.op * R.op) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h]
        simp
      exact Row.op_mul_op_ne_zero S R ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  · intro h
    rw [h]
    simp

lemma op_anticommute_iff (R S : Row n) : R.op * S.op = -(S.op * R.op) ↔ symp R S = 1 := by
  rw [symplecticCommutation]
  constructor
  · intro h
    rcases zmod2_cases (symp R S) with h0 | h1
    · exfalso
      rw [h0, ZMod.val_zero, pow_zero, one_smul] at h
      have h2 : (2 : ℂ) • (S.op * R.op) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h]
        simp
      exact Row.op_mul_op_ne_zero S R ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
    · exact h1
  · intro h
    rw [h]
    simp [show (1 : ZMod 2).val = 1 from rfl]

/-! ## `rowsum` -/

/-- The phase bit that `rowsum` computes. -/
def rowsumR (Rh Ri : Row n) : ZMod 2 :=
  let s := 2 * (Rh.r.val : ℤ) + 2 * (Ri.r.val : ℤ) + ∑ j, gExp (Ri.x j) (Ri.z j) (Rh.x j) (Rh.z j)
  if s % 4 = 0 then 0 else if s % 4 = 2 then 1 else Rh.r

lemma foldl_add_finRange (f : Fin n → ℤ) (s : ℤ) :
    (List.finRange n).foldl (fun s j => s + f j) s = s + ∑ j, f j := by
  rw [Fin.sum_univ_def]
  generalize List.finRange n = l
  induction l generalizing s with
  | nil => simp
  | cons j l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

lemma rowsum_val (Rh Ri : Row n) :
    (rowsum Rh Ri).val = ⟨Ri.x + Rh.x, Ri.z + Rh.z, rowsumR Rh Ri⟩ := by
  simp only [rowsum, Costed.val_bind, forEach_val, Costed.val_pure]
  rw [foldl_add_finRange]
  have h := foldl_rowUpdate_all (fun j v => Ri.x j + v) (fun j v => Ri.z j + v)
    ⟨Rh.x, Rh.z, rowsumR Rh Ri⟩
  simp only at h
  rw [rowsumR] at h ⊢
  rw [h]
  rfl

lemma rowsum_cost (Rh Ri : Row n) : (rowsum Rh Ri).cost = 2 * n + 1 := by
  simp only [rowsum, Costed.cost_bind, tick_cost]
  rw [forEach_pure_cost, forEach_pure_cost, List.length_finRange]
  ring

lemma rowsum_x (Rh Ri : Row n) : (rowsum Rh Ri).val.x = Ri.x + Rh.x := by
  rw [rowsum_val]

lemma rowsum_z (Rh Ri : Row n) : (rowsum Rh Ri).val.z = Ri.z + Rh.z := by
  rw [rowsum_val]

/-- The product of two rows: `R S = (-1)^{r_R + r_S} i^{∑ k_j} W` with `W` the row of the summed bits. -/
lemma op_mul_op (R S : Row n) :
    R.op * S.op = ((-1 : ℂ) ^ R.r.val * (-1) ^ S.r.val *
      Complex.I ^ (∑ j, (pauliPhase (R.label j) (S.label j) : ℕ))) •
        pauliString (fun j => pauliLabel (R.x j + S.x j) (R.z j + S.z j)) := by
  rw [Row.op_eq, Row.op_eq, smul_mul_smul_comm, pauliString_mul, smul_smul]
  congr 2
  funext j
  rw [pauliLabel_add]
  rfl

lemma neg_one_pow_eq_I_pow (k : ℕ) : (-1 : ℂ) ^ k = Complex.I ^ (2 * k) := by
  rw [pow_mul, Complex.I_sq]

/-- **AG04's `rowsum`**: for commuting rows it computes the product `R_i R_h`. -/
theorem rowsum_op (Rh Ri : Row n) (h : symp Rh Ri = 0) :
    (rowsum Rh Ri).val.op = Ri.op * Rh.op := by
  rw [op_mul_op, rowsum_val, Row.op_eq]
  have hlabel : Row.label (⟨Ri.x + Rh.x, Ri.z + Rh.z, rowsumR Rh Ri⟩ : Row n) =
      fun j => pauliLabel (Ri.x j + Rh.x j) (Ri.z j + Rh.z j) := rfl
  rw [hlabel]
  congr 1
  -- the phase
  set N : ℕ := ∑ j, (pauliPhase (Ri.label j) (Rh.label j) : ℕ) with hN
  set M : ℕ := 2 * Ri.r.val + 2 * Rh.r.val + N with hM
  have hrhs : (-1 : ℂ) ^ Ri.r.val * (-1) ^ Rh.r.val * Complex.I ^ N = Complex.I ^ (M % 4) := by
    rw [neg_one_pow_eq_I_pow, neg_one_pow_eq_I_pow, ← pow_add, ← pow_add, ← I_pow_mod]
  rw [hrhs]
  -- `M` is even
  have hNpar : N % 2 = anticommCount Rh.label Ri.label % 2 := by
    rw [hN, Finset.sum_nat_mod, anticommCount, Finset.card_filter]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pauliPhase_mod_two]
    simp only [anticommuting_comm (Ri.label j)]
  have hcount : anticommCount Rh.label Ri.label % 2 = 0 := by
    have h2 := h
    rw [symp_eq_anticommCount] at h2
    have h3 := congrArg ZMod.val h2
    rwa [ZMod.val_natCast, ZMod.val_zero] at h3
  have hMeven : M % 4 = 0 ∨ M % 4 = 2 := by omega
  -- the sum `s` of AG04 is `M` mod 4
  have hs : (2 * (Rh.r.val : ℤ) + 2 * (Ri.r.val : ℤ) +
      ∑ j, gExp (Ri.x j) (Ri.z j) (Rh.x j) (Rh.z j)) % 4 = ((M % 4 : ℕ) : ℤ) := by
    have hg : (∑ j, gExp (Ri.x j) (Ri.z j) (Rh.x j) (Rh.z j)) % 4 = (N : ℤ) % 4 := by
      rw [Finset.sum_int_mod, hN, Nat.cast_sum, Finset.sum_int_mod (n := 4) (f := fun j =>
        ((pauliPhase (Ri.label j) (Rh.label j) : ℕ) : ℤ))]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact gExp_emod _ _ _ _
    rw [Int.add_emod, hg, ← Int.add_emod, hM]
    push_cast
    omega
  rcases hMeven with h0 | h2
  · have hs0 : (2 * (Rh.r.val : ℤ) + 2 * (Ri.r.val : ℤ) +
        ∑ j, gExp (Ri.x j) (Ri.z j) (Rh.x j) (Rh.z j)) % 4 = 0 := by rw [hs, h0]; rfl
    simp only [rowsumR, hs0, ↓reduceIte, h0, ZMod.val_zero, pow_zero]
  · have hs2 : (2 * (Rh.r.val : ℤ) + 2 * (Ri.r.val : ℤ) +
        ∑ j, gExp (Ri.x j) (Ri.z j) (Rh.x j) (Rh.z j)) % 4 = 2 := by rw [hs, h2]; rfl
    simp only [rowsumR, hs2, ↓reduceIte, h2, show (2 : ℤ) ≠ 0 by norm_num]
    rw [show (1 : ZMod 2).val = 1 from rfl, Complex.I_sq, pow_one]

theorem rowsum_claim : Rowsum := fun _ Rh Ri h => rowsum_op Rh Ri h

/-! ## The gate procedures -/

lemma conj_smul (U : Op n) (c : ℂ) (A : Op n) : U * (c • A) * Uᴴ = c • (U * A * Uᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma comp_one (w : Fin 1 ↪ Fin n) (s : PauliIndex n) : s ∘ w = ![s (w 0)] := by
  funext i
  fin_cases i
  rfl

lemma comp_two (w : Fin 2 ↪ Fin n) (s : PauliIndex n) : s ∘ w = ![s (w 0), s (w 1)] := by
  funext i
  fin_cases i <;> rfl

lemma extend_one (w : Fin 1 ↪ Fin n) (p : Fin 4) (s : PauliIndex n) :
    Function.extend w ![p] s = Function.update s (w 0) p := by
  funext j
  by_cases hj : j = w 0
  · subst hj
    rw [Function.update_self]
    exact w.injective.extend_apply ![p] s 0
  · rw [Function.update_of_ne hj, Function.extend_apply']
    rintro ⟨i, hi⟩
    fin_cases i
    exact hj hi.symm

lemma extend_two (w : Fin 2 ↪ Fin n) (p q : Fin 4) (s : PauliIndex n) :
    Function.extend w ![p, q] s = Function.update (Function.update s (w 0) p) (w 1) q := by
  have h01 : w 0 ≠ w 1 := fun h => absurd (w.injective h) (by decide)
  funext j
  by_cases hb : j = w 1
  · subst hb
    rw [Function.update_self]
    exact w.injective.extend_apply ![p, q] s 1
  · rw [Function.update_of_ne hb]
    by_cases ha : j = w 0
    · subst ha
      rw [Function.update_self]
      exact w.injective.extend_apply ![p, q] s 0
    · rw [Function.update_of_ne ha, Function.extend_apply']
      rintro ⟨i, hi⟩
      fin_cases i
      · exact ha hi.symm
      · exact hb hi.symm

lemma hRow_label (a : Fin n) (R : Row n) :
    (hRow a R).label = Function.update R.label a (hIdx (R.label a)) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp only [Row.label, hRow, Function.update_self]
    generalize R.x j = x
    generalize R.z j = z
    revert x z
    decide
  · simp [Row.label, hRow, Function.update_of_ne hj]

lemma pRow_label (a : Fin n) (R : Row n) :
    (pRow a R).label = Function.update R.label a (pIdx (R.label a)) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp only [Row.label, pRow, Function.update_self]
    generalize R.x j = x
    generalize R.z j = z
    revert x z
    decide
  · simp [Row.label, pRow, Function.update_of_ne hj]

lemma cnotA_bits (xa za xb zb : ZMod 2) :
    pauliLabel xa (za + zb) = cnotA (pauliLabel xa za) (pauliLabel xb zb) := by
  revert xa za xb zb
  decide

lemma cnotB_bits (xa za xb zb : ZMod 2) :
    pauliLabel (xb + xa) zb = cnotB (pauliLabel xa za) (pauliLabel xb zb) := by
  revert xa za xb zb
  decide

lemma cnotRow_label {a b : Fin n} (hab : a ≠ b) (R : Row n) :
    (cnotRow a b R).label = Function.update (Function.update R.label a
      (cnotA (R.label a) (R.label b))) b (cnotB (R.label a) (R.label b)) := by
  funext j
  by_cases hb : j = b
  · subst hb
    rw [Function.update_self]
    show pauliLabel (Function.update R.x j (R.x j + R.x a) j)
      (Function.update R.z a (R.z a + R.z j) j) = _
    rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
    exact cnotB_bits _ _ _ _
  · rw [Function.update_of_ne hb]
    by_cases ha : j = a
    · subst ha
      rw [Function.update_self]
      show pauliLabel (Function.update R.x b (R.x b + R.x j) j)
        (Function.update R.z j (R.z j + R.z b) j) = _
      rw [Function.update_self, Function.update_of_ne hab]
      exact cnotA_bits _ _ _ _
    · rw [Function.update_of_ne ha]
      show pauliLabel (Function.update R.x b (R.x b + R.x a) j)
        (Function.update R.z a (R.z a + R.z b) j) = _
      rw [Function.update_of_ne hb, Function.update_of_ne ha]
      rfl

lemma hSign_eq (x z : ZMod 2) : hSign (pauliLabel x z) = (-1 : ℂ) ^ (x * z).val := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    simp [hSign, pauliLabel, show (1 : ZMod 2).val = 1 from rfl]

lemma pSign_eq (x z : ZMod 2) : pSign (pauliLabel x z) = (-1 : ℂ) ^ (x * z).val := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    simp [pSign, pauliLabel, show (1 : ZMod 2).val = 1 from rfl]

lemma cnotS_eq (xa za xb zb : ZMod 2) :
    cnotS (pauliLabel xa za) (pauliLabel xb zb) = (-1 : ℂ) ^ (xa * zb * (xb + za + 1)).val := by
  rcases zmod2_cases xa with rfl | rfl <;> rcases zmod2_cases za with rfl | rfl <;>
    rcases zmod2_cases xb with rfl | rfl <;> rcases zmod2_cases zb with rfl | rfl <;>
    simp [cnotS, pauliLabel, show (1 : ZMod 2).val = 1 from rfl,
      show (1 + 1 : ZMod 2) = 0 from rfl]

lemma hRow_op (w : Fin 1 ↪ Fin n) (R : Row n) :
    (hRow (w 0) R).op = embed w (cliffordMat 1 .H) * R.op * (embed w (cliffordMat 1 .H))ᴴ := by
  rw [Row.op_eq R, conj_smul, conj_embed w (H_conj (R.label (w 0))) R.label (comp_one w _),
    extend_one, smul_smul, Row.op_eq, hRow_label]
  congr 1
  show (-1 : ℂ) ^ (R.r + R.x (w 0) * R.z (w 0)).val =
    (-1) ^ R.r.val * hSign (pauliLabel (R.x (w 0)) (R.z (w 0)))
  rw [hSign_eq, neg_one_pow_val_add]

lemma pRow_op (w : Fin 1 ↪ Fin n) (R : Row n) :
    (pRow (w 0) R).op = embed w (cliffordMat 1 .P) * R.op * (embed w (cliffordMat 1 .P))ᴴ := by
  rw [Row.op_eq R, conj_smul, conj_embed w (P_conj (R.label (w 0))) R.label (comp_one w _),
    extend_one, smul_smul, Row.op_eq, pRow_label]
  congr 1
  show (-1 : ℂ) ^ (R.r + R.x (w 0) * R.z (w 0)).val =
    (-1) ^ R.r.val * pSign (pauliLabel (R.x (w 0)) (R.z (w 0)))
  rw [pSign_eq, neg_one_pow_val_add]

lemma cnotRow_op (w : Fin 2 ↪ Fin n) (R : Row n) :
    (cnotRow (w 0) (w 1) R).op =
      embed w (cliffordMat 2 .CNOT) * R.op * (embed w (cliffordMat 2 .CNOT))ᴴ := by
  have h01 : w 0 ≠ w 1 := fun h => absurd (w.injective h) (by decide)
  rw [Row.op_eq R, conj_smul,
    conj_embed w (CNOT_conj (R.label (w 0)) (R.label (w 1))) R.label (comp_two w _),
    extend_two, smul_smul, Row.op_eq, cnotRow_label h01]
  congr 1
  show (-1 : ℂ) ^ (R.r + R.x (w 0) * R.z (w 1) * (R.x (w 1) + R.z (w 0) + 1)).val =
    (-1) ^ R.r.val * cnotS (pauliLabel (R.x (w 0)) (R.z (w 0))) (pauliLabel (R.x (w 1)) (R.z (w 1)))
  rw [cnotS_eq, neg_one_pow_val_add]

/-- The row update of an instruction. -/
def gateRow : Instr CliffordGate n → Row n → Row n
  | ⟨.H, w⟩ => hRow (w 0)
  | ⟨.P, w⟩ => pRow (w 0)
  | ⟨.CNOT, w⟩ => cnotRow (w 0) (w 1)

lemma gateStep_val (i : Instr CliffordGate n) (T : Tableau n) :
    (gateStep i T).val = fun k => gateRow i (T k) := by
  obtain ⟨g, w⟩ := i
  cases g <;> exact forAllRows_val _ _

lemma gateStep_cost (i : Instr CliffordGate n) (T : Tableau n) : (gateStep i T).cost = 2 * n := by
  obtain ⟨g, w⟩ := i
  cases g <;> exact forAllRows_cost _ _

lemma gateRow_op (i : Instr CliffordGate n) (R : Row n) :
    (gateRow i R).op = i.eval cliffordMat * R.op * (i.eval cliffordMat)ᴴ := by
  obtain ⟨g, w⟩ := i
  cases g
  · exact hRow_op w R
  · exact pRow_op w R
  · exact cnotRow_op w R

/-- **AG04's gate procedures**: every row `R` becomes `U R U†`. -/
theorem gateUpdates : GateUpdates := by
  intro n i T k
  rw [gateStep_val]
  exact gateRow_op i (T k)

end QCertBench.STABSIM
