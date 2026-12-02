import QCertBench.STABSIM.Invariant

/-!
# STABSIM: the invariant at the start, after a gate, and after a measurement

* `initialTableau` (`InitialTableau`) and `good_init`.
* `good_gate`: a gate conjugates every row, which keeps the symplectic products (`symp_conj`).
* Case I (`good_caseI`, `prob_caseI`): Got98H §7. The stabilizer row `R_p` anticommutes with `Z_a` and
  fixes `ψ`, so `⟨ψ, Z_a ψ⟩ = 0` and both outcomes have probability `1/2`; the new rows fix the state
  after the outcome, and the Gram matrix is again AG04's.
* Case II (`caseII`): AG04's argument. The scratch row is the product of the stabilizer rows
  `R_{i+n}` with `x_{ia} = 1`; its bits have zero form with every row after `Z_a`'s bits are subtracted,
  so it is `±Z_a` (`Good.eq_zero_of_form`), and `Z_a ψ = (-1)^r ψ`.
-/

namespace QCertBench.STABSIM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

variable {n : ℕ}

/-! ## The initial tableau -/

lemma initTableau_label_inr (j : Fin n) :
    (initTableau n (.inr j)).label = Function.update (fun _ => 0) j 3 := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [Row.label, initTableau, pauliLabel]
  · simp [Row.label, initTableau, pauliLabel, Function.update_of_ne hk, Ne.symm hk]

lemma initTableau_label_inl (j : Fin n) :
    (initTableau n (.inl j)).label = Function.update (fun _ => 0) j 1 := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [Row.label, initTableau, pauliLabel]
  · simp [Row.label, initTableau, pauliLabel, Function.update_of_ne hk, Ne.symm hk]

/-- **AG04 §III and Got97 §5.7**: the initial stabilizer rows are `Z_j`, the destabilizer rows `X_j`. -/
theorem initialTableau : InitialTableau := by
  intro n j
  refine ⟨?_, ?_⟩
  · rw [Row.op_eq, initTableau_label_inr]
    show ((-1 : ℂ) ^ (0 : ZMod 2).val) • _ = _
    simp
  · rw [Row.op_eq, initTableau_label_inl]
    show ((-1 : ℂ) ^ (0 : ZMod 2).val) • _ = _
    simp

lemma good_init (n : ℕ) : Good (initTableau n) (ketZero n) where
  norm := ketZero_norm n
  fix h := by
    rw [(initialTableau n h).1]
    exact act_string_ketZero (zAt_ZI h)
  gram k l := by
    rcases k with i | i <;> rcases l with j | j <;>
      simp [symp, initTableau, partner, eq_comm]

/-! ## Gates -/

lemma conj_mul_conj' {U : Op n} (hU : Uᴴ * U = 1) (A B : Op n) :
    (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [mul_assoc]
    _ = U * (A * B) * Uᴴ := by rw [hU, mul_one]; simp only [mul_assoc]

/-- Conjugation keeps the symplectic product. -/
lemma symp_conj {R S R' S' : Row n} {U : Op n} (hU : Uᴴ * U = 1)
    (hR : R'.op = U * R.op * Uᴴ) (hS : S'.op = U * S.op * Uᴴ) : symp R' S' = symp R S := by
  have h1 := symplecticCommutation n R' S'
  have key : R'.op * S'.op = ((-1 : ℂ) ^ (symp R S).val) • (S'.op * R'.op) := by
    rw [hR, hS, conj_mul_conj' hU, conj_mul_conj' hU, symplecticCommutation, conj_smul]
  rw [h1] at key
  exact neg_one_pow_val_inj (smul_left_injective ℂ (Row.op_mul_op_ne_zero S' R') key)

/-- The unitary of an instruction. -/
noncomputable def instrU (i : Instr CliffordGate n) : UOp n := ⟨i.eval cliffordMat, instr_mem i⟩

lemma good_gate {T : Tableau n} {ψ : State n} (hG : Good T ψ) (i : Instr CliffordGate n) :
    Good (gateStep i T).val (act (i.eval cliffordMat) ψ) where
  norm := by
    rw [show i.eval cliffordMat = ((instrU i : UOp n) : Op n) from rfl, uOp_act_norm]
    exact hG.norm
  fix h := by
    rw [gateStep_val]
    show act (gateRow i (T (.inr h))).op _ = _
    rw [gateRow_op, ← act_mul_apply]
    have hU : (i.eval cliffordMat)ᴴ * i.eval cliffordMat = 1 := uOp_conjTranspose_mul (instrU i)
    rw [mul_assoc, hU, mul_one, act_mul_apply, hG.fix h]
  gram k l := by
    rw [gateStep_val]
    show symp (gateRow i (T k)) (gateRow i (T l)) = _
    rw [symp_conj (uOp_conjTranspose_mul (instrU i)) (gateRow_op i (T k)) (gateRow_op i (T l))]
    exact hG.gram k l

/-! ## The measurement projector -/

/-- `Z` on wire `a` with the sign bit `b`, as a row: AG04's new stabilizer row in Case I. -/
def zRow (a : Fin n) (b : ZMod 2) : Row n := ⟨fun _ => 0, fun j => if j = a then 1 else 0, b⟩

/-- The bits of `Z_a`. -/
def ez (a : Fin n) : BV n := (fun _ => 0, fun j => if j = a then 1 else 0)

lemma zRow_vec (a : Fin n) (b : ZMod 2) : (zRow a b).vec = ez a := rfl

lemma zRow_label (a : Fin n) (b : ZMod 2) : (zRow a b).label = zAt a := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp [Row.label, zRow, pauliLabel, zAt]
  · simp [Row.label, zRow, pauliLabel, zAt, hj]

lemma zRow_op (a : Fin n) (b : ZMod 2) :
    (zRow a b).op = ((-1 : ℂ) ^ b.val) • pauliString (zAt a) := by
  rw [Row.op_eq, zRow_label]
  rfl

lemma form_ez (u : BV n) (a : Fin n) : form u (ez a) = u.1 a := by
  simp [form, ez]

lemma symp_zRow (R : Row n) (a : Fin n) (b : ZMod 2) : symp R (zRow a b) = R.x a := by
  rw [symp_eq_form, zRow_vec, form_ez]
  rfl

lemma commute_Z_iff (R : Row n) (a : Fin n) :
    R.op * pauliString (zAt a) = pauliString (zAt a) * R.op ↔ R.x a = 0 := by
  have h := op_commute_iff R (zRow a 0)
  rw [zRow_op, symp_zRow] at h
  simpa using h

lemma anticommute_Z_iff (R : Row n) (a : Fin n) :
    R.op * pauliString (zAt a) = -(pauliString (zAt a) * R.op) ↔ R.x a = 1 := by
  have h := op_anticommute_iff R (zRow a 0)
  rw [zRow_op, symp_zRow] at h
  simpa using h

lemma measProj_apply (a : Fin n) (b : ZMod 2) (φ : State n) :
    measProj (wire a) ![b] φ =
      (1 / 2 : ℂ) • (φ + ((-1 : ℂ) ^ b.val) • act (pauliString (zAt a)) φ) := by
  rw [measProj, embed_proj_wire a b, act_smul_apply, act_add, _root_.add_apply,
    act_one_apply, act_smul_apply]
  rfl

lemma inner_act (A : Op n) (x y : State n) : inner ℂ x (act A y) = inner ℂ (act Aᴴ x) y := by
  rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma norm_Z_act (a : Fin n) (φ : State n) : ‖act (pauliString (zAt a)) φ‖ = ‖φ‖ :=
  uOp_act_norm (pU (zAt a)) φ

lemma norm_neg_one_pow (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by simp

lemma Z_mul_Z (a : Fin n) : pauliString (zAt a) * pauliString (zAt a) = 1 := pauliString_mul_self _

lemma norm_post {M : Type} {P : M → State n →L[ℂ] State n} {φ : State n} {b : M}
    (hp : prob P φ b ≠ 0) : ‖post P φ b‖ = 1 := by
  rw [post, norm_smul, norm_inv, Complex.norm_real, norm_norm]
  refine inv_mul_cancel₀ ?_
  intro h0
  apply hp
  rw [prob, h0]
  simp

/-- A row that fixes `ψ` and commutes with `Z_a` fixes the measured state. -/
lemma fix_measProj {R : Op n} {ψ : State n} (hRψ : act R ψ = ψ) {a : Fin n}
    (hRZ : R * pauliString (zAt a) = pauliString (zAt a) * R) (b : ZMod 2) :
    act R (measProj (wire a) ![b] ψ) = measProj (wire a) ![b] ψ := by
  rw [measProj_apply, map_smul, map_add, map_smul, hRψ, ← act_mul_apply, hRZ, act_mul_apply, hRψ]

lemma fix_post {R : Op n} {ψ : State n} (hRψ : act R ψ = ψ) {a : Fin n}
    (hRZ : R * pauliString (zAt a) = pauliString (zAt a) * R) (b : ZMod 2) :
    act R (post (measProj (wire a)) ψ ![b]) = post (measProj (wire a)) ψ ![b] := by
  rw [post, map_smul, fix_measProj hRψ hRZ]

lemma zRow_fix_measProj (a : Fin n) (b : ZMod 2) (ψ : State n) :
    act (zRow a b).op (measProj (wire a) ![b] ψ) = measProj (wire a) ![b] ψ := by
  rw [zRow_op, measProj_apply, map_smul, map_add, map_smul, act_smul_apply, act_smul_apply,
    ← act_mul_apply, Z_mul_Z, act_one_apply, smul_smul, neg_one_pow_val_sq, one_smul, add_comm]

lemma zRow_fix_post (a : Fin n) (b : ZMod 2) (ψ : State n) :
    act (zRow a b).op (post (measProj (wire a)) ψ ![b]) = post (measProj (wire a)) ψ ![b] := by
  rw [post, map_smul, zRow_fix_measProj]

/-! ## Case I -/

lemma form_add_right' (u v v' : BV n) : form u (v + v') = form u v + form u v' := by
  rw [form_comm, form_add_left, form_comm v, form_comm v']

lemma form_smul_right' (c : ZMod 2) (u v : BV n) : form u (c • v) = c * form u v := by
  rw [form_comm, form_smul_left, form_comm]

lemma bv_add_self (u : BV n) : u + u = 0 := by
  ext j <;> simp [zmod2_add_self]

variable {T : Tableau n} {ψ : State n} {a : Fin n}

lemma inner_Z_eq_zero (hG : Good T ψ) {q : Fin n} (hq : (T (.inr q)).x a = 1) :
    inner ℂ ψ (act (pauliString (zAt a)) ψ) = 0 := by
  set R := (T (.inr q)).op with hRdef
  have hR : act R ψ = ψ := hG.fix q
  have hRZ : R * pauliString (zAt a) = -(pauliString (zAt a) * R) := (anticommute_Z_iff _ a).2 hq
  have hZψ : act (pauliString (zAt a)) ψ = -act R (act (pauliString (zAt a)) ψ) := by
    conv_lhs => rw [← hR]
    rw [← act_mul_apply, ← act_mul_apply, show pauliString (zAt a) * R = -(R * pauliString (zAt a))
      by rw [hRZ, neg_neg], act_neg_apply]
  have h : inner ℂ ψ (act (pauliString (zAt a)) ψ) = -inner ℂ ψ (act (pauliString (zAt a)) ψ) := by
    conv_lhs => rw [hZψ]
    rw [inner_neg_right, inner_act, hRdef, Row.op_conjTranspose, ← hRdef, hR]
  linear_combination h / 2

/-- **Case I**: each outcome has Born probability `1/2`. -/
lemma prob_caseI (hG : Good T ψ) {q : Fin n} (hq : (T (.inr q)).x a = 1) (b : ZMod 2) :
    prob (measProj (wire a)) ψ ![b] = 1 / 2 := by
  have horth : inner ℂ ψ (((-1 : ℂ) ^ b.val) • act (pauliString (zAt a)) ψ) = 0 := by
    rw [inner_smul_right, inner_Z_eq_zero hG hq, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [norm_smul, norm_neg_one_pow, one_mul, norm_Z_act, hG.norm] at h
  have h2 : ‖ψ + ((-1 : ℂ) ^ b.val) • act (pauliString (zAt a)) ψ‖ ^ 2 = 2 := by
    rw [sq, h]
    norm_num
  rw [prob, measProj_apply, norm_smul, mul_pow, h2]
  norm_num

/-- Case I's first step on one row `R`, with the row `p` equal to `y`. -/
def caseIG (a q : Fin n) (y : Row n) (k : RowIdx n) (R : Row n) : Row n :=
  if k ≠ .inr q ∧ R.x a = 1 then (rowsum R y).val else R

/-- The rows of the tableau after Case I's first step. -/
def caseIRow (a q : Fin n) (T : Tableau n) (k : RowIdx n) : Row n :=
  caseIG a q (T (.inr q)) k (T k)

/-- One pass of Case I's first loop. -/
def stepI (a q : Fin n) (T : Tableau n) (i : RowIdx n) : Tableau n :=
  if i ≠ .inr q ∧ (T i).x a = 1 then Function.update T i (rowsum (T i) (T (.inr q))).val else T

lemma loopI_val (a q : Fin n) (T : Tableau n) :
    (forEach (allRows n)
      (fun T i => if i ≠ .inr q ∧ (T i).x a = 1 then do
          let R ← rowsum (T i) (T (.inr q))
          pure (Function.update T i R)
        else pure T)
      T).val = (allRows n).foldl (stepI a q) T := by
  rw [forEach_val]
  congr 1
  funext T i
  unfold stepI
  split_ifs <;> rfl

lemma stepI_eq (a q : Fin n) :
    stepI a q = fun g i => Function.update g i (caseIG a q (g (.inr q)) i (g i)) := by
  funext g i
  unfold stepI caseIG
  split_ifs with h
  · rfl
  · simp

lemma foldl_update_dep {ι α : Type} [DecidableEq ι] (p : ι) (G : α → ι → α → α)
    (hG : ∀ y x, G y p x = x) :
    ∀ l : List ι, l.Nodup → ∀ f : ι → α,
      l.foldl (fun g i => Function.update g i (G (g p) i (g i))) f =
        fun k => if k ∈ l then G (f p) k (f k) else f k := by
  intro l
  induction l with
  | nil => intro _ f; funext k; simp
  | cons i l ih =>
    intro hl f
    rw [List.nodup_cons] at hl
    have hp : Function.update f i (G (f p) i (f i)) p = f p := by
      by_cases hi : p = i
      · subst hi
        rw [Function.update_self, hG]
      · rw [Function.update_of_ne hi]
    rw [List.foldl_cons, ih hl.2, hp]
    funext k
    by_cases hk : k ∈ l
    · have hki : k ≠ i := fun h => hl.1 (h ▸ hk)
      simp [hk, Function.update_of_ne hki]
    · by_cases hki : k = i
      · subst hki
        simp [hk]
      · simp [hk, hki]

lemma measRandom_val (a q : Fin n) (coin : ZMod 2) (T : Tableau n) :
    (measRandom a q coin T).val = Function.update (Function.update (caseIRow a q T) (.inl q)
      (T (.inr q))) (.inr q) (zRow a coin) := by
  simp only [measRandom, Costed.val_bind, writeRow_val]
  rw [loopI_val, stepI_eq, foldl_update_dep (.inr q) (caseIG a q) (fun y x => by simp [caseIG])
    (allRows n) (nodup_allRows n) T]
  have hq : caseIG a q (T (.inr q)) (.inr q) (T (.inr q)) = T (.inr q) := by simp [caseIG]
  simp only [mem_allRows, ↓reduceIte, hq]
  rfl

lemma caseIRow_vec (a q : Fin n) (T : Tableau n) (k : RowIdx n) (hk : k ≠ .inr q) :
    (caseIRow a q T k).vec = (T k).vec + (T k).x a • (T (.inr q)).vec := by
  rw [caseIRow, caseIG]
  split_ifs with h
  · rw [h.2, one_smul, add_comm]
    simp only [Row.vec, rowsum_x, rowsum_z]
    rfl
  · have h0 : (T k).x a = 0 := by
      rcases zmod2_cases ((T k).x a) with h0 | h1
      · exact h0
      · exact absurd ⟨hk, h1⟩ h
    rw [h0, zero_smul, add_zero]

/-- The Gram matrix after Case I. -/
lemma gram_caseI (v : RowIdx n → BV n)
    (hv : ∀ k l, form (v k) (v l) = if l = partner k then 1 else 0)
    (q : Fin n) (hp : (v (.inr q)).1 a = 1) (v' : RowIdx n → BV n)
    (h1 : ∀ k, k ≠ .inl q → k ≠ .inr q → v' k = v k + (v k).1 a • v (.inr q))
    (h2 : v' (.inl q) = v (.inr q)) (h3 : v' (.inr q) = ez a) :
    ∀ k l, form (v' k) (v' l) = if l = partner k then 1 else 0 := by
  -- the form of an untouched row with the other rows
  have hpart : ∀ k l : RowIdx n, l = partner k ↔ k = partner l := by
    intro k l
    constructor <;> rintro rfl <;> simp
  have hpp : form (v (.inr q)) (v (.inr q)) = 0 := form_self _
  have hpk : ∀ k, k ≠ .inl q → form (v (.inr q)) (v k) = 0 := by
    intro k hk
    rw [hv]
    exact ite_eq_right hk
  have hkp : ∀ k, k ≠ .inl q → form (v k) (v (.inr q)) = 0 := by
    intro k hk
    rw [form_comm]
    exact hpk k hk
  -- the three kinds of rows
  have hother : ∀ k, k ≠ .inl q → k ≠ .inr q → ∀ w,
      form (v' k) w = form (v k) w + (v k).1 a * form (v (.inr q)) w := by
    intro k hk1 hk2 w
    rw [h1 k hk1 hk2, form_add_left, form_smul_left]
  have key : ∀ k l, k ≠ .inl q → k ≠ .inr q → form (v' k) (v' l) =
      if l = partner k then 1 else 0 := by
    intro k l hk1 hk2
    rw [hother k hk1 hk2]
    by_cases hl1 : l = .inl q
    · subst hl1
      rw [h2, hkp k hk1, hpp, mul_zero, add_zero, ite_eq_right]
      intro h
      exact hk2 ((hpart k _).1 h)
    · by_cases hl2 : l = .inr q
      · subst hl2
        rw [h3, form_ez, form_ez, hp, mul_one, zmod2_add_self, ite_eq_right]
        intro h
        exact hk1 ((hpart k _).1 h)
      · rw [h1 l hl1 hl2]
        simp only [form_add_right', form_smul_right', hpp, hkp k hk1, hpk l hl1, mul_zero,
          add_zero]
        exact hv k l
  intro k l
  by_cases hk1 : k = .inl q
  · subst hk1
    by_cases hl1 : l = .inl q
    · subst hl1
      rw [h2, hpp]
      simp
    · by_cases hl2 : l = .inr q
      · subst hl2
        rw [h2, h3, form_ez, hp]
        simp
      · rw [form_comm, key l _ hl1 hl2]
        rcases l with l | l <;> simp_all [partner]
  · by_cases hk2 : k = .inr q
    · subst hk2
      by_cases hl1 : l = .inl q
      · subst hl1
        rw [h3, h2, form_comm, form_ez, hp]
        simp
      · by_cases hl2 : l = .inr q
        · subst hl2
          rw [h3, form_self]
          simp
        · rw [form_comm, key l _ hl1 hl2]
          rcases l with l | l <;> simp_all [partner]
    · exact key k l hk1 hk2

/-- **Case I**: the invariant holds after the outcome `b`. -/
lemma good_caseI (hG : Good T ψ) {q : Fin n} (hq : (T (.inr q)).x a = 1) (b : ZMod 2) :
    Good (measRandom a q b T).val (post (measProj (wire a)) ψ ![b]) where
  norm := by
    refine norm_post ?_
    rw [prob_caseI hG hq]
    norm_num
  fix h := by
    rw [measRandom_val]
    by_cases hh : h = q
    · subst hh
      rw [Function.update_self]
      exact zRow_fix_post a b ψ
    · rw [Function.update_of_ne (by simpa using hh), Function.update_of_ne (by simp)]
      rw [caseIRow, caseIG]
      split_ifs with hc
      · have hs : symp (T (.inr h)) (T (.inr q)) = 0 := hG.symp_ss h q
        refine fix_post ?_ ?_ b
        · rw [rowsum_op _ _ hs, act_mul_apply, hG.fix h, hG.fix q]
        · rw [commute_Z_iff, rowsum_x, Pi.add_apply, hq, hc.2, zmod2_add_self]
      · have h0 : (T (.inr h)).x a = 0 := by
          rcases zmod2_cases ((T (.inr h)).x a) with h0 | h1
          · exact h0
          · exact absurd ⟨by simpa using hh, h1⟩ hc
        exact fix_post (hG.fix h) ((commute_Z_iff _ a).2 h0) b
  gram k l := by
    rw [symp_eq_form]
    refine gram_caseI (fun k => (T k).vec) (fun k l => hG.gram k l) q hq (fun k => ((measRandom a q b T).val k).vec) ?_ ?_ ?_ k l
    · intro k hk1 hk2
      rw [measRandom_val, Function.update_of_ne hk2, Function.update_of_ne hk1,
        caseIRow_vec a q T k hk2]
      rfl
    · rw [measRandom_val, Function.update_of_ne (by simp), Function.update_self]
    · rw [measRandom_val, Function.update_self, zRow_vec]

/-! ## Case II -/

lemma measDet_val (a : Fin n) (T : Tableau n) (S : Row n) :
    (measDet a T S).val = (List.finRange n).foldl (fun S i =>
      if (T (.inl i)).x a = 1 then (rowsum S (T (.inr i))).val else S) (zeroRow n) := by
  simp only [measDet, Costed.val_bind, writeBits_val, forEach_val]
  congr 1
  funext S i
  split_ifs <;> rfl

lemma zeroRow_op : (zeroRow n).op = 1 := by
  rw [Row.op_eq]
  show ((-1 : ℂ) ^ (0 : ZMod 2).val) • pauliString (fun _ => pauliLabel 0 0) = 1
  rw [show (fun _ : Fin n => pauliLabel 0 0) = fun _ => 0 from rfl, pauliString_zero']
  simp

lemma caseII_acc (hG : Good T ψ) (a : Fin n) :
    ∀ (l : List (Fin n)) (S : Row n), act S.op ψ = ψ → (∀ k, symp S (T (.inr k)) = 0) →
      act (l.foldl (fun S i => if (T (.inl i)).x a = 1 then (rowsum S (T (.inr i))).val else S)
          S).op ψ = ψ ∧
        (l.foldl (fun S i => if (T (.inl i)).x a = 1 then (rowsum S (T (.inr i))).val else S)
          S).vec = S.vec + (l.map fun i => (T (.inl i)).x a • (T (.inr i)).vec).sum := by
  intro l
  induction l with
  | nil => intro S hS _; simp [hS]
  | cons i l ih =>
    intro S hS hSs
    rw [List.foldl_cons]
    split_ifs with hi
    · have hsymp : symp S (T (.inr i)) = 0 := hSs i
      have h1 : act (rowsum S (T (.inr i))).val.op ψ = ψ := by
        rw [rowsum_op _ _ hsymp, act_mul_apply, hS, hG.fix i]
      have h2 : ∀ k, symp (rowsum S (T (.inr i))).val (T (.inr k)) = 0 := by
        intro k
        rw [symp_eq_form, show (rowsum S (T (.inr i))).val.vec = (T (.inr i)).vec + S.vec by
          simp only [Row.vec, rowsum_x, rowsum_z]; rfl, form_add_left, ← symp_eq_form,
          ← symp_eq_form, hG.symp_ss, hSs, add_zero]
      obtain ⟨h3, h4⟩ := ih _ h1 h2
      refine ⟨h3, ?_⟩
      have hv : (rowsum S (T (.inr i))).val.vec = (T (.inr i)).vec + S.vec := by
        simp only [Row.vec, rowsum_x, rowsum_z]
        rfl
      rw [h4, List.map_cons, List.sum_cons, hi, one_smul, hv]
      abel
    · have h0 : (T (.inl i)).x a = 0 := by
        rcases zmod2_cases ((T (.inl i)).x a) with h0 | h1
        · exact h0
        · exact absurd h1 hi
      obtain ⟨h3, h4⟩ := ih S hS hSs
      refine ⟨h3, ?_⟩
      rw [h4, List.map_cons, List.sum_cons, h0, zero_smul, zero_add]

/-- **Case II** (AG04's argument): the scratch row is `±Z_a` and fixes `ψ`. -/
lemma caseII (hG : Good T ψ) (a : Fin n) (hnone : ∀ q, (T (.inr q)).x a ≠ 1) (S0 : Row n) :
    (measDet a T S0).val.vec = ez a ∧ act (measDet a T S0).val.op ψ = ψ := by
  rw [measDet_val]
  have hz : act (zeroRow n).op ψ = ψ := by rw [zeroRow_op, act_one_apply]
  have hzs : ∀ k, symp (zeroRow n) (T (.inr k)) = 0 := fun k => by simp [symp, zeroRow]
  obtain ⟨hfix, hvec⟩ := caseII_acc hG a (List.finRange n) (zeroRow n) hz hzs
  refine ⟨?_, hfix⟩
  set S := (List.finRange n).foldl (fun S i =>
    if (T (.inl i)).x a = 1 then (rowsum S (T (.inr i))).val else S) (zeroRow n)
  have hsum : S.vec = ∑ i, (T (.inl i)).x a • (T (.inr i)).vec := by
    rw [hvec, Fin.sum_univ_def]
    show (0 : BV n) + _ = _
    rw [zero_add]
  have hstab0 : ∀ q, (T (.inr q)).x a = 0 := by
    intro q
    rcases zmod2_cases ((T (.inr q)).x a) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone q)
  have hu : ∀ k, form (S.vec + ez a) (T k).vec = 0 := by
    intro k
    rw [form_add_left, form_comm (ez a), form_ez, hsum, form_sum_left]
    rcases k with j | j
    · have hds : ∀ i, form (T (.inr i)).vec (T (.inl j)).vec = if i = j then 1 else 0 := by
        intro i
        rw [← symp_eq_form, symp_comm, hG.symp_ds]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij, Ne.symm hij]
      simp only [hds, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      exact zmod2_add_self _
    · have hss : ∀ i, form (T (.inr i)).vec (T (.inr j)).vec = 0 := fun i => by
        rw [← symp_eq_form, hG.symp_ss]
      simp only [hss, mul_zero, Finset.sum_const_zero, zero_add]
      exact hstab0 j
  have h0 := hG.eq_zero_of_form _ hu
  calc S.vec = S.vec + ez a + ez a := by rw [add_assoc, bv_add_self, add_zero]
    _ = ez a := by rw [h0, zero_add]

lemma caseII_op (hG : Good T ψ) (a : Fin n) (hnone : ∀ q, (T (.inr q)).x a ≠ 1) (S0 : Row n) :
    (measDet a T S0).val.op = ((-1 : ℂ) ^ (measDet a T S0).val.r.val) • pauliString (zAt a) := by
  have hvec := (caseII hG a hnone S0).1
  rw [Row.op_eq]
  congr 2
  funext j
  have hx : (measDet a T S0).val.x j = 0 := congrFun (congrArg Prod.fst hvec) j
  have hz : (measDet a T S0).val.z j = if j = a then 1 else 0 :=
    congrFun (congrArg Prod.snd hvec) j
  simp only [Row.label, hx, hz]
  by_cases hj : j = a
  · subst hj
    simp [pauliLabel, zAt]
  · simp [pauliLabel, zAt, hj]

/-- **Case II**: `Z_a ψ = (-1)^r ψ`, so the outcome `r` has probability `1` and leaves `ψ`. -/
lemma measProj_caseII (hG : Good T ψ) (a : Fin n) (hnone : ∀ q, (T (.inr q)).x a ≠ 1)
    (S0 : Row n) (b : ZMod 2) :
    measProj (wire a) ![b] ψ = if b = (measDet a T S0).val.r then ψ else 0 := by
  set r := (measDet a T S0).val.r with hr
  have hfix := (caseII hG a hnone S0).2
  rw [caseII_op hG a hnone S0, act_smul_apply, ← hr] at hfix
  have hZ : act (pauliString (zAt a)) ψ = ((-1 : ℂ) ^ r.val) • ψ := by
    have := congrArg (fun v => ((-1 : ℂ) ^ r.val) • v) hfix
    simp only [smul_smul, neg_one_pow_val_sq, one_smul] at this
    exact this
  rw [measProj_apply, hZ, smul_smul]
  split_ifs with hb
  · rw [hb, neg_one_pow_val_sq, one_smul, ← two_smul ℂ ψ, smul_smul]
    norm_num
  · have hneg : (-1 : ℂ) ^ b.val * (-1) ^ r.val = -1 := by
      rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases r with h | h <;> rw [h] at hb ⊢ <;>
        first | exact absurd rfl hb | norm_num [show (1 : ZMod 2).val = 1 from rfl]
    rw [hneg, neg_one_smul, add_neg_cancel, smul_zero]

end QCertBench.STABSIM
