import QCertBench.AMPTRANS.Blocks

/-!
# AMPTRANS: the comparator (SLSB18 Eq. (4))

`act_nest` and `act_nestU`: by induction on the nesting of Gidney's Fig. 2, the comparator XORs
`1 ⊕ carry` into the flag, returns every other wire, and has the factor `2^{-k/2}` when its
uncomputation is measured. With `carryOut_eq_one_iff`, on the registers of `Statement`, this is the
claim `Comparison` (`comparison`).
-/

namespace QCertBench.AMPTRANS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS

noncomputable section

variable {M : ℕ}

/-! ## The wires of one nesting -/

/-- The wires of `nest` are distinct. -/
structure Wires (c : Option (Fin M)) (f : Fin M) {k : ℕ} (A B C : Fin k → Fin M) : Prop where
  aa : Function.Injective A
  bb : Function.Injective B
  ab : ∀ i j, A i ≠ B j
  ac : ∀ i j, A i ≠ C j
  bc : ∀ i j, B i ≠ C j
  cc : Function.Injective C
  af : ∀ i, A i ≠ f
  bf : ∀ i, B i ≠ f
  cf : ∀ i, C i ≠ f
  ca : ∀ i, c ≠ some (A i)
  cb : ∀ i, c ≠ some (B i)
  cC : ∀ i, c ≠ some (C i)
  fc : c ≠ some f

/-- The wires of the inner nesting. -/
lemma Wires.tail {c : Option (Fin M)} {f : Fin M} {k : ℕ} {A B C : Fin (k + 1) → Fin M}
    (h : Wires c f A B C) :
    Wires (some (C 0)) f (A ∘ Fin.succ) (B ∘ Fin.succ) (C ∘ Fin.succ) where
  aa := h.aa.comp (Fin.succ_injective _)
  bb := h.bb.comp (Fin.succ_injective _)
  ab _ _ := h.ab _ _
  ac _ _ := h.ac _ _
  bc _ _ := h.bc _ _
  cc := h.cc.comp (Fin.succ_injective _)
  af _ := h.af _
  bf _ := h.bf _
  cf _ := h.cf _
  ca i e := h.ac (i.succ) 0 (Option.some.inj e).symm
  cb i e := h.bc (i.succ) 0 (Option.some.inj e).symm
  cC i e := Fin.succ_ne_zero i (h.cc (Option.some.inj e)).symm
  fc e := h.cf 0 (Option.some.inj e)

/-! ## The center of the nesting -/

lemma act_flagStep {c : Option (Fin M)} {f : Fin M} (hf : c ≠ some f) (y : Qubits M) :
    act (evalG (flagStep c f)) (ket y) = ket (Function.update y f (y f + 1 + cv y c)) := by
  have hx : ∀ z : Qubits M, act (evalG (xC f)) (ket z) = ket (Function.update z f (1 - z f)) :=
    act_xC f
  rw [flagStep, act_evalG_append, hx, act_carryCnot hf, cv_update hf, Function.update_self,
    Function.update_idem]
  have h : ∀ u : Fin 2, 1 - u = u + 1 := by decide
  rw [h]

/-! ## The nesting -/

/-- What the first half of a block leaves on the wires. -/
def upLabel (c : Option (Fin M)) (a b c' : Fin M) (y : Qubits M) : Qubits M :=
  Function.update (Function.update (Function.update y a (1 - y a + cv y c)) b
    (y b + cv y c)) c' (y c' + (1 - y a + cv y c) * (y b + cv y c) + cv y c)

/-- `upLabel` changes only the block's own wires. -/
lemma upLabel_of_ne {c : Option (Fin M)} {a b c' j : Fin M} (ha : j ≠ a) (hb : j ≠ b)
    (hc : j ≠ c') (y : Qubits M) : upLabel c a b c' y j = y j := by
  rw [upLabel, Function.update_of_ne hc, Function.update_of_ne hb, Function.update_of_ne ha]

lemma upLabel_carry {c : Option (Fin M)} {a b c' : Fin M} (hac' : a ≠ c') (hbc' : b ≠ c')
    (hab : a ≠ b) (y : Qubits M) (h0 : y c' = 0) :
    (upLabel c a b c' y c' = maj3 (y a) (y b) (cv y c)) ∧
    upLabel c a b c' y a = 1 - y a + cv y c ∧ upLabel c a b c' y b = y b + cv y c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [upLabel, Function.update_self, h0, maj3, zero_add]
  · rw [upLabel, Function.update_of_ne hac', Function.update_of_ne hab, Function.update_self]
  · rw [upLabel, Function.update_of_ne hbc', Function.update_self]

/-- `upLabel` leaves the incoming carry alone. -/
lemma cv_upLabel {c : Option (Fin M)} {a b c' : Fin M} (hca : c ≠ some a) (hcb : c ≠ some b)
    (hcc' : c ≠ some c') (y : Qubits M) : cv (upLabel c a b c' y) c = cv y c := by
  rw [upLabel, cv_update hcc', cv_update hcb, cv_update hca]

/-- The flag update, across the first half of a block. -/
lemma update_upLabel {c : Option (Fin M)} {a b c' f : Fin M} (haf : a ≠ f) (hbf : b ≠ f)
    (hcf : c' ≠ f) (hfc : c ≠ some f) (y : Qubits M) (v : Fin 2) :
    Function.update (upLabel c a b c' y) f v = upLabel c a b c' (Function.update y f v) := by
  funext j
  by_cases hj : j = f
  · subst hj
    rw [Function.update_self, upLabel_of_ne haf.symm hbf.symm hcf.symm, Function.update_self]
  · rw [Function.update_of_ne hj]
    simp only [upLabel, cv_update hfc, Function.update_of_ne haf, Function.update_of_ne hbf,
      Function.update_of_ne hcf]
    by_cases hc : j = c'
    · subst hc
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hc, Function.update_of_ne hc]
      by_cases hb : j = b
      · subst hb
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hb, Function.update_of_ne hb]
        by_cases ha : j = a
        · subst ha
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne ha, Function.update_of_ne ha, Function.update_of_ne hj]

/-- Bits of the block undone. -/
lemma bit_restore_a (a v : Fin 2) : 1 - (1 - a + v + v) = a := by
  revert a v
  decide

lemma bit_restore_b (b v : Fin 2) : b + v + v = b := by
  revert b v
  decide

/-- The second half of a block, after the first and a flag update: the wires are back. -/
lemma restore_label {c : Option (Fin M)} {a b c' f : Fin M} (hab : a ≠ b) (hac' : a ≠ c')
    (hbc' : b ≠ c') (haf : a ≠ f) (hbf : b ≠ f) (hcf : c' ≠ f) (hca : c ≠ some a)
    (hcb : c ≠ some b) (hcc' : c ≠ some c') (hfc : c ≠ some f) (y : Qubits M) (hy : y c' = 0)
    (F : Fin 2) :
    let z := Function.update (upLabel c a b c' y) f F
    Function.update (Function.update (Function.update z c' 0) b (z b + cv z c)) a
      (1 - (z a + cv z c)) = Function.update y f F := by
  intro z
  obtain ⟨-, hA, hB⟩ := upLabel_carry (c := c) hac' hbc' hab y hy
  have hza : z a = 1 - y a + cv y c := by
    rw [show z a = upLabel c a b c' y a from Function.update_of_ne haf _ _, hA]
  have hzb : z b = y b + cv y c := by
    rw [show z b = upLabel c a b c' y b from Function.update_of_ne hbf _ _, hB]
  have hzc : cv z c = cv y c := by
    rw [show cv z c = cv (upLabel c a b c' y) c from cv_update hfc _ _, cv_upLabel hca hcb hcc']
  rw [hza, hzb, hzc, bit_restore_a, bit_restore_b]
  funext j
  by_cases ha : j = a
  · subst ha
    rw [Function.update_self, Function.update_of_ne haf]
  · rw [Function.update_of_ne ha]
    by_cases hb : j = b
    · subst hb
      rw [Function.update_self, Function.update_of_ne hbf]
    · rw [Function.update_of_ne hb]
      by_cases hc : j = c'
      · subst hc
        rw [Function.update_self, Function.update_of_ne hcf, hy]
      · rw [Function.update_of_ne hc]
        by_cases hf : j = f
        · subst hf
          rw [show z j = F from Function.update_self _ _ _, Function.update_self]
        · rw [show z j = upLabel c a b c' y j from Function.update_of_ne hf _ _,
            upLabel_of_ne ha hb hc, Function.update_of_ne hf]

/-- What the inner nesting reads: its carries, the flag, its incoming carry and its digits. -/
lemma inner_values {c : Option (Fin M)} {f : Fin M} {k : ℕ} {A B C : Fin (k + 1) → Fin M}
    (hW : Wires c f A B C) (y : Qubits M) (hy : ∀ i, y (C i) = 0) :
    let y₁ := upLabel c (A 0) (B 0) (C 0) y
    (∀ i, y₁ ((C ∘ Fin.succ) i) = 0) ∧ y₁ f = y f ∧
      cv y₁ (some (C 0)) = maj3 ((y ∘ A) 0) ((y ∘ B) 0) (cv y c) ∧
      y₁ ∘ (A ∘ Fin.succ) = (y ∘ A) ∘ Fin.succ ∧ y₁ ∘ (B ∘ Fin.succ) = (y ∘ B) ∘ Fin.succ := by
  intro y₁
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have h : y₁ (C i.succ) = y (C i.succ) :=
      upLabel_of_ne (hW.ac _ _).symm (hW.bc _ _).symm
        (fun e => Fin.succ_ne_zero i (hW.cc e)) y
    exact h.trans (hy _)
  · exact upLabel_of_ne (hW.af 0).symm (hW.bf 0).symm (hW.cf 0).symm y
  · exact (upLabel_carry (c := c) (hW.ac 0 0) (hW.bc 0 0) (hW.ab 0 0) y (hy 0)).1
  · funext i
    exact upLabel_of_ne (fun e => Fin.succ_ne_zero i (hW.aa e)) (hW.ab _ _) (hW.ac _ _) y
  · funext i
    exact upLabel_of_ne (hW.ab _ _).symm (fun e => Fin.succ_ne_zero i (hW.bb e)) (hW.bc _ _) y

lemma branchScale_succ (k : ℕ) :
    branchScale (k + 1) = branchScale k * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
  pow_succ _ _

/-- **The measured nesting.** With the carries in `|0⟩`, whatever the outcomes, it XORs
`1 ⊕ carry` into the flag and returns every other wire, with the factor `2^{-k/2}`. -/
lemma act_nest {f : Fin M} : ∀ (k : ℕ) (c : Option (Fin M)) (A B C : Fin k → Fin M)
    (m : Fin k → Fin 2), Wires c f A B C → ∀ y : Qubits M, (∀ i, y (C i) = 0) →
    act (evalM (nest c f k A B C m)) (ket y) =
      branchScale k • ket (Function.update y f (y f + 1 + carryOut (cv y c) k (y ∘ A) (y ∘ B)))
  | 0, c, _, _, _, _, hW, y, _ => by
    rw [nest, evalM_lift, act_flagStep hW.fc, branchScale, pow_zero, one_smul]
    rfl
  | k + 1, c, A, B, C, m, hW, y, hy => by
    have hup : act (evalM (lift (blockUp c (A 0) (B 0) (C 0)))) (ket y) =
        ket (upLabel c (A 0) (B 0) (C 0) y) := by
      rw [evalM_lift, act_blockUp (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0) (hW.ca 0) (hW.cb 0) (hW.cC 0)]
      rfl
    obtain ⟨h0, hf, hcv, hA, hB⟩ := inner_values hW y hy
    rw [nest, act_evalM_append, act_evalM_append, hup,
      act_nest k _ _ _ _ _ hW.tail _ h0, hf, hcv, hA, hB, map_smul]
    set F := y f + 1 + carryOut (maj3 ((y ∘ A) 0) ((y ∘ B) 0) (cv y c)) k
      ((y ∘ A) ∘ Fin.succ) ((y ∘ B) ∘ Fin.succ) with hF
    have hz : (Function.update (upLabel c (A 0) (B 0) (C 0) y) f F) (C 0) =
        (Function.update (upLabel c (A 0) (B 0) (C 0) y) f F) (A 0) *
          (Function.update (upLabel c (A 0) (B 0) (C 0) y) f F) (B 0) +
        cv (Function.update (upLabel c (A 0) (B 0) (C 0) y) f F) c := by
      obtain ⟨hc, ha, hb⟩ :=
        upLabel_carry (c := c) (hW.ac 0 0) (hW.bc 0 0) (hW.ab 0 0) y (hy 0)
      rw [Function.update_of_ne (hW.cf 0), Function.update_of_ne (hW.af 0),
        Function.update_of_ne (hW.bf 0), cv_update hW.fc,
        cv_upLabel (hW.ca 0) (hW.cb 0) (hW.cC 0), hc, ha, hb]
      rfl
    rw [act_blockDown (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0) (hW.ca 0) (hW.cb 0) (hW.cC 0) _ _ hz,
      restore_label (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0) (hW.af 0) (hW.bf 0) (hW.cf 0) (hW.ca 0)
        (hW.cb 0) (hW.cC 0) hW.fc y (hy 0) F, smul_smul, branchScale_succ]
    rfl

/-- **The unitary nesting.** The same action, with no factor. -/
lemma act_nestU {f : Fin M} : ∀ (k : ℕ) (c : Option (Fin M)) (A B C : Fin k → Fin M),
    Wires c f A B C → ∀ y : Qubits M, (∀ i, y (C i) = 0) →
    act (evalG (nestU c f k A B C)) (ket y) =
      ket (Function.update y f (y f + 1 + carryOut (cv y c) k (y ∘ A) (y ∘ B)))
  | 0, c, _, _, _, hW, y, _ => by
    rw [nestU, act_flagStep hW.fc]
    rfl
  | k + 1, c, A, B, C, hW, y, hy => by
    have hup : ∀ y' : Qubits M, act (evalG (blockUp c (A 0) (B 0) (C 0))) (ket y') =
        ket (upLabel c (A 0) (B 0) (C 0) y') := fun y' => by
      rw [act_blockUp (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0) (hW.ca 0) (hW.cb 0) (hW.cC 0)]
      rfl
    obtain ⟨h0, hf, hcv, hA, hB⟩ := inner_values hW y hy
    rw [nestU, act_evalG_append, act_evalG_append, hup,
      act_nestU k _ _ _ _ hW.tail _ h0, hf, hcv, hA, hB]
    set F := y f + 1 + carryOut (maj3 ((y ∘ A) 0) ((y ∘ B) 0) (cv y c)) k
      ((y ∘ A) ∘ Fin.succ) ((y ∘ B) ∘ Fin.succ) with hF
    rw [update_upLabel (hW.af 0) (hW.bf 0) (hW.cf 0) hW.fc]
    exact act_reversed_of_act (hup _)

/-! ## On the registers of the statement -/

section Registers

variable {k n : ℕ}

lemma label_dataW (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) (i : Fin n) :
    label e b x f c (dataW k n i) = b i.rev := by
  simp [label, dataW, Fin.append_left, Fin.append_right]

lemma label_refW (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) (i : Fin n) :
    label e b x f c (refW k n i) = x i.rev := by
  simp [label, refW, Fin.append_left, Fin.append_right]

lemma label_flagW (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    label e b x f c (flagW k n) = f := by
  simp [label, flagW, Fin.append_left, Fin.append_right]

lemma label_ancW (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) (i : Fin n) :
    label e b x f c (ancW k n i) = c i := by
  simp [label, ancW, Fin.append_right]

/-- Setting the flag of a label. -/
lemma update_label_flag (e : Qubits k) (b x : Qubits n) (f v : Fin 2) (c : Qubits n) :
    Function.update (label e b x f c) (flagW k n) v = label e b x v c := by
  funext j
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · refine Fin.addCases (fun j₃ => ?_) (fun j₄ => ?_) j₁
    · rw [Function.update_of_ne]
      · simp [label, Fin.append_left]
      · simp [flagW, Fin.ext_iff]
        omega
    · have hj : j₄ = 0 := Subsingleton.elim _ _
      subst hj
      show Function.update (label e b x f c) (flagW k n) v (flagW k n) = label e b x v c (flagW k n)
      rw [Function.update_self, label_flagW]
  · rw [Function.update_of_ne]
    · simp [label, Fin.append_right]
    · simp [flagW, Fin.ext_iff]
      omega

/-- The wires of the comparator are distinct. -/
lemma wires_comparator :
    Wires none (flagW k n) (refW k n) (dataW k n) (ancW k n) where
  aa i j h := by
    simp only [refW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
    ext
    omega
  bb i j h := by
    simp only [dataW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
    ext
    omega
  ab i j h := by
    simp only [refW, dataW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
    omega
  ac i j h := by
    simp only [refW, ancW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
    omega
  bc i j h := by
    simp only [dataW, ancW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
    omega
  cc i j h := by
    simp only [ancW, Fin.ext_iff, Fin.val_natAdd] at h
    ext
    omega
  af i h := by
    simp only [refW, flagW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
    omega
  bf i h := by
    simp only [dataW, flagW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
    omega
  cf i h := by
    simp only [ancW, flagW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
    omega
  ca _ := by simp
  cb _ := by simp
  cC _ := by simp
  fc := by simp

/-- `1 ⊕ carry` is the flag value of Eq. (4). -/
lemma flag_of_carry (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    f + 1 + carryOut 0 n (label e b x f c ∘ refW k n) (label e b x f c ∘ dataW k n) =
      f + flagBit x b := by
  have hA : label e b x f c ∘ refW k n = x ∘ Fin.rev := funext fun i => label_refW e b x f c i
  have hB : label e b x f c ∘ dataW k n = b ∘ Fin.rev := funext fun i => label_dataW e b x f c i
  rw [hA, hB]
  have h := carryOut_eq_one_iff n 0 (x ∘ Fin.rev) (b ∘ Fin.rev)
  rw [← toNat_eq_regVal, ← toNat_eq_regVal] at h
  simp only [Fin.val_zero, add_zero] at h
  unfold flagBit
  by_cases hlt : toNat x < toNat b
  · rw [ite_eq_left hlt, h.2 hlt]
    generalize f = u
    revert u
    decide
  · rw [ite_eq_right hlt]
    have h0 : carryOut 0 n (x ∘ Fin.rev) (b ∘ Fin.rev) = 0 := by
      have hne := mt h.1 hlt
      omega
    rw [h0, add_zero]

/-- **Claim `Comparison`** (SLSB18 Eq. (4)). -/
theorem comparison : Comparison := by
  intro k n e b x f
  have hy : ∀ i, label e b x f 0 (ancW k n i) = 0 := fun i => label_ancW e b x f 0 i
  constructor
  · intro m
    rw [comparator, act_nest n none _ _ _ m wires_comparator _ hy, label_flagW]
    show _ • ket (Function.update _ _ (f + 1 + carryOut 0 n _ _)) = _
    rw [flag_of_carry, update_label_flag]
  · rw [comparatorU, act_nestU n none _ _ _ wires_comparator _ hy, label_flagW]
    show ket (Function.update _ _ (f + 1 + carryOut 0 n _ _)) = _
    rw [flag_of_carry, update_label_flag]

end Registers

end

end QCertBench.AMPTRANS
