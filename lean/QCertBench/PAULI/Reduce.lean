import QCertBench.PAULI.Conj

/-!
# PAULI: reducing a Pauli string to `Z` or `X` on one wire by a circuit

The inner step of both generation and AG04 Theorem 1 (iii) ⇒ (i), in the manner of the elimination
in AG04 §VI and of Got98 §III: a Clifford circuit on wires `≥ k` turns a string that is `I` below
`k` into `Z` on wire `k`, and a string that anticommutes with `Z_k` into `X_k` while it fixes `Z_k`.
All gates stay on wires `≥ k`, so they fix every string that is `I` on wires `≥ k`.
-/

namespace QCertBench.PAULI

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {n : ℕ}

/-! ## Circuits acting on strings -/

/-- The circuit `C` sends `W_s` to `c W_t` under conjugation. -/
def Maps (C : Circuit CliffordGate n) (s t : PauliIndex n) (c : ℂ) : Prop :=
  cliffordOp C * pauliString s * (cliffordOp C)ᴴ = c • pauliString t

lemma Maps.nil (s : PauliIndex n) : Maps [] s s 1 := by
  simp [Maps, cliffordOp]

lemma Maps.append {C D : Circuit CliffordGate n} {s t u : PauliIndex n} {c d : ℂ}
    (h : Maps C s t c) (h' : Maps D t u d) : Maps (C ++ D) s u (c * d) := by
  unfold Maps at *
  show Circuit.eval cliffordMat (C ++ D) * _ * (Circuit.eval cliffordMat (C ++ D))ᴴ = _
  rw [Circuit.eval_append, conjTranspose_mul]
  calc Circuit.eval cliffordMat D * Circuit.eval cliffordMat C * pauliString s *
        ((Circuit.eval cliffordMat C)ᴴ * (Circuit.eval cliffordMat D)ᴴ)
      = Circuit.eval cliffordMat D *
          (Circuit.eval cliffordMat C * pauliString s * (Circuit.eval cliffordMat C)ᴴ) *
            (Circuit.eval cliffordMat D)ᴴ := by simp only [mul_assoc]
    _ = _ := by
        rw [show Circuit.eval cliffordMat C * pauliString s * (Circuit.eval cliffordMat C)ᴴ = _ from h,
          mul_smul_comm, smul_mul_assoc, show Circuit.eval cliffordMat D * pauliString t *
            (Circuit.eval cliffordMat D)ᴴ = _ from h', smul_smul]

lemma maps_singleton (i : Instr CliffordGate n) (s t : PauliIndex n) (c : ℂ) :
    Maps [i] s t c ↔
      i.eval cliffordMat * pauliString s * (i.eval cliffordMat)ᴴ = c • pauliString t := by
  have h : cliffordOp [i] = i.eval cliffordMat := by
    show 1 * i.eval cliffordMat = _
    rw [one_mul]
  rw [Maps, h]

/-- All gates of `C` act on wires `≥ k`. -/
def OnWires (k : ℕ) (C : Circuit CliffordGate n) : Prop :=
  ∀ i ∈ C, ∀ l, k ≤ (i.wires l : ℕ)

lemma OnWires.append {k : ℕ} {C D : Circuit CliffordGate n} (h : OnWires k C) (h' : OnWires k D) :
    OnWires k (C ++ D) := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · exact h i hi
  · exact h' i hi

lemma onWires_nil (k : ℕ) : OnWires k ([] : Circuit CliffordGate n) := by
  intro i hi
  simp at hi

lemma onWires_singleton {k : ℕ} {i : Instr CliffordGate n} (h : ∀ l, k ≤ (i.wires l : ℕ)) :
    OnWires k [i] := by
  intro i' hi'
  rw [List.mem_singleton] at hi'
  rw [hi']
  exact h

/-- A circuit on wires `≥ k` fixes every string that is `I` on those wires. -/
lemma Maps.of_onWires {k : ℕ} {C : Circuit CliffordGate n} (hC : OnWires k C) (s : PauliIndex n)
    (hs : ∀ j : Fin n, k ≤ (j : ℕ) → s j = 0) : Maps C s s 1 := by
  induction C with
  | nil => exact Maps.nil s
  | cons i C ih =>
    have hi : Maps [i] s s 1 := by
      rw [maps_singleton]
      have h0 : s ∘ i.wires = fun _ => 0 := funext fun l => hs _ (hC i (List.mem_cons_self) l)
      have hU : i.eval cliffordMat = embed i.wires (cliffordMat _ i.gate) := rfl
      have hg : cliffordMat _ i.gate * pauliString (fun _ => 0) * (cliffordMat _ i.gate)ᴴ =
          (1 : ℂ) • pauliString (fun _ => 0) := by
        rw [pauliString_zero', mul_one, one_smul, cliffordMat_mul_conjTranspose]
      have h1 := conj_embed i.wires hg s h0
      rwa [show Function.extend i.wires (fun _ => 0) s = s by
        rw [← h0]; exact extend_comp_self _ _] at h1
    have h2 := hi.append (ih fun i' hi' => hC i' (List.mem_cons_of_mem _ hi'))
    rwa [one_mul] at h2

/-! ## Reachability -/

/-- A circuit on wires `≥ k` sends `W_s` to `±W_t` and fixes each string in `F`. -/
def Reach (k : ℕ) (F : PauliIndex n → Prop) (s t : PauliIndex n) : Prop :=
  ∃ (C : Circuit CliffordGate n) (c : ℂ), OnWires k C ∧ (c = 1 ∨ c = -1) ∧ Maps C s t c ∧
    ∀ f, F f → Maps C f f 1

lemma Reach.refl (k : ℕ) (F : PauliIndex n → Prop) (s : PauliIndex n) : Reach k F s s :=
  ⟨[], 1, onWires_nil k, Or.inl rfl, Maps.nil s, fun f _ => Maps.nil f⟩

lemma sign_mul {c d : ℂ} (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) : c * d = 1 ∨ c * d = -1 := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp

lemma Reach.trans {k : ℕ} {F : PauliIndex n → Prop} {s t u : PauliIndex n}
    (h : Reach k F s t) (h' : Reach k F t u) : Reach k F s u := by
  obtain ⟨C, c, hC, hc, hM, hF⟩ := h
  obtain ⟨D, d, hD, hd, hM', hF'⟩ := h'
  refine ⟨C ++ D, c * d, hC.append hD, sign_mul hc hd, hM.append hM', fun f hf => ?_⟩
  have := (hF f hf).append (hF' f hf)
  rwa [one_mul] at this

lemma Reach.of_eq {k : ℕ} {F : PauliIndex n → Prop} {s t : PauliIndex n} (h : s = t) :
    Reach k F s t := h ▸ Reach.refl k F s

lemma reach_H {k : ℕ} {F : PauliIndex n → Prop} (a : Fin n) (ha : k ≤ (a : ℕ))
    (hF : ∀ f, F f → f a = 0) (s : PauliIndex n) :
    Reach k F s (Function.update s a (hIdx (s a))) := by
  refine ⟨[hI a], hSign (s a), onWires_singleton fun _ => ha, ?_, ?_, fun f hf => ?_⟩
  · generalize s a = p
    fin_cases p <;> simp [hSign]
  · rw [maps_singleton]
    exact hI_conj a s
  · rw [maps_singleton, hI_conj, hF f hf]
    have : hSign 0 = 1 := rfl
    have h' : hIdx 0 = 0 := rfl
    rw [this, h', one_smul, ← hF f hf, Function.update_eq_self, one_smul]

lemma reach_P {k : ℕ} {F : PauliIndex n → Prop} (a : Fin n) (ha : k ≤ (a : ℕ))
    (hF : ∀ f, F f → f a = 0 ∨ f a = 3) (s : PauliIndex n) :
    Reach k F s (Function.update s a (pIdx (s a))) := by
  refine ⟨[pI a], pSign (s a), onWires_singleton fun _ => ha, ?_, ?_, fun f hf => ?_⟩
  · generalize s a = p
    fin_cases p <;> simp [pSign]
  · rw [maps_singleton]
    exact pI_conj a s
  · rw [maps_singleton, pI_conj]
    have h0 : pIdx (f a) = f a ∧ pSign (f a) = 1 := by
      rcases hF f hf with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
    rw [h0.1, h0.2, Function.update_eq_self]

lemma reach_CNOT {k : ℕ} {F : PauliIndex n → Prop} {a b : Fin n} (hab : a ≠ b) (ha : k ≤ (a : ℕ))
    (hb : k ≤ (b : ℕ))
    (hF : ∀ f, F f → cnotS (f a) (f b) = 1 ∧ cnotA (f a) (f b) = f a ∧ cnotB (f a) (f b) = f b)
    (s : PauliIndex n) :
    Reach k F s (Function.update (Function.update s a (cnotA (s a) (s b))) b (cnotB (s a) (s b))) := by
  refine ⟨[cI a b hab], cnotS (s a) (s b), onWires_singleton fun l => ?_, ?_, ?_, fun f hf => ?_⟩
  · fin_cases l
    · exact ha
    · exact hb
  · rw [cnotS]
    split_ifs <;> simp
  · rw [maps_singleton]
    exact cI_conj hab s
  · rw [maps_singleton, cI_conj]
    obtain ⟨h1, h2, h3⟩ := hF f hf
    rw [h1, h2, h3, Function.update_eq_self, Function.update_eq_self]

/-- One wire to `X`, for a non-identity label. -/
lemma reach_to_X {k : ℕ} {F : PauliIndex n → Prop} (a : Fin n) (ha : k ≤ (a : ℕ))
    (hF : ∀ f, F f → f a = 0) (s : PauliIndex n) (hs : s a ≠ 0) :
    Reach k F s (Function.update s a 1) := by
  have hP := reach_P (F := F) a ha (fun f hf => Or.inl (hF f hf)) s
  have hH := reach_H (F := F) a ha hF s
  have hp4 : s a = 1 ∨ s a = 2 ∨ s a = 3 := by
    generalize s a = p at hs
    revert p
    decide
  rcases hp4 with h | h | h
  · exact Reach.of_eq (by rw [← h, Function.update_eq_self])
  · rw [h] at hP
    exact hP
  · rw [h] at hH
    exact hH

/-- One wire to `Z`, for a non-identity label. -/
lemma reach_to_Z {k : ℕ} {F : PauliIndex n → Prop} (a : Fin n) (ha : k ≤ (a : ℕ))
    (hF : ∀ f, F f → f a = 0) (s : PauliIndex n) (hs : s a ≠ 0) :
    Reach k F s (Function.update s a 3) := by
  have hH : ∀ u : PauliIndex n, u a = 1 → Reach k F u (Function.update u a 3) := fun u hu => by
    have := reach_H (F := F) a ha hF u
    rwa [hu] at this
  refine (reach_to_X a ha hF s hs).trans ?_
  have h := hH (Function.update s a 1) (Function.update_self _ _ _)
  rwa [Function.update_idem] at h

/-! ## From a string to `Z` on wire `k` -/

/-- Every non-identity wire of `s` becomes `Z`. -/
lemma reach_all_Z (k : ℕ) (F : PauliIndex n → Prop) (hF : ∀ f, F f → ∀ a : Fin n, f a = 0)
    (s : PauliIndex n) (hs : ∀ j : Fin n, (j : ℕ) < k → s j = 0) :
    Reach k F s fun j => if s j = 0 then 0 else 3 := by
  classical
  have hT : ∀ T : Finset (Fin n), Reach k F s fun j => if j ∈ T ∧ s j ≠ 0 then 3 else s j := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact Reach.of_eq (by simp)
    | insert a T ha ih =>
      by_cases h0 : s a = 0
      · refine ih.trans (Reach.of_eq ?_)
        funext j
        by_cases hj : j = a
        · subst hj
          simp [h0]
        · simp [hj]
      · have hak : k ≤ (a : ℕ) := by
          by_contra hlt
          exact h0 (hs a (Nat.lt_of_not_le hlt))
        refine ih.trans ((reach_to_Z a hak (fun f hf => hF f hf a) _ (by simpa [ha] using h0)).trans
          (Reach.of_eq ?_))
        funext j
        by_cases hj : j = a
        · subst hj
          simp [h0]
        · simp [hj]
  refine (hT Finset.univ).trans (Reach.of_eq ?_)
  funext j
  by_cases h0 : s j = 0 <;> simp [h0]

/-- A string of `I`s and `Z`s on wires `≥ k`, not all `I`, goes to `Z` on wire `k`. -/
lemma reach_gather (k : Fin n) (u : PauliIndex n) (hu : ∀ j, u j = 0 ∨ u j = 3)
    (hlow : ∀ j : Fin n, (j : ℕ) < k → u j = 0) (hne : ∃ b, u b = 3) :
    Reach (k : ℕ) (fun _ => False) u (zAt k) := by
  classical
  -- first make wire `k` a `Z`
  have hstart : ∃ v : PauliIndex n, Reach (k : ℕ) (fun _ => False) u v ∧ v k = 3 ∧
      (∀ j, v j = 0 ∨ v j = 3) ∧ (∀ j : Fin n, (j : ℕ) < k → v j = 0) := by
    rcases hu k with h0 | h3
    · obtain ⟨b, hb⟩ := hne
      have hbk : b ≠ k := by
        rintro rfl
        rw [h0] at hb
        exact absurd hb (by decide)
      have hkb : (k : ℕ) ≤ b := by
        by_contra hlt
        have := hlow b (Nat.lt_of_not_le hlt)
        rw [this] at hb
        exact absurd hb (by decide)
      have hstep := reach_CNOT (F := fun _ => False) (k := (k : ℕ)) hbk.symm le_rfl hkb
        (fun _ h => h.elim) u
      rw [h0, hb] at hstep
      refine ⟨_, hstep, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne hbk.symm, Function.update_self]
        rfl
      · intro j
        by_cases hjb : j = b
        · subst hjb
          right
          rw [Function.update_self]
          rfl
        · rw [Function.update_of_ne hjb]
          by_cases hjk : j = k
          · subst hjk
            right
            rw [Function.update_self]
            rfl
          · rw [Function.update_of_ne hjk]
            exact hu j
      · intro j hj
        have hjk : j ≠ k := by
          rintro rfl
          exact lt_irrefl _ hj
        have hjb : j ≠ b := by
          rintro rfl
          exact absurd hj (not_lt.2 hkb)
        rw [Function.update_of_ne hjb, Function.update_of_ne hjk]
        exact hlow j hj
    · exact ⟨u, Reach.refl _ _ _, h3, hu, hlow⟩
  obtain ⟨v, hv, hvk, hv03, hvlow⟩ := hstart
  refine hv.trans ?_
  -- then clear the other wires into wire `k`
  have hT : ∀ T : Finset (Fin n), Reach (k : ℕ) (fun _ => False) v
      fun j => if j ∈ T ∧ j ≠ k then 0 else v j := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact Reach.of_eq (by simp)
    | insert a T ha ih =>
      by_cases hak : a = k
      · refine ih.trans (Reach.of_eq ?_)
        funext j
        by_cases hjk : j = k
        · simp [hjk]
        · have hja : j ≠ a := fun h => hjk (h.trans hak)
          simp [hjk, hja]
      · rcases hv03 a with h0 | h3
        · refine ih.trans (Reach.of_eq ?_)
          funext j
          by_cases hja : j = a
          · subst hja
            simp [h0]
          · simp [hja]
        · have hka : (k : ℕ) ≤ a := by
            by_contra hlt
            have := hvlow a (Nat.lt_of_not_le hlt)
            rw [this] at h3
            exact absurd h3 (by decide)
          set w : PauliIndex n := fun j => if j ∈ T ∧ j ≠ k then 0 else v j with hw
          have hva : w a = 3 := by simp [hw, ha, h3]
          have hvk' : w k = 3 := by simp [hw, hvk]
          have hstep := reach_CNOT (F := fun _ => False) (k := (k : ℕ)) hak hka le_rfl
            (fun _ h => h.elim) w
          rw [hva, hvk'] at hstep
          refine ih.trans (hstep.trans (Reach.of_eq ?_))
          funext j
          by_cases hjk : j = k
          · subst hjk
            rw [Function.update_self]
            show (3 : Fin 4) = _
            simp [hvk]
          · rw [Function.update_of_ne hjk]
            by_cases hja : j = a
            · subst hja
              rw [Function.update_self]
              show (0 : Fin 4) = _
              simp [hjk]
            · rw [Function.update_of_ne hja]
              simp [hw, hja]
  refine (hT Finset.univ).trans (Reach.of_eq ?_)
  funext j
  by_cases hjk : j = k
  · subst hjk
    simp [zAt, hvk]
  · simp [zAt, hjk]

/-- `W_s` under conjugation, with a phase in front. -/
lemma Maps.smul {C : Circuit CliffordGate n} {s t : PauliIndex n} {c : ℂ} (h : Maps C s t c)
    (c₀ : ℂ) : cliffordOp C * (c₀ • pauliString s) * (cliffordOp C)ᴴ =
      (c₀ * c) • pauliString t := by
  rw [mul_smul_comm, smul_mul_assoc, show cliffordOp C * pauliString s * (cliffordOp C)ᴴ = _ from h,
    smul_smul]

lemma hI_single (k : Fin n) (p : Fin 4) :
    Maps [hI k] (Function.update (fun _ => 0) k p) (Function.update (fun _ => 0) k (hIdx p))
      (hSign p) := by
  rw [maps_singleton, hI_conj, Function.update_self, Function.update_idem]

lemma pI_single (k : Fin n) (p : Fin 4) :
    Maps [pI k] (Function.update (fun _ => 0) k p) (Function.update (fun _ => 0) k (pIdx p))
      (pSign p) := by
  rw [maps_singleton, pI_conj, Function.update_self, Function.update_idem]

/-- This circuit flips the sign of `Z_k`: it is `X` on wire `k`, as `H P² H`. -/
lemma flip_Z (k : Fin n) :
    Maps ([hI k] ++ [pI k] ++ [pI k] ++ [hI k]) (zAt k) (zAt k) (-1) := by
  have h1 : Maps [hI k] (zAt k) (xAt k) 1 := hI_single k 3
  have h2 : Maps [pI k] (xAt k) (Function.update (fun _ => 0) k 2) 1 := pI_single k 1
  have h3 : Maps [pI k] (Function.update (fun _ => 0) k 2) (xAt k) (-1) := pI_single k 2
  have h4 : Maps [hI k] (xAt k) (zAt k) 1 := hI_single k 1
  have h := ((h1.append h2).append h3).append h4
  simpa using h

/-- `P²` flips the sign of `X_k` and fixes `Z_k`. -/
lemma flip_X (k : Fin n) : Maps ([pI k] ++ [pI k]) (xAt k) (xAt k) (-1) := by
  have h2 : Maps [pI k] (xAt k) (Function.update (fun _ => 0) k 2) 1 := pI_single k 1
  have h3 : Maps [pI k] (Function.update (fun _ => 0) k 2) (xAt k) (-1) := pI_single k 2
  simpa using h2.append h3

lemma P_fix_Z (k : Fin n) : Maps [pI k] (zAt k) (zAt k) 1 := pI_single k 3

/-- **A signed string that is `I` below `k` and not the identity goes to `Z_k`.** -/
lemma exists_to_Z (k : Fin n) (s : PauliIndex n) (hlow : ∀ j : Fin n, (j : ℕ) < k → s j = 0)
    (hne : ∃ j, s j ≠ 0) {c₀ : ℂ} (hc₀ : c₀ = 1 ∨ c₀ = -1) :
    ∃ C : Circuit CliffordGate n, OnWires (k : ℕ) C ∧
      cliffordOp C * (c₀ • pauliString s) * (cliffordOp C)ᴴ = pauliString (zAt k) := by
  have h1 := reach_all_Z (k : ℕ) (fun _ => False) (fun _ h => h.elim) s hlow
  have h2 := reach_gather k (fun j => if s j = 0 then 0 else 3)
    (fun j => by by_cases h : s j = 0 <;> simp [h])
    (fun j hj => by simp [hlow j hj])
    (by
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, by simp [hj]⟩)
  obtain ⟨C, c, hC, hc, hM, -⟩ := h1.trans h2
  have hk : ∀ i ∈ ([hI k] ++ [pI k] ++ [pI k] ++ [hI k] : Circuit CliffordGate n), ∀ l,
      (k : ℕ) ≤ (i.wires l : ℕ) := by
    intro i hi l
    simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact le_rfl
  rcases sign_mul hc₀ hc with he | he
  · exact ⟨C, hC, by rw [hM.smul, he, one_smul]⟩
  · refine ⟨C ++ ([hI k] ++ [pI k] ++ [pI k] ++ [hI k]), hC.append hk, ?_⟩
    rw [(hM.append (flip_Z k)).smul, ← mul_assoc, he]
    simp

/-- **A signed string that is `I` below `k` and anticommutes with `Z_k` goes to `X_k`, by a circuit
that fixes `Z_k`.** -/
lemma exists_to_X (k : Fin n) (h : PauliIndex n) (hlow : ∀ j : Fin n, (j : ℕ) < k → h j = 0)
    (hk : h k = 1 ∨ h k = 2) {c₀ : ℂ} (hc₀ : c₀ = 1 ∨ c₀ = -1) :
    ∃ C : Circuit CliffordGate n, OnWires (k : ℕ) C ∧ Maps C (zAt k) (zAt k) 1 ∧
      cliffordOp C * (c₀ • pauliString h) * (cliffordOp C)ᴴ = pauliString (xAt k) := by
  classical
  have hzne : ∀ a : Fin n, a ≠ k → (zAt k) a = 0 := fun a ha => Function.update_of_ne ha _ _
  let F : PauliIndex n → Prop := fun f => f = zAt k
  have hT : ∀ T : Finset (Fin n), Reach (k : ℕ) F h fun j => if j ∈ T ∧ j ≠ k then 0 else h j := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact Reach.of_eq (by simp)
    | insert a T ha ih =>
      by_cases hak : a = k
      · refine ih.trans (Reach.of_eq ?_)
        funext j
        by_cases hjk : j = k
        · simp [hjk]
        · have hja : j ≠ a := fun h' => hjk (h'.trans hak)
          simp [hjk, hja]
      · by_cases h0 : h a = 0
        · refine ih.trans (Reach.of_eq ?_)
          funext j
          by_cases hja : j = a
          · subst hja
            simp [h0]
          · simp [hja]
        · have hka : (k : ℕ) ≤ a := by
            by_contra hlt
            exact h0 (hlow a (Nat.lt_of_not_le hlt))
          set v : PauliIndex n := fun j => if j ∈ T ∧ j ≠ k then 0 else h j with hv
          have hva : v a = h a := by simp [hv, ha]
          have hvk : v k = h k := by simp [hv]
          have hstep1 := reach_to_X (F := F) a hka (fun f hf => by rw [hf]; exact hzne a hak) v
            (by rw [hva]; exact h0)
          have hstep2 := reach_CNOT (F := F) (k := (k : ℕ)) (Ne.symm hak) le_rfl hka
            (fun f hf => by
              subst hf
              rw [hzne a hak, zAt, Function.update_self]
              exact ⟨rfl, rfl, rfl⟩) (Function.update v a 1)
          rw [Function.update_self, Function.update_of_ne (Ne.symm hak), hvk] at hstep2
          refine ih.trans (hstep1.trans (hstep2.trans (Reach.of_eq ?_)))
          funext j
          have hA : cnotA (h k) 1 = h k := by rcases hk with hk | hk <;> rw [hk] <;> rfl
          have hB : cnotB (h k) 1 = 0 := by rcases hk with hk | hk <;> rw [hk] <;> rfl
          rw [hA, hB]
          by_cases hja : j = a
          · subst hja
            rw [Function.update_self]
            simp [hak]
          · rw [Function.update_of_ne hja]
            by_cases hjk : j = k
            · subst hjk
              rw [Function.update_self]
              simp
            · rw [Function.update_of_ne hjk, Function.update_of_ne hja]
              simp [hja, hv]
  have hfin : Reach (k : ℕ) F h (xAt k) := by
    refine (hT Finset.univ).trans ?_
    have hform : (fun j => if j ∈ (Finset.univ : Finset (Fin n)) ∧ j ≠ k then 0 else h j) =
        Function.update (fun _ => 0) k (h k) := by
      funext j
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [hjk]
    rw [hform]
    rcases hk with hk | hk
    · rw [hk]
      exact Reach.refl _ _ _
    · rw [hk]
      refine (reach_P (F := F) k le_rfl (fun f hf => by
        rw [hf, zAt, Function.update_self]
        exact Or.inr rfl) _).trans (Reach.of_eq ?_)
      rw [Function.update_self, Function.update_idem]
      rfl
  obtain ⟨C, c, hC, hc, hM, hF⟩ := hfin
  have hk' : OnWires (k : ℕ) ([pI k] ++ [pI k] : Circuit CliffordGate n) := by
    intro i hi l
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact le_rfl
  rcases sign_mul hc₀ hc with he | he
  · exact ⟨C, hC, hF _ rfl, by rw [hM.smul, he, one_smul]⟩
  · refine ⟨C ++ ([pI k] ++ [pI k]), hC.append hk', ?_, ?_⟩
    · have := (hF _ rfl).append ((P_fix_Z k).append (P_fix_Z k))
      simpa using this
    · rw [(hM.append (flip_X k)).smul, ← mul_assoc, he]
      simp

end

end QCertBench.PAULI
