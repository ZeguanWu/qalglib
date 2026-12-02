import QCertBench.QROM.Branch

/-!
# QROM: correctness and counts of `tree`

By induction on the levels. `tree_spec` is the correctness of a subtree, on every outcome pattern:
the value of the index bits is `lv`, and the parent flag controls the operation of that value.
`tree_measCount`, `tree_tCount`, `tree_leaves` and `tree_instrs` are the counts, read from the same
program.
-/

namespace QCertBench.QROM

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU Matrix

noncomputable section

variable {n w : ℕ}

/-- The value of the index bits of a list of levels, most significant first. -/
def lv : List (Fin n × Fin n) → Qubits n → ℕ
  | [], _ => 0
  | (b, _) :: r, z => (z b : ℕ) * 2 ^ r.length + lv r z

/-- The wire `t` is not on these levels. -/
def Fresh (t : Fin n) (l : List (Fin n × Fin n)) : Prop :=
  ∀ x ∈ l, x.1 ≠ t ∧ x.2 ≠ t

/-- The levels' wires are distinct and off the system register. -/
def Good (s : Fin w ↪ Fin n) : List (Fin n × Fin n) → Prop
  | [] => True
  | (b, a) :: r => b ≠ a ∧ OffS s b ∧ OffS s a ∧ Fresh b r ∧ Fresh a r ∧ Good s r

lemma lv_lt (l : List (Fin n × Fin n)) (z : Qubits n) : lv l z < 2 ^ l.length := by
  induction l with
  | nil => simp [lv]
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    have hb : (z b : ℕ) ≤ 1 := by omega
    have : (z b : ℕ) * 2 ^ r.length ≤ 1 * 2 ^ r.length := Nat.mul_le_mul_right _ hb
    simp only [lv, List.length_cons, pow_succ]
    omega

lemma lv_congr {l : List (Fin n × Fin n)} {z z' : Qubits n} (h : ∀ x ∈ l, z x.1 = z' x.1) :
    lv l z = lv l z' := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    simp only [lv]
    rw [h (b, a) (by simp), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

lemma lv_update {l : List (Fin n × Fin n)} {t : Fin n} (h : Fresh t l) (z : Qubits n) (c : Fin 2) :
    lv l (Function.update z t c) = lv l z :=
  lv_congr fun x hx => Function.update_of_ne (h x hx).1 _ _

lemma good_off {s : Fin w ↪ Fin n} {l : List (Fin n × Fin n)} (h : Good s l) :
    ∀ x ∈ l, OffS s x.1 ∧ OffS s x.2 := by
  induction l with
  | nil => simp
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    obtain ⟨_, h1, h2, _, _, hr⟩ := h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h1, h2⟩
    · exact ih hr y hy

lemma lv_fill {s : Fin w ↪ Fin n} {l : List (Fin n × Fin n)} (h : Good s l) (v : Qubits w)
    (z : Qubits n) : lv l (fill s v z) = lv l z :=
  lv_congr fun x hx => fill_off (good_off h x hx).1 v z

/-- The AND wires of a branching level. -/
def andW (p b a : Fin n) (h : p ≠ b ∧ p ≠ a ∧ b ≠ a) : AndWires n :=
  ⟨p, b, a, h.1, h.2.1, h.2.2⟩

lemma branch_pos {p b a : Fin n} (h : p ≠ b ∧ p ≠ a ∧ b ≠ a) (left right : Prog n) :
    branch p b a left right =
      .gates (oneC Gate.X b ++ andCompute (andW p b a h) ++ oneC Gate.X b) ::
        (left ++ .gates (cnotC p a) :: (right ++ [.meas (andUncomputeReset (andW p b a h))])) := by
  rw [branch, dite_eq_left h]
  simp [andW]

lemma measCount_branch {p b a : Fin n} (h : p ≠ b ∧ p ≠ a ∧ b ≠ a) (left right : Prog n) :
    (branch p b a left right).measCount = left.measCount + right.measCount + 1 := by
  rw [branch_pos h]
  simp [Prog.measCount]
  omega

lemma fresh_tail {t : Fin n} {x : Fin n × Fin n} {r : List (Fin n × Fin n)} (h : Fresh t (x :: r)) :
    Fresh t r :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

lemma fresh_head {t : Fin n} {b a : Fin n} {r : List (Fin n × Fin n)} (h : Fresh t ((b, a) :: r)) :
    t ≠ b ∧ t ≠ a :=
  ⟨(h (b, a) (by simp)).1.symm, (h (b, a) (by simp)).2.symm⟩

/-! ## The number of measurements -/

lemma tree_measCount {s : Fin w ↪ Fin n} (leaf : ℕ → Fin n → Circuit Gate n) :
    ∀ (l : List (Fin n × Fin n)) (lo m : ℕ) (p : Fin n), Good s l → Fresh p l → 1 ≤ m →
      m ≤ 2 ^ l.length → (tree leaf l lo m p).measCount = m - 1 := by
  intro l
  induction l with
  | nil =>
    intro lo m p _ _ hm hm2
    have : m = 1 := by simpa using le_antisymm hm2 hm
    subst this
    simp [tree, Prog.measCount]
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    intro lo m p hG hF hm hm2
    obtain ⟨hba, _, _, _, hFa, hGr⟩ := hG
    have hd := fresh_head hF
    simp only [List.length_cons, pow_succ] at hm2
    simp only [tree]
    by_cases hc : m ≤ 2 ^ r.length
    · rw [ite_eq_left hc]
      exact ih lo m p hGr (fresh_tail hF) hm hc
    · rw [ite_eq_right hc, measCount_branch ⟨hd.1, hd.2, hba⟩, ih lo _ a hGr hFa Nat.one_le_two_pow le_rfl,
        ih _ _ a hGr hFa (by omega) (by omega)]
      have : 1 ≤ 2 ^ r.length := Nat.one_le_two_pow
      omega

/-! ## Correctness -/

section Spec

variable {s : Fin w ↪ Fin n} {V : ℕ → Op w} {leaf : ℕ → Fin n → Circuit Gate n} {L : ℕ}
  {Flag : Fin n → Prop}

lemma tree_spec (hleaf : ∀ ℓ < L, ∀ q, Flag q → gateOp (leaf ℓ q) = ctrlOn q (embed s (V ℓ))) :
    ∀ (l : List (Fin n × Fin n)) (lo m : ℕ) (p : Fin n), Good s l → OffS s p → Fresh p l → Flag p →
      (∀ x ∈ l, Flag x.2) → 1 ≤ m → m ≤ 2 ^ l.length → lo + m ≤ L →
      ∀ ψ : State n, ‖ψ‖ = 1 → (∀ x ∈ l, ∀ z, z x.2 ≠ 0 → ψ z = 0) →
      (∀ z, z p = 1 → m ≤ lv l z → ψ z = 0) →
      ∀ bs : List (Fin 2), bs.length = (tree leaf l lo m p).measCount →
        (tree leaf l lo m p).prob bs ψ = (1 / 2) ^ (m - 1) ∧
        (∀ z, (tree leaf l lo m p).output bs ψ z =
          if z p = 1 then act (embed s (V (lo + lv l z))) ψ z else ψ z) ∧
        ‖(tree leaf l lo m p).output bs ψ‖ = 1 := by
  intro l
  induction l with
  | nil =>
    intro lo m p _ _ _ hFp _ hm hm2 hlo ψ hn _ _ bs hbs
    have hm1 : m = 1 := by simpa using le_antisymm hm2 hm
    subst hm1
    have hT : tree leaf [] lo 1 p = [.gates (leaf lo p)] := by simp [tree]
    rw [hT] at hbs ⊢
    have hb : bs = [] := List.length_eq_zero_iff.1 (by simpa [Prog.measCount] using hbs)
    subst hb
    refine ⟨by simp [Prog.prob], fun z => ?_, ?_⟩
    · simp only [Prog.output]
      rw [hleaf lo (by omega) p hFp, act_ctrlOn]
      simp [lv]
    · simp only [Prog.output]
      rw [norm_act_unitary (gateOp_mem _), hn]
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    intro lo m p hG hOp hF hFp hFl hm hm2 hlo ψ hn hanc hrange bs hbs
    obtain ⟨hba, hOb, hOa, hFb, hFa, hGr⟩ := id hG
    have hd := fresh_head hF
    have hFr := fresh_tail hF
    have hFlr : ∀ x ∈ r, Flag x.2 := fun x hx => hFl x (List.mem_cons_of_mem _ hx)
    have hFla : Flag a := hFl (b, a) (by simp)
    have hancr : ∀ x ∈ r, ∀ z, z x.2 ≠ 0 → ψ z = 0 := fun x hx => hanc x (List.mem_cons_of_mem _ hx)
    have hA : ∀ z, z a ≠ 0 → ψ z = 0 := hanc (b, a) (by simp)
    simp only [List.length_cons, pow_succ] at hm2
    set h := 2 ^ r.length with hh
    have hh1 : 1 ≤ h := Nat.one_le_two_pow
    have hlvc : ∀ z : Qubits n, lv ((b, a) :: r) z = (z b : ℕ) * h + lv r z := fun z => rfl
    simp only [tree] at hbs ⊢
    by_cases hc : m ≤ h
    · -- the control on this level's index bit is removed
      rw [ite_eq_left hc] at hbs ⊢
      have hr' : ∀ z, z p = 1 → m ≤ lv r z → ψ z = 0 := fun z hz hmz =>
        hrange z hz (by rw [hlvc]; omega)
      obtain ⟨h1, h2, h3⟩ := ih lo m p hGr hOp hFr hFp hFlr hm hc hlo ψ hn hancr hr' bs hbs
      refine ⟨h1, fun z => ?_, h3⟩
      rw [h2]
      by_cases hz : z p = 1
      · rw [ite_eq_left hz, ite_eq_left hz]
        rcases bit_cases (z b) with he | he
        · rw [hlvc, he]
          simp
        · have hzero : ∀ ℓ, act (embed s (V ℓ)) ψ z = 0 := fun ℓ =>
            act_embed_zero _ fun v => hrange _ (by rw [fill_off hOp, hz]) (by
              rw [hlvc, fill_off hOb, he, lv_fill hGr]
              simp only [Fin.val_one, one_mul]
              omega)
          rw [hzero, hzero]
      · rw [ite_eq_right hz, ite_eq_right hz]
    · -- a branching level
      rw [ite_eq_right hc] at hbs ⊢
      have hw : p ≠ b ∧ p ≠ a ∧ b ≠ a := ⟨hd.1, hd.2, hba⟩
      set A := andW p b a hw with hAdef
      have hmr : m - h ≤ h := by omega
      have hmr1 : 1 ≤ m - h := by omega
      have hmL := tree_measCount (s := s) leaf r lo h a hGr hFa hh1 le_rfl
      have hmR := tree_measCount (s := s) leaf r (lo + h) (m - h) a hGr hFa hmr1 hmr
      rw [measCount_branch hw, hmL, hmR] at hbs
      obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := split_pattern bs (a := h - 1) (b := m - h - 1 + 1) hbs
      obtain ⟨b₂', b₃, rfl, hb₂', hb₃⟩ := split_pattern b₂ (a := m - h - 1) (b := 1) hb₂
      obtain ⟨β, rfl⟩ := List.length_eq_one_iff.1 hb₃
      rw [branch_pos hw]
      -- the states after the steps
      set ψ₁ := act (gateOp (oneC Gate.X b ++ andCompute A ++ oneC Gate.X b)) ψ with hψ₁
      have h₁ : ∀ z, ψ₁ z = ψ (Function.update z a (z a + z p * (z b + 1))) := fun z =>
        act_computeOff A hA z
      have hn₁ : ‖ψ₁‖ = 1 := by rw [hψ₁, norm_act_unitary (gateOp_mem _), hn]
      have hanc₁ : ∀ x ∈ r, ∀ z, z x.2 ≠ 0 → ψ₁ z = 0 := fun x hx z hz => by
        rw [h₁]
        refine hancr x hx _ ?_
        rwa [Function.update_of_ne (hFa x hx).2]
      have hrange₁ : ∀ z, z a = 1 → h ≤ lv r z → ψ₁ z = 0 := fun z _ hz => by
        have := lv_lt r z
        omega
      obtain ⟨hpL, h₂, hn₂⟩ := ih lo h a hGr hOa hFa hFla hFlr hh1 le_rfl (by omega) ψ₁ hn₁ hanc₁ hrange₁
        b₁ (by rw [hmL, hb₁])
      set ψ₂ := (tree leaf r lo h a).output b₁ ψ₁ with hψ₂
      set ψ₃ := act (gateOp (cnotC p a)) ψ₂ with hψ₃
      have h₃ : ∀ z, ψ₃ z = ψ₂ (Function.update z a (z a + z p)) := fun z => act_cnot hd.2 ψ₂ z
      have hn₃ : ‖ψ₃‖ = 1 := by rw [hψ₃, norm_act_unitary (gateOp_mem _), hn₂]
      have hℓL : ∀ z c, (fun z => lo + lv r z) (Function.update z a c) = (fun z => lo + lv r z) z :=
        fun z c => by simp only [lv_update hFa]
      have hℓR : ∀ z c, (fun z => lo + h + lv r z) (Function.update z a c) =
          (fun z => lo + h + lv r z) z := fun z c => by simp only [lv_update hFa]
      have hanc₃ : ∀ x ∈ r, ∀ z, z x.2 ≠ 0 → ψ₃ z = 0 := fun x hx z hz => by
        have hz' : Function.update z a (z a + z p) x.2 ≠ 0 := by
          rwa [Function.update_of_ne (hFa x hx).2]
        rw [h₃, h₂]
        split
        · exact act_embed_zero _ fun v => hanc₁ x hx _ (by
            rw [fill_off (good_off hGr x hx).2]
            exact hz')
        · exact hanc₁ x hx _ hz'
      have hrange₃ : ∀ z, z a = 1 → m - h ≤ lv r z → ψ₃ z = 0 := fun z hz hmz => by
        rw [psi3_one (s := s) (V := V) (ℓL := fun z => lo + lv r z) hd.1 hd.2 hba hOp hOb hOa hA h₁ h₂ h₃ hz]
        split
        · rename_i hcc
          refine hrange _ (by rw [Function.update_of_ne hd.2, hcc.1]) ?_
          rw [hlvc, Function.update_of_ne hba, hcc.2, lv_update hFa]
          simp only [Fin.val_one, one_mul]
          omega
        · rfl
      obtain ⟨hpR, h₄, hn₄⟩ := ih (lo + h) (m - h) a hGr hOa hFa hFla hFlr hmr1 hmr (by omega) ψ₃ hn₃
        hanc₃ hrange₃ b₂' (by rw [hmR, hb₂'])
      set ψ₄ := (tree leaf r (lo + h) (m - h) a).output b₂' ψ₃ with hψ₄
      have hAnd : AndHolds A ψ₄ := fun y hy =>
        psi4_andHolds (s := s) (V := V) (ℓL := fun z => lo + lv r z) (ℓR := fun z => lo + h + lv r z)
          hd.1 hd.2 hba hOp hOb hOa hA h₁ h₂ h₃ h₄ hℓL y hy
      obtain ⟨hprob, hout⟩ := reset_spec A hn₄ hAnd β
      have hL₁ : b₁.length = (tree leaf r lo h a).measCount := by rw [hmL, hb₁]
      have hL₂ : b₂'.length = (tree leaf r (lo + h) (m - h) a).measCount := by rw [hmR, hb₂']
      refine ⟨?_, fun z => ?_, ?_⟩
      · simp only [Prog.prob]
        rw [Prog.prob_append _ _ _ _ hL₁]
        simp only [Prog.prob]
        rw [Prog.prob_append _ _ _ _ hL₂]
        simp only [Prog.prob]
        rw [hpL, hpR, hprob, mul_one, ← pow_succ, ← pow_add]
        congr 1
        omega
      · simp only [Prog.output]
        rw [Prog.output_append _ _ _ _ hL₁]
        simp only [Prog.output]
        rw [Prog.output_append _ _ _ _ hL₂]
        simp only [Prog.output]
        rw [hout, act_andOp_apply]
        have hsig : sig A z = Function.update z a (z a + z p * z b) := rfl
        rw [hsig]
        rw [andOp_psi4 (s := s) (V := V) (ℓL := fun z => lo + lv r z)
          (ℓR := fun z => lo + h + lv r z) hd.1 hd.2 hba hOp hOb hOa hA h₁ h₂ h₃ h₄ hℓL hℓR z]
        have hidx : (if z b = 1 then (fun z => lo + h + lv r z) z else (fun z => lo + lv r z) z) =
            lo + lv ((b, a) :: r) z := by
          rw [hlvc]
          rcases bit_cases (z b) with he | he
          · rw [he]
            simp
          · rw [he, ite_eq_left rfl]
            simp only [Fin.val_one, one_mul]
            omega
        rw [hidx]
      · simp only [Prog.output]
        rw [Prog.output_append _ _ _ _ hL₁]
        simp only [Prog.output]
        rw [Prog.output_append _ _ _ _ hL₂]
        simp only [Prog.output]
        rw [hout, norm_act_unitary (andOp_mem A), hn₄]

end Spec

/-! ## The counts -/

lemma tCount_reset (A : AndWires n) (β : Fin 2) : (andUncomputeReset A).tCount β = 0 := by
  have h0 : tCount (oneC Gate.H A.a) = 0 := by rw [tCount_oneC]; simp [isT]
  have hX : tCount (oneC Gate.X A.a) = 0 := by rw [tCount_oneC]; simp [isT]
  show tCount (oneC Gate.H A.a) + tCount (_ ++ _) = 0
  rw [h0, QCertBench.MBU.tCount_append]
  rcases bit_cases β with rfl | rfl
  · simp [tCount, Circuit.count, andUncompute]
  · simp only [andUncompute, ite_true]
    rw [tCount_czC, hX]

lemma tCount_computeOff (A : AndWires n) (b : Fin n) :
    tCount (oneC Gate.X b ++ andCompute A ++ oneC Gate.X b) = 4 := by
  have hX : tCount (oneC Gate.X b) = 0 := by rw [tCount_oneC]; simp [isT]
  rw [QCertBench.MBU.tCount_append, QCertBench.MBU.tCount_append, hX, tCount_andCompute]

lemma tree_tCount {s : Fin w ↪ Fin n} (leaf : ℕ → Fin n → Circuit Gate n) :
    ∀ (l : List (Fin n × Fin n)) (lo m : ℕ) (p : Fin n), Good s l → Fresh p l → 1 ≤ m →
      m ≤ 2 ^ l.length → ∀ bs : List (Fin 2), bs.length = (tree leaf l lo m p).measCount →
      (tree leaf l lo m p).tCount bs =
        4 * (m - 1) + ((treeLeaves l lo m p).map fun x => tCount (leaf x.1 x.2)).sum := by
  intro l
  induction l with
  | nil =>
    intro lo m p _ _ hm hm2 bs hbs
    have hm1 : m = 1 := by simpa using le_antisymm hm2 hm
    subst hm1
    have hT : tree leaf [] lo 1 p = [.gates (leaf lo p)] := by simp [tree]
    rw [hT] at hbs ⊢
    simp [Prog.tCount, treeLeaves]
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    intro lo m p hG hF hm hm2 bs hbs
    obtain ⟨hba, _, _, _, hFa, hGr⟩ := hG
    have hd := fresh_head hF
    simp only [List.length_cons, pow_succ] at hm2
    simp only [tree] at hbs ⊢
    simp only [treeLeaves]
    by_cases hc : m ≤ 2 ^ r.length
    · rw [ite_eq_left hc] at hbs ⊢
      rw [ite_eq_left hc]
      exact ih lo m p hGr (fresh_tail hF) hm hc bs hbs
    · rw [ite_eq_right hc] at hbs ⊢
      rw [ite_eq_right hc]
      have hh1 : 1 ≤ 2 ^ r.length := Nat.one_le_two_pow
      have hw : p ≠ b ∧ p ≠ a ∧ b ≠ a := ⟨hd.1, hd.2, hba⟩
      have hmL := tree_measCount (s := s) leaf r lo (2 ^ r.length) a hGr hFa hh1 le_rfl
      have hmR := tree_measCount (s := s) leaf r (lo + 2 ^ r.length) (m - 2 ^ r.length) a hGr hFa
        (by omega) (by omega)
      rw [measCount_branch hw, hmL, hmR] at hbs
      obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := split_pattern bs (a := 2 ^ r.length - 1)
        (b := m - 2 ^ r.length - 1 + 1) hbs
      obtain ⟨b₂', b₃, rfl, hb₂', hb₃⟩ := split_pattern b₂ (a := m - 2 ^ r.length - 1) (b := 1) hb₂
      obtain ⟨β, rfl⟩ := List.length_eq_one_iff.1 hb₃
      have hL₁ : b₁.length = (tree leaf r lo (2 ^ r.length) a).measCount := by rw [hmL, hb₁]
      have hL₂ : b₂'.length = (tree leaf r (lo + 2 ^ r.length) (m - 2 ^ r.length) a).measCount := by
        rw [hmR, hb₂']
      rw [branch_pos hw]
      simp only [Prog.tCount]
      rw [Prog.tCount_append _ _ _ _ hL₁]
      simp only [Prog.tCount]
      rw [Prog.tCount_append _ _ _ _ hL₂]
      simp only [Prog.tCount]
      rw [tCount_computeOff, ih lo _ a hGr hFa hh1 le_rfl b₁ hL₁,
        ih _ _ a hGr hFa (by omega) (by omega) b₂' hL₂, tCount_cnotC, tCount_reset, List.map_append,
        List.sum_append]
      have : 4 * (m - 1) = 4 + 4 * (2 ^ r.length - 1) + 4 * (m - 2 ^ r.length - 1) := by omega
      omega

lemma tree_leaves (l : List (Fin n × Fin n)) (lo m : ℕ) (p : Fin n) (hm2 : m ≤ 2 ^ l.length) :
    (treeLeaves l lo m p).map Prod.fst = List.range' lo m := by
  induction l generalizing lo m p with
  | nil =>
    have hm : m = 0 ∨ m = 1 := by
      simp at hm2
      omega
    rcases hm with rfl | rfl <;> simp [treeLeaves]
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    simp only [List.length_cons, pow_succ] at hm2
    simp only [treeLeaves]
    by_cases hc : m ≤ 2 ^ r.length
    · rw [ite_eq_left hc]
      exact ih lo m p hc
    · rw [ite_eq_right hc, List.map_append, ih lo _ a le_rfl, ih _ _ a (by omega)]
      have hmm : m = 2 ^ r.length + (m - 2 ^ r.length) := by omega
      conv_rhs => rw [hmm]
      rw [List.range'_append_1]

lemma tree_leaves_flag (l : List (Fin n × Fin n)) (lo m : ℕ) (p : Fin n) :
    ∀ x ∈ treeLeaves l lo m p, x.2 = p ∨ ∃ y ∈ l, x.2 = y.2 := by
  induction l generalizing lo m p with
  | nil =>
    intro x hx
    simp only [treeLeaves] at hx
    split at hx
    · simp at hx
    · left
      rw [List.mem_singleton.1 hx]
  | cons y r ih =>
    obtain ⟨b, a⟩ := y
    intro x hx
    simp only [treeLeaves] at hx
    split at hx
    · rcases ih lo m p x hx with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · have hx' : ∃ lo' m', x ∈ treeLeaves r lo' m' a := by
        rcases List.mem_append.1 hx with h | h
        · exact ⟨_, _, h⟩
        · exact ⟨_, _, h⟩
      obtain ⟨lo', m', h⟩ := hx'
      rcases ih lo' m' a x h with h | ⟨y, hy, h⟩
      · exact Or.inr ⟨(b, a), by simp, h⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- Every gate of the fixed part is a T or Clifford gate. -/
lemma tree_instrs (leaf : ℕ → Fin n → Circuit Gate n)
    (hleaf : ∀ ℓ q, ∀ i ∈ leaf ℓ q, isT i.gate = true ∨ isClifford i.gate = true)
    (l : List (Fin n × Fin n)) (lo m : ℕ) (p : Fin n) :
    ∀ i ∈ (tree leaf l lo m p).instrs, isT i.gate = true ∨ isClifford i.gate = true := by
  have hX : ∀ (t : Fin n), ∀ i ∈ oneC Gate.X t, isT i.gate = true ∨ isClifford i.gate = true := by
    intro t i hi
    rw [oneC, List.mem_singleton] at hi
    subst hi
    exact Or.inr rfl
  have hH : ∀ (t : Fin n), ∀ i ∈ oneC Gate.H t, isT i.gate = true ∨ isClifford i.gate = true := by
    intro t i hi
    rw [oneC, List.mem_singleton] at hi
    subst hi
    exact Or.inr rfl
  induction l generalizing lo m p with
  | nil =>
    intro i hi
    simp only [tree] at hi
    split at hi
    · simp [Prog.instrs] at hi
    · simp only [Prog.instrs, List.append_nil] at hi
      exact hleaf _ _ i hi
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    intro i hi
    simp only [tree] at hi
    split at hi
    · exact ih _ _ _ i hi
    · unfold branch at hi
      split at hi
      · simp only [Prog.instrs, List.mem_append, Prog.mem_instrs_append] at hi
        rcases hi with ((h | h) | h) | (h | h | h) | ((h | h) | h) | h
        · exact hX _ _ h
        · exact (and_compute_cost n _).2.2.2 i h
        · exact hX _ _ h
        · exact ih _ _ _ i h
        · exact Or.inr (mem_cnotC_clifford h)
        · exact ih _ _ _ i h
        · exact hH _ _ h
        · have h' : i ∈ (andUncompute _).fix 0 ++ (if (0 : Fin 2) = 1 then oneC Gate.X _ else []) := h
          simp [andUncompute] at h'
        · have h' : i ∈ (andUncompute _).fix 1 ++ (if (1 : Fin 2) = 1 then oneC Gate.X _ else []) := h
          simp only [andUncompute, ite_true, List.mem_append] at h'
          rcases h' with h' | h'
          · exact Or.inr (mem_czC_clifford h')
          · exact hX _ _ h'
        · simp at h
      · simp [Prog.instrs] at hi

lemma tree_zero (leaf : ℕ → Fin n → Circuit Gate n) (l : List (Fin n × Fin n)) (lo : ℕ) (p : Fin n) :
    tree leaf l lo 0 p = [] := by
  induction l generalizing lo p with
  | nil => simp [tree]
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    simp [tree, ih]

end

end QCertBench.QROM
