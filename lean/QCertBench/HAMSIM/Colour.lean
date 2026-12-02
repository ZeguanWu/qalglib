import QCertBench.HAMSIM.Statement

/-!
# HAMSIM: deterministic coin tossing (BACS, proof of Lemma 2)

BACS's scheme for the index `ν`, on natural numbers. A chain of values `x_0, x_1, …` is replaced by
the chain of the values `(bit, position)` of the first position where `x_l` and `x_{l+1}` differ; the
last value uses position `0` ("we simply take `x_l^{(1)}` to be the first bit …, and the binary
representation of `0`"). Bit positions are counted from the least significant bit, and the pair
`(bit, position)` is stored as `2·position + bit`; BACS's labels are the same pairs in another
encoding (`ITEM.md`, R8).

* `ctList` keeps neighbouring values different (`ctList_adjNe`) and maps values `< k` to values
  `< 2⌈log₂ k⌉ = phi k` (`ctList_bound`);
* a value of `ctList` depends only on the value at its position and the next one
  (`take_ctList`), so a chain and its extension by one element at the front agree after
  `z` rounds on the head as long as they agree on `z + 1` places (`nuOf_ne`);
* BACS's `z_n` is `zn n`, the number of iterations of `k ↦ 2⌈log₂ k⌉` that lead from `2ⁿ` to at most
  `6`, and `zn n ≤ log* n + 3` (`zn_le`).
-/

namespace QCertBench.HAMSIM

noncomputable section

/-! ## One round -/

theorem exists_testBit_ne {a b : ℕ} (h : a ≠ b) : ∃ i, a.testBit i ≠ b.testBit i := by
  by_contra hc
  push Not at hc
  exact h (Nat.eq_of_testBit_eq hc)

/-- The first (lowest) position where `a` and `b` differ. -/
def diffPos (a b : ℕ) : ℕ :=
  sInf {i | a.testBit i ≠ b.testBit i}

theorem testBit_diffPos {a b : ℕ} (h : a ≠ b) :
    a.testBit (diffPos a b) ≠ b.testBit (diffPos a b) :=
  Nat.sInf_mem (s := {i | a.testBit i ≠ b.testBit i}) (exists_testBit_ne h)

/-- The value `(bit of a, position)` for neighbours `a, b`. -/
def ctStep (a b : ℕ) : ℕ :=
  2 * diffPos a b + (a.testBit (diffPos a b)).toNat

/-- The value at the end of a chain: `(first bit, position 0)`. -/
def ctEnd (a : ℕ) : ℕ :=
  (a.testBit 0).toNat

/-- One round of the scheme on a chain. -/
def ctList : List ℕ → List ℕ
  | [] => []
  | [a] => [ctEnd a]
  | a :: b :: l => ctStep a b :: ctList (b :: l)

/-- Neighbouring values differ. -/
def AdjNe : List ℕ → Prop
  | a :: b :: l => a ≠ b ∧ AdjNe (b :: l)
  | _ => True

theorem toNat_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem ctStep_ne_ctStep {a b c : ℕ} (hab : a ≠ b) : ctStep a b ≠ ctStep b c := by
  intro h
  have ha := toNat_lt_two (a.testBit (diffPos a b))
  have hb := toNat_lt_two (b.testBit (diffPos b c))
  have hpos : diffPos a b = diffPos b c := by
    unfold ctStep at h; omega
  have hbit : (a.testBit (diffPos a b)).toNat = (b.testBit (diffPos b c)).toNat := by
    unfold ctStep at h; omega
  rw [← hpos] at hbit
  have := testBit_diffPos hab
  apply this
  revert hbit
  cases a.testBit (diffPos a b) <;> cases b.testBit (diffPos a b) <;> simp

theorem ctStep_ne_ctEnd {a b : ℕ} (hab : a ≠ b) : ctStep a b ≠ ctEnd b := by
  intro h
  have ha := toNat_lt_two (a.testBit (diffPos a b))
  have hb := toNat_lt_two (b.testBit 0)
  have hpos : diffPos a b = 0 := by
    unfold ctStep ctEnd at h; omega
  have key : (a.testBit (diffPos a b)).toNat = (b.testBit 0).toNat := by
    unfold ctStep ctEnd at h; omega
  have := testBit_diffPos hab
  rw [hpos] at this key
  apply this
  revert key
  cases a.testBit 0 <;> cases b.testBit 0 <;> simp

theorem ctList_adjNe : ∀ l : List ℕ, AdjNe l → AdjNe (ctList l)
  | [], _ => trivial
  | [_], _ => trivial
  | [a, b], h => by
    exact ⟨ctStep_ne_ctEnd h.1, trivial⟩
  | a :: b :: c :: l, h => by
    refine ⟨ctStep_ne_ctStep h.1, ?_⟩
    exact ctList_adjNe (b :: c :: l) h.2

theorem length_ctList : ∀ l : List ℕ, (ctList l).length = l.length
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp [ctList, length_ctList (b :: l)]

/-- `2⌈log₂ k⌉`. -/
def phi (k : ℕ) : ℕ :=
  2 * Nat.clog 2 k

theorem diffPos_lt {a b k : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    diffPos a b < Nat.clog 2 k := by
  by_contra hc
  push Not at hc
  have hk : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have hpow : 2 ^ Nat.clog 2 k ≤ 2 ^ diffPos a b := Nat.pow_le_pow_right (by norm_num) hc
  have h1 : a.testBit (diffPos a b) = false := Nat.testBit_lt_two_pow (by omega)
  have h2 : b.testBit (diffPos a b) = false := Nat.testBit_lt_two_pow (by omega)
  exact testBit_diffPos hab (h1.trans h2.symm)

theorem ctStep_lt {a b k : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) : ctStep a b < phi k := by
  have h := diffPos_lt ha hb hab
  have hb' := toNat_lt_two (a.testBit (diffPos a b))
  unfold ctStep phi
  omega

theorem clog_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) : 1 ≤ Nat.clog 2 k :=
  Nat.clog_pos (by norm_num) hk

theorem ctEnd_lt {a k : ℕ} (hk : 2 ≤ k) : ctEnd a < phi k := by
  have h := clog_pos_of_two_le hk
  have hb' := toNat_lt_two (a.testBit 0)
  unfold ctEnd phi
  omega

/-- All values below `k`. -/
def AllLt (k : ℕ) (l : List ℕ) : Prop :=
  ∀ a ∈ l, a < k

theorem ctList_bound {k : ℕ} (hk : 2 ≤ k) :
    ∀ l : List ℕ, AdjNe l → AllLt k l → AllLt (phi k) (ctList l)
  | [], _, _ => by simp [AllLt, ctList]
  | [a], _, _ => by
    intro x hx
    simp only [ctList, List.mem_singleton] at hx
    rw [hx]
    exact ctEnd_lt hk
  | a :: b :: l, h, hlt => by
    intro x hx
    simp only [ctList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ctStep_lt (hlt a (by simp)) (hlt b (by simp)) h.1
    · exact ctList_bound hk (b :: l) h.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) x hx

/-! ## Agreement of chains -/

theorem take_ctList : ∀ (n : ℕ) (A B : List ℕ), A.take (n + 1) = B.take (n + 1) →
    (ctList A).take n = (ctList B).take n
  | 0, _, _, _ => by simp
  | n + 1, [], B, h => by
    have : B = [] := by
      cases B with
      | nil => rfl
      | cons _ _ => simp at h
    rw [this]
  | n + 1, a :: A, [], h => by simp at h
  | n + 1, a :: A, b :: B, h => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases A with
    | nil =>
      have : B = [] := by
        cases B with
        | nil => rfl
        | cons _ _ => simp at h
      rw [this]
    | cons a1 A =>
      cases B with
      | nil => simp at h
      | cons b1 B =>
        simp only [List.take_succ_cons, List.cons.injEq] at h
        obtain ⟨rfl, h'⟩ := h
        simp only [ctList, List.take_succ_cons]
        rw [take_ctList n (a1 :: A) (a1 :: B) (by simp [h'])]

theorem take_iterate_ctList (z : ℕ) : ∀ (n : ℕ) (A B : List ℕ),
    A.take (n + z) = B.take (n + z) → (ctList^[z] A).take n = (ctList^[z] B).take n := by
  induction z with
  | zero => intro n A B h; simpa using h
  | succ z ih =>
    intro n A B h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact take_ctList n _ _ (ih (n + 1) A B (by rw [show n + 1 + z = n + (z + 1) by ring]; exact h))

theorem length_iterate_ctList (z : ℕ) (l : List ℕ) : (ctList^[z] l).length = l.length := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Function.iterate_succ_apply', length_ctList, ih]

/-- The extension by one element at the front stays one element in front. -/
theorem iterate_ctList_cons (z : ℕ) (w : ℕ) (A : List ℕ) (hA : A ≠ []) :
    ∃ w', ctList^[z] (w :: A) = w' :: ctList^[z] A := by
  induction z with
  | zero => exact ⟨w, rfl⟩
  | succ z ih =>
    obtain ⟨w', h⟩ := ih
    rw [Function.iterate_succ_apply', h, Function.iterate_succ_apply']
    have hne : ctList^[z] A ≠ [] := by
      intro h0
      have := length_iterate_ctList z A
      rw [h0] at this
      exact hA (List.length_eq_zero_iff.1 this.symm)
    obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl]
    exact ⟨ctStep w' c, rfl⟩

theorem iterate_ctList_adjNe (z : ℕ) (l : List ℕ) (h : AdjNe l) : AdjNe (ctList^[z] l) := by
  induction z with
  | zero => exact h
  | succ z ih => rw [Function.iterate_succ_apply']; exact ctList_adjNe _ ih

/-- The index `ν` of a chain after `z` rounds: the first value. -/
def nuOf (z : ℕ) (l : List ℕ) : ℕ :=
  (ctList^[z] l).headD 0

theorem headD_eq_of_take_one {A B : List ℕ} (h : A.take 1 = B.take 1) :
    A.headD 0 = B.headD 0 := by
  cases A with
  | nil =>
    cases B with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a A =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h
      simp [h]

/-- **The property of `ν`** (BACS: "`w_0^{(z_n)}` again differs from `x_0^{(z_n)}`"). If `w :: A` is a
chain with neighbouring values different, and `A` agrees with `B` on `z + 1` places, then the indices
of `w :: A` and `B` differ. -/
theorem nuOf_ne {z w : ℕ} {A B : List ℕ} (hA : A ≠ []) (hadj : AdjNe (w :: A))
    (hAB : A.take (1 + z) = B.take (1 + z)) : nuOf z (w :: A) ≠ nuOf z B := by
  obtain ⟨w', h⟩ := iterate_ctList_cons z w A hA
  have hne : ctList^[z] A ≠ [] := by
    intro h0
    have := length_iterate_ctList z A
    rw [h0] at this
    exact hA (List.length_eq_zero_iff.1 this.symm)
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hadj' := iterate_ctList_adjNe z _ hadj
  rw [h, hl] at hadj'
  have hhead := headD_eq_of_take_one (take_iterate_ctList z 1 A B hAB)
  rw [hl] at hhead
  unfold nuOf
  rw [h, ← hhead]
  simpa using hadj'.1

/-- The values after `z` rounds stay below the iterated bound. -/
theorem iterate_ctList_bound {k : ℕ} (hk : 2 ≤ k) {l : List ℕ} (hadj : AdjNe l) (hlt : AllLt k l)
    (z : ℕ) : AllLt (phi^[z] k) (ctList^[z] l) ∧ 2 ≤ phi^[z] k := by
  induction z with
  | zero => exact ⟨hlt, hk⟩
  | succ z ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ctList_bound ih.2 _ (iterate_ctList_adjNe z l hadj) ih.1, ?_⟩
    exact Nat.mul_le_mul_left 2 (clog_pos_of_two_le ih.2)

/-! ## `z_n` and `log* n` -/

theorem phi_lt {k : ℕ} (hk : 7 ≤ k) : phi k < k := by
  set c := Nat.clog 2 k with hc
  have hc1 : 1 ≤ c := clog_pos_of_two_le (by omega)
  have hlt : 2 ^ (c - 1) < k := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  unfold phi
  rw [← hc]
  rcases Nat.lt_or_ge c 4 with h | h
  · omega
  · have h2 : ∀ d, 4 ≤ d → 2 * d ≤ 2 ^ (d - 1) := by
      intro d hd
      induction d, hd using Nat.le_induction with
      | base => norm_num
      | succ d hd ih =>
        have : 2 ^ (d + 1 - 1) = 2 * 2 ^ (d - 1) := by
          rw [show d + 1 - 1 = d - 1 + 1 by omega, pow_succ]; ring
        omega
    have := h2 c h
    omega

theorem exists_iterate_phi_le (k : ℕ) : ∃ z, phi^[z] k ≤ 6 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 7 with h | h
    · exact ⟨0, by simpa using (by omega : k ≤ 6)⟩
    · obtain ⟨z, hz⟩ := ih (phi k) (phi_lt h)
      exact ⟨z + 1, by rwa [Function.iterate_succ_apply]⟩

/-- BACS's `z_n`: "the number of times we must iterate `l ↦ 2⌈log₂ l⌉` (starting at `2ⁿ`) to obtain
`6` or less"; the start is at least `2`, which only matters for `n = 0`. -/
def zn (n : ℕ) : ℕ :=
  sInf {z | phi^[z] (max 2 (2 ^ n)) ≤ 6}

theorem iterate_phi_zn (n : ℕ) : phi^[zn n] (max 2 (2 ^ n)) ≤ 6 :=
  Nat.sInf_mem (s := {z | phi^[z] (max 2 (2 ^ n)) ≤ 6}) (exists_iterate_phi_le _)

theorem phi_mono {a b : ℕ} (h : a ≤ b) : phi a ≤ phi b := by
  unfold phi
  have := Nat.clog_mono_right 2 h
  omega

theorem clog_le_logb {K : ℕ} (hK : 2 ≤ K) : (Nat.clog 2 K : ℝ) ≤ Real.logb 2 K + 1 := by
  have hc := clog_pos_of_two_le hK
  have hlt : 2 ^ (Nat.clog 2 K - 1) < K := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hlt' : ((2 : ℝ) ^ (Nat.clog 2 K - 1)) ≤ (K : ℝ) := by exact_mod_cast hlt.le
  have h1 : ((Nat.clog 2 K - 1 : ℕ) : ℝ) ≤ Real.logb 2 K := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < K)),
      Real.rpow_natCast]
    exact hlt'
  rw [Nat.cast_sub hc] at h1
  push_cast at h1
  linarith

theorem logb_two_le_sub_one {x : ℝ} (hx : 2 ≤ x) : Real.logb 2 x ≤ x - 1 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog20 : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog20]
  have h1 : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [Real.log_div (by linarith) (by norm_num)]; ring
  have h2 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [h1]
  nlinarith

theorem exists_iterate_logb_lt (N : ℕ) : ∀ x : ℝ, x ≤ N → ∃ r, (Real.logb 2)^[r] x < 2 := by
  induction N with
  | zero =>
    intro x hx
    exact ⟨0, by simpa using (by norm_num at hx; linarith : x < 2)⟩
  | succ N ih =>
    intro x hx
    rcases lt_or_ge x 2 with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨r, hr⟩ := ih (Real.logb 2 x) (by
        have := logb_two_le_sub_one h
        push_cast at hx
        linarith)
      exact ⟨r + 1, by rwa [Function.iterate_succ_apply]⟩

theorem logStar_mem (n : ℕ) : (Real.logb 2)^[logStar n] (n : ℝ) < 2 :=
  Nat.sInf_mem (s := {r : ℕ | (Real.logb 2)^[r] (n : ℝ) < 2}) (exists_iterate_logb_lt n _ le_rfl)

/-- For `n ≥ 2`, `log* n ≥ 1`. -/
theorem one_le_logStar {n : ℕ} (hn : 2 ≤ n) : 1 ≤ logStar n := by
  by_contra h
  have h0 : logStar n = 0 := by omega
  have := logStar_mem n
  rw [h0] at this
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Function.iterate_zero, id_eq] at this
  linarith

/-- **BACS: `z_n` is of order `log* n`**: `z_n ≤ log* n + 3`. -/
theorem zn_le (n : ℕ) : zn n ≤ logStar n + 3 := by
  set b : ℕ → ℝ := fun r => (Real.logb 2)^[r] (n : ℝ) with hb
  have hb0 : b 0 = n := rfl
  have hbs : ∀ r, b (r + 1) = Real.logb 2 (b r) := fun r => by
    simp only [hb, Function.iterate_succ_apply']
  set k0 := max 2 (2 ^ n) with hk0
  have hk02 : 2 ≤ k0 := le_max_left _ _
  have hS : ({r : ℕ | b r < 3}).Nonempty :=
    ⟨logStar n, by
      have := logStar_mem n
      simp only [Set.mem_ofPred_eq, hb]
      linarith⟩
  set r0 := sInf {r : ℕ | b r < 3} with hr0
  have hr0mem : b r0 < 3 := Nat.sInf_mem hS
  have hr0le : r0 ≤ logStar n := Nat.sInf_le (by
    have := logStar_mem n
    simp only [Set.mem_ofPred_eq, hb]
    linarith)
  have hbig : ∀ r < r0, 3 ≤ b r := fun r hr => by
    have := Nat.notMem_of_lt_sInf hr
    simpa using this
  have hK2 : ∀ r, 2 ≤ phi^[r] k0 := fun r =>
    (iterate_ctList_bound hk02 (l := []) trivial (by simp [AllLt]) r).2
  have hC : ∀ r, r ≤ r0 → (phi^[r + 1] k0 : ℝ) ≤ 2 * (b r + 3) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hb0]
      have h2 : k0 ≤ 2 ^ (n + 1) := by
        rw [hk0]
        apply max_le
        · calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : Nat.clog 2 k0 ≤ n + 1 := Nat.clog_le_of_le_pow h2
      have h4 : phi k0 ≤ 2 * (n + 1) := by unfold phi; omega
      have h5 : (phi k0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by exact_mod_cast h4
      linarith
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have hbr := hbig r (by omega)
      rw [Function.iterate_succ_apply', hbs]
      set K := phi^[r + 1] k0 with hK
      have hK2' : 2 ≤ K := hK2 (r + 1)
      have hKle : (K : ℝ) ≤ 4 * b r := by linarith
      have hKpos : (0 : ℝ) < K := by
        have : (2 : ℝ) ≤ K := by exact_mod_cast hK2'
        linarith
      have h2 : Real.logb 2 K ≤ Real.logb 2 (4 * b r) :=
        Real.logb_le_logb_of_le (by norm_num) hKpos hKle
      have h3 : Real.logb 2 (4 * b r) = 2 + Real.logb 2 (b r) := by
        rw [Real.logb_mul (by norm_num) (by linarith)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
        simp
      have h4 := clog_le_logb hK2'
      have h5 : (phi K : ℝ) = 2 * (Nat.clog 2 K : ℝ) := by
        unfold phi; push_cast; ring
      rw [h5]
      linarith
  have hfin : phi^[r0 + 3] k0 ≤ 6 := by
    have h1 := hC r0 le_rfl
    have h2 : (phi^[r0 + 1] k0 : ℝ) < 12 := by linarith
    have h3 : phi^[r0 + 1] k0 ≤ 11 := by
      have : phi^[r0 + 1] k0 < 12 := by exact_mod_cast h2
      omega
    have h8 : phi 11 ≤ 8 := by
      have : Nat.clog 2 11 ≤ 4 := Nat.clog_le_of_le_pow (by norm_num)
      unfold phi; omega
    have h6 : phi 8 ≤ 6 := by
      have : Nat.clog 2 8 ≤ 3 := Nat.clog_le_of_le_pow (by norm_num)
      unfold phi; omega
    rw [show r0 + 3 = (r0 + 1) + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (phi_mono ((phi_mono h3).trans h8)).trans h6
  have hz : zn n ≤ r0 + 3 := Nat.sInf_le hfin
  omega

end

end QCertBench.HAMSIM
