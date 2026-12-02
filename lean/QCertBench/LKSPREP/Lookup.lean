import QCertBench.LKSPREP.LookupBasic

/-!
# LKSPREP: the lookups of Fig. 1c and Fig. 1d

`half_spec`: `Select` then `swapCopy` (half of Fig. 1d) on a unit vector. `dirty_lookup` composes two
halves (Eq. (8)). `garbage_lookup` is Fig. 1c, `lookup_cost` the counts of Table 2.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix

noncomputable section

variable {n : ℕ}

lemma numQ_mul_ge (N k : ℕ) : N ≤ numQ N k * 2 ^ k := by
  have hd : 0 < 2 ^ k := by positivity
  have h1 := Nat.div_add_mod (N + 2 ^ k - 1) (2 ^ k)
  have h2 := Nat.mod_lt (N + 2 ^ k - 1) hd
  simp only [numQ]
  rw [mul_comm]
  omega

lemma numQ_pos {N k : ℕ} (hN : 1 ≤ N) : 1 ≤ numQ N k := by
  have hd : 0 < 2 ^ k := by positivity
  simp only [numQ]
  rw [Nat.le_div_iff_mul_le hd]
  omega

namespace LookupWires

variable {N k b : ℕ} (W : LookupWires n N k b)

lemma inRange_sel {φ : State n} (hr : W.InRange φ) : W.sel.InRange (numQ N k) φ := by
  intro z hz
  apply hr
  have := numQ_mul_ge N k
  have h2 : numQ N k * 2 ^ k ≤ W.sel.val z * 2 ^ k := Nat.mul_le_mul_right _ hz
  simp only [idx]
  omega

/-- The `Select` of the lookups. -/
abbrev sel' (a : ℕ → Qubits b) : Prog n :=
  selectProg W.sel.ctrl W.sel.levels W.sel.sys (numQ N k) (selWord a k)

lemma sel'_eq (a : ℕ → Qubits b) : W.sel' a = unary W.sel (numQ N k) (W.sel.xorLeaf (selWord a k)) :=
  rfl

/-- The word that `Select` writes for the label `z`. -/
abbrev selA (a : ℕ → Qubits b) (z : Qubits n) : Qubits (2 ^ k * b) :=
  selWord a k (W.sel.val z)

/-! ## Wires that the steps leave alone -/

lemma xorOut_sel_off (u : Qubits b) (z : Qubits n) :
    (W.xorOut u z) W.sel.ctrl = z W.sel.ctrl :=
  W.xorOut_off _ _ fun j => W.out_ctrl j

lemma val_xorOut (u : Qubits b) (z : Qubits n) : W.sel.val (W.xorOut u z) = W.sel.val z :=
  val_congr W.sel fun j => W.xorOut_off _ _ fun l => W.out_idx l j

lemma anc_xorOut (u : Qubits b) (z : Qubits n) (j) : (W.xorOut u z) (W.sel.anc j) = z (W.sel.anc j) :=
  W.xorOut_off _ _ fun l => W.out_anc l j

lemma rb_xorOut (u : Qubits b) (z : Qubits n) (j) : (W.xorOut u z) (W.rb j) = z (W.rb j) :=
  W.xorOut_off _ _ fun l h => W.rb_out j l h.symm

lemma idx_xorOut (u : Qubits b) (z : Qubits n) : W.idx (W.xorOut u z) = W.idx z := by
  simp only [idx, val_xorOut, rb_xorOut]

lemma rb_xorOn (u : Qubits (2 ^ k * b)) (z : Qubits n) (j) : (W.sel.xorOn u z) (W.rb j) = z (W.rb j) :=
  xorOn_off W.sel u z fun i h => W.rb_sys j i h.symm

lemma ctrl_xorOn (u : Qubits (2 ^ k * b)) (z : Qubits n) : (W.sel.xorOn u z) W.sel.ctrl = z W.sel.ctrl :=
  xorOn_off W.sel u z fun i h => W.sel.ctrl_sys i h.symm

lemma anc_xorOn (u : Qubits (2 ^ k * b)) (z : Qubits n) (j) :
    (W.sel.xorOn u z) (W.sel.anc j) = z (W.sel.anc j) :=
  xorOn_off W.sel u z fun i h => W.sel.anc_sys j i h.symm

lemma idx_xorOn (u : Qubits (2 ^ k * b)) (z : Qubits n) : W.idx (W.sel.xorOn u z) = W.idx z := by
  simp only [idx, xorOn_val, rb_xorOn]

lemma xorOn_xorOut (u : Qubits (2 ^ k * b)) (v : Qubits b) (z : Qubits n) :
    W.sel.xorOn u (W.xorOut v z) = W.xorOut v (W.sel.xorOn u z) := by
  funext t
  by_cases ho : ∃ l, W.out l = t
  · obtain ⟨l, rfl⟩ := ho
    rw [xorOn_off W.sel _ _ fun i h => W.out_sys l i h.symm, xorOut_out, xorOut_out,
      xorOn_off W.sel _ _ fun i h => W.out_sys l i h.symm]
  · have ho' : ∀ l, W.out l ≠ t := fun l h => ho ⟨l, h⟩
    rw [xorOut_off W _ _ ho']
    by_cases hs : ∃ i, W.sel.sys i = t
    · obtain ⟨i, rfl⟩ := hs
      rw [xorOn_sys, xorOn_sys, xorOut_off W _ _ ho']
    · have hs' : ∀ i, W.sel.sys i ≠ t := fun i h => hs ⟨i, h⟩
      rw [xorOn_off W.sel _ _ hs', xorOn_off W.sel _ _ hs', xorOut_off W _ _ ho']

lemma rv_xorOn (u : Qubits (2 ^ k * b)) (z : Qubits n) : W.rv (W.sel.xorOn u z) = W.rv z :=
  W.rv_congr fun j => W.rb_xorOn u z j

/-- `Select` adds `a_x` to register `r`. -/
lemma regR_xorOn (a : ℕ → Qubits b) (z : Qubits n) :
    W.regR (W.sel.xorOn (W.selA a z) z) = W.regR z + a (W.idx z) := by
  funext j
  simp only [regR, rv_xorOn, Pi.add_apply]
  rw [reg_eq, xorOn_sys]
  congr 1
  simp only [selA, selWord, Equiv.symm_apply_apply, idx, rv_val]

lemma selA_xorOut (a : ℕ → Qubits b) (u : Qubits b) (z : Qubits n) :
    W.selA a (W.xorOut u z) = W.selA a z := by
  simp only [selA, val_xorOut]

lemma selA_xorOn (a : ℕ → Qubits b) (u : Qubits (2 ^ k * b)) (z : Qubits n) :
    W.selA a (W.sel.xorOn u z) = W.selA a z := by
  simp only [selA, xorOn_val]

/-! ## `Select` -/

lemma select_output (a : ℕ → Qubits b) {φ : State n} (hn : ‖φ‖ = 1)
    (hanc : W.sel.AncillasZero φ) (hr : W.InRange φ) (bs : List (Fin 2))
    (hbs : bs.length = (W.sel' a).measCount) :
    (W.sel' a).prob bs φ = (1 / 2) ^ (numQ N k - 1) ∧
      (∀ z, (W.sel' a).output bs φ z =
        if z W.sel.ctrl = 1 then φ (W.sel.xorOn (W.selA a z) z) else φ z) ∧
      W.sel.AncillasZero ((W.sel' a).output bs φ) :=
  xor_output W.sel (selWord a k) hn hanc (W.inRange_sel hr) bs hbs

/-- The label map of `Select` on the control-on labels. -/
def selσ (a : ℕ → Qubits b) (z : Qubits n) : Qubits n :=
  if z W.sel.ctrl = 1 then W.sel.xorOn (W.selA a z) z else z

lemma selσ_selσ (a : ℕ → Qubits b) (z : Qubits n) : W.selσ a (W.selσ a z) = z := by
  by_cases hc : z W.sel.ctrl = 1
  · simp only [selσ, hc, ite_true, ctrl_xorOn, selA_xorOn]
    exact xorOn_xorOn W.sel _ z
  · simp only [selσ, hc, ite_false]

/-! ## Half of Fig. 1d: `Select`, then the middle block -/

/-- The amplitudes after `Select` and the middle block. -/
def halfAmp (a : ℕ → Qubits b) (f : Qubits n → ℂ) (z : Qubits n) : ℂ :=
  f (W.selσ a (W.xorOut (W.regR z) z))

lemma half_spec (a : ℕ → Qubits b) {φ : State n} (hn : ‖φ‖ = 1)
    (hanc : W.sel.AncillasZero φ) (hr : W.InRange φ) (bs : List (Fin 2))
    (hbs : bs.length = (W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).measCount) :
    (W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).prob bs φ = (1 / 2) ^ (numQ N k - 1) ∧
      (∀ z, (W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).output bs φ z = W.halfAmp a (fun y => φ y) z) ∧
      ‖(W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).output bs φ‖ = 1 ∧
      W.sel.AncillasZero ((W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).output bs φ) ∧
      W.InRange ((W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).output bs φ) := by
  have hbs' : bs.length = (W.sel' a).measCount := by
    rw [hbs, Prog.measCount_append]
    simp [Prog.measCount]
  obtain ⟨h1, h2, h3⟩ := W.select_output a hn hanc hr bs hbs'
  have hb : bs ++ [] = bs := List.append_nil bs
  have hout : (W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).output bs φ =
      act (gateOp (swapCopy W.sel.sys W.rb W.out)) ((W.sel' a).output bs φ) := by
    conv_lhs => rw [← hb]
    rw [Prog.output_append _ _ _ _ hbs']
    rfl
  have hprob : (W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).prob bs φ =
      (W.sel' a).prob bs φ := by
    rw [← hb, Prog.prob_append _ _ _ _ hbs']
    simp [Prog.prob]
  -- the output of `Select` as a permutation
  have hsel : ∀ z, (W.sel' a).output bs φ z = φ (W.selσ a z) := fun z => by
    rw [h2 z]
    simp only [selσ]
    split_ifs <;> rfl
  have hamp : ∀ z, (W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)]).output bs φ z =
      W.halfAmp a (fun y => φ y) z := fun z => by
    rw [hout, act_swapCopy, hsel]
    rfl
  refine ⟨hprob.trans h1, hamp, ?_, ?_, ?_⟩
  · rw [hout, norm_of_perm (σ := fun y => W.xorOut (W.regR y) y)
      (fun y => by simp only [regR_xorOut, xorOut_self]) (W.act_swapCopy _),
      norm_of_perm (W.selσ_selσ a) hsel, hn]
  · intro j z hz
    rw [hamp]
    apply hanc j
    simp only [selσ]
    split_ifs
    · rwa [anc_xorOn, anc_xorOut]
    · rwa [anc_xorOut]
  · intro z hz
    rw [hamp]
    apply hr
    simp only [selσ]
    split_ifs
    · rwa [idx_xorOn, idx_xorOut]
    · rwa [idx_xorOut]

lemma ctrl_selσ (a : ℕ → Qubits b) (z : Qubits n) : (W.selσ a z) W.sel.ctrl = z W.sel.ctrl := by
  simp only [selσ]
  split_ifs
  · exact W.ctrl_xorOn _ _
  · rfl

/-- Two halves: the amplitudes of Fig. 1d (Eq. (8)). -/
lemma halfAmp_halfAmp (a : ℕ → Qubits b) (φ : State n) (z : Qubits n) :
    W.halfAmp a (fun y => W.halfAmp a (fun y' => φ y') y) z =
      if z W.sel.ctrl = 1 then φ (W.xorOut (a (W.idx z)) z) else φ z := by
  simp only [halfAmp]
  by_cases hc : z W.sel.ctrl = 1
  · have hc' : (W.xorOut (W.regR z) z) W.sel.ctrl = 1 := by rw [xorOut_sel_off, hc]
    simp only [hc, ite_true]
    -- the label after the first half, seen from the second
    set w := W.sel.xorOn (W.selA a (W.xorOut (W.regR z) z)) (W.xorOut (W.regR z) z) with hw
    have hsw : W.selσ a (W.xorOut (W.regR z) z) = w := by simp only [selσ, hc', ite_true]; exact hw.symm
    rw [hsw]
    have hRw : W.regR w = W.regR z + a (W.idx z) := by
      rw [hw, regR_xorOn, regR_xorOut, idx_xorOut]
    have hcw : (W.xorOut (W.regR w) w) W.sel.ctrl = 1 := by
      rw [xorOut_sel_off, hw, ctrl_xorOn, xorOut_sel_off, hc]
    simp only [selσ, hcw, ite_true]
    rw [hRw, selA_xorOut, hw, selA_xorOn, selA_xorOut, ← xorOn_xorOut, xorOn_xorOn, xorOut_xorOut]
    have e : W.regR z + (W.regR z + a (W.idx z)) = a (W.idx z) := by
      funext j
      simp only [Pi.add_apply]
      rw [← add_assoc, QROM.bit_add_self, zero_add]
    rw [e]
  · have hc' : (W.xorOut (W.regR z) z) W.sel.ctrl ≠ 1 := by rw [xorOut_sel_off]; exact hc
    simp only [hc, ite_false, selσ, hc']
    have hcw : (W.xorOut (W.regR (W.xorOut (W.regR z) z)) (W.xorOut (W.regR z) z)) W.sel.ctrl ≠ 1 := by
      rw [xorOut_sel_off, xorOut_sel_off]; exact hc
    simp only [hcw, ite_false, regR_xorOut, xorOut_self, hc]

end LookupWires

/-- **`DirtyLookup`** (Fig. 1d, Eq. (8)). -/
theorem dirty_lookup : DirtyLookup := by
  intro n N k b W a φ hn hanc hr bs hbs
  set H : Prog n := W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)] with hH
  have hprog : W.dirtyProg a = H ++ H := by
    simp only [LookupWires.dirtyProg, dirtyLookupProg, hH, LookupWires.sel', List.append_assoc,
      List.cons_append, List.nil_append]
  rw [hprog] at hbs ⊢
  rw [Prog.measCount_append] at hbs
  obtain ⟨b1, b2, rfl, hb1, hb2⟩ := split_pattern bs hbs
  obtain ⟨p1, o1, n1, a1, r1⟩ := W.half_spec a hn hanc hr b1 hb1
  obtain ⟨p2, o2, -, a2, -⟩ := W.half_spec a n1 a1 r1 b2 hb2
  refine ⟨?_, fun z => ?_, ?_⟩
  · rw [Prog.prob_append _ _ _ _ hb1, p1, p2, ← pow_add]
    congr 1
    omega
  · rw [Prog.output_append _ _ _ _ hb1, o2, ← W.halfAmp_halfAmp a φ z]
    simp only [LookupWires.halfAmp, o1]
  · rw [Prog.output_append _ _ _ _ hb1]
    exact a2

namespace LookupWires

variable {N k b : ℕ} (W : LookupWires n N k b)

lemma clearRegs_reg (z : Qubits n) (i : Fin (2 ^ k)) (j : Fin b) : W.clearRegs z (W.reg i j) = 0 := by
  rw [clearRegs, reg_eq, xorOn_sys, QROM.bit_add_self]

lemma clearRegs_off (z : Qubits n) {t : Fin n} (ht : ∀ i, W.sel.sys i ≠ t) : W.clearRegs z t = z t :=
  xorOn_off W.sel _ _ ht

lemma sys_of_reg {t : Fin n} (h : ∀ i j, W.reg i j ≠ t) : ∀ i, W.sel.sys i ≠ t := fun i h' =>
  h _ _ (by rw [← W.sys_reg i, h'])

lemma xorOn_reg (u : Qubits (2 ^ k * b)) (z : Qubits n) (i : Fin (2 ^ k)) (j : Fin b) :
    W.sel.xorOn u z (W.reg i j) = z (W.reg i j) + u (finProdFinEquiv (i, j)) := by
  rw [reg_eq, xorOn_sys]

lemma idx_div (z : Qubits n) : W.idx z / 2 ^ k = W.sel.val z := by
  have h := CIRCUIT.toNat_lt fun j => z (W.rb j)
  have hd : 0 < 2 ^ k := by positivity
  simp only [idx]
  rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hd,
    Nat.div_eq_of_lt h, add_zero]

lemma idx_mod (z : Qubits n) : W.idx z % 2 ^ k = toNat fun j => z (W.rb j) := by
  have h := CIRCUIT.toNat_lt fun j => z (W.rb j)
  simp only [idx]
  rw [Nat.mul_add_mod_of_lt h]

lemma idx_wire_ne_reg (j : Fin (Nat.clog 2 (numQ N k))) (i : Fin (2 ^ k)) (j' : Fin b) :
    W.reg i j' ≠ W.sel.idx j := fun h => W.sel.idx_sys j _ (by rw [← reg_eq]; exact h.symm)

lemma ctrl_ne_reg (i : Fin (2 ^ k)) (j' : Fin b) : W.reg i j' ≠ W.sel.ctrl := fun h =>
  W.sel.ctrl_sys _ (by rw [← reg_eq]; exact h.symm)

end LookupWires

/-- **`GarbageLookup`** (Fig. 1c, Eq. (5)). -/
theorem garbage_lookup : GarbageLookup := by
  intro n N k b W a
  refine ⟨fun x i => a (x / 2 ^ k * 2 ^ k + netPos k (x % 2 ^ k) i), fun x => ?_, ?_⟩
  · show a (x / 2 ^ k * 2 ^ k + netPos k (x % 2 ^ k) 0) = a x
    rw [netPos_zero k _ (Nat.mod_lt _ (by positivity)), Nat.div_add_mod']
  intro φ hn hanc hc hr hz bs hbs
  have hgp : W.garbageProg a = W.sel' a ++ [Step.gates (swapNet k W.rb W.reg)] := rfl
  rw [hgp] at hbs ⊢
  have hbs' : bs.length = (W.sel' a).measCount := by
    rw [hbs, Prog.measCount_append]
    simp [Prog.measCount]
  obtain ⟨h1, h2, h3⟩ := W.select_output a hn hanc hr bs hbs'
  have hb : bs ++ [] = bs := List.append_nil bs
  have hout : (W.sel' a ++ [Step.gates (swapNet k W.rb W.reg)]).output bs φ =
      act (gateOp (swapNet k W.rb W.reg)) ((W.sel' a).output bs φ) := by
    conv_lhs => rw [← hb]
    rw [Prog.output_append _ _ _ _ hbs']
    rfl
  set φ1 := (W.sel' a).output bs φ with hφ1
  -- the support of `φ1`
  have hsupp : ∀ y, φ1 y ≠ 0 → ∀ i j, y (W.reg i j) = W.selA a y (finProdFinEquiv (i, j)) := by
    intro y hy i j
    rw [h2] at hy
    by_cases hcy : y W.sel.ctrl = 1
    · rw [if_pos hcy] at hy
      by_contra hne
      apply hy
      apply hz
      refine ⟨i, j, ?_⟩
      rw [LookupWires.xorOn_reg]
      intro h0
      apply hne
      have := congrArg (· + W.selA a y (finProdFinEquiv (i, j))) h0
      simpa [add_assoc, QROM.bit_add_self] using this
    · rw [if_neg hcy] at hy
      exact absurd (hc y hcy) hy
  -- the output amplitudes
  have hout_z : ∀ z, act (gateOp (swapNet k W.rb W.reg)) φ1 z =
      if ∀ i j, z (W.reg i j) = a (W.idx z / 2 ^ k * 2 ^ k + netPos k (W.idx z % 2 ^ k) i) j
      then φ (W.clearRegs z) else 0 := by
    intro z
    set y0 := W.sel.xorOn (W.selA a z) (W.clearRegs z) with hy0
    have hoff0 : ∀ t, (∀ i j, W.reg i j ≠ t) → y0 t = z t := fun t ht => by
      rw [hy0, xorOn_off W.sel _ _ (W.sys_of_reg ht), W.clearRegs_off _ (W.sys_of_reg ht)]
    have hval0 : W.sel.val y0 = W.sel.val z :=
      val_congr W.sel fun j => hoff0 _ fun i j' => W.idx_wire_ne_reg j i j'
    have hrv0 : W.rv y0 = W.rv z := W.rv_congr fun j => hoff0 _ fun i j' h => W.rb_reg j i j' h.symm
    have hreg0 : ∀ i j, y0 (W.reg i j) = W.selA a z (finProdFinEquiv (i, j)) := fun i j => by
      rw [hy0, LookupWires.xorOn_reg, W.clearRegs_reg, zero_add]
    have hreg : ∀ i j, W.swapLab y0 (W.reg i j) =
        a (W.idx z / 2 ^ k * 2 ^ k + netPos k (W.idx z % 2 ^ k) i) j := fun i j => by
      rw [W.swapLab_reg, hreg0, hrv0]
      simp only [LookupWires.selA, selWord, Equiv.symm_apply_apply]
      rw [W.idx_div, W.idx_mod, W.rv_val]
    have key : W.swapLab y0 = z ↔
        ∀ i j, z (W.reg i j) = a (W.idx z / 2 ^ k * 2 ^ k + netPos k (W.idx z % 2 ^ k) i) j := by
      constructor
      · intro h i j
        rw [← hreg i j, h]
      · intro h
        refine W.label_ext (fun i j => by rw [hreg, h]) (fun t ht => ?_)
        rw [W.swapLab_off _ ht, hoff0 t ht]
    rw [act_eq_sum_ket, Finset.sum_eq_single y0]
    · rw [W.act_swap, ket_apply]
      by_cases hcond : ∀ i j, z (W.reg i j) =
          a (W.idx z / 2 ^ k * 2 ^ k + netPos k (W.idx z % 2 ^ k) i) j
      · rw [if_pos (key.2 hcond).symm, if_pos hcond, one_mul, hφ1, h2]
        have hcz : y0 W.sel.ctrl = z W.sel.ctrl := hoff0 _ fun i j => W.ctrl_ne_reg i j
        by_cases hcz1 : z W.sel.ctrl = 1
        · rw [if_pos (hcz.trans hcz1)]
          rw [show W.selA a y0 = W.selA a z by simp only [LookupWires.selA, hval0], hy0,
            xorOn_xorOn]
        · rw [if_neg (by rw [hcz]; exact hcz1), hc _ (by rw [hcz]; exact hcz1)]
          refine (hc _ ?_).symm
          rw [W.clearRegs_off _ fun i h => W.sel.ctrl_sys i h.symm]
          exact hcz1
      · rw [if_neg fun h => hcond (key.1 h.symm), if_neg hcond, zero_mul]
    · intro y _ hy
      rw [W.act_swap, ket_apply]
      by_cases hφy : φ1 y = 0
      · rw [hφy, mul_zero]
      · rw [if_neg, zero_mul]
        intro hzy
        apply hy
        have hregy := hsupp y hφy
        have hoffy : ∀ t, (∀ i j, W.reg i j ≠ t) → y t = z t := fun t ht => by
          rw [hzy, W.swapLab_off _ ht]
        have hvaly : W.sel.val y = W.sel.val z :=
          val_congr W.sel fun j => hoffy _ fun i j' => W.idx_wire_ne_reg j i j'
        refine W.label_ext (fun i j => ?_) (fun t ht => by rw [hoffy t ht, hoff0 t ht])
        rw [hregy, hreg0, LookupWires.selA, LookupWires.selA, hvaly]
    · simp
  refine ⟨?_, fun z => ?_, ?_⟩
  · rw [← hb, Prog.prob_append _ _ _ _ hbs', h1]
    simp [Prog.prob]
  · rw [hout, hout_z]
  · intro j z hzj
    rw [hout, hout_z]
    split_ifs
    · apply hanc j
      rwa [W.clearRegs_off _ fun i h => W.sel.anc_sys j i h.symm]
    · rfl

lemma tCount_copy {k b : ℕ} (sys : Fin (2 ^ k * b) → Fin n) (out : Fin b → Fin n) :
    tCount ((List.finRange b).flatMap fun j => cnotC (regOf sys (reg0 k) j) (out j)) = 0 := by
  rw [tCount_flatMap]
  simp [tCount_cnotC]

lemma tCount_swapCopy {k b : ℕ} (sys : Fin (2 ^ k * b) → Fin n) (rb : Fin k → Fin n)
    (out : Fin b → Fin n) : tCount (swapCopy sys rb out) = 14 * b * (2 ^ k - 1) := by
  rw [swapCopy, MBU.tCount_append, MBU.tCount_append, tCount_copy, tCount_inverse, tCount_swapNet]
  ring

lemma mem_swapCopy_TC {k b : ℕ} (sys : Fin (2 ^ k * b) → Fin n) (rb : Fin k → Fin n)
    (out : Fin b → Fin n) (i : Instr Gate n) (hi : i ∈ swapCopy sys rb out) :
    isT i.gate = true ∨ isClifford i.gate = true := by
  simp only [swapCopy, List.mem_append] at hi
  rcases hi with (h | h) | h
  · exact isHCT_TC _ (mem_swapNet_HCT k rb _ i h)
  · obtain ⟨j, _, h⟩ := List.mem_flatMap.1 h
    exact Or.inr (mem_cnotC_clifford h)
  · exact isHCT_TC _ (mem_inverse_HCT (mem_swapNet_HCT k rb _) i h)

lemma prog_gates_tCount (C : Circuit Gate n) : Prog.tCount [.gates C] [] = tCount C := by
  simp [Prog.tCount]

/-- **`LookupCost`** (Table 2). -/
theorem lookup_cost : LookupCost := by
  intro n N k b W a hN
  have hL := numQ_pos (k := k) hN
  obtain ⟨hm, hT, hI⟩ := qrom_cost n (numQ N k) (2 ^ k * b) W.sel (selWord a k) hL
  have hgp : W.garbageProg a = W.sel' a ++ [Step.gates (swapNet k W.rb W.reg)] := rfl
  set H : Prog n := W.sel' a ++ [Step.gates (swapCopy W.sel.sys W.rb W.out)] with hH
  have hdp : W.dirtyProg a = H ++ H := by
    simp only [LookupWires.dirtyProg, dirtyLookupProg, hH, LookupWires.sel', List.append_assoc,
      List.cons_append, List.nil_append]
  have hmS : (W.sel' a).measCount = numQ N k - 1 := hm
  have hmH : H.measCount = numQ N k - 1 := by
    rw [hH, Prog.measCount_append, hmS]
    simp [Prog.measCount]
  have hbound1 : b * (2 ^ k - 1) ≤ b * 2 ^ k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  refine ⟨?_, ?_, fun bs hbs => ?_, fun bs hbs => ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hgp, Prog.measCount_append, hmS]
    simp [Prog.measCount]
  · rw [hdp, Prog.measCount_append, hmH]
    ring
  · have hbs' : bs.length = (W.sel' a).measCount := by
      rw [hgp, Prog.measCount_append] at hbs
      simpa [Prog.measCount] using hbs
    rw [hgp, ← List.append_nil bs, Prog.tCount_append _ _ _ _ hbs', prog_gates_tCount,
      tCount_swapNet]
    have : (W.sel' a).tCount bs + 4 = 4 * numQ N k := hT bs hbs'
    simp only [LookupWires.sel'] at this ⊢
    omega
  · rw [hdp, Prog.measCount_append] at hbs
    obtain ⟨b1, b2, rfl, hb1, hb2⟩ := split_pattern bs hbs
    rw [hdp, Prog.tCount_append _ _ _ _ hb1]
    have hT' : ∀ c : List (Fin 2), c.length = H.measCount → H.tCount c =
        4 * (numQ N k - 1) + 14 * b * (2 ^ k - 1) := by
      intro c hc
      have hc' : c.length = (W.sel' a).measCount := by rw [hc, hmH, hmS]
      rw [hH, ← List.append_nil c, Prog.tCount_append _ _ _ _ hc', prog_gates_tCount,
        tCount_swapCopy]
      have : (W.sel' a).tCount c + 4 = 4 * numQ N k := hT c hc'
      simp only [LookupWires.sel'] at this ⊢
      omega
    rw [hT' b1 hb1, hT' b2 hb2]
    ring
  · simp only [mul_assoc]
    omega
  · simp only [mul_assoc]
    omega
  · rw [hgp, Prog.mem_instrs_append] at hi
    rcases hi with hi | hi
    · exact hI i hi
    · simp only [Prog.instrs, List.append_nil] at hi
      exact isHCT_TC _ (mem_swapNet_HCT k W.rb W.reg i hi)
  · rw [hdp, Prog.mem_instrs_append] at hi
    have hH' : ∀ i ∈ H.instrs, isT i.gate = true ∨ isClifford i.gate = true := by
      intro i hi
      rw [hH, Prog.mem_instrs_append] at hi
      rcases hi with hi | hi
      · exact hI i hi
      · simp only [Prog.instrs, List.append_nil] at hi
        exact mem_swapCopy_TC _ _ _ i hi
    rcases hi with hi | hi <;> exact hH' i hi

end

end QCertBench.LKSPREP
