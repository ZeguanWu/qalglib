import QCertBench.QROM.Tree

/-!
# QROM: the main theorem

The levels of `IterWires` are `Good`, and `lv` of them is the index (`levels_good`, `lv_levels`). The
X-product leaves meet the leaf hypothesis (`gateOp_xorLeaf`). `statement : Statement`.
-/

namespace QCertBench.QROM

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU Matrix

noncomputable section

variable {n k w : ℕ}

/-! ## The levels of `IterWires` -/

lemma good_ofFn {s : Fin w ↪ Fin n} :
    ∀ {k : ℕ} (g h : Fin k → Fin n), Function.Injective g → Function.Injective h →
      (∀ i j, g i ≠ h j) → (∀ j, OffS s (g j)) → (∀ j, OffS s (h j)) →
      Good s (List.ofFn fun j => (g j, h j)) := by
  intro k
  induction k with
  | zero => intros; simp [Good]
  | succ k ih =>
    intro g h hg hh hgh hog hoh
    rw [List.ofFn_succ]
    have hmem : ∀ x ∈ List.ofFn (fun j : Fin k => (g j.succ, h j.succ)),
        ∃ j : Fin k, x = (g j.succ, h j.succ) := by
      intro x hx
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact ⟨j, rfl⟩
    refine ⟨hgh 0 0, hog 0, hoh 0, fun x hx => ?_, fun x hx => ?_,
      ih _ _ (fun i j hij => Fin.succ_injective _ (hg hij)) (fun i j hij => Fin.succ_injective _ (hh hij))
        (fun i j => hgh _ _) (fun j => hog _) (fun j => hoh _)⟩
    · obtain ⟨j, rfl⟩ := hmem x hx
      exact ⟨fun hij => absurd (hg hij) (Fin.succ_ne_zero j), (hgh 0 j.succ).symm⟩
    · obtain ⟨j, rfl⟩ := hmem x hx
      exact ⟨hgh j.succ 0, fun hij => absurd (hh hij) (Fin.succ_ne_zero j)⟩

lemma mem_levels (W : IterWires n k w) {x : Fin n × Fin n} (hx : x ∈ W.levels) :
    ∃ j, x = (W.idx j, W.anc j) := by
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  exact ⟨j, rfl⟩

lemma levels_good (W : IterWires n k w) : Good W.sysEmb W.levels :=
  good_ofFn _ _ W.idx_inj W.anc_inj W.idx_anc (fun j i => (W.idx_sys j i).symm)
    (fun j i => (W.anc_sys j i).symm)

lemma ctrl_off (W : IterWires n k w) : OffS W.sysEmb W.ctrl := fun i => (W.ctrl_sys i).symm

lemma ctrl_fresh (W : IterWires n k w) : Fresh W.ctrl W.levels := fun x hx => by
  obtain ⟨j, rfl⟩ := mem_levels W hx
  exact ⟨(W.ctrl_idx j).symm, (W.ctrl_anc j).symm⟩

@[simp] lemma levels_length (W : IterWires n k w) : W.levels.length = k := by
  simp [IterWires.levels]

lemma toNat_succ {k : ℕ} (x : Qubits (k + 1)) :
    toNat x = (x 0 : ℕ) * 2 ^ k + toNat fun i : Fin k => x i.succ := by
  simp only [CIRCUIT.toNat]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  omega

lemma lv_ofFn : ∀ {k : ℕ} (g h : Fin k → Fin n) (z : Qubits n),
    lv (List.ofFn fun j => (g j, h j)) z = toNat fun j => z (g j) := by
  intro k
  induction k with
  | zero =>
    intro g h z
    simp [lv, CIRCUIT.toNat]
  | succ k ih =>
    intro g h z
    rw [List.ofFn_succ, toNat_succ]
    simp only [lv, List.length_ofFn]
    rw [ih]

lemma lv_levels (W : IterWires n k w) (z : Qubits n) : lv W.levels z = W.val z :=
  lv_ofFn _ _ z

lemma val_congr (W : IterWires n k w) {z z' : Qubits n} (h : ∀ j, z (W.idx j) = z' (W.idx j)) :
    W.val z = W.val z' := by
  simp only [IterWires.val, h]

lemma val_fill (W : IterWires n k w) (v : Qubits w) (z : Qubits n) :
    W.val (fill W.sysEmb v z) = W.val z :=
  val_congr W fun j => fill_off (fun i => (W.idx_sys j i).symm) v z

lemma isFlag_of_mem (W : IterWires n k w) {x : Fin n × Fin n} (hx : x ∈ W.levels) : W.IsFlag x.2 := by
  obtain ⟨j, rfl⟩ := mem_levels W hx
  exact Or.inr ⟨j, rfl⟩

lemma one_le_of_unit (W : IterWires n k w) {L : ℕ} {φ : State n} (hn : ‖φ‖ = 1)
    (hr : W.InRange L φ) : 1 ≤ L := by
  by_contra hL
  have hL0 : L = 0 := by omega
  subst hL0
  have : φ = 0 := by
    ext z
    exact hr z (Nat.zero_le _)
  rw [this, norm_zero] at hn
  exact zero_ne_one hn

lemma act_selectOp (W : IterWires n k w) (V : ℕ → Op w) (φ : State n) (z : Qubits n) :
    act (selectOp W V) φ z =
      if z W.ctrl = 1 then act (embed W.sysEmb (V (W.val z))) φ z else φ z := by
  rw [act_apply]
  by_cases h : z W.ctrl = 1
  · simp only [selectOp, of_apply, h, ite_true]
    rw [act_apply]
  · simp only [selectOp, of_apply, h, ite_false]
    simp [Matrix.one_apply]

/-! ## The general claim -/

theorem select_correct : SelectCorrect := by
  intro n L w W V leaf hleaf φ hn hanc hr bs hbs
  have hL := one_le_of_unit W hn hr
  have hL2 : L ≤ 2 ^ W.levels.length := by
    rw [levels_length]
    exact Nat.le_pow_clog (by norm_num) L
  have hflag : ∀ x ∈ W.levels, W.IsFlag x.2 := fun x hx => isFlag_of_mem W hx
  have hancl : ∀ x ∈ W.levels, ∀ z, z x.2 ≠ 0 → φ z = 0 := fun x hx z hz => by
    obtain ⟨j, rfl⟩ := mem_levels W hx
    exact hanc j z hz
  obtain ⟨h1, h2, _⟩ := tree_spec (s := W.sysEmb) (V := V) (leaf := leaf) (L := L) (Flag := W.IsFlag)
    hleaf W.levels 0 L W.ctrl (levels_good W) (ctrl_off W) (ctrl_fresh W) (Or.inl rfl) hflag hL hL2
    (by omega) φ hn hancl (fun z _ hz => hr z (by rwa [lv_levels] at hz)) bs hbs
  have hout : (unary W L leaf).output bs φ = act (selectOp W V) φ := by
    ext z
    rw [act_selectOp, unary, h2, lv_levels, zero_add]
  refine ⟨h1, hout, fun j z hz => ?_⟩
  rw [hout, act_selectOp]
  split
  · exact act_embed_zero _ fun v => hanc j _ (by
      rw [fill_off (fun i => (W.anc_sys j i).symm)]
      exact hz)
  · exact hanc j z hz

theorem unary_structure : UnaryStructure := by
  intro n L w W leaf hL
  have hL2 : L ≤ 2 ^ W.levels.length := by
    rw [levels_length]
    exact Nat.le_pow_clog (by norm_num) L
  have hG := levels_good W
  have hF := ctrl_fresh W
  have hm := tree_measCount (s := W.sysEmb) leaf W.levels 0 L W.ctrl hG hF hL hL2
  refine ⟨hm, ?_, fun x hx => ?_, fun bs hbs => ?_⟩
  · rw [unaryLeaves, tree_leaves _ _ _ _ hL2, List.range_eq_range']
  · rcases tree_leaves_flag _ _ _ _ x hx with h | ⟨y, hy, h⟩
    · exact Or.inl h
    · rw [h]
      exact isFlag_of_mem W hy
  · exact tree_tCount (s := W.sysEmb) leaf W.levels 0 L W.ctrl hG hF hL hL2 bs hbs

/-! ## X-products -/

/-- The X-product of a word as an operator on the system register. -/
def xorMat {w : ℕ} (u : Qubits w) : Op w :=
  Matrix.of fun x y => if x = y + u then 1 else 0

lemma xorOn_sys (W : IterWires n k w) (u : Qubits w) (z : Qubits n) (j : Fin w) :
    W.xorOn u z (W.sys j) = z (W.sys j) + u j := by
  simp only [IterWires.xorOn]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    rw [ite_eq_right fun h => hi (W.sys_inj h)]
  · simp

lemma xorOn_off (W : IterWires n k w) (u : Qubits w) (z : Qubits n) {t : Fin n}
    (ht : ∀ j, W.sys j ≠ t) : W.xorOn u z t = z t := by
  simp [IterWires.xorOn, ht]

lemma xorOn_val (W : IterWires n k w) (u : Qubits w) (z : Qubits n) :
    W.val (W.xorOn u z) = W.val z :=
  val_congr W fun j => xorOn_off W u z fun i => (W.idx_sys j i).symm

lemma xorOn_xorOn (W : IterWires n k w) (u : Qubits w) (z : Qubits n) :
    W.xorOn u (W.xorOn u z) = z := by
  funext t
  by_cases ht : ∃ j, W.sys j = t
  · obtain ⟨j, rfl⟩ := ht
    rw [xorOn_sys, xorOn_sys, add_add_cancel]
  · have ht' : ∀ j, W.sys j ≠ t := fun j h => ht ⟨j, h⟩
    rw [xorOn_off W u _ ht', xorOn_off W u _ ht']

lemma act_embed_xorMat (W : IterWires n k w) (u : Qubits w) (φ : State n) (z : Qubits n) :
    act (embed W.sysEmb (xorMat u)) φ z = φ (W.xorOn u z) := by
  rw [act_embed_sum, Finset.sum_eq_single (z ∘ W.sysEmb + u)]
  · have hl : fill W.sysEmb (z ∘ W.sysEmb + u) z = W.xorOn u z := by
      funext t
      by_cases ht : ∃ j, W.sys j = t
      · obtain ⟨j, rfl⟩ := ht
        rw [xorOn_sys]
        exact fill_on (s := W.sysEmb) _ z j
      · have ht' : ∀ j, W.sys j ≠ t := fun j h => ht ⟨j, h⟩
        rw [xorOn_off W u _ ht']
        exact fill_off (s := W.sysEmb) (fun i => ht' i) _ z
    have hself : (z ∘ W.sysEmb) = (z ∘ W.sysEmb + u) + u := by
      funext j
      exact (add_add_cancel _ _).symm
    rw [xorMat, of_apply, ite_eq_left hself, one_mul, hl]
  · intro v _ hv
    rw [xorMat, of_apply, ite_eq_right, zero_mul]
    intro h
    apply hv
    rw [h]
    funext j
    exact (add_add_cancel _ _).symm
  · simp

/-- The word with the bits of the list `l` set. -/
def listWord {w : ℕ} (l : List (Fin w)) : Qubits w :=
  fun j => if j ∈ l then 1 else 0

/-- `CNOT`s from `q` to the wires of `l`, on amplitudes. -/
lemma act_cnots (W : IterWires n k w) {q : Fin n} (hq : ∀ j, q ≠ W.sys j) (l : List (Fin w))
    (hl : l.Nodup) (φ : State n) (z : Qubits n) :
    act (gateOp (l.flatMap fun j => cnotC q (W.sys j))) φ z =
      if z q = 1 then φ (W.xorOn (listWord l) z) else φ z := by
  induction l generalizing φ with
  | nil =>
    have h0 : W.xorOn (listWord []) z = z := by
      funext t
      simp [IterWires.xorOn, listWord]
    simp only [List.flatMap_nil, h0]
    show act (1 : Op n) φ z = _
    rw [act_one]
    simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, act_app, ih hl.2]
    by_cases hz : z q = 1
    · rw [ite_eq_left hz, ite_eq_left hz, act_cnot (hq j)]
      have hxq : W.xorOn (listWord l) z q = 1 := by
        rw [xorOn_off W _ _ fun i h => hq i h.symm, hz]
      rw [hxq]
      have hlab : Function.update (W.xorOn (listWord l) z) (W.sys j)
          (W.xorOn (listWord l) z (W.sys j) + 1) = W.xorOn (listWord (j :: l)) z := by
        funext t
        by_cases ht : ∃ i, W.sys i = t
        · obtain ⟨i, rfl⟩ := ht
          rw [xorOn_sys]
          by_cases hij : i = j
          · subst hij
            rw [Function.update_self, xorOn_sys]
            simp [listWord, hl.1]
          · rw [Function.update_of_ne fun h => hij (W.sys_inj h), xorOn_sys, xorOn_sys]
            simp [listWord, hij]
        · have ht' : ∀ i, W.sys i ≠ t := fun i h => ht ⟨i, h⟩
          rw [xorOn_off W _ _ ht', Function.update_of_ne fun h => ht ⟨j, h.symm⟩,
            xorOn_off W _ _ ht']
      rw [hlab]
    · rw [ite_eq_right hz, ite_eq_right hz, act_cnot (hq j)]
      have hz0 : z q = 0 := (bit_cases (z q)).resolve_right hz
      rw [hz0, add_zero, Function.update_eq_self]

lemma listWord_filter (d : Qubits w) :
    listWord ((List.finRange w).filter fun j => d j = 1) = d := by
  funext j
  simp only [listWord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  rcases bit_cases (d j) with h | h <;> simp [h]

lemma nodup_filter : ((List.finRange w).filter fun j => (fun _ => true) j).Nodup :=
  (List.nodup_finRange w).filter _

lemma flag_ne_sys (W : IterWires n k w) {q : Fin n} (hq : W.IsFlag q) (j : Fin w) : q ≠ W.sys j := by
  rcases hq with rfl | ⟨i, rfl⟩
  · exact W.ctrl_sys j
  · exact W.anc_sys i j

/-- The X-product leaf meets the leaf hypothesis. -/
lemma gateOp_xorLeaf (W : IterWires n k w) (d : ℕ → Qubits w) (ℓ : ℕ) (q : Fin n) (hq : W.IsFlag q) :
    gateOp (W.xorLeaf d ℓ q) = ctrlOn q (embed W.sysEmb (xorMat (d ℓ))) := by
  refine op_ext fun y => ?_
  ext z
  rw [act_ctrlOn, act_embed_xorMat, IterWires.xorLeaf,
    act_cnots W (flag_ne_sys W hq) _ ((List.nodup_finRange w).filter _), listWord_filter]

lemma xor_output (W : IterWires n (Nat.clog 2 L) w) (d : ℕ → Qubits w) {φ : State n} (hn : ‖φ‖ = 1)
    (hanc : W.AncillasZero φ) (hr : W.InRange L φ) (bs : List (Fin 2))
    (hbs : bs.length = (unary W L (W.xorLeaf d)).measCount) :
    (unary W L (W.xorLeaf d)).prob bs φ = (1 / 2) ^ (L - 1) ∧
      (∀ z, (unary W L (W.xorLeaf d)).output bs φ z =
        if z W.ctrl = 1 then φ (W.xorOn (d (W.val z)) z) else φ z) ∧
      W.AncillasZero ((unary W L (W.xorLeaf d)).output bs φ) := by
  obtain ⟨h1, h2, h3⟩ := select_correct n L w W (fun ℓ => xorMat (d ℓ)) (W.xorLeaf d)
    (fun ℓ _ q hq => gateOp_xorLeaf W d ℓ q hq) φ hn hanc hr bs hbs
  refine ⟨h1, fun z => ?_, h3⟩
  rw [h2, act_selectOp, act_embed_xorMat]

theorem xor_correct : XorCorrect :=
  fun _ _ _ W d _ hn hanc hr bs hbs => xor_output W d hn hanc hr bs hbs

theorem indexed_not : IndexedNot := by
  intro n L W φ hn hanc hr bs hbs
  obtain ⟨h1, h2, h3⟩ := xor_output W (unitWord L) hn hanc hr bs hbs
  refine ⟨h1, fun z ℓ hz => ?_, fun z hz => ?_, h3⟩
  · rw [h2, hz]
    have : W.xorOn (unitWord L ℓ) z = Function.update z (W.sys ℓ) (z (W.sys ℓ) + 1) := by
      funext t
      by_cases ht : ∃ j, W.sys j = t
      · obtain ⟨j, rfl⟩ := ht
        rw [xorOn_sys]
        by_cases hj : j = ℓ
        · subst hj
          simp [unitWord]
        · have hjv : (j : ℕ) ≠ ℓ := fun h => hj (Fin.ext h)
          rw [Function.update_of_ne fun h => hj (W.sys_inj h)]
          simp [unitWord, hjv]
      · have ht' : ∀ j, W.sys j ≠ t := fun j h => ht ⟨j, h⟩
        rw [xorOn_off W _ _ ht', Function.update_of_ne fun h => ht ⟨ℓ, h.symm⟩]
    rw [this]
  · rw [h2]
    split
    · exact hr _ (by rwa [xorOn_val])
    · exact hr z hz

theorem qrom_lookup : QromLookup := by
  intro n L w W d φ hn hanc hr hc hdat bs hbs
  obtain ⟨h1, h2, h3⟩ := xor_output W d hn hanc hr bs hbs
  refine ⟨h1, fun z => ?_, h3⟩
  rw [h2]
  have hx : ∀ u, ¬ (∀ j, z (W.sys j) = u j) → φ (W.xorOn u z) = 0 := by
    intro u hu
    push Not at hu
    obtain ⟨j, hj⟩ := hu
    refine hdat j _ ?_
    rw [xorOn_sys]
    revert hj
    generalize z (W.sys j) = p
    generalize u j = q
    revert p q
    decide
  by_cases hz : z W.ctrl = 1
  · rw [ite_eq_left hz]
    split
    · rfl
    · rename_i h
      exact hx _ h
  · rw [ite_eq_right hz, hc z hz]
    split
    · refine (hc _ ?_).symm
      rwa [xorOn_off W _ _ fun i => (W.ctrl_sys i).symm]
    · rfl

/-! ## Counts of QROM -/

lemma tCount_xorLeaf (W : IterWires n k w) (d : ℕ → Qubits w) (ℓ : ℕ) (q : Fin n) :
    tCount (W.xorLeaf d ℓ q) = 0 := by
  rw [IterWires.xorLeaf]
  generalize (List.finRange w).filter (fun j => d ℓ j = 1) = l
  induction l with
  | nil => simp [tCount, Circuit.count]
  | cons j l ih =>
    rw [List.flatMap_cons, QCertBench.MBU.tCount_append, tCount_cnotC, ih]

lemma xorLeaf_instrs (W : IterWires n k w) (d : ℕ → Qubits w) (ℓ : ℕ) (q : Fin n) :
    ∀ i ∈ W.xorLeaf d ℓ q, isT i.gate = true ∨ isClifford i.gate = true := by
  intro i hi
  rw [IterWires.xorLeaf, List.mem_flatMap] at hi
  obtain ⟨j, _, hj⟩ := hi
  exact Or.inr (mem_cnotC_clifford hj)

lemma sum_map_zero {α : Type*} (l : List α) (f : α → ℕ) (h : ∀ a, f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h, ih]

theorem qrom_cost : QromCost := by
  intro n L w W d hL
  obtain ⟨hm, _, _, ht⟩ := unary_structure n L w W (W.xorLeaf d) hL
  refine ⟨hm, fun bs hbs => ?_, tree_instrs _ (fun ℓ q => xorLeaf_instrs W d ℓ q) _ _ _ _⟩
  have h0 : ((unaryLeaves W L).map fun x => tCount (W.xorLeaf d x.1 x.2)).sum = 0 :=
    sum_map_zero _ _ fun x => tCount_xorLeaf W d x.1 x.2
  rw [ht bs hbs, h0]
  omega

theorem linear_t : LinearT := by
  refine ⟨4, fun n L w W d bs hbs => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [unary, tree_zero, Prog.tCount]
  · have := (qrom_cost n L w W d hL).2.1 bs hbs
    omega

/-! ## The interface for later items -/

lemma first_wordFlip (d : ℕ → Qubits w) (y : Qubits (k + w)) (i : Fin k) :
    wordFlip d y (Fin.castAdd w i) = y (Fin.castAdd w i) := by
  simp [wordFlip]

lemma second_wordFlip (d : ℕ → Qubits w) (y : Qubits (k + w)) (j : Fin w) :
    wordFlip d y (Fin.natAdd k j) =
      y (Fin.natAdd k j) + d (toNat fun i => y (Fin.castAdd w i)) j := by
  simp [wordFlip]

lemma wordFlip_wordFlip (d : ℕ → Qubits w) (y : Qubits (k + w)) :
    wordFlip d (wordFlip d y) = y := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun j => ?_) t
  · rw [first_wordFlip, first_wordFlip]
  · rw [second_wordFlip, second_wordFlip]
    simp only [first_wordFlip]
    exact add_add_cancel _ _

lemma act_wordOracle_ket (d : ℕ → Qubits w) (y : Qubits (k + w)) :
    act (wordOracle d) (ket y) = ket (wordFlip d y) := by
  ext x
  rw [act_ket, ket_apply]
  rfl

lemma wordOracle_conjTranspose (d : ℕ → Qubits w) :
    (wordOracle (k := k) d)ᴴ = wordOracle d := by
  ext x y
  rw [conjTranspose_apply]
  simp only [wordOracle, of_apply]
  have h : (y = wordFlip d x) ↔ (x = wordFlip d y) := by
    constructor <;> rintro rfl <;> rw [wordFlip_wordFlip]
  by_cases hxy : x = wordFlip d y
  · rw [ite_eq_left hxy, ite_eq_left (h.2 hxy), star_one]
  · rw [ite_eq_right hxy, ite_eq_right (fun h' => hxy (h.1 h')), star_zero]

theorem wordOracle_mem (d : ℕ → Qubits w) :
    wordOracle (k := k) d ∈ unitaryGroup (Qubits (k + w)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, wordOracle_conjTranspose]
  refine op_ext fun y => ?_
  rw [act_mul_apply, act_wordOracle_ket, act_wordOracle_ket, wordFlip_wordFlip, act_one,
    one_apply_eq_self]

lemma wordOracle_one (d : ℕ → Qubits 1) :
    wordOracle (k := k) d = QCertBench.Query.bitOracle fun x => d (toNat x) 0 := by
  ext x y
  simp only [wordOracle, QCertBench.Query.bitOracle, of_apply]
  have h : wordFlip d y = QCertBench.Query.bitFlip (fun x => d (toNat x) 0) y := by
    funext t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · rw [first_wordFlip]
      simp [QCertBench.Query.bitFlip, QCertBench.Query.addr]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      rw [second_wordFlip]
      simp [QCertBench.Query.bitFlip, QCertBench.Query.target]
      rfl
  rw [h]

lemma embed_wordOracle (W : IterWires n k w) (d : ℕ → Qubits w) (φ : State n) (z : Qubits n) :
    act (embed W.idxSysEmb (wordOracle d)) φ z = φ (W.xorOn (d (W.val z)) z) := by
  rw [act_embed_sum, Finset.sum_eq_single (wordFlip d (z ∘ W.idxSysEmb))]
  · have hl : fill W.idxSysEmb (wordFlip d (z ∘ W.idxSysEmb)) z = W.xorOn (d (W.val z)) z := by
      funext t
      by_cases ht : ∃ j, W.sys j = t
      · obtain ⟨j, rfl⟩ := ht
        rw [xorOn_sys]
        have hw : W.sys j = W.idxSysEmb (Fin.natAdd k j) := by
          show W.sys j = Fin.append W.idx W.sys (Fin.natAdd k j)
          rw [Fin.append_right]
        rw [hw, fill_on, second_wordFlip, ← hw]
        have hv : (toNat fun i => (z ∘ W.idxSysEmb) (Fin.castAdd w i)) = W.val z := by
          simp only [IterWires.val, Function.comp]
          congr 1
          funext i
          congr 1
          show Fin.append W.idx W.sys (Fin.castAdd w i) = W.idx i
          rw [Fin.append_left]
        rw [hv]
        show z (Fin.append W.idx W.sys (Fin.natAdd k j)) + _ = _
        rw [Fin.append_right]
      · have ht' : ∀ j, W.sys j ≠ t := fun j h => ht ⟨j, h⟩
        rw [xorOn_off W _ _ ht']
        by_cases hi : ∃ i, W.idx i = t
        · obtain ⟨i, rfl⟩ := hi
          have hw : W.idx i = W.idxSysEmb (Fin.castAdd w i) := by
            show W.idx i = Fin.append W.idx W.sys (Fin.castAdd w i)
            rw [Fin.append_left]
          rw [hw, fill_on, first_wordFlip]
          rfl
        · refine fill_off (s := W.idxSysEmb) (fun e he => ?_) _ z
          revert he
          refine Fin.addCases (fun i => ?_) (fun j => ?_) e
          · intro he
            apply hi
            refine ⟨i, ?_⟩
            rw [← he]
            show W.idx i = Fin.append W.idx W.sys (Fin.castAdd w i)
            rw [Fin.append_left]
          · intro he
            apply ht
            refine ⟨j, ?_⟩
            rw [← he]
            show W.sys j = Fin.append W.idx W.sys (Fin.natAdd k j)
            rw [Fin.append_right]
    rw [wordOracle, of_apply, ite_eq_left (wordFlip_wordFlip d _).symm, one_mul, hl]
  · intro v _ hv
    rw [wordOracle, of_apply, ite_eq_right, zero_mul]
    intro h
    apply hv
    rw [h, wordFlip_wordFlip]
  · simp

theorem query_interface : QueryInterface := by
  refine ⟨fun n L w W d φ hn hanc hr hc bs hbs => ?_, fun k w d => wordOracle_mem d,
    fun k d => wordOracle_one d⟩
  obtain ⟨_, h2, _⟩ := xor_output W d hn hanc hr bs hbs
  ext z
  rw [h2, embed_wordOracle]
  by_cases hz : z W.ctrl = 1
  · rw [ite_eq_left hz]
  · rw [ite_eq_right hz, hc z hz]
    refine (hc _ ?_).symm
    rwa [xorOn_off W _ _ fun i => (W.ctrl_sys i).symm]

/-- **QROM.** Babbush et al. (arXiv:1805.03662v2) §III A, §III C: unary iteration and QROM, on every
outcome pattern, with the exact T-count. -/
theorem statement : Statement :=
  ⟨select_correct, unary_structure, xor_correct, indexed_not, qrom_lookup, qrom_cost, linear_t,
    query_interface⟩

end

end QCertBench.QROM
