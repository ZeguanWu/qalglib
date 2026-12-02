import QCertBench.MCGATE.Toffoli
import QCertBench.MCGATE.Clean

/-!
# MCGATE: `C^k(g)` by NC Fig. 4.10, with controls on any pattern (proof of claim (2))

* `gateOp_mcNet`: the network `mcNet` is EXACTUNIV's `fib t (y ↦ g if andQ … y, else I)`, by the
  induction of EXACTUNIV's `mc_circ` (each Toffoli is the basis permutation `toffMap`,
  `gateOp_ncToffoli_perm`, and conjugating by it is `perm_fib_perm`).
* `mcCirc_fib`: with the work bits `0`, the condition is "all controls are `1`" (`andQ_spec`).
* `mcCircOn_fib`: the `X` gates on the controls with `b_i = 0` are a basis permutation that reads
  those controls flipped (`perm_fib_perm` again).
* `mctrlOn_op1`: `mctrlOn b U` is `fib` on the last wire; EXACTUNIV's `fib_J` then gives the clean
  implementation in the form `C J = J U` (`cleanImpl_iff_J`).
-/

namespace QCertBench.MCGATE

open Matrix QCertBench.CIRCUIT QCertBench.EXACTUNIV

noncomputable section

variable {N : ℕ}

/-! ## Gates as `fib` and `perm` -/

/-- The `2 × 2` matrix of a one-qubit gate. -/
def m2 (g : Gate 1) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => g.mat ![a] ![b]

lemma op1_m2 (g : Gate 1) : op1 (m2 g) = g.mat := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y]
  rfl

lemma gateOp_oneC_fib (g : Gate 1) (t : Fin N) :
    MBU.gateOp (MBU.oneC g t) = fib t (fun _ => m2 g) := by
  rw [MBU.oneC, MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
  show embed (AA.wire t) g.mat = _
  rw [← op1_m2 g]
  exact embed_w1 t (m2 g)

lemma gateOp_ctrlC_fib (g : Gate 1) {c t : Fin N} (h : c ≠ t) :
    MBU.gateOp (ctrlC g c t) = fib t (fun y => if y c = 1 then m2 g else 1) := by
  rw [ctrlC, dite_eq_right h, MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
  show embed ⟨![c, t], ARITH.injective_vec2 h⟩ (controlled g.mat) = _
  rw [← op1_m2 g]
  exact embed_w2_controlled h (m2 g)

lemma act_perm_ket (σ : Qubits N → Qubits N) (y : Qubits N) :
    act (perm σ) (ket y) = ket (σ y) := by
  rw [act_ket]
  ext x
  simp [perm, ket_apply]

lemma perm_mul_perm (σ τ : Qubits N → Qubits N) : perm σ * perm τ = perm (σ ∘ τ) :=
  AA.op_ext fun y => by
    rw [AA.act_mul_apply, act_perm_ket, act_perm_ket, act_perm_ket]
    rfl

lemma perm_id : perm (fun y : Qubits N => y) = 1 :=
  AA.op_ext fun y => by rw [act_perm_ket, act_one]; rfl

lemma gateOp_oneC_X (j : Fin N) : MBU.gateOp (MBU.oneC Gate.X j) = perm (flipMap j) :=
  AA.op_ext fun y => by
    rw [act_perm_ket, MBU.act_oneC, AA.act_X_wire, flipMap]
    congr 2
    generalize y j = b
    fin_cases b <;> rfl

lemma gateOp_xOn (zs : List (Fin N)) : MBU.gateOp (xOn zs) = perm (flipList zs) := by
  induction zs with
  | nil => exact perm_id.symm
  | cons j zs ih =>
    rw [xOn, List.flatMap_cons, ← xOn, MBU.gateOp, Circuit.eval_append, ← MBU.gateOp,
      ← MBU.gateOp, ih, gateOp_oneC_X, perm_mul_perm]
    rfl

lemma toffMap_comm (a b w : Fin N) : toffMap a b w = toffMap b a w := by
  funext y
  unfold toffMap
  simp only [and_comm]

/-! ## NC Fig. 4.10 -/

/-- **The network `mcNet` is `fib`** (EXACTUNIV's `mc_circ`, for our circuit). -/
theorem gateOp_mcNet (t : Fin N) (g : Gate 1) : ∀ (cs ws : List (Fin N)) (acc : Fin N),
    cs.length = ws.length → Good t acc cs ws →
      MBU.gateOp (mcNet t g acc cs ws) = fib t (fun y => if andQ acc cs ws y then m2 g else 1) := by
  intro cs
  induction cs with
  | nil =>
    intro ws acc hl hg
    obtain ⟨-, -, hat, -⟩ := hg
    cases ws with
    | nil =>
      show MBU.gateOp (ctrlC g acc t) = _
      rw [gateOp_ctrlC_fib g hat]
      simp [andQ]
    | cons w ws => simp at hl
  | cons c cs ih =>
    intro ws acc hl hg
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      obtain ⟨hacs, haws, hat, htcs, htws, hcs, hws, hcw⟩ := hg
      have hca : c ≠ acc := fun h => hacs (h ▸ List.mem_cons_self)
      have haw : acc ≠ w := fun h => haws (h ▸ List.mem_cons_self)
      have hcw' : c ≠ w := fun h => hcw c List.mem_cons_self (h ▸ List.mem_cons_self)
      have hct : c ≠ t := fun h => htcs (h ▸ List.mem_cons_self)
      have hwt : w ≠ t := fun h => htws (h ▸ List.mem_cons_self)
      have hg' : Good t w cs ws := by
        refine ⟨fun h => hcw _ (List.mem_cons_of_mem _ h) List.mem_cons_self,
          (List.nodup_cons.1 hws).1, hwt, fun h => htcs (List.mem_cons_of_mem _ h),
          fun h => htws (List.mem_cons_of_mem _ h), (List.nodup_cons.1 hcs).2,
          (List.nodup_cons.1 hws).2, fun c' hc' hw' => hcw c' (List.mem_cons_of_mem _ hc')
            (List.mem_cons_of_mem _ hw')⟩
      show MBU.gateOp (ncToffoli acc c w ++ mcNet t g w cs ws ++ ncToffoli acc c w) = _
      rw [MBU.gateOp, Circuit.eval_append, Circuit.eval_append, ← MBU.gateOp, ← MBU.gateOp,
        ih ws w (by simpa using hl) hg', gateOp_ncToffoli_perm hca.symm haw hcw',
        toffMap_comm acc c w, ← Matrix.mul_assoc,
        perm_fib_perm (toffMap_invol hcw' haw) (toffMap_fixes hct hat hwt)]
      rfl

lemma size_mcNet (t : Fin N) (g : Gate 1) : ∀ (cs ws : List (Fin N)) (acc : Fin N),
    cs.length = ws.length → Good t acc cs ws →
      Circuit.size (mcNet t g acc cs ws) = 32 * cs.length + 1 := by
  intro cs
  induction cs with
  | nil =>
    intro ws acc hl hg
    obtain ⟨-, -, hat, -⟩ := hg
    cases ws with
    | nil => exact size_ctrlC g hat
    | cons w ws => simp at hl
  | cons c cs ih =>
    intro ws acc hl hg
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      obtain ⟨hacs, haws, hat, htcs, htws, hcs, hws, hcw⟩ := hg
      have hca : c ≠ acc := fun h => hacs (h ▸ List.mem_cons_self)
      have haw : acc ≠ w := fun h => haws (h ▸ List.mem_cons_self)
      have hcw' : c ≠ w := fun h => hcw c List.mem_cons_self (h ▸ List.mem_cons_self)
      have hwt : w ≠ t := fun h => htws (h ▸ List.mem_cons_self)
      have hg' : Good t w cs ws := by
        refine ⟨fun h => hcw _ (List.mem_cons_of_mem _ h) List.mem_cons_self,
          (List.nodup_cons.1 hws).1, hwt, fun h => htcs (List.mem_cons_of_mem _ h),
          fun h => htws (List.mem_cons_of_mem _ h), (List.nodup_cons.1 hcs).2,
          (List.nodup_cons.1 hws).2, fun c' hc' hw' => hcw c' (List.mem_cons_of_mem _ hc')
            (List.mem_cons_of_mem _ hw')⟩
      show Circuit.size (ncToffoli acc c w ++ mcNet t g w cs ws ++ ncToffoli acc c w) = _
      rw [size_append, size_append, size_ncToffoli hca.symm haw hcw',
        ih ws w (by simpa using hl) hg', List.length_cons]
      ring

lemma twoQubit_mcNet (t : Fin N) (g : Gate 1) :
    ∀ (cs ws : List (Fin N)) (acc : Fin N), TwoQubit (mcNet t g acc cs ws) := by
  intro cs
  induction cs with
  | nil => intro ws acc; exact twoQubit_ctrlC g acc t
  | cons c cs ih =>
    intro ws acc
    cases ws with
    | nil => exact twoQubit_ctrlC g acc t
    | cons w ws =>
      show TwoQubit (ncToffoli acc c w ++ mcNet t g w cs ws ++ ncToffoli acc c w)
      exact twoQubit_append.2 ⟨twoQubit_append.2 ⟨twoQubit_ncToffoli _ _ _, ih ws w⟩,
        twoQubit_ncToffoli _ _ _⟩

lemma twoQubit_mcGate (t : Fin N) (g : Gate 1) (cs ws : List (Fin N)) :
    TwoQubit (mcGate t g cs ws) := by
  cases cs with
  | nil => exact twoQubit_oneC g t
  | cons c cs => exact twoQubit_mcNet t g cs ws c

/-! ## The layout of `mcCirc` -/

lemma mcCtrlW_val (k : ℕ) (i : Fin k) : ((mcCtrlW k i : Fin _) : ℕ) = i := rfl
lemma mcTgtW_val (k : ℕ) : ((mcTgtW k : Fin _) : ℕ) = k := rfl
lemma mcWorkW_val (k : ℕ) (j : Fin (k - 1)) : ((mcWorkW k j : Fin _) : ℕ) = k + 1 + j := rfl

lemma mcTgtW_eq (k : ℕ) : mcTgtW k = Fin.castAdd (k - 1) (Fin.last k) := Fin.ext rfl

lemma mcCtrlW_eq (k : ℕ) (i : Fin k) : mcCtrlW k i = Fin.castAdd (k - 1) (Fin.castSucc i) :=
  Fin.ext rfl

lemma mcWorkW_eq (k : ℕ) (j : Fin (k - 1)) : mcWorkW k j = Fin.natAdd (k + 1) j :=
  Fin.ext rfl

/-- The controls after the first, and the work wires, of `mcCirc (k + 1)`. -/
lemma mcCirc_succ (k : ℕ) (g : Gate 1) :
    mcCirc (k + 1) g = mcNet (mcTgtW (k + 1)) g (mcCtrlW (k + 1) 0)
      ((List.finRange k).map fun i => mcCtrlW (k + 1) i.succ)
      ((List.finRange k).map (mcWorkW (k + 1))) := by
  rw [mcCirc, List.finRange_succ, List.map_cons, List.map_map]
  rfl

lemma good_mcCirc (k : ℕ) :
    Good (mcTgtW (k + 1)) (mcCtrlW (k + 1) 0)
      ((List.finRange k).map fun i => mcCtrlW (k + 1) i.succ)
      ((List.finRange k).map (mcWorkW (k + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro i h
    have := congrArg Fin.val h
    simp [mcCtrlW_val] at this
  · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro j h
    have := congrArg Fin.val h
    simp only [mcCtrlW_val, mcWorkW_val, Fin.val_zero] at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp only [mcCtrlW_val, mcTgtW_val, Fin.val_zero] at this
    omega
  · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro i h
    have := congrArg Fin.val h
    simp only [mcCtrlW_val, mcTgtW_val, Fin.val_succ] at this
    have := i.isLt
    omega
  · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro j h
    have := congrArg Fin.val h
    simp only [mcWorkW_val, mcTgtW_val] at this
    omega
  · refine (List.nodup_finRange k).map fun i j h => ?_
    have := congrArg Fin.val h
    simp only [mcCtrlW_val, Fin.val_succ] at this
    exact Fin.ext (by omega)
  · refine (List.nodup_finRange k).map fun i j h => ?_
    have := congrArg Fin.val h
    simp only [mcWorkW_val] at this
    exact Fin.ext (by omega)
  · simp only [List.mem_map, List.mem_finRange, true_and, not_exists, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i j h
    have := congrArg Fin.val h
    simp only [mcCtrlW_val, mcWorkW_val, Fin.val_succ] at this
    have := i.isLt
    omega

lemma append_mcCtrlW (k : ℕ) (x : Qubits (k + 1)) (i : Fin k) :
    Fin.append x (0 : Qubits (k - 1)) (mcCtrlW k i) = x (Fin.castSucc i) := by
  rw [mcCtrlW_eq, Fin.append_left]

lemma append_mcWorkW (k : ℕ) (x : Qubits (k + 1)) (j : Fin (k - 1)) :
    Fin.append x (0 : Qubits (k - 1)) (mcWorkW k j) = 0 := by
  rw [mcWorkW_eq, Fin.append_right]
  rfl

/-- **`mcCirc` is a `fib` on the target** whose condition, with the work bits `0`, is "all
controls are `1`". -/
lemma mcCirc_fib (k : ℕ) (g : Gate 1) :
    ∃ H : Qubits ((k + 1) + (k - 1)) → Matrix (Fin 2) (Fin 2) ℂ,
      MBU.gateOp (mcCirc k g) = fib (mcTgtW k) H ∧
      ∀ x : Qubits (k + 1),
        H (Fin.append x 0) = if ∀ i : Fin k, x (Fin.castSucc i) = 1 then m2 g else 1 := by
  cases k with
  | zero =>
    refine ⟨fun _ => m2 g, gateOp_oneC_fib g _, fun x => ?_⟩
    rw [ite_eq_left (fun i => i.elim0)]
  | succ k =>
    refine ⟨_, by rw [mcCirc_succ]; exact gateOp_mcNet _ g _ _ _ (by simp) (good_mcCirc k), ?_⟩
    intro x
    have hw : ∀ w ∈ (List.finRange k).map (mcWorkW (k + 1)), Fin.append x 0 w = 0 := by
      intro w hw
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
      exact append_mcWorkW (k + 1) x j
    have hspec := andQ_spec (mcTgtW (k + 1)) _ _ (mcCtrlW (k + 1) 0) (Fin.append x 0) (by simp)
      (good_mcCirc k) hw
    have hall : (Fin.append x 0 (mcCtrlW (k + 1) 0) = 1 ∧
        ∀ c ∈ (List.finRange k).map (fun i => mcCtrlW (k + 1) i.succ), Fin.append x 0 c = 1) ↔
        ∀ i : Fin (k + 1), x (Fin.castSucc i) = 1 := by
      rw [Fin.forall_fin_succ, append_mcCtrlW]
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, append_mcCtrlW]
    by_cases h : ∀ i : Fin (k + 1), x (Fin.castSucc i) = 1
    · rw [ite_eq_left h, ite_eq_left (hspec.2 (hall.2 h))]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hall.1 (hspec.1 h')))]

lemma size_mcCirc (k : ℕ) (g : Gate 1) : Circuit.size (mcCirc k g) = 32 * (k - 1) + 1 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [mcCirc_succ, size_mcNet _ g _ _ _ (by simp) (good_mcCirc k)]
    simp

lemma twoQubit_mcCirc (k : ℕ) (g : Gate 1) : TwoQubit (mcCirc k g) :=
  twoQubit_mcGate _ g _ _

/-! ## Controls on a pattern -/

/-- The controls with `b_i = 0`. -/
def zeroCtrls (k : ℕ) (b : Qubits k) : List (Fin ((k + 1) + (k - 1))) :=
  ((List.finRange k).filter fun i => b i = 0).map (mcCtrlW k)

lemma mcCircOn_eq (k : ℕ) (b : Qubits k) (g : Gate 1) :
    mcCircOn k b g = xOn (zeroCtrls k b) ++ mcCirc k g ++ xOn (zeroCtrls k b) := rfl

lemma mem_zeroCtrls {k : ℕ} {b : Qubits k} {p : Fin ((k + 1) + (k - 1))} :
    p ∈ zeroCtrls k b ↔ ∃ i : Fin k, b i = 0 ∧ mcCtrlW k i = p := by
  simp [zeroCtrls, List.mem_map, List.mem_filter]

lemma mcCtrlW_injective (k : ℕ) : Function.Injective (mcCtrlW k) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; simpa [mcCtrlW_val] using this)

lemma nodup_zeroCtrls (k : ℕ) (b : Qubits k) : (zeroCtrls k b).Nodup :=
  ((List.nodup_finRange k).filter _).map (mcCtrlW_injective k)

lemma length_zeroCtrls_le (k : ℕ) (b : Qubits k) : (zeroCtrls k b).length ≤ k := by
  rw [zeroCtrls, List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_finRange).le

lemma flipList_invol {zs : List (Fin N)} (hz : zs.Nodup) (y : Qubits N) :
    flipList zs (flipList zs y) = y := by
  funext i
  rw [flipList_apply zs _ i hz, flipList_apply zs _ i hz]
  split_ifs
  · exact fin2_add_one_add_one _
  · rfl

lemma flipList_fixes {zs : List (Fin N)} (hz : zs.Nodup) {t : Fin N} (ht : t ∉ zs) :
    Fixes t (flipList zs) := by
  intro y c
  funext i
  rw [flipList_apply zs _ i hz]
  by_cases hi : i = t
  · subst hi
    rw [ite_eq_right ht, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, flipList_apply zs _ i hz]

lemma tgt_not_mem_zeroCtrls (k : ℕ) (b : Qubits k) : mcTgtW k ∉ zeroCtrls k b := by
  rw [mem_zeroCtrls]
  rintro ⟨i, -, h⟩
  have := congrArg Fin.val h
  simp only [mcCtrlW_val, mcTgtW_val] at this
  exact absurd this (Nat.ne_of_lt i.isLt)

/-- **Controls on `|b⟩`**: still a `fib` on the target, now reading the controls against `b`. -/
lemma mcCircOn_fib (k : ℕ) (b : Qubits k) (g : Gate 1) :
    ∃ H : Qubits ((k + 1) + (k - 1)) → Matrix (Fin 2) (Fin 2) ℂ,
      MBU.gateOp (mcCircOn k b g) = fib (mcTgtW k) H ∧
      ∀ x : Qubits (k + 1),
        H (Fin.append x 0) = if ∀ i : Fin k, x (Fin.castSucc i) = b i then m2 g else 1 := by
  obtain ⟨H, hop, hH⟩ := mcCirc_fib k g
  have hz := nodup_zeroCtrls k b
  refine ⟨fun y => H (flipList (zeroCtrls k b) y), ?_, fun x => ?_⟩
  · rw [mcCircOn_eq, MBU.gateOp, Circuit.eval_append, Circuit.eval_append, ← MBU.gateOp,
      ← MBU.gateOp, hop, gateOp_xOn, ← Matrix.mul_assoc,
      perm_fib_perm (flipList_invol hz) (flipList_fixes hz (tgt_not_mem_zeroCtrls k b))]
  · -- flipping keeps the work bits `0`
    set x' : Qubits (k + 1) := fun j => flipList (zeroCtrls k b) (Fin.append x 0) (Fin.castAdd _ j)
    have hflip : flipList (zeroCtrls k b) (Fin.append x 0) = Fin.append x' 0 := by
      refine (append_ext_iff _ _).2 ⟨rfl, fun j => ?_⟩
      rw [flipList_apply _ _ _ hz, ite_eq_right, Fin.append_right]
      · rfl
      · rw [mem_zeroCtrls]
        rintro ⟨i, -, h⟩
        have := congrArg Fin.val h
        simp only [mcCtrlW_val, Fin.val_natAdd] at this
        have := i.isLt
        omega
    show H (flipList (zeroCtrls k b) (Fin.append x 0)) = _
    rw [hflip, hH]
    have hx' : ∀ i : Fin k, x' (Fin.castSucc i) = if b i = 0 then x (Fin.castSucc i) + 1
        else x (Fin.castSucc i) := by
      intro i
      show flipList _ _ (Fin.castAdd _ (Fin.castSucc i)) = _
      rw [flipList_apply _ _ _ hz, Fin.append_left]
      have hmem : Fin.castAdd (k - 1) (Fin.castSucc i) ∈ zeroCtrls k b ↔ b i = 0 := by
        rw [mem_zeroCtrls]
        constructor
        · rintro ⟨j, hj, h⟩
          rw [mcCtrlW_eq] at h
          rwa [Fin.castSucc_injective _ (Fin.castAdd_injective _ _ h)] at hj
        · intro h
          exact ⟨i, h, mcCtrlW_eq k i⟩
      by_cases hb : b i = 0
      · rw [ite_eq_left (hmem.2 hb), ite_eq_left hb]
      · rw [ite_eq_right (fun h => hb (hmem.1 h)), ite_eq_right hb]
    have hiff : (∀ i : Fin k, x' (Fin.castSucc i) = 1) ↔ ∀ i : Fin k, x (Fin.castSucc i) = b i := by
      refine forall_congr' fun i => ?_
      rw [hx']
      generalize x (Fin.castSucc i) = p
      generalize b i = q
      fin_cases p <;> fin_cases q <;> decide
    by_cases h : ∀ i : Fin k, x (Fin.castSucc i) = b i
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

/-! ## `mctrlOn` as a `fib` -/

lemma appendEquiv_symm_append {m n : ℕ} (p : Qubits m) (q : Qubits n) :
    (Fin.appendEquiv m n).symm (Fin.append p q) = (p, q) := by
  rw [Fin.appendEquiv_symm_apply]
  exact Prod.ext (funext fun i => Fin.append_left _ _ _) (funext fun j => Fin.append_right _ _ _)

lemma last_eq_natAdd (k : ℕ) : Fin.last k = Fin.natAdd k (0 : Fin 1) := Fin.ext rfl

lemma castSucc_eq_castAdd {k : ℕ} (i : Fin k) : Fin.castSucc i = Fin.castAdd 1 i := rfl

lemma append_last {k : ℕ} (r : Qubits k) (v : Qubits 1) : Fin.append r v (Fin.last k) = v 0 := by
  rw [last_eq_natAdd, Fin.append_right]

lemma append_castSucc {k : ℕ} (r : Qubits k) (v : Qubits 1) (i : Fin k) :
    Fin.append r v (Fin.castSucc i) = r i := by
  rw [castSucc_eq_castAdd, Fin.append_left]

lemma agreeOff_last_append {k : ℕ} (p p' : Qubits k) (q q' : Qubits 1) :
    AgreeOff (Fin.last k) (Fin.append p q) (Fin.append p' q') ↔ p = p' := by
  constructor
  · intro h
    funext i
    have := h (Fin.castSucc i) (Fin.castSucc_ne_last i)
    rwa [append_castSucc, append_castSucc] at this
  · rintro rfl j hj
    induction j using Fin.lastCases with
    | last => exact absurd rfl hj
    | cast i => rw [append_castSucc, append_castSucc]

/-- **`mctrlOn b U` for a one-qubit `U` is `fib` on the last wire.** -/
lemma mctrlOn_op1 {k : ℕ} (b : Qubits k) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    mctrlOn b (op1 A) =
      fib (Fin.last k) (fun x => if ∀ i : Fin k, x (Fin.castSucc i) = b i then A else 1) := by
  ext z z'
  obtain ⟨p, q, rfl⟩ : ∃ (p : Qubits k) (q : Qubits 1), z = Fin.append p q :=
    ⟨_, _, (append_data_work z).symm⟩
  obtain ⟨p', q', rfl⟩ : ∃ (p : Qubits k) (q : Qubits 1), z' = Fin.append p q :=
    ⟨_, _, (append_data_work z').symm⟩
  rw [mctrlOn, reindex_apply, submatrix_apply, appendEquiv_symm_append, appendEquiv_symm_append,
    fib_apply]
  have hupd : ∀ i : Fin k, Function.update (Fin.append p' q') (Fin.last k) 0 (Fin.castSucc i) =
      p' i := fun i => by
    rw [Function.update_of_ne (Fin.castSucc_ne_last i), append_castSucc]
  have hq1 : ∀ v v' : Qubits 1, v = v' ↔ v 0 = v' 0 := fun v v' => by
    constructor
    · rintro rfl; rfl
    · intro h; rw [qubits1_eq v, qubits1_eq v', h]
  have hb : (∀ i : Fin k, p' i = b i) ↔ p' = b := ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [agreeOff_last_append, hupd, hb, append_last, Matrix.add_apply, kroneckerMap_apply,
    Matrix.sub_apply, proj, Matrix.single_apply, one_apply, op1, of_apply, hq1]
  by_cases hpp : p = p'
  · subst hpp
    by_cases hpb : p = b
    · subst hpb
      simp
    · simp [hpb, Ne.symm hpb, one_apply]
  · have : ¬(b = p ∧ b = p') := fun h => hpp (h.1.symm.trans h.2)
    simp [hpp, this]

/-! ## Claim (2) -/

lemma cleanImpl_of_fib {k : ℕ} (C : Circuit Gate ((k + 1) + (k - 1)))
    (H : Qubits ((k + 1) + (k - 1)) → Matrix (Fin 2) (Fin 2) ℂ) (b : Qubits k) (g : Gate 1)
    (hop : MBU.gateOp C = fib (mcTgtW k) H)
    (hH : ∀ x : Qubits (k + 1),
      H (Fin.append x 0) = if ∀ i : Fin k, x (Fin.castSucc i) = b i then m2 g else 1) :
    CleanImpl gateI C (mctrlOn b g.mat) := by
  rw [cleanImpl_iff_J, show Circuit.eval gateI C = MBU.gateOp C from rfl, hop, mcTgtW_eq, fib_J (Fin.last k) H _ (fun x => hH x), ← op1_m2 g, mctrlOn_op1]

/-- **Claim (2)**, NC Fig. 4.10 with counts, and controls on any pattern. -/
theorem multiControlled_claim : MultiControlled := by
  intro k g
  obtain ⟨H, hop, hH⟩ := mcCirc_fib k g
  refine ⟨cleanImpl_of_fib _ H _ g hop hH, size_mcCirc k g, twoQubit_mcCirc k g, fun b => ?_⟩
  obtain ⟨H', hop', hH'⟩ := mcCircOn_fib k b g
  refine ⟨cleanImpl_of_fib _ H' b g hop' hH', ?_, ?_⟩
  · rw [mcCircOn_eq, size_append, size_append, size_xOn, size_mcCirc]
    have := length_zeroCtrls_le k b
    omega
  · rw [mcCircOn_eq]
    exact twoQubit_append.2 ⟨twoQubit_append.2 ⟨twoQubit_xOn _, twoQubit_mcCirc k g⟩,
      twoQubit_xOn _⟩

end

end QCertBench.MCGATE
