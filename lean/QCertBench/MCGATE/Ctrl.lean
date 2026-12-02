import QCertBench.MCGATE.Refl
import QCertBench.QUBSIM.Program

/-!
# MCGATE: controlled circuits (proof of claim (4))

* `ctrlGate_clean`: each gate's controlled version is a clean implementation of `controlled g`:
  `ctrl u` for one-qubit `u`; `C²(u)` by the network of claim (2) for `ctrl u`
  (`controlled_fib` writes `controlled (fib t F)` as a `fib`, and EXACTUNIV's `fib_J` finishes); the
  Fredkin circuit `CNOT`, Toffoli, `CNOT` for `SWAP`, on basis states.
* `ctrlInstr_clean`: placed on the instruction's wires (claim (5)'s `cleanImpl_place`), with item
  QUBSIM's `controlled_embed` (`controlled (embed w U) = embed (liftW w) (controlled U)`).
* `ctrlCirc_clean`: products (`controlled_mul`); `ctrlCircW_clean`: regrouping the work wires.
-/

namespace QCertBench.MCGATE

open Matrix QCertBench.CIRCUIT QCertBench.EXACTUNIV

noncomputable section

/-! ## Arity -/

lemma gate_arity_pos : ∀ {k : ℕ} (_ : Gate k), 1 ≤ k
  | _, .H => le_refl _
  | _, .X => le_refl _
  | _, .phase _ => le_refl _
  | _, .Ry _ => le_refl _
  | _, .SWAP => by omega
  | _, .ctrl _ => by omega

/-! ## `controlled` of a `fib` -/

/-- The control bit of a label on `1 + n` qubits. -/
abbrev ctl {n : ℕ} (z : Qubits (1 + n)) : Fin 2 := z (Fin.castAdd n 0)

/-- The rest of a label on `1 + n` qubits. -/
abbrev rest {n : ℕ} (z : Qubits (1 + n)) : Qubits n := fun j => z (Fin.natAdd 1 j)

lemma agreeOff_natAdd {n : ℕ} (t : Fin n) (x y : Qubits (1 + n)) :
    AgreeOff (Fin.natAdd 1 t) x y ↔ ctl x = ctl y ∧ AgreeOff t (rest x) (rest y) := by
  constructor
  · intro h
    refine ⟨h _ fun e => absurd (congrArg Fin.val e) (by simp; omega), fun j hj => h _ fun e => hj ?_⟩
    exact Fin.natAdd_injective _ _ e
  · rintro ⟨h0, h1⟩ i hi
    refine Fin.addCases (fun c hi => ?_) (fun j hi => ?_) i hi
    · rw [Subsingleton.elim c 0]
      exact h0
    · exact h1 j fun e => hi (by rw [e])

/-- **A control on a `fib`**: `controlled (fib t F)` is `fib` on the same wire, `F` when the
control is `1` and `I` otherwise. -/
lemma controlled_fib {n : ℕ} (t : Fin n) (F : Qubits n → Matrix (Fin 2) (Fin 2) ℂ) :
    controlled (fib t F) =
      fib (Fin.natAdd 1 t) (fun z => if ctl z = 1 then F (rest z) else 1) := by
  ext x y
  rw [QUBSIM.controlled_apply, fib_apply, fib_apply]
  have hctl : ctl (Function.update y (Fin.natAdd 1 t) 0) = ctl y :=
    Function.update_of_ne (fun e => absurd (congrArg Fin.val e) (by simp; omega)) _ _
  have hrest : rest (Function.update y (Fin.natAdd 1 t) 0) = Function.update (rest y) t 0 := by
    funext j
    simp [rest, Function.update_apply]
  have hx : x (Fin.natAdd 1 t) = rest x t := rfl
  have hy : y (Fin.natAdd 1 t) = rest y t := rfl
  have hxr : (fun j => x (Fin.natAdd 1 j)) = rest x := rfl
  have hyr : (fun j => y (Fin.natAdd 1 j)) = rest y := rfl
  have hcx : x (Fin.castAdd n 0) = ctl x := rfl
  have hcy : y (Fin.castAdd n 0) = ctl y := rfl
  rw [hctl, hrest, hx, hy, hxr, hyr, hcx, hcy]
  by_cases hag : AgreeOff (Fin.natAdd 1 t) x y
  · obtain ⟨h0, h1⟩ := (agreeOff_natAdd t x y).1 hag
    rw [ite_eq_left hag, ite_eq_left h1, h0]
    rcases fin2_cases (ctl y) with hc | hc
    · rw [hc, ite_eq_right (by decide)]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
        Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]
      by_cases he : rest x = rest y
      · rw [he, one_apply_eq, one_apply_eq]
      · rw [one_apply_ne he, one_apply_ne]
        intro h
        exact he (by rw [eq_update_of_agree h1, h]; simp)
    · rw [hc, ite_eq_left rfl]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add]
  · rw [ite_eq_right hag]
    by_cases h0 : ctl x = ctl y
    · have h1 : ¬AgreeOff t (rest x) (rest y) := fun h => hag ((agreeOff_natAdd t x y).2 ⟨h0, h⟩)
      have hne : rest x ≠ rest y := fun h => h1 (h ▸ fun _ _ => rfl)
      rw [ite_eq_right h1, one_apply_ne hne, mul_zero, mul_zero, add_zero]
    · rcases fin2_cases (ctl x) with hx' | hx' <;> rcases fin2_cases (ctl y) with hy' | hy' <;>
        simp_all

/-! ## The controlled versions of single gates -/

lemma op1_eq_fib (A : Matrix (Fin 2) (Fin 2) ℂ) : op1 A = fib (0 : Fin 1) (fun _ => A) := by
  rw [← embed_w1, show w1 (0 : Fin 1) = Function.Embedding.refl (Fin 1) from
    Function.Embedding.ext fun i => Subsingleton.elim _ _, embed_refl]

/-- `controlled (op1 A)` as a `fib`. -/
lemma controlled_op1_fib (A : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled (op1 A) = fib (Fin.natAdd 1 (0 : Fin 1)) (fun z => if ctl z = 1 then A else 1) := by
  rw [op1_eq_fib, controlled_fib]

/-- `controlled (controlled (op1 A))` as a `fib`. -/
lemma controlled2_op1_fib (A : Matrix (Fin 2) (Fin 2) ℂ) :
    controlled (controlled (op1 A)) =
      fib (Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1)))
        (fun z => if ctl z = 1 then (if ctl (rest z) = 1 then A else 1) else 1) := by
  rw [controlled_op1_fib, controlled_fib]

lemma ctrl1_clean (u : Gate 1) :
    CleanImpl gateI (ctrlC u (0 : Fin ((1 + 1) + 1)) 1) (controlled u.mat) := by
  rw [cleanImpl_iff_J, show Circuit.eval gateI (ctrlC u (0 : Fin ((1 + 1) + 1)) 1) =
    MBU.gateOp (ctrlC u (0 : Fin ((1 + 1) + 1)) 1) from rfl, gateOp_ctrlC_fib u (by decide),
    ← op1_m2 u, controlled_op1_fib,
    show (1 : Fin ((1 + 1) + 1)) = Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 1)) from rfl]
  refine fib_J _ _ _ fun x => ?_
  rfl

lemma cc_clean (u : Gate 1) :
    CleanImpl gateI (mcNet (2 : Fin ((1 + (1 + 1)) + 1)) u 0 [1] [3])
      (controlled (controlled u.mat)) := by
  have hg : Good (2 : Fin ((1 + (1 + 1)) + 1)) 0 [1] [3] := by
    unfold Good
    decide
  rw [cleanImpl_iff_J, show Circuit.eval gateI (mcNet (2 : Fin ((1 + (1 + 1)) + 1)) u 0 [1] [3]) =
    MBU.gateOp (mcNet (2 : Fin ((1 + (1 + 1)) + 1)) u 0 [1] [3]) from rfl,
    gateOp_mcNet _ u [1] [3] 0 rfl hg, ← op1_m2 u, controlled2_op1_fib,
    show (2 : Fin ((1 + (1 + 1)) + 1)) =
      Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1))) from rfl]
  refine fib_J _ _ _ fun x => ?_
  have hw : ∀ w ∈ [(3 : Fin ((1 + (1 + 1)) + 1))], Fin.append x (fun _ => 0) w = 0 := by
    intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    rw [show (3 : Fin ((1 + (1 + 1)) + 1)) = Fin.natAdd (1 + (1 + 1)) (0 : Fin 1) from rfl,
      Fin.append_right]
  have hspec :=
    andQ_spec (2 : Fin ((1 + (1 + 1)) + 1)) [1] [3] 0 (Fin.append x fun _ => 0) rfl hg hw
  have h0 : Fin.append x (fun _ : Fin 1 => (0 : Fin 2)) 0 = ctl x := by
    rw [show (0 : Fin ((1 + (1 + 1)) + 1)) = Fin.castAdd 1 (Fin.castAdd (1 + 1) (0 : Fin 1)) from rfl,
      Fin.append_left]
  have h1 : Fin.append x (fun _ : Fin 1 => (0 : Fin 2)) 1 = ctl (rest x) := by
    rw [show (1 : Fin ((1 + (1 + 1)) + 1)) =
      Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 1))) from rfl, Fin.append_left]
  simp only [List.mem_singleton, forall_eq, h0, h1] at hspec
  by_cases hc : ctl x = 1 ∧ ctl (rest x) = 1
  · rw [ite_eq_left (hspec.2 hc), ite_eq_left hc.1, ite_eq_left hc.2]
  · rw [ite_eq_right (fun h => hc (hspec.1 h))]
    by_cases h0 : ctl x = 1
    · rw [ite_eq_left h0, ite_eq_right (fun h => hc ⟨h0, h⟩)]
    · rw [ite_eq_right h0]

/-- The Fredkin circuit on basis states (`SWAP` controlled by wire `0`, work wire `3` untouched). -/
lemma cswap_label : ∀ x : Qubits (1 + 2),
    (let y0 : Qubits ((1 + 2) + 1) := Fin.append x 0
     let y1 := Function.update y0 1 (y0 1 + y0 2)
     let y2 := Function.update y1 2 (y1 2 + y1 0 * y1 1)
     Function.update y2 1 (y2 1 + y2 2)) =
      Fin.append (Fin.append ![x 0]
        (if x 0 = 1 then ![x 2, x 1] else ![x 1, x 2])) 0 := by
  decide

lemma cswap_clean :
    CleanImpl gateI (ARITH.cnotC (2 : Fin ((1 + 2) + 1)) 1 ++ ncToffoli 0 1 2 ++ ARITH.cnotC 2 1)
      (controlled swapMat) := by
  refine cleanImpl_of_ket gateI _ _ fun x => ?_
  show act (MBU.gateOp _) _ = _
  rw [MBU.act_app, MBU.act_app, ARITH.act_cnotC (by decide), act_ncToffoli_ket (by decide)
    (by decide) (by decide), ARITH.act_cnotC (by decide), cswap_label x]
  have hx : x = Fin.append ![x 0] ![x 1, x 2] := by
    funext i
    fin_cases i <;> rfl
  conv_rhs => rw [hx]
  rw [← tensor_ket ![x 0] ![x 1, x 2], act_controlled_tensor,
    ← tensor_ket (Fin.append ![x 0] (if x 0 = 1 then ![x 2, x 1] else ![x 1, x 2])) (0 : Qubits 1),
    ← tensor_ket ![x 0]]
  congr 2
  rcases fin2_cases (x 0) with h | h
  · rw [ite_eq_right (show ¬(x 0 = 1) by rw [h]; decide), h]
    simp [act_one]
  · rw [ite_eq_left h, h]
    simp only [Fin.val_one, pow_one]
    exact (gate_actions.2.2.2.2.2 (x 1) (x 2)).symm

/-! ## Each gate -/

lemma good_cc : Good (2 : Fin ((1 + (1 + 1)) + 1)) 0 [1] [3] := by
  unfold Good
  decide

lemma ctrlCtrlGate_clean : ∀ {k : ℕ} (g : Gate k), 1 + k ≤ 2 →
    CleanImpl gateI (ctrlCtrlGate g) (controlled (controlled g.mat))
  | _, .H, _ => cc_clean Gate.H
  | _, .X, _ => cc_clean Gate.X
  | _, .phase φ, _ => cc_clean (Gate.phase φ)
  | _, .Ry θ, _ => cc_clean (Gate.Ry θ)
  | _, .SWAP, h => absurd h (by omega)
  | _, .ctrl g, h => absurd h (by have := gate_arity_pos g; omega)

lemma ctrlGate_clean : ∀ {k : ℕ} (g : Gate k), k ≤ 2 →
    CleanImpl gateI (ctrlGate g) (controlled g.mat)
  | _, .H, _ => ctrl1_clean Gate.H
  | _, .X, _ => ctrl1_clean Gate.X
  | _, .phase φ, _ => ctrl1_clean (Gate.phase φ)
  | _, .Ry θ, _ => ctrl1_clean (Gate.Ry θ)
  | _, .SWAP, _ => cswap_clean
  | _, .ctrl g, h => ctrlCtrlGate_clean g h

lemma size_cc (u : Gate 1) :
    Circuit.size (mcNet (2 : Fin ((1 + (1 + 1)) + 1)) u 0 [1] [3]) = 33 := by
  rw [size_mcNet _ u [1] [3] 0 rfl good_cc]
  rfl

lemma size_cswap :
    Circuit.size (ARITH.cnotC (2 : Fin ((1 + 2) + 1)) 1 ++ ncToffoli 0 1 2 ++ ARITH.cnotC 2 1) =
      18 := by
  rw [size_append, size_append, size_cnotC (by decide), size_ncToffoli (by decide) (by decide)
    (by decide)]

lemma size_ctrlCtrlGate_le : ∀ {k : ℕ} (g : Gate k), 1 + k ≤ 2 →
    Circuit.size (ctrlCtrlGate g) ≤ 33
  | _, .H, _ => (size_cc Gate.H).le
  | _, .X, _ => (size_cc Gate.X).le
  | _, .phase φ, _ => (size_cc (Gate.phase φ)).le
  | _, .Ry θ, _ => (size_cc (Gate.Ry θ)).le
  | _, .SWAP, h => absurd h (by omega)
  | _, .ctrl g, h => absurd h (by have := gate_arity_pos g; omega)

lemma size_ctrlGate_le : ∀ {k : ℕ} (g : Gate k), k ≤ 2 → Circuit.size (ctrlGate g) ≤ 33
  | _, .H, _ => (size_ctrlC Gate.H (by decide)).trans_le (by omega)
  | _, .X, _ => (size_ctrlC Gate.X (by decide)).trans_le (by omega)
  | _, .phase φ, _ => (size_ctrlC (Gate.phase φ) (by decide)).trans_le (by omega)
  | _, .Ry θ, _ => (size_ctrlC (Gate.Ry θ) (by decide)).trans_le (by omega)
  | _, .SWAP, _ => size_cswap.trans_le (by omega)
  | _, .ctrl g, h => size_ctrlCtrlGate_le g h

lemma twoQubit_ctrlCtrlGate : ∀ {k : ℕ} (g : Gate k), 1 + k ≤ 2 → TwoQubit (ctrlCtrlGate g)
  | _, .H, _ => twoQubit_mcNet _ _ _ _ _
  | _, .X, _ => twoQubit_mcNet _ _ _ _ _
  | _, .phase _, _ => twoQubit_mcNet _ _ _ _ _
  | _, .Ry _, _ => twoQubit_mcNet _ _ _ _ _
  | _, .SWAP, h => absurd h (by omega)
  | _, .ctrl g, h => absurd h (by have := gate_arity_pos g; omega)

lemma twoQubit_ctrlGate : ∀ {k : ℕ} (g : Gate k), k ≤ 2 → TwoQubit (ctrlGate g)
  | _, .H, _ => twoQubit_ctrlC _ _ _
  | _, .X, _ => twoQubit_ctrlC _ _ _
  | _, .phase _, _ => twoQubit_ctrlC _ _ _
  | _, .Ry _, _ => twoQubit_ctrlC _ _ _
  | _, .SWAP, _ => twoQubit_append.2 ⟨twoQubit_append.2 ⟨twoQubit_cnotC _ _,
      twoQubit_ncToffoli _ _ _⟩, twoQubit_cnotC _ _⟩
  | _, .ctrl g, h => twoQubit_ctrlCtrlGate g h

/-! ## Each instruction, and the whole circuit -/

lemma sumEmb_refl_eq_liftW {j n : ℕ} (w : Fin j ↪ Fin n) :
    sumEmb (Function.Embedding.refl (Fin 1)) w = QUBSIM.liftW w := by
  refine Function.Embedding.ext fun i => ?_
  refine Fin.addCases (fun c => ?_) (fun c => ?_) i
  · rw [sumEmb_castAdd, QUBSIM.liftW_left, Subsingleton.elim c 0]
    rfl
  · rw [sumEmb_natAdd, QUBSIM.liftW_right]

lemma ctrlInstr_clean {m : ℕ} (i : Instr Gate m) (hi : i.arity ≤ 2) :
    CleanImpl gateI (ctrlInstr i) (controlled (i.eval gateI)) := by
  have h := cleanImpl_place gateI (sumEmb (Function.Embedding.refl (Fin 1)) i.wires)
    (Function.Embedding.refl (Fin 1)) (ctrlGate_clean i.gate hi)
  have e : embed (sumEmb (Function.Embedding.refl (Fin 1)) i.wires) (controlled i.gate.mat) =
      controlled (i.eval gateI) := by
    rw [sumEmb_refl_eq_liftW, ← QUBSIM.controlled_embed]
    rfl
  rw [e] at h
  exact h

lemma ctrlCirc_cons {m : ℕ} (i : Instr Gate m) (C : Circuit Gate m) :
    ctrlCirc (i :: C) = ctrlInstr i ++ ctrlCirc C := by
  simp [ctrlCirc, List.flatMap_cons]

lemma ctrlCirc_clean {m : ℕ} (C : Circuit Gate m) (hT : TwoQubit C) :
    CleanImpl gateI (ctrlCirc C) (controlled (MBU.gateOp C)) := by
  induction C with
  | nil =>
    rw [show MBU.gateOp ([] : Circuit Gate m) = 1 from rfl, controlled_one]
    exact cleanImpl_nil' gateI
  | cons i C ih =>
    rw [ctrlCirc_cons, show MBU.gateOp (i :: C) = MBU.gateOp C * i.eval gateI from rfl,
      ← controlled_mul]
    exact cleanImpl_append gateI (ctrlInstr_clean i (hT i List.mem_cons_self))
      (ih fun j hj => hT j (List.mem_cons_of_mem _ hj))

lemma size_ctrlCirc_le {m : ℕ} (C : Circuit Gate m) (hT : TwoQubit C) :
    Circuit.size (ctrlCirc C) ≤ 33 * Circuit.size C := by
  induction C with
  | nil => exact le_refl _
  | cons i C ih =>
    rw [ctrlCirc_cons, size_append, ctrlInstr, size_mapWires]
    have h1 := size_ctrlGate_le i.gate (hT i List.mem_cons_self)
    have h2 := ih fun j hj => hT j (List.mem_cons_of_mem _ hj)
    have h3 : Circuit.size (i :: C) = Circuit.size C + 1 := rfl
    rw [h3]
    omega

lemma twoQubit_ctrlCirc {m : ℕ} (C : Circuit Gate m) (hT : TwoQubit C) :
    TwoQubit (ctrlCirc C) :=
  twoQubit_flatMap C _ fun i hi => twoQubit_mapWires _ (twoQubit_ctrlGate i.gate (hT i hi))

/-! ## Regrouping the work wires -/

lemma append_apply_val {a b : ℕ} (x : Qubits a) (y : Qubits b) (i : Fin (a + b)) :
    Fin.append x y i =
      if h : (i : ℕ) < a then x ⟨i, h⟩ else y ⟨i - a, by have := i.isLt; omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, dite_eq_left (by simp)]
    rfl
  · rw [Fin.append_right, dite_eq_right (by simp)]
    congr 1
    exact Fin.ext (by simp)

lemma regroup_label {d w : ℕ} (h : (1 + (d + w)) + 1 = (1 + d) + (w + 1)) (c : Qubits 1)
    (a : Qubits d) (q : Qubits w) (s : Qubits 1) :
    (Fin.append (Fin.append c a) (Fin.append q s)) ∘ (finCongr h).toEmbedding =
      Fin.append (Fin.append c (Fin.append a q)) s := by
  funext i
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, finCongr_apply, append_apply_val,
    Fin.val_cast]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega)

lemma zero_eq_append_zero {w : ℕ} : (0 : Qubits (w + 1)) = Fin.append (0 : Qubits w) 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

lemma embed_finCongr_apply {a b : ℕ} (h : a = b) (M : Op a) (z y : Qubits b) :
    embed (finCongr h).toEmbedding M z y = M (z ∘ (finCongr h).toEmbedding)
      (y ∘ (finCongr h).toEmbedding) := by
  rw [embed_apply, ite_eq_left]
  intro j hj
  exact (hj ((finCongr h).symm j) (by simp)).elim

lemma ctrlCircW_clean {d w : ℕ} (C : Circuit Gate (d + w)) (U : Op d) (hT : TwoQubit C)
    (hC : CleanImpl gateI C U) : CleanImpl gateI (ctrlCircW C) (controlled U) := by
  have h1 := ctrlCirc_clean C hT
  rw [cleanImpl_iff_J] at h1 hC ⊢
  have hE : ∀ (Z : Qubits (1 + (d + w))) (s : Qubits 1) (X : Qubits (1 + (d + w))),
      Circuit.eval gateI (ctrlCirc C) (Fin.append Z s) (Fin.append X 0) =
        if s = 0 then controlled (MBU.gateOp C) Z X else 0 := by
    intro Z s X
    have := congrFun (congrFun h1 (Fin.append Z s)) X
    rw [mul_J_apply, J_mul_apply] at this
    rw [this]
    have hd : dataOf (Fin.append Z s) = Z := funext fun i => Fin.append_left _ _ _
    have hw : (∀ j, Fin.append Z s (Fin.natAdd (1 + (d + w)) j) = 0) ↔ s = 0 := by
      simp only [Fin.append_right]
      exact ⟨fun h => funext h, fun h j => by rw [h]; rfl⟩
    simp only [hd, hw]
  have hG : ∀ (a : Qubits d) (q : Qubits w) (u : Qubits d),
      MBU.gateOp C (Fin.append a q) (Fin.append u 0) = if q = 0 then U a u else 0 := by
    intro a q u
    have := congrFun (congrFun hC (Fin.append a q)) u
    rw [mul_J_apply, J_mul_apply] at this
    rw [show MBU.gateOp C = Circuit.eval gateI C from rfl, this]
    have hd : dataOf (Fin.append a q) = a := funext fun i => Fin.append_left _ _ _
    have hw : (∀ j, Fin.append a q (Fin.natAdd d j) = 0) ↔ q = 0 := by
      simp only [Fin.append_right]
      exact ⟨fun h => funext h, fun h j => by rw [h]; rfl⟩
    simp only [hd, hw]
  rw [ctrlCircW, AE.eval_mapWires]
  ext z x
  rw [mul_J_apply, J_mul_apply, embed_finCongr_apply]
  obtain ⟨p, r, rfl⟩ : ∃ (p : Qubits (1 + d)) (r : Qubits (w + 1)), z = Fin.append p r :=
    ⟨_, _, (append_data_work z).symm⟩
  obtain ⟨c, a, rfl⟩ : ∃ (c : Qubits 1) (a : Qubits d), p = Fin.append c a :=
    ⟨_, _, (append_data_work p).symm⟩
  obtain ⟨q, s, rfl⟩ : ∃ (q : Qubits w) (s : Qubits 1), r = Fin.append q s :=
    ⟨_, _, (append_data_work r).symm⟩
  obtain ⟨c', a', rfl⟩ : ∃ (c' : Qubits 1) (a' : Qubits d), x = Fin.append c' a' :=
    ⟨_, _, (append_data_work x).symm⟩
  rw [zero_eq_append_zero, regroup_label, regroup_label, hE]
  have hd : dataOf (Fin.append (Fin.append c a) (Fin.append q s)) = Fin.append c a :=
    funext fun i => Fin.append_left _ _ _
  have hw : (∀ j, Fin.append q s j = 0) ↔ q = 0 ∧ s = 0 := by
    constructor
    · intro h
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩
      · have := h (Fin.castAdd 1 j)
        rwa [Fin.append_left] at this
      · have := h (Fin.natAdd w j)
        rwa [Fin.append_right] at this
    · rintro ⟨rfl, rfl⟩ j
      rw [← zero_eq_append_zero]
      rfl
  simp only [hd, QUBSIM.controlled_apply, Fin.append_left, Fin.append_right]
  rw [hG]
  have hr1 : (fun j => Fin.append c (Fin.append a q) (Fin.natAdd 1 j)) = Fin.append a q :=
    funext fun j => Fin.append_right _ _ _
  have hr2 : (fun j => Fin.append c' (Fin.append a' (0 : Qubits w)) (Fin.natAdd 1 j)) =
      Fin.append a' 0 := funext fun j => Fin.append_right _ _ _
  have hr3 : (fun j => Fin.append c a (Fin.natAdd 1 j)) = a := funext fun j => Fin.append_right _ _ _
  have hr4 : (fun j => Fin.append c' a' (Fin.natAdd 1 j)) = a' :=
    funext fun j => Fin.append_right _ _ _
  rw [hr1, hr2, hr3, hr4]
  have hone : (1 : Op (d + w)) (Fin.append a q) (Fin.append a' 0) =
      if q = 0 then (1 : Op d) a a' else 0 := by
    by_cases hq : q = 0
    · subst hq
      rw [ite_eq_left rfl]
      by_cases ha : a = a'
      · rw [ha, one_apply_eq, one_apply_eq]
      · rw [one_apply_ne ha, one_apply_ne]
        intro h
        exact ha (funext fun j => by simpa [Fin.append_left] using congrFun h (Fin.castAdd w j))
    · rw [ite_eq_right hq, one_apply_ne]
      intro h
      apply hq
      funext j
      have := congrFun h (Fin.natAdd d j)
      simpa [Fin.append_right] using this
  rw [hone]
  simp only [hw]
  by_cases hs : s = 0 <;> by_cases hq : q = 0 <;> simp [hs, hq]

/-! ## Claim (4) -/

/-- **Claim (4)**: controlled circuits. -/
theorem controlledCircuit_claim : ControlledCircuit := by
  refine ⟨fun m C hT => ⟨ctrlCirc_clean C hT, size_ctrlCirc_le C hT, twoQubit_ctrlCirc C hT,
      Circuit.eval_inverse _ _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).2) C,
      size_inverse _ C, twoQubit_inverse _ hT⟩,
    fun d w C U hT hC => ⟨ctrlCircW_clean C U hT hC, ?_, ?_⟩⟩
  · rw [ctrlCircW, size_mapWires]
    exact size_ctrlCirc_le C hT
  · exact twoQubit_mapWires _ (twoQubit_ctrlCirc C hT)

end

end QCertBench.MCGATE
