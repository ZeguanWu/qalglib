import QCertBench.SSOORACLE.Count

/-!
# SSOORACLE: the controlled `C` (factors F5 and F7; issue SSO-20)

`controlled (Z Y X) = (1 ⊗ Z) controlled(Y) (1 ⊗ X)` when `Z X = 1` (`controlled_conj`). In
`C = O_val M O_val` with its copies (`cProg`), the CNOT copies and the two value-oracle calls undo
each other (`zp_mul_xp`), so only the gates of `M` need a control (MCGATE's `ctrlCirc`), and no
controlled oracle call is used. The extra work qubit of `ctrlCirc` is moved behind `C`'s work
register (`cleanImpl_regroup`, MCGATE's `ctrlCircW_clean` for any middle part). Placed in the
select's register, `cFac` implements `controlled (1 ⊗ uR C)`; its inverse program implements
`controlled (1 ⊗ uR C†)` (`cleanImpl_cxhFac`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)

noncomputable section

/-! ## Controlling the middle of a conjugation -/

lemma split1 {N : ℕ} (y : Qubits (1 + N)) :
    y = Fin.append ![y (Fin.castAdd N 0)] (fun i => y (Fin.natAdd 1 i)) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := y)]
  congr 1
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

lemma controlled_conj {N : ℕ} (X Y Z : Op N) (hZX : Z * X = 1) :
    kron (1 : Op 1) Z * (controlled Y * kron (1 : Op 1) X) = controlled (Z * (Y * X)) := by
  apply AA.op_ext
  intro y
  obtain ⟨a, r, rfl⟩ : ∃ (a : Fin 2) (r : Qubits N), y = Fin.append ![a] r := ⟨_, _, split1 y⟩
  rw [← tensor_ket, AA.act_mul_apply, AA.act_mul_apply, LTQLSP.act_kron, act_one_apply,
    act_controlled_tensor, LTQLSP.act_kron, act_one_apply, act_controlled_tensor]
  congr 1
  rcases EXACTUNIV.fin2_cases a with rfl | rfl
  · rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, pow_zero, pow_zero, act_one_apply, act_one_apply,
      ← AA.act_mul_apply, hZX, act_one_apply]
  · rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one, pow_one, AA.act_mul_apply, AA.act_mul_apply]

/-- The wires of `N` qubits between the control and the extra work qubit. -/
def midEmb (N : ℕ) : Fin N ↪ Fin ((1 + N) + 1) := (Fin.natAddEmb 1).trans (Fin.castAddEmb 1)

lemma embed_midEmb {N : ℕ} (X : Op N) :
    embed (midEmb N) X = kron (kron (1 : Op 1) X) (1 : Op 1) := by
  rw [midEmb, AE.embed_trans, DENSITY.embed_natAddEmb_eq_kron, DENSITY.embed_castAddEmb_eq_kron]

/-- **Controlling only the middle of a conjugation.** -/
theorem cleanImpl_ctrlConj {G : ℕ → Type} {I : ∀ k, G k → Op k} {N : ℕ} (X Z : Circuit G N)
    (D : Circuit G ((1 + N) + 1)) (Y : Op N) (hD : MCGATE.CleanImpl I D (controlled Y))
    (hZX : Circuit.eval I Z * Circuit.eval I X = 1) :
    MCGATE.CleanImpl I (X.mapWires (midEmb N) ++ D ++ Z.mapWires (midEmb N))
      (controlled (Circuit.eval I Z * (Y * Circuit.eval I X))) := by
  have hmid : ∀ C : Circuit G N, MCGATE.CleanImpl I (C.mapWires (midEmb N))
      (kron (1 : Op 1) (Circuit.eval I C)) := by
    intro C ψ
    rw [AE.eval_mapWires, embed_midEmb, LTQLSP.act_kron, act_one_apply]
  have h := MCGATE.cleanImpl_append (I := I) (MCGATE.cleanImpl_append (I := I) (hmid X) hD) (hmid Z)
  rw [controlled_conj _ _ _ hZX] at h
  exact h

/-- **Regrouping the work wires** (MCGATE's `ctrlCircW_clean`, for any circuit that implements
`controlled V` with one extra work qubit, `V` a clean implementation of `U`). -/
theorem cleanImpl_regroup {G : ℕ → Type} (I : ∀ k, G k → Op k) {d w : ℕ}
    (D : Circuit G ((1 + (d + w)) + 1)) (V : Op (d + w)) (U : Op d)
    (h1 : MCGATE.CleanImpl I D (controlled V))
    (hC : V * EXACTUNIV.J d w = EXACTUNIV.J d w * U) :
    MCGATE.CleanImpl I
      (D.mapWires (finCongr (by omega : (1 + (d + w)) + 1 = (1 + d) + (w + 1))).toEmbedding)
      (controlled U) := by
  rw [MCGATE.cleanImpl_iff_J] at h1 ⊢
  have hE : ∀ (Z : Qubits (1 + (d + w))) (s : Qubits 1) (X : Qubits (1 + (d + w))),
      Circuit.eval I D (Fin.append Z s) (Fin.append X 0) =
        if s = 0 then controlled V Z X else 0 := by
    intro Z s X
    have := congrFun (congrFun h1 (Fin.append Z s)) X
    rw [MCGATE.mul_J_apply, MCGATE.J_mul_apply] at this
    rw [this]
    have hd : EXACTUNIV.dataOf (Fin.append Z s) = Z := funext fun i => Fin.append_left _ _ _
    have hw : (∀ j, Fin.append Z s (Fin.natAdd (1 + (d + w)) j) = 0) ↔ s = 0 := by
      simp only [Fin.append_right]
      exact ⟨fun h => funext h, fun h j => by rw [h]; rfl⟩
    simp only [hd, hw]
  have hG : ∀ (a : Qubits d) (q : Qubits w) (u : Qubits d),
      V (Fin.append a q) (Fin.append u 0) = if q = 0 then U a u else 0 := by
    intro a q u
    have := congrFun (congrFun hC (Fin.append a q)) u
    rw [MCGATE.mul_J_apply, MCGATE.J_mul_apply] at this
    rw [this]
    have hd : EXACTUNIV.dataOf (Fin.append a q) = a := funext fun i => Fin.append_left _ _ _
    have hw : (∀ j, Fin.append a q (Fin.natAdd d j) = 0) ↔ q = 0 := by
      simp only [Fin.append_right]
      exact ⟨fun h => funext h, fun h j => by rw [h]; rfl⟩
    simp only [hd, hw]
  rw [AE.eval_mapWires]
  ext z x
  rw [MCGATE.mul_J_apply, MCGATE.J_mul_apply, MCGATE.embed_finCongr_apply]
  obtain ⟨p, r, rfl⟩ : ∃ (p : Qubits (1 + d)) (r : Qubits (w + 1)), z = Fin.append p r :=
    ⟨_, _, (MCGATE.append_data_work z).symm⟩
  obtain ⟨c, a, rfl⟩ : ∃ (c : Qubits 1) (a : Qubits d), p = Fin.append c a :=
    ⟨_, _, (MCGATE.append_data_work p).symm⟩
  obtain ⟨q, s, rfl⟩ : ∃ (q : Qubits w) (s : Qubits 1), r = Fin.append q s :=
    ⟨_, _, (MCGATE.append_data_work r).symm⟩
  obtain ⟨c', a', rfl⟩ : ∃ (c' : Qubits 1) (a' : Qubits d), x = Fin.append c' a' :=
    ⟨_, _, (MCGATE.append_data_work x).symm⟩
  rw [MCGATE.zero_eq_append_zero, MCGATE.regroup_label, MCGATE.regroup_label, hE]
  have hd : EXACTUNIV.dataOf (Fin.append (Fin.append c a) (Fin.append q s)) = Fin.append c a :=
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
      rw [← MCGATE.zero_eq_append_zero]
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

/-! ## `C`: the copies and the two oracle calls undo each other -/

variable {n p w : ℕ}

lemma val_mul_self {code : Sparse.ValueCode p} {A : Op n} {Ov : Op (n + n + p)}
    (hO : IsValXor code A Ov) : Ov * Ov = 1 := by
  obtain ⟨-, c, -, hact⟩ := hO
  apply AA.op_ext
  intro y
  rw [← Fin.append_castAdd_natAdd (f := y), ← Fin.append_castAdd_natAdd
    (f := fun i => y (Fin.castAdd p i))]
  rw [AA.act_mul_apply, hact, hact, act_one_apply]
  congr 2
  funext k
  rw [add_assoc, fin2_add_self, add_zero]

lemma cnot_mul_self {N : ℕ} {c t : Fin N} (h : c ≠ t) :
    MBU.gateOp (cnot c t) * MBU.gateOp (cnot c t) = 1 := by
  apply AA.op_ext
  intro y
  rw [AA.act_mul_apply, act_cnot h, act_cnot h, act_one_apply, Function.update_self,
    Function.update_of_ne h, Function.update_idem, add_assoc, fin2_add_self, add_zero,
    Function.update_eq_self]

lemma mul_palin {M : Type*} [Monoid M] (a b c d : M) (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (hd : d * d = 1) : a * (b * (c * d)) * (d * (c * (b * a))) = 1 := by
  simp only [mul_assoc]
  rw [← mul_assoc d d, hd, one_mul, ← mul_assoc c c, hc, one_mul, ← mul_assoc b b, hb, one_mul, ha]

lemma postC_mul_preC : MBU.gateOp (postC n p w) * MBU.gateOp (preC n p w) = 1 := by
  have hpre : MBU.gateOp (preC n p w) = MBU.gateOp (cnot (cU n p w) (dQ n p w)) *
      (MBU.gateOp (cnot (dQ n p w) (cU n p w)) * (MBU.gateOp (cnot (dT n p w) (cT n p w)) *
        MBU.gateOp (cnot (dB n p w) (cB n p w)))) := by
    simp only [preC, MBU.gateOp, Circuit.eval_append]
  have hpost : MBU.gateOp (postC n p w) = MBU.gateOp (cnot (dB n p w) (cB n p w)) *
      (MBU.gateOp (cnot (dT n p w) (cT n p w)) * (MBU.gateOp (cnot (dQ n p w) (cU n p w)) *
        MBU.gateOp (cnot (cU n p w) (dQ n p w)))) := by
    simp only [postC, MBU.gateOp, Circuit.eval_append]
  rw [hpre, hpost]
  exact mul_palin _ _ _ _ (cnot_mul_self ne_dB_cB) (cnot_mul_self ne_dT_cT)
    (cnot_mul_self ne_dQ_cU) (cnot_mul_self (Ne.symm ne_dQ_cU))

/-- The value-oracle instruction of `C`. -/
def valI (n p w : ℕ) : Instr (QSym Box (size n p) access) (Rg n + WC p w) :=
  ⟨Sum.inr ⟨Box.val, BoxSym.fwd⟩, eV n p w⟩

/-- `X = O_val · pre` and `Z = post · O_val` (time order: `pre` first). -/
def cXp (n p w : ℕ) : Program Box (size n p) access (Rg n + WC p w) :=
  Program.ofCircuit (preC n p w) ++ [valI n p w]
def cZp (n p w : ℕ) : Program Box (size n p) access (Rg n + WC p w) :=
  [valI n p w] ++ Program.ofCircuit (postC n p w)

lemma cProg_split (M : Circuit Gate (WC p w)) :
    cProg n p M = cXp n p w ++ Program.ofCircuit (M.mapWires (Fin.natAddEmb (Rg n))) ++ cZp n p w := by
  simp only [cProg, cXp, cZp, valI, List.append_assoc]

lemma zp_mul_xp {code : Sparse.ValueCode p} {A : Op n} {O : ∀ i, Op (size n p i)}
    (hO : IsValXor code A (O .val)) :
    Circuit.eval (interp O) (cZp n p w) * Circuit.eval (interp O) (cXp n p w) = 1 := by
  have hv : Circuit.eval (interp O) [valI n p w] = embed (eV n p w) (O .val : Op ((n + n) + p)) := by
    show 1 * _ = _
    rw [one_mul]
    rfl
  have hvv : (O .val : Op ((n + n) + p)) * (O .val : Op ((n + n) + p)) = 1 := val_mul_self hO
  have hee : embed (eV n p w) (O .val : Op ((n + n) + p)) * embed (eV n p w) (O .val : Op ((n + n) + p)) =
      1 :=
    (embed_mul (eV n p w) (O .val : Op ((n + n) + p)) (O .val : Op ((n + n) + p))).symm.trans
      ((congrArg (embed (eV n p w)) hvv).trans (embed_one _))
  rw [cZp, cXp, Circuit.eval_append, Circuit.eval_append, eval_ofCircuit', eval_ofCircuit', hv,
    mul_assoc, ← mul_assoc (embed (eV n p w) (O .val : Op ((n + n) + p))), hee, one_mul,
    postC_mul_preC]

/-! ## The controlled `C` -/

/-- `R₁R₂q₃q₄` in the register `5 + sys n` (labels and system). -/
def e5 (n : ℕ) : Fin (Rg n) ↪ Fin (5 + sys n) := (rgEmb n).trans (Fin.natAddEmb 5)

lemma embed_e5 (X : Op (Rg n)) : embed (e5 n) X = kron (1 : Op 5) (uR X) := by
  rw [e5, embed_trans_natAdd, embed_rgEmb]
  rfl

/-- `C`'s register placed in `(5 + sys n) + WC`. -/
def eC (n p w : ℕ) : Fin (Rg n + WC p w) ↪ Fin ((5 + sys n) + WC p w) :=
  MCGATE.sumEmb (e5 n) (Function.Embedding.refl _)

/-- `M` on `C`'s work register, placed. -/
def cMid (n : ℕ) (M : Circuit Gate (WC p w)) : Circuit Gate ((5 + sys n) + WC p w) :=
  (M.mapWires (Fin.natAddEmb (Rg n))).mapWires (eC n p w)

/-- **The controlled `C`** on `D + (WC + 1)`: `X`, `ctrl(M)`, `Z`, with the extra work qubit of
`ctrlCirc` moved behind `C`'s work register. -/
def ccProg (n p : ℕ) (M : Circuit Gate (WC p w)) :
    Program Box (size n p) access (Dr n + (WC p w + 1)) :=
  (((cXp n p w).mapWires (eC n p w)).mapWires (midEmb _) ++
      Program.ofCircuit (MCGATE.ctrlCirc (cMid n M)) ++
      ((cZp n p w).mapWires (eC n p w)).mapWires (midEmb _)).mapWires
    (finCongr (by omega :
      (1 + ((5 + sys n) + WC p w)) + 1 = (1 + (5 + sys n)) + (WC p w + 1))).toEmbedding

theorem cleanImpl_ccProg {code : Sparse.ValueCode p} {s : ℝ} {g : ℂ → ℂ} {CM : ℕ}
    {M : Circuit Gate (WC p w)} (hM : IsArith code s g CM M) {A : Op n} {O : ∀ i, Op (size n p i)}
    (hO : IsValXor code A (O .val)) :
    MCGATE.CleanImpl (interp O) (ccProg n p M) (controlled (kron (1 : Op 5) (uR (cOp hM hO)))) := by
  have hT : MCGATE.TwoQubit (cMid n M) :=
    MCGATE.twoQubit_mapWires _ (MCGATE.twoQubit_mapWires _ hM.1)
  have hD : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit (MCGATE.ctrlCirc (cMid n M)) : Program Box (size n p) access _)
      (controlled (MBU.gateOp (cMid n M))) := cleanImpl_ofCircuit (MCGATE.ctrlCirc_clean _ hT)
  have hZX : Circuit.eval (interp O) ((cZp n p w).mapWires (eC n p w)) *
      Circuit.eval (interp O) ((cXp n p w).mapWires (eC n p w)) = 1 := by
    rw [AE.eval_mapWires, AE.eval_mapWires, ← embed_mul, zp_mul_xp hO, embed_one]
  have hA := cleanImpl_ctrlConj _ _ _ _ hD hZX
  have hP : Circuit.eval (interp O) ((cProg n p M).mapWires (eC n p w)) *
      EXACTUNIV.J (5 + sys n) (WC p w) = EXACTUNIV.J (5 + sys n) (WC p w) * embed (e5 n) (cOp hM hO) :=
    (MCGATE.cleanImpl_iff_J _ _ _).1
      (MCGATE.cleanImpl_place (interp O) (e5 n) (Function.Embedding.refl _) (cleanImpl_cProg hM hO))
  have hV : Circuit.eval (interp O) ((cProg n p M).mapWires (eC n p w)) =
      Circuit.eval (interp O) ((cZp n p w).mapWires (eC n p w)) *
        (MBU.gateOp (cMid n M) * Circuit.eval (interp O) ((cXp n p w).mapWires (eC n p w))) := by
    rw [AE.eval_mapWires, AE.eval_mapWires, AE.eval_mapWires, cMid, MBU.gateOp, AE.eval_mapWires,
      cProg_split, Circuit.eval_append, Circuit.eval_append, eval_ofCircuit', embed_mul, embed_mul]
  rw [hV] at hP
  have h := cleanImpl_regroup (interp O) _ _ _ hA hP
  rw [embed_e5] at h
  exact h

/-! ## Block form, placement and inverse -/

lemma blk_ctrlK (X : Op (sys n)) :
    Blk (controlled (kron (1 : Op 5) X)) (fun q _ => if q = 1 then X else 1) := by
  intro q l φ
  rw [act_controlled_tensor]
  congr 1
  rcases EXACTUNIV.fin2_cases q with rfl | rfl
  · dsimp only
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, pow_zero, act_one_apply,
      ite_eq_right (show ¬((0 : Fin 2) = 1) by decide), act_one_apply]
  · dsimp only
    rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one, LTQLSP.act_kron, act_one_apply,
      ite_eq_left rfl]

lemma uR_conjTranspose (B : Op (Rg n)) : (uR B)ᴴ = uR Bᴴ := by
  rw [uR, uR, SSOLCU.unassoc, SSOLCU.unassoc, conjTranspose_reindex, DENSITY.kron_conjTranspose,
    conjTranspose_one]

/-- F5: the controlled `C` in the select's register, its work on the wires `f`. -/
def cFac {wk : ℕ} (n p : ℕ) (M : Circuit Gate (WC p w)) (f : Fin (WC p w + 1) ↪ Fin wk) :
    Program Box (size n p) access (Dr n + wk) :=
  (ccProg n p M).mapWires (MCGATE.sumEmb (Function.Embedding.refl (Fin (Dr n))) f)

/-- F7: the inverse program of `cFac`. -/
def cxhFac {wk : ℕ} (n p : ℕ) (M : Circuit Gate (WC p w)) (f : Fin (WC p w + 1) ↪ Fin wk) :
    Program Box (size n p) access (Dr n + wk) :=
  Circuit.inverse qadj (cFac n p M f)

section Fac

variable {code : Sparse.ValueCode p} {s : ℝ} {g : ℂ → ℂ} {CM : ℕ} {M : Circuit Gate (WC p w)}
  {A : Op n} {O : ∀ i, Op (size n p i)}

theorem cleanImpl_cFac (hM : IsArith code s g CM M) (hO : IsValXor code A (O .val)) {wk : ℕ}
    (f : Fin (WC p w + 1) ↪ Fin wk) :
    MCGATE.CleanImpl (interp O) (cFac n p M f) (controlled (kron (1 : Op 5) (uR (cOp hM hO)))) := by
  have h := MCGATE.cleanImpl_place (interp O) (Function.Embedding.refl (Fin (Dr n))) f
    (cleanImpl_ccProg hM hO)
  rw [embed_refl] at h
  exact h

theorem cleanImpl_cxhFac (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ)
    (hM : IsArith code s g CM M) (hO : IsValXor code A (O .val)) {wk : ℕ}
    (f : Fin (WC p w + 1) ↪ Fin wk) :
    MCGATE.CleanImpl (interp O) (cxhFac n p M f)
      (controlled (kron (1 : Op 5) (uR (cOp hM hO)ᴴ))) := by
  have h := cleanImpl_cFac hM hO f
  have hu := isU_of_cleanImpl h (Circuit.eval_mem_unitaryGroup _ (interp_mem_unitaryGroup hU) _)
  have h' := cleanImpl_inv hU hO hu h
  rw [controlled_conjTranspose, DENSITY.kron_conjTranspose, conjTranspose_one, uR_conjTranspose] at h'
  exact h'

end Fac

/-! ## Counts -/

lemma size_preC_le : Circuit.size (preC n p w) ≤ 4 := by
  rw [preC, MCGATE.size_append, MCGATE.size_append, MCGATE.size_append]
  have h1 : Circuit.size (cnot (dB n p w) (cB n p w)) ≤ 1 := size_ctrlC_le _ _ _
  have h2 : Circuit.size (cnot (dT n p w) (cT n p w)) ≤ 1 := size_ctrlC_le _ _ _
  have h3 : Circuit.size (cnot (dQ n p w) (cU n p w)) ≤ 1 := size_ctrlC_le _ _ _
  have h4 : Circuit.size (cnot (cU n p w) (dQ n p w)) ≤ 1 := size_ctrlC_le _ _ _
  omega

lemma size_postC_le : Circuit.size (postC n p w) ≤ 4 := by
  rw [postC, MCGATE.size_append, MCGATE.size_append, MCGATE.size_append]
  have h1 : Circuit.size (cnot (dB n p w) (cB n p w)) ≤ 1 := size_ctrlC_le _ _ _
  have h2 : Circuit.size (cnot (dT n p w) (cT n p w)) ≤ 1 := size_ctrlC_le _ _ _
  have h3 : Circuit.size (cnot (dQ n p w) (cU n p w)) ≤ 1 := size_ctrlC_le _ _ _
  have h4 : Circuit.size (cnot (cU n p w) (dQ n p w)) ≤ 1 := size_ctrlC_le _ _ _
  omega

lemma twoQubit_preC : MCGATE.TwoQubit (preC n p w) :=
  MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2
    ⟨MCGATE.twoQubit_ctrlC _ _ _, MCGATE.twoQubit_ctrlC _ _ _⟩, MCGATE.twoQubit_ctrlC _ _ _⟩,
    MCGATE.twoQubit_ctrlC _ _ _⟩

lemma twoQubit_postC : MCGATE.TwoQubit (postC n p w) :=
  MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2
    ⟨MCGATE.twoQubit_ctrlC _ _ _, MCGATE.twoQubit_ctrlC _ _ _⟩, MCGATE.twoQubit_ctrlC _ _ _⟩,
    MCGATE.twoQubit_ctrlC _ _ _⟩

lemma calls_ccProg (M : Circuit Gate (WC p w)) (i : Box) (c : Call) :
    Program.calls i c (ccProg n p M) = if i = Box.val ∧ c = Call.fwd then 2 else 0 := by
  simp only [ccProg, cXp, cZp, calls_mapWires, calls_append, calls_ofCircuit]
  cases i <;> cases c <;> rfl

lemma gateCount_ccProg {code : Sparse.ValueCode p} {s : ℝ} {g : ℂ → ℂ} {CM : ℕ}
    {M : Circuit Gate (WC p w)} (hM : IsArith code s g CM M) :
    gateCount (ccProg n p M) ≤ 33 * CM + 8 := by
  have hT : MCGATE.TwoQubit (cMid n M) :=
    MCGATE.twoQubit_mapWires _ (MCGATE.twoQubit_mapWires _ hM.1)
  have h1 := MCGATE.size_ctrlCirc_le _ hT
  have h1' : Circuit.size (cMid n M) = Circuit.size M := by
    rw [cMid, MCGATE.size_mapWires, MCGATE.size_mapWires]
  have h2 := hM.2.1
  have h3 := size_preC_le (n := n) (p := p) (w := w)
  have h4 := size_postC_le (n := n) (p := p) (w := w)
  have h0 : gateCount [valI n p w] = 0 := rfl
  simp only [ccProg, cXp, cZp, gateCount_mapWires, gateCount_append, gateCount_ofCircuit, h0]
  omega

lemma gatesTwoQubit_ccProg {code : Sparse.ValueCode p} {s : ℝ} {g : ℂ → ℂ} {CM : ℕ}
    {M : Circuit Gate (WC p w)} (hM : IsArith code s g CM M) : GatesTwoQubit (ccProg n p M) := by
  have hT : MCGATE.TwoQubit (cMid n M) :=
    MCGATE.twoQubit_mapWires _ (MCGATE.twoQubit_mapWires _ hM.1)
  have hv : GatesTwoQubit [valI n p w] := gatesTwoQubit_box _ _
  refine gatesTwoQubit_mapWires _ (gatesTwoQubit_append (gatesTwoQubit_append ?_ ?_) ?_)
  · exact gatesTwoQubit_mapWires _ (gatesTwoQubit_mapWires _
      (gatesTwoQubit_append (gatesTwoQubit_ofCircuit twoQubit_preC) hv))
  · exact gatesTwoQubit_ofCircuit (MCGATE.twoQubit_ctrlCirc _ hT)
  · exact gatesTwoQubit_mapWires _ (gatesTwoQubit_mapWires _
      (gatesTwoQubit_append hv (gatesTwoQubit_ofCircuit twoQubit_postC)))

end

end QCertBench.SSOORACLE
