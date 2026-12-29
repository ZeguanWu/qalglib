import QAlgLib.EXACTAMP.Sanity
import QAlgLib.EXACTAMP.Amplify
import QAlgLib.CTMODEL.Main
import QAlgLib.MCGATE.Main

/-!
# EXACTAMP: the signal rotations in Clifford+T (Lemma V.3)

YZZ26 p. 8, in the order of the printed proof.

* **The decomposition.** GSLW (their Fig. 1b and the equation before Lemma 19) write
  `e^{iφ(2Π−I)} = C_ΠNOT (I ⊗ e^{−iφσ_z}) C_ΠNOT` on a fresh ancilla in `|0⟩`. With `Π = |0^a⟩⟨0^a|`
  the two `C_ΠNOT` gates are Toffoli gates with `a` controls on `0` (`toff_rz_toff`).
* **The Toffoli gate** is exact with at most `14(a − 1)` `T` gates and `a − 1` clean ancillas
  (`ctToff`): item `MCGATE`'s network (Nielsen–Chuang Fig. 4.10) written with item `CTMODEL`'s
  Toffoli gates of 7 `T` gates each.
* **The `Rz` gate** `e^{−iφσ_z} ∈ SU(2)` is approximated by Lemma II.5, the flagged hypothesis
  (`exists_rotProg`).
* **The sequence.** The `M` errors add up (`implementsWithin_seqOp`).
-/

namespace QAlgLib.EXACTAMP

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### The Toffoli gate -/

section Toffoli

variable {N : ℕ}

/-- An `X` on each wire of `zs` (item `MCGATE`'s `xOn`). -/
def ctXOn (zs : List (Fin N)) : Program N :=
  zs.flatMap fun j => ctX j

/-- Item `MCGATE`'s `mcNet t X` (Nielsen–Chuang Fig. 4.10) in Clifford+T. -/
def ctNet (t : Fin N) : Fin N → List (Fin N) → List (Fin N) → Program N
  | acc, c :: cs, w :: ws => ctToffoli acc c w ++ ctNet t w cs ws ++ ctToffoli acc c w
  | acc, _, _ => ctCNOT acc t

/-- Item `MCGATE`'s `mcGate t X` in Clifford+T. -/
def ctGate (t : Fin N) : List (Fin N) → List (Fin N) → Program N
  | [], _ => ctX t
  | c :: cs, ws => ctNet t c cs ws

lemma progOp_ctX_gateOp (j : Fin N) : progOp (ctX j) = MBU.gateOp (MBU.oneC Gate.X j) := by
  rw [progOp_ctX, MBU.oneC, MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
  rfl

lemma tCount_ctX (j : Fin N) : tCount (ctX j) = 0 := rfl

lemma progOp_ctXOn (zs : List (Fin N)) : progOp (ctXOn zs) = MBU.gateOp (MCGATE.xOn zs) := by
  induction zs with
  | nil => rfl
  | cons j zs ih =>
    rw [ctXOn, MCGATE.xOn, List.flatMap_cons, List.flatMap_cons, progOp_append, gateOp_append,
      progOp_ctX_gateOp]
    exact congrArg (· * _) ih

lemma tCount_ctXOn (zs : List (Fin N)) : tCount (ctXOn zs) = 0 := by
  induction zs with
  | nil => rfl
  | cons j zs ih =>
    rw [ctXOn, List.flatMap_cons, tCount_append, tCount_ctX, zero_add]
    exact ih

lemma progOp_ctNet (t : Fin N) : ∀ (cs ws : List (Fin N)) (acc : Fin N),
    progOp (ctNet t acc cs ws) = MBU.gateOp (MCGATE.mcNet t Gate.X acc cs ws)
  | [], _, acc => by
    simp only [ctNet, MCGATE.mcNet]
    exact progOp_ctCNOT_gateOp acc t
  | _ :: _, [], acc => by
    simp only [ctNet, MCGATE.mcNet]
    exact progOp_ctCNOT_gateOp acc t
  | c :: cs, w :: ws, acc => by
    rw [ctNet, MCGATE.mcNet, progOp_append, progOp_append, gateOp_append, gateOp_append,
      progOp_ctToffoli, progOp_ctNet t cs ws w]

lemma tCount_ctNet_le (t : Fin N) : ∀ (cs ws : List (Fin N)) (acc : Fin N),
    tCount (ctNet t acc cs ws) ≤ 14 * ws.length
  | [], _, acc => by
    simp only [ctNet]
    rw [tCount_ctCNOT]
    exact Nat.zero_le _
  | _ :: _, [], acc => by
    simp only [ctNet]
    rw [tCount_ctCNOT]
    exact Nat.zero_le _
  | c :: cs, w :: ws, acc => by
    have := tCount_ctNet_le t cs ws w
    rw [ctNet, tCount_append, tCount_append, tCount_ctToffoli, List.length_cons]
    omega

lemma progOp_ctGate (t : Fin N) : ∀ cs ws : List (Fin N),
    progOp (ctGate t cs ws) = MBU.gateOp (MCGATE.mcGate t Gate.X cs ws)
  | [], _ => progOp_ctX_gateOp t
  | c :: cs, ws => progOp_ctNet t cs ws c

lemma tCount_ctGate_le (t : Fin N) : ∀ cs ws : List (Fin N),
    tCount (ctGate t cs ws) ≤ 14 * ws.length
  | [], _ => (tCount_ctX t).trans_le (Nat.zero_le _)
  | c :: cs, ws => tCount_ctNet_le t cs ws c

end Toffoli

/-- **The Toffoli gate with `a` controls on `0`**: item `MCGATE`'s `mcCircOn a 0 X` in Clifford+T,
with `a − 1` clean ancillas. -/
def ctToff (a : ℕ) : Program ((a + 1) + (a - 1)) :=
  ctXOn (((List.finRange a).filter fun i => (0 : Qubits a) i = 0).map (MCGATE.mcCtrlW a)) ++
      ctGate (MCGATE.mcTgtW a) ((List.finRange a).map (MCGATE.mcCtrlW a))
        ((List.finRange (a - 1)).map (MCGATE.mcWorkW a)) ++
    ctXOn (((List.finRange a).filter fun i => (0 : Qubits a) i = 0).map (MCGATE.mcCtrlW a))

theorem exactImpl_ctToff (a : ℕ) :
    ExactImpl (ctToff a) (MCGATE.mctrlOn (0 : Qubits a) (op1 pauliXMat)) := by
  have h : progOp (ctToff a) = MBU.gateOp (MCGATE.mcCircOn a 0 Gate.X) := by
    rw [ctToff, MCGATE.mcCircOn, MCGATE.mcCirc, progOp_append, progOp_append, gateOp_append,
      gateOp_append, progOp_ctXOn, progOp_ctGate]
  intro ψ
  show act (progOp (ctToff a)) _ = _
  rw [h]
  exact ((MCGATE.multiControlled_claim a Gate.X).2.2.2 0).1 ψ

theorem tCount_ctToff_le (a : ℕ) : tCount (ctToff a) ≤ 14 * (a - 1) := by
  have h := tCount_ctGate_le (MCGATE.mcTgtW a) ((List.finRange a).map (MCGATE.mcCtrlW a))
    ((List.finRange (a - 1)).map (MCGATE.mcWorkW a))
  rw [List.length_map, List.length_finRange] at h
  rw [ctToff, tCount_append, tCount_append, tCount_ctXOn]
  omega

/-! ### The decomposition of a signal rotation (GSLW Fig. 1b) -/

/-- The `Rz` gate `e^{−iφσ_z}`. -/
def rzMat (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-((φ : ℂ) * Complex.I)), 0; 0, Complex.exp ((φ : ℂ) * Complex.I)]

theorem rzMat_mem (φ : ℝ) : rzMat φ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h1 : Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) =
      Complex.exp (-((φ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose, rzMat]
  generalize Complex.exp ((φ : ℂ) * Complex.I) = E at h1 h2 ⊢
  generalize Complex.exp (-((φ : ℂ) * Complex.I)) = E' at h1 h2 ⊢
  have h3 : (starRingEnd ℂ) E' = E := by rw [← h2, Complex.conj_conj]
  have h4 : E * E' = 1 := by rw [mul_comm, h1]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  · rw [det_fin_two_of, h1, mul_zero, sub_zero]

/-- The signal rotation on the `a` signal ancillas alone. -/
def ancRot (a : ℕ) (φ : ℝ) : Op a :=
  Matrix.diagonal fun x => if x = 0 then Complex.exp ((φ : ℂ) * Complex.I)
    else Complex.exp (-((φ : ℂ) * Complex.I))

theorem signalRot_eq_embed (n a : ℕ) (φ : ℝ) :
    signalRot n a φ = embed (Fin.natAddEmb n) (ancRot a φ) := by
  rw [signalRot_eq]
  ext z y
  rw [diagonal_apply, embed_apply, ancRot, diagonal_apply]
  by_cases hzy : z = y
  · subst hzy
    have h : (z ∘ (Fin.natAddEmb n) = (0 : Qubits a)) ↔ ∀ j : Fin a, z (Fin.natAdd n j) = 0 :=
      funext_iff
    rw [ite_eq_left rfl, ite_eq_left (Agree.refl _ _), ite_eq_left rfl]
    simp only [h]
  · rw [ite_eq_right hzy]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (eq_of_agree_of_comp_eq h1 h2) hzy

/-- **GSLW Fig. 1b** for `Π = |0^a⟩⟨0^a|`: with the fresh ancilla in `|0⟩`, the Toffoli gate with
`a` controls on `0`, `e^{−iφσ_z}` on its target, and the Toffoli gate again act as the signal
rotation and return the ancilla to `|0⟩`. -/
theorem toff_rz_toff (a : ℕ) (φ : ℝ) :
    MCGATE.mctrlOn (0 : Qubits a) (op1 pauliXMat) *
          embed (AA.wire (Fin.last a)) (op1 (rzMat φ)) *
        MCGATE.mctrlOn (0 : Qubits a) (op1 pauliXMat) * EXACTUNIV.J a 1 =
      EXACTUNIV.J a 1 * ancRot a φ := by
  have hw : embed (AA.wire (Fin.last a)) (op1 (rzMat φ)) =
      EXACTUNIV.fib (Fin.last a) fun _ => rzMat φ := EXACTUNIV.embed_w1 _ _
  rw [MCGATE.mctrlOn_op1, hw, EXACTUNIV.fib_mul, EXACTUNIV.fib_mul]
  ext z x
  have hx : ∀ i : Fin a, Function.update (Fin.append x (0 : Qubits 1)) (Fin.last a) 0
      (Fin.castSucc i) = x i := fun i => by
    rw [Function.update_of_ne (Fin.castSucc_ne_last i), MCGATE.append_castSucc]
  have hl : Fin.append x (0 : Qubits 1) (Fin.last a) = 0 := MCGATE.append_last x 0
  have h0 : (∀ i : Fin a, x i = (0 : Qubits a) i) ↔ x = 0 := funext_iff.symm
  have hz : z = Fin.append x (0 : Qubits 1) ↔
      EXACTUNIV.AgreeOff (Fin.last a) z (Fin.append x 0) ∧ z (Fin.last a) = 0 := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl, hl⟩
    · rintro ⟨h1, h2⟩
      rw [EXACTUNIV.eq_update_of_agree h1, h2, ← hl, Function.update_eq_self]
  rw [MCGATE.mul_J_apply, EXACTUNIV.fib_apply, ancRot, mul_diagonal, J_apply]
  simp only [hx, hl, h0, hz]
  by_cases hA : EXACTUNIV.AgreeOff (Fin.last a) z (Fin.append x 0)
  · generalize z (Fin.last a) = b
    by_cases h : x = 0 <;> fin_cases b <;>
      simp [hA, h, rzMat, pauliXMat, mul_apply, Fin.sum_univ_two]
  · simp [hA]

/-- What a unitary implements exactly, with clean ancillas, is unitary. -/
theorem mem_unitaryGroup_of_mul_J {k m : ℕ} {V : Op (k + m)} {U : Op k}
    (hV : V ∈ unitaryGroup (Qubits (k + m)) ℂ) (h : V * EXACTUNIV.J k m = EXACTUNIV.J k m * U) :
    U ∈ unitaryGroup (Qubits k) ℂ := by
  have hV' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  calc Uᴴ * U = (EXACTUNIV.J k m * U)ᴴ * (EXACTUNIV.J k m * U) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ U, J_conj_mul_J,
          Matrix.one_mul]
    _ = (EXACTUNIV.J k m)ᴴ * ((Vᴴ * V) * EXACTUNIV.J k m) := by
        rw [← h, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = 1 := by rw [hV', Matrix.one_mul, J_conj_mul_J]

/-- The Toffoli gate with `a` controls on `0` is unitary. -/
theorem toff_mem (a : ℕ) :
    MCGATE.mctrlOn (0 : Qubits a) (op1 pauliXMat) ∈ unitaryGroup (Qubits (a + 1)) ℂ :=
  mem_unitaryGroup_of_mul_J (progOp_mem_unitaryGroup (ctToff a))
    ((MCGATE.cleanImpl_iff_J ctMat _ _).1 (exactImpl_ctToff a))

theorem signalRot_mem (n a : ℕ) (φ : ℝ) :
    signalRot n a φ ∈ unitaryGroup (Qubits (n + a)) ℂ := by
  have h1 : rzMat φ * (rzMat φ)ᴴ = 1 :=
    mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (rzMat_mem φ)).1
  rw [signalRot_eq_embed]
  exact embed_mem_unitaryGroup _ (mem_unitaryGroup_of_mul_J
    (mul_mem (mul_mem (toff_mem a) (embed_mem_unitaryGroup _ (op1_mem_unitaryGroup h1)))
      (toff_mem a)) (toff_rz_toff a φ))

/-! ### One signal rotation -/

/-- `op1` as a unital `⋆`-algebra homomorphism. -/
def op1Hom : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Op 1 where
  toFun := op1
  map_one' := op1_one
  map_mul' := op1_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [AA.op1_smul, op1_one]
  map_star' := op1_conjTranspose

theorem norm_op1_le (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖op1 A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le op1Hom A

/-- An `H`/`T` word with a phase `ω^j`, as a program on the wire `t`. The last letter of the word
acts first. -/
theorem exists_wordProg {N : ℕ} (t : Fin N) (w : List Bool) (j : ℕ) :
    ∃ C : Program N, tCount C ≤ w.length ∧
      progOp C = embed (AA.wire t) (op1 (FLAGGED.omega ^ j • FLAGGED.htWord w)) := by
  induction j with
  | zero =>
    rw [pow_zero, one_smul]
    induction w with
    | nil =>
      refine ⟨[], Nat.zero_le _, ?_⟩
      show 1 = embed (AA.wire t) (op1 1)
      rw [op1_one, embed_one]
    | cons b w ih =>
      obtain ⟨C, h1, h2⟩ := ih
      cases b
      · refine ⟨C ++ ct1 .H t, ?_, ?_⟩
        · rw [tCount_append, List.length_cons]
          exact h1.trans (Nat.le_succ _)
        · rw [progOp_append, progOp_H, h2, wire_mul]
          rfl
      · refine ⟨C ++ ct1 .T t, ?_, ?_⟩
        · rw [tCount_append, List.length_cons]
          exact Nat.add_le_add_right h1 1
        · rw [progOp_append, progOp_T, h2, wire_mul]
          rfl
  | succ j ih =>
    obtain ⟨C, h1, h2⟩ := ih
    refine ⟨C ++ ctOmega t, ?_, ?_⟩
    · rw [tCount_append]
      exact h1
    · rw [progOp_append, progOp_ctOmega, h2, Matrix.smul_mul, Matrix.one_mul, ← embed_smul,
        ← AA.op1_smul, smul_smul, pow_succ']
      rfl

/-- **One signal rotation** (YZZ26 p. 8): two Toffoli gates and an approximate `Rz` gate. -/
theorem exists_rotProg {c : ℝ} (hc : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ R ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ (w : List Bool) (j : ℕ),
        (w.length : ℝ) ≤ c * Real.logb 2 (2 / ε) ∧
          FLAGGED.omega ^ j • FLAGGED.htWord w ∈ specialUnitaryGroup (Fin 2) ℂ ∧
          ‖R - FLAGGED.omega ^ j • FLAGGED.htWord w‖ ≤ ε)
    (n : ℕ) {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (φ : ℝ) :
    ∃ C : Program ((n + a) + a),
      (tCount C : ℝ) ≤ 28 * (a - 1) + c * Real.logb 2 (2 / ε) ∧
        ImplementsWithin (progOp C) (signalRot n a φ) ε := by
  obtain ⟨w, j, hlen, hmem, hdist⟩ := hc ε h0 h1 _ (rzMat_mem φ)
  obtain ⟨Cw, hCw1, hCw2⟩ := exists_wordProg (Fin.last a) w j
  obtain ⟨B, hB⟩ : ∃ B, B = MCGATE.mctrlOn (0 : Qubits a) (op1 pauliXMat) := ⟨_, rfl⟩
  have hBu : B ∈ unitaryGroup (Qubits (a + 1)) ℂ := hB ▸ toff_mem a
  have hBn := norm_le_one_of_unitary hBu
  have hBi : ExactImpl (ctToff a) B := hB ▸ exactImpl_ctToff a
  -- the error of the `Rz` gate is the error of the rotation
  have happ : ImplementsWithin (m := 1) (B * progOp Cw * B) (ancRot a φ) ε := by
    have h2 := toff_rz_toff a φ
    rw [← hB] at h2
    rw [implementsWithin_iff_norm, ← h2, hCw2, ← Matrix.sub_mul, ← Matrix.sub_mul,
      ← Matrix.mul_sub, ← embed_sub]
    have h3 : ‖embed (AA.wire (Fin.last a)) (op1 (FLAGGED.omega ^ j • FLAGGED.htWord w) -
        op1 (rzMat φ))‖ ≤ ε := by
      refine (norm_embed_le _ _).trans ?_
      have h4 : op1 (FLAGGED.omega ^ j • FLAGGED.htWord w) - op1 (rzMat φ) =
          op1 (FLAGGED.omega ^ j • FLAGGED.htWord w - rzMat φ) := rfl
      rw [h4]
      refine (norm_op1_le _).trans ?_
      rw [norm_sub_rev]
      exact hdist
    generalize embed (AA.wire (Fin.last a)) (op1 (FLAGGED.omega ^ j • FLAGGED.htWord w) -
        op1 (rzMat φ)) = D at h3
    calc ‖B * D * B * EXACTUNIV.J a 1‖ ≤ ‖B * D * B‖ * ‖EXACTUNIV.J a 1‖ := l2_opNorm_mul _ _
      _ ≤ (‖B‖ * ‖D‖ * ‖B‖) * ‖EXACTUNIV.J a 1‖ := by
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ (1 * ε * 1) * 1 := by
          gcongr
          exact norm_J_le a 1
      _ = ε := by ring
  have hmid : ExactImpl (m := a - 1) (Circuit.mapWires (Fin.castAddEmb (a - 1)) Cw)
      (progOp Cw) := by
    rw [ExactImpl, MCGATE.cleanImpl_iff_J]
    show progOp (Circuit.mapWires (Fin.castAddEmb (a - 1)) Cw) * EXACTUNIV.J (a + 1) (a - 1) =
      EXACTUNIV.J (a + 1) (a - 1) * progOp Cw
    rw [progOp_mapWires, embed_castAdd_mul_J]
  have htan : TanApprox (ancRot a φ) ε
      (tCount (ctToff a) + tCount Cw + tCount (ctToff a)) 1 (a - 1) := by
    refine ⟨B * progOp Cw * B, mul_mem (mul_mem hBu (progOp_mem_unitaryGroup Cw)) hBu, happ,
      ctToff a ++ Circuit.mapWires (Fin.castAddEmb (a - 1)) Cw ++ ctToff a, ?_, ?_⟩
    · rw [tCount_append, tCount_append, tCount_mapWires]
    · have := MCGATE.cleanImpl_append ctMat (MCGATE.cleanImpl_append ctMat hBi hmid) hBi
      rw [← Matrix.mul_assoc] at this
      exact this
  have heps := (ancillaCount_claim a (ancRot a φ) ε _ _).2 ⟨1, a - 1, rfl, htan⟩
  obtain ⟨C, hC1, hC2⟩ := (relabel_claim.2.2 a (n + a) (1 + (a - 1)) a (Fin.natAddEmb n)
    (ancRot a φ) ε _ (by omega)).1 heps
  refine ⟨C, ?_, ?_⟩
  · have h5 := tCount_ctToff_le a
    have h6 : tCount C ≤ 28 * (a - 1) + w.length := by rw [hC1]; omega
    have h7 : (tCount C : ℝ) ≤ ((28 * (a - 1) + w.length : ℕ) : ℝ) := by exact_mod_cast h6
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha] at h7
    push_cast at h7
    linarith
  · rw [signalRot_eq_embed]
    exact hC2

/-! ### The sequence -/

/-- **The errors add up** (YZZ26 p. 8): if each signal rotation is implemented to error `ε`, then a
sequence with `M` signal rotations and exact calls is implemented to error `M ε`. -/
theorem implementsWithin_seqOp {n a m : ℕ} {R : ℝ → Program ((n + a) + m)} {ε : ℝ}
    (hR : ∀ φ, ImplementsWithin (progOp (R φ)) (signalRot n a φ) ε)
    {W : Op (n + a)} (hW : W ∈ unitaryGroup (Qubits (n + a)) ℂ) (w : List Letter) :
    ImplementsWithin (seqOp (pad (Nat.le_add_right (n + a) m) W) (fun φ => progOp (R φ)) w)
      (seqOp W (signalRot n a) w) ((angles w).length * ε) := by
  -- the calls are exact
  have hcall : ∀ {U : Op (n + a)}, ImplementsWithin (pad (Nat.le_add_right (n + a) m) U) U 0 :=
    fun {U} => by
      have h : pad (Nat.le_add_right (n + a) m) U = embed (Fin.castAddEmb m) U := rfl
      rw [implementsWithin_iff_norm, h, embed_castAdd_mul_J, sub_self, norm_zero]
  have hstar : star (pad (Nat.le_add_right (n + a) m) W) =
      pad (Nat.le_add_right (n + a) m) (star W) := (embed_conjTranspose _ W).symm
  induction w with
  | nil =>
    rw [show angles [] = [] from rfl, List.length_nil, Nat.cast_zero, zero_mul]
    exact implementsWithin_one _ _
  | cons x w ih =>
    have hU := norm_le_one_of_unitary (seqOp_mem_unitary hW (signalRot_mem n a) w)
    rw [seqOp_cons, seqOp_cons]
    cases x with
    | W =>
      have h := implementsWithin_mul (norm_le_one_of_unitary (pad_mem_unitaryGroup _ hW)) hU ih
        hcall
      rwa [add_zero] at h
    | Wdag =>
      have h := implementsWithin_mul
        (norm_le_one_of_unitary (pad_mem_unitaryGroup _ (Unitary.star_mem hW))) hU ih hcall
      rw [add_zero, ← hstar] at h
      exact h
    | rot φ =>
      have h := implementsWithin_mul (norm_le_one_of_unitary (progOp_mem_unitaryGroup (R φ))) hU ih
        (hR φ)
      have hl : ((angles (.rot φ :: w)).length : ℝ) * ε = (angles w).length * ε + ε := by
        rw [show angles (.rot φ :: w) = φ :: angles w from rfl, List.length_cons]
        push_cast
        ring
      rw [hl]
      exact h

/-- **YZZ26 Lemma V.3**, with the flagged hypothesis for Lemma II.5. -/
theorem lemmaV3 (hCT : FLAGGED.SingleQubitCliffordTApprox) : LemmaV3 := by
  obtain ⟨c, hc⟩ := hCT
  refine ⟨28 + max c 0, fun n a M w η ha hM _ hw h0 h1 => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  choose R hR1 hR2 using exists_rotProg hc n ha (div_pos h0 hM0) ((div_lt_one hM0).2 h1)
  refine ⟨a, R, by nlinarith, ?_, fun W hW => ?_⟩
  · -- (96)
    have hL : 0 ≤ Real.logb 2 (M / η) := Real.logb_nonneg one_lt_two ((one_le_div h0).2 h1.le)
    have h2 : Real.logb 2 (2 / (η / M)) = 1 + Real.logb 2 (M / η) := by
      rw [div_div_eq_mul_div, mul_div_assoc, Real.logb_mul two_ne_zero (div_pos hM0 h0).ne',
        Real.logb_self_eq_one one_lt_two]
    generalize Real.logb 2 (M / η) = L at hL h2
    have h3 : ∀ φ, (tCount (R φ) : ℝ) ≤ (28 + max c 0) * (a + L) := fun φ => by
      refine (hR1 φ).trans ?_
      rw [h2]
      have h4 := mul_le_mul_of_nonneg_right (le_max_left c 0) (by linarith : 0 ≤ 1 + L)
      nlinarith [mul_nonneg hc0 (sub_nonneg.2 ha1)]
    have h5 : ∀ l : List ℝ, (((l.map fun φ => tCount (R φ)).sum : ℕ) : ℝ) ≤
        l.length * ((28 + max c 0) * (a + L)) := by
      intro l
      induction l with
      | nil => simp
      | cons φ l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul]
        linarith [h3 φ]
    refine (h5 _).trans_eq ?_
    rw [hw]
    ring
  · have h := implementsWithin_seqOp hR2 hW w
    rwa [hw, mul_div_cancel₀ _ hM0.ne'] at h

end

end QAlgLib.EXACTAMP
