import QCertBench.MNRSSEARCH.Basic

/-!
# MNRSSEARCH: MNRS Proposition 2, the walk from four updates

* `act_Zy`, `act_Zx`: `ref(|0̄⟩)` on one half of the encoded walk register is `2∑|x,0̄⟩⟨x,0̄| − I`
  (`0̄` has the code `0`).
* `act_walkOp`: `walkProg` is `ref(B)·ref(A) = W(P)` on the encoded register (`act_conj` twice).
* `eval_ctrlWalkProg`: with `ref(|0̄⟩)` controlled, the updates cancel when the control is `0`.
* `prop2`: the claim `Prop2`.
-/

namespace QCertBench.MNRSSEARCH

open QCertBench.CIRCUIT QCertBench.Query Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB)
open QCertBench.BACKTRACK (encode IsReflBox)
open scoped InnerProductSpace

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {r : ℕ}

/-- `2|0⟩⟨0| − I`. -/
abbrev zr (r : ℕ) : Op r := (2 : ℂ) • proj 0 - 1

lemma act_zr_ket (b : Qubits r) : act (zr r) (ket b) = (if b = 0 then (1 : ℂ) else -1) • ket b := by
  rw [AA.act_sub, act_smul, act_one, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    act_proj_ket]
  split_ifs with h
  · subst h
    rw [two_smul, one_smul, add_sub_cancel_right]
  · rw [smul_zero, zero_sub, neg_one_smul]

lemma zr_unitary : zr r ∈ unitaryGroup (Qubits r) ℂ := by
  show (2 : ℂ) • proj 0 - 1 ∈ unitaryGroup (Qubits r) ℂ
  rw [← AA.eval_zeroRefl]
  exact Circuit.eval_mem_unitaryGroup _ (fun k g => (gates_unitary k g).1) _

lemma eval_zeroRefl_y (U : ∀ b : Box, Op (size r b)) :
    Program.eval U (Program.ofCircuit (Circuit.mapWires (Fin.natAddEmb r) (AA.zeroRefl r)) :
      MProgram r (r + r)) = embed (Fin.natAddEmb r) (zr r) := by
  rw [AA.Program.eval_ofCircuit, AE.eval_mapWires, AA.eval_zeroRefl]

lemma eval_zeroRefl_x (U : ∀ b : Box, Op (size r b)) :
    Program.eval U (Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb r) (AA.zeroRefl r)) :
      MProgram r (r + r)) = embed (Fin.castAddEmb r) (zr r) := by
  rw [AA.Program.eval_ofCircuit, AE.eval_mapWires, AA.eval_zeroRefl]

lemma act_embed_castAdd {k l : ℕ} (A : Op k) (v : State k) (u : State l) :
    act (embed (Fin.castAddEmb l) A) (tensor v u) = tensor (act A v) u := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one]
  rfl

omit [Fintype X] [DecidableEq X] in
lemma ket_pairEnc (e : X ↪ Qubits r) (p : X × X) :
    (ket (pairEnc e p) : State (r + r)) = tensor (ket (e p.1)) (ket (e p.2)) :=
  (tensor_ket _ _).symm

omit [DecidableEq X] in
lemma encode_pairEnc (e : X ↪ Qubits r) (v : EuclideanSpace ℂ (X × X)) :
    encode (pairEnc e) v = ∑ p : X × X, v p • tensor (ket (e p.1)) (ket (e p.2)) := by
  rw [encode]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ket_pairEnc]

omit [Fintype X] [DecidableEq X] in
lemma e_eq_zero_iff {e : X ↪ Qubits r} {x₀ : X} (he : e x₀ = 0) (y : X) : e y = 0 ↔ y = x₀ := by
  constructor
  · intro h
    exact e.injective (h.trans he.symm)
  · rintro rfl
    exact he

/-- The vector `2∑_x |x,0̄⟩⟨x,0̄| v − v`: keep the `y = x₀` part, negate the rest. -/
lemma reflSum_y (x₀ : X) (v : EuclideanSpace ℂ (X × X)) :
    reflSum (fun x : X => EuclideanSpace.single (x, x₀) (1 : ℂ)) v =
      WithLp.toLp 2 fun p => if p.2 = x₀ then v p else -v p := by
  ext ⟨a, b⟩
  simp only [reflSum, PiLp.sub_apply, PiLp.smul_apply, sum_apply',
    EuclideanSpace.inner_single_left, map_one, one_mul, single_apply', smul_eq_mul,
    mul_ite, mul_one, mul_zero, Prod.mk.injEq]
  by_cases h : b = x₀
  · subst h
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
    ring
  · simp [h]

lemma reflSum_x (x₀ : X) (v : EuclideanSpace ℂ (X × X)) :
    reflSum (fun y : X => EuclideanSpace.single (x₀, y) (1 : ℂ)) v =
      WithLp.toLp 2 fun p => if p.1 = x₀ then v p else -v p := by
  ext ⟨a, b⟩
  simp only [reflSum, PiLp.sub_apply, PiLp.smul_apply, sum_apply',
    EuclideanSpace.inner_single_left, map_one, one_mul, single_apply', smul_eq_mul,
    mul_ite, mul_one, mul_zero, Prod.mk.injEq]
  by_cases h : a = x₀
  · subst h
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
    ring
  · simp [h]

/-- `ref(|0̄⟩)` on the second register. -/
lemma act_Zy {e : X ↪ Qubits r} {x₀ : X} (he : e x₀ = 0) (v : EuclideanSpace ℂ (X × X)) :
    act (embed (Fin.natAddEmb r) (zr r)) (encode (pairEnc e) v) =
      encode (pairEnc e) (reflSum (fun x : X => EuclideanSpace.single (x, x₀) (1 : ℂ)) v) := by
  rw [reflSum_y, encode_pairEnc, encode_pairEnc, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, AE.act_embed_natAdd, act_zr_ket, tensor_smul_right, smul_smul]
  simp only [e_eq_zero_iff he]
  by_cases h : p.2 = x₀ <;> simp [h]

/-- `ref(|0̄⟩)` on the first register. -/
lemma act_Zx {e : X ↪ Qubits r} {x₀ : X} (he : e x₀ = 0) (v : EuclideanSpace ℂ (X × X)) :
    act (embed (Fin.castAddEmb r) (zr r)) (encode (pairEnc e) v) =
      encode (pairEnc e) (reflSum (fun y : X => EuclideanSpace.single (x₀, y) (1 : ℂ)) v) := by
  rw [reflSum_x, encode_pairEnc, encode_pairEnc, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, act_embed_castAdd, act_zr_ket, tensor_smul_left, smul_smul]
  simp only [e_eq_zero_iff he]
  by_cases h : p.1 = x₀ <;> simp [h]

/-- `V_B ref_x V_B† · V_A ref_y V_A†` for two operators on the walk register. -/
def walkOpOf (VA VB : Op (r + r)) : Op (r + r) :=
  VB * embed (Fin.castAddEmb r) (zr r) * VBᴴ * (VA * embed (Fin.natAddEmb r) (zr r) * VAᴴ)

/-- The same with `ref(B)` first. -/
def walkInvOpOf (VA VB : Op (r + r)) : Op (r + r) :=
  VA * embed (Fin.natAddEmb r) (zr r) * VAᴴ * (VB * embed (Fin.castAddEmb r) (zr r) * VBᴴ)

/-- The operator of `walkProg`. -/
lemma eval_walkProg (U : ∀ b : Box, Op (size r b)) :
    Program.eval U (walkProg r) = walkOpOf (opA U) (opB U) := by
  rw [walkProg, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, eval_zeroRefl_x, eval_zeroRefl_y, eval_callB, eval_callInvA',
    AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, one_mul, instrEval_callA,
    instrEval_callInvB', embed_refl, embed_refl, embed_refl, embed_refl, walkOpOf]
  noncomm_ring

/-- The operator of `walkInvProg`. -/
lemma eval_walkInvProg (U : ∀ b : Box, Op (size r b)) :
    Program.eval U (walkInvProg r) = walkInvOpOf (opA U) (opB U) := by
  rw [walkInvProg, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, eval_zeroRefl_x, eval_zeroRefl_y, eval_callA, eval_callInvB',
    AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, one_mul, instrEval_callB,
    instrEval_callInvA', embed_refl, embed_refl, embed_refl, embed_refl, walkInvOpOf]
  noncomm_ring

lemma zr_conjTranspose : (zr r)ᴴ = zr r := by
  rw [zr, conjTranspose_sub, conjTranspose_smul, proj_conjTranspose, conjTranspose_one]
  simp

lemma walkOpOf_conjTranspose (VA VB : Op (r + r)) :
    (walkOpOf VA VB)ᴴ = walkInvOpOf VA VB := by
  rw [walkOpOf, walkInvOpOf]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← embed_conjTranspose,
    zr_conjTranspose]
  noncomm_ring

lemma eval_walkInvProg_eq (U : ∀ b : Box, Op (size r b)) :
    Program.eval U (walkInvProg r) = (Program.eval U (walkProg r))ᴴ := by
  rw [eval_walkInvProg, eval_walkProg, walkOpOf_conjTranspose]

/-- **`walkProg` is `W(P)` on the encoded walk register.** -/
lemma act_walkOp {P : Matrix X X ℝ} {e : X ↪ Qubits r} {x₀ : X} (he : e x₀ = 0)
    {U : ∀ b : Box, Op (size r b)} (hU : IsUpdates P e x₀ (U .updA) (U .updB))
    (v : EuclideanSpace ℂ (X × X)) :
    act (Program.eval U (walkProg r)) (encode (pairEnc e) v) =
      encode (pairEnc e) (SZEGEDYDETECT.mu P v) := by
  have huA : opA U ∈ unitaryGroup (Qubits (r + r)) ℂ := hU.unitaryA
  have huB : opB U ∈ unitaryGroup (Qubits (r + r)) ℂ := hU.unitaryB
  have hA := act_conj (pairEnc e) huA hU.walkSpaceA
    (fun x : X => EuclideanSpace.single (x, x₀) (1 : ℂ)) (walkA P) (act_Zy he)
    (fun x => by rw [encode_single]; exact hU.mapsA x)
  have hB := act_conj (pairEnc e) huB hU.walkSpaceB
    (fun y : X => EuclideanSpace.single (x₀, y) (1 : ℂ)) (walkB P) (act_Zx he)
    (fun y => by rw [encode_single]; exact hU.mapsB y)
  rw [eval_walkProg, walkOpOf, AA.act_mul_apply, hA, hB]
  congr 1
  simp only [SZEGEDYDETECT.mu, SZEGEDYSPEC.walkOp, JORDANROT.reflProd, JORDANROT.refl,
    SZEGEDYSPEC.proj, mul_apply_eq_comp, _root_.sub_apply,
    _root_.smul_apply, one_apply_eq_self, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, reflSum]

lemma conjTranspose_unitary {k : ℕ} {V : Op k} (hV : V ∈ unitaryGroup (Qubits k) ℂ) :
    Vᴴ ∈ unitaryGroup (Qubits k) ℂ := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV

lemma walkOpOf_unitary {VA VB : Op (r + r)} (hA : VA ∈ unitaryGroup (Qubits (r + r)) ℂ)
    (hB : VB ∈ unitaryGroup (Qubits (r + r)) ℂ) :
    walkOpOf VA VB ∈ unitaryGroup (Qubits (r + r)) ℂ := by
  have hz1 : embed (Fin.castAddEmb r) (zr r) ∈ unitaryGroup (Qubits (r + r)) ℂ :=
    embed_mem_unitaryGroup _ zr_unitary
  have hz2 : embed (Fin.natAddEmb r) (zr r) ∈ unitaryGroup (Qubits (r + r)) ℂ :=
    embed_mem_unitaryGroup _ zr_unitary
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hB hz1)
    (conjTranspose_unitary hB))
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ hA hz2) (conjTranspose_unitary hA))

lemma walkOp_unitary {P : Matrix X X ℝ} {e : X ↪ Qubits r} {x₀ : X}
    {U : ∀ b : Box, Op (size r b)} (hU : IsUpdates P e x₀ (U .updA) (U .updB)) :
    Program.eval U (walkProg r) ∈ unitaryGroup (Qubits (r + r)) ℂ := by
  rw [eval_walkProg]
  exact walkOpOf_unitary (VA := opA U) (VB := opB U) hU.unitaryA hU.unitaryB

/-! ## The controlled walk -/

lemma ctrlWires_eq_liftW {j n : ℕ} (w : Fin j ↪ Fin n) : ctrlWires w = QUBSIM.liftW w := rfl

lemma eval_ctrlZeroRefl_on (U : ∀ b : Box, Op (size r b)) (w : Fin r ↪ Fin (r + r)) :
    Program.eval U (Program.ofCircuit (Circuit.mapWires (ctrlWires w) (AE.ctrlZeroRefl r)) :
      MProgram r (1 + (r + r))) = controlled (embed w (zr r)) := by
  rw [AA.Program.eval_ofCircuit, AE.eval_mapWires, AE.eval_ctrlZeroRefl, ctrlWires_eq_liftW,
    ← QUBSIM.controlled_embed]

lemma act_tail (A : Op (r + r)) (b : Fin 2) (u : State (r + r)) :
    act (embed (Fin.natAddEmb 1) A) (tensor (ket ![b]) u) = tensor (ket ![b]) (act A u) :=
  AE.act_embed_natAdd A _ u

/-- `V₂ c(Z₂) V₂† · V₁ c(Z₁) V₁†` with the `V`s on the target wires. -/
def ctrlConj (V₁ V₂ Z₁ Z₂ : Op (r + r)) : Op (1 + (r + r)) :=
  embed (Fin.natAddEmb 1) V₂ * controlled Z₂ * embed (Fin.natAddEmb 1) V₂ᴴ *
    (embed (Fin.natAddEmb 1) V₁ * controlled Z₁ * embed (Fin.natAddEmb 1) V₁ᴴ)

lemma eval_ctrlWalkProg_eq (U : ∀ b : Box, Op (size r b)) :
    Program.eval U (ctrlWalkProg r) =
      ctrlConj (opA U) (opB U) (embed (Fin.natAddEmb r) (zr r))
        (embed (Fin.castAddEmb r) (zr r)) := by
  rw [ctrlWalkProg, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, eval_ctrlZeroRefl_on, eval_ctrlZeroRefl_on, eval_callB, eval_callInvA',
    AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, one_mul, instrEval_callA,
    instrEval_callInvB', ctrlConj]
  noncomm_ring

lemma eval_ctrlWalkInvProg_eq (U : ∀ b : Box, Op (size r b)) :
    Program.eval U (ctrlWalkInvProg r) =
      ctrlConj (opB U) (opA U) (embed (Fin.castAddEmb r) (zr r))
        (embed (Fin.natAddEmb r) (zr r)) := by
  rw [ctrlWalkInvProg, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, eval_ctrlZeroRefl_on, eval_ctrlZeroRefl_on, eval_callA, eval_callInvB',
    AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, one_mul, instrEval_callB,
    instrEval_callInvA', ctrlConj]
  noncomm_ring

/-- **The controls pass to the reflections**: on control `0` the `V`s cancel. -/
lemma ctrlConj_eq {V₁ V₂ Z₁ Z₂ : Op (r + r)} (h₁ : V₁ ∈ unitaryGroup (Qubits (r + r)) ℂ)
    (h₂ : V₂ ∈ unitaryGroup (Qubits (r + r)) ℂ) :
    ctrlConj V₁ V₂ Z₁ Z₂ = controlled (V₂ * Z₂ * V₂ᴴ * (V₁ * Z₁ * V₁ᴴ)) := by
  refine AE.op_ext_one fun b u => ?_
  rw [ctrlConj]
  simp only [AA.act_mul_apply, act_tail, act_controlled_tensor]
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, pow_zero, act_one, one_apply_eq_self]
    rw [act_act_conjTranspose h₁, act_act_conjTranspose h₂]
  · simp only [Fin.mk_one, Fin.isValue, pow_one]
    rw [AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply,
      AA.act_mul_apply]

lemma eval_ctrlWalkProg {P : Matrix X X ℝ} {e : X ↪ Qubits r} {x₀ : X}
    {U : ∀ b : Box, Op (size r b)} (hU : IsUpdates P e x₀ (U .updA) (U .updB)) :
    Program.eval U (ctrlWalkProg r) = controlled (Program.eval U (walkProg r)) := by
  have hA : opA U ∈ unitaryGroup (Qubits (r + r)) ℂ := hU.unitaryA
  have hB : opB U ∈ unitaryGroup (Qubits (r + r)) ℂ := hU.unitaryB
  rw [eval_ctrlWalkProg_eq, ctrlConj_eq hA hB, eval_walkProg, walkOpOf]

lemma eval_ctrlWalkInvProg {P : Matrix X X ℝ} {e : X ↪ Qubits r} {x₀ : X}
    {U : ∀ b : Box, Op (size r b)} (hU : IsUpdates P e x₀ (U .updA) (U .updB)) :
    Program.eval U (ctrlWalkInvProg r) = controlled (Program.eval U (walkProg r))ᴴ := by
  have hA : opA U ∈ unitaryGroup (Qubits (r + r)) ℂ := hU.unitaryA
  have hB : opB U ∈ unitaryGroup (Qubits (r + r)) ℂ := hU.unitaryB
  rw [eval_ctrlWalkInvProg_eq, ctrlConj_eq hB hA, eval_walkProg, walkOpOf_conjTranspose,
    walkInvOpOf]

/-! ## Counts -/

lemma counts_walkProg :
    updates (walkProg r) = 4 ∧ updates (walkInvProg r) = 4 ∧
      updates (ctrlWalkProg r) = 4 ∧ updates (ctrlWalkInvProg r) = 4 ∧
      Program.queries (walkProg r) = 4 ∧ Program.queries (walkInvProg r) = 4 ∧
      Program.queries (ctrlWalkProg r) = 4 ∧ Program.queries (ctrlWalkInvProg r) = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [updates, walkProg, walkInvProg, ctrlWalkProg, ctrlWalkInvProg, calls_append,
      queries_append, calls_ofCircuit, queries_ofCircuit, calls_pair, queries_pair, calls_call,
      calls_callInvA, calls_callInvB, queries_singleton_call, queries_singleton_callInvA,
      queries_singleton_callInvB] <;>
    simp

/-- The setup and check calls of the walk programs. -/
lemma setups_checks_walkProg :
    setups (walkProg r) = 0 ∧ setups (walkInvProg r) = 0 ∧ setups (ctrlWalkProg r) = 0 ∧
      setups (ctrlWalkInvProg r) = 0 ∧ checks (walkProg r) = 0 ∧ checks (walkInvProg r) = 0 ∧
      checks (ctrlWalkProg r) = 0 ∧ checks (ctrlWalkInvProg r) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [setups, checks, walkProg, walkInvProg, ctrlWalkProg, ctrlWalkInvProg, calls_append,
      calls_ofCircuit, calls_pair, calls_call, calls_callInvA, calls_callInvB] <;>
    simp

/-- **MNRS Proposition 2 with the controlled walk.** -/
theorem prop2 : Prop2 := by
  intro X _ _ P _ r e x₀ he U hU
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := counts_walkProg (r := r)
  exact ⟨⟨walkOp_unitary hU, act_walkOp he hU⟩, eval_walkInvProg_eq U, eval_ctrlWalkProg hU,
    eval_ctrlWalkInvProg hU, c1, c2, c3, c4, c5, c6, c7, c8⟩

end

end QCertBench.MNRSSEARCH
