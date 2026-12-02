import QCertBench.TAYLORGATES.Prep
import QCertBench.MCGATE.Clean
import QCertBench.OAA2D.Basic

/-!
# TAYLORGATES: one segment as a program (proofs of `Calls`, `Implements`, `Gates`)

* Counting: `gates`, `Program.calls` and `Program.queries` of appends, placed programs, `ofCircuit`,
  `dagger` and `selProg`; `calls : Calls`; the exact count `gates_segOf`.
* `GateArity2` of the pieces.
* `cleanImpl_segOf`: from MCGATE's claim (3) (`MCGATE.Reflection`), `segOf C` implements
  `−W R W† R W` with clean work qubits: the reflection is MCGATE's `reflZeroCirc` placed by MCGATE's
  `cleanImpl_place` (claim (5), proved), the other pieces leave the work qubits alone, and the pieces compose
  by MCGATE's `cleanImpl_append`.
* `implements_of`, `gates_of`: the claims `Implements` and `Gates` from `MCGATE.Reflection`.
-/

namespace QCertBench.TAYLORGATES

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.TAYLORSIM

noncomputable section

variable {K d n : ℕ}

/-! ## Counting gates and calls -/

lemma gates_append {N : ℕ} (P Q : Prog d n N) : gates (P ++ Q) = gates P + gates Q :=
  List.countP_append

lemma gates_mapWires {N M : ℕ} (e : Fin N ↪ Fin M) (P : Prog d n N) :
    gates (Circuit.mapWires e P) = gates P :=
  AE.count_mapWires _ e P

lemma calls_mapWires {N M : ℕ} (e : Fin N ↪ Fin M) (P : Prog d n N) (i : Box) (c : Call) :
    Program.calls i c (Circuit.mapWires e P) = Program.calls i c P :=
  AE.count_mapWires _ e P

lemma queries_mapWires {N M : ℕ} (e : Fin N ↪ Fin M) (P : Prog d n N) :
    Program.queries (Circuit.mapWires e P) = Program.queries P :=
  AE.count_mapWires _ e P

lemma gates_ofCircuit {N : ℕ} (C : Circuit Gate N) :
    gates (Program.ofCircuit C : Prog d n N) = Circuit.size C := by
  simp [gates, Circuit.count, Program.ofCircuit, List.countP_map, Circuit.size]

lemma gates_dagger {N : ℕ} (P : Prog d n N) : gates (dagger P) = gates P := by
  simp only [gates, Circuit.count, dagger, Circuit.inverse, List.countP_reverse, List.countP_map]
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨i, b⟩ <;> rfl

lemma gates_reverse_flatten {N : ℕ} :
    ∀ l : List (Prog d n N), gates l.reverse.flatten = (l.map gates).sum
  | [] => rfl
  | P :: l => by
    rw [List.reverse_cons, List.flatten_append, gates_append, gates_reverse_flatten l]
    simp [List.flatten, add_comm]

lemma gates_selProg : gates (selProg K d n) = K + 1 := by
  have h0 : gates (phaseInstr (n := n) (K := K) (d := d) (Sum.inl 0) Real.pi ::
      (List.ofFn fun i : Fin K => stepProg (n := n) (d := d) i).reverse.flatten) =
      gates (List.ofFn fun i : Fin K => stepProg (n := n) (d := d) i).reverse.flatten + 1 := by
    simp [gates, Circuit.count, List.countP_cons, phaseInstr]
  rw [selProg, h0, gates_reverse_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.sum_ofFn]
  have : ∀ i : Fin K, gates (stepProg (n := n) (d := d) i) = 1 := fun i => rfl
  simp [this]

lemma gates_wCirc (C : Circuit Gate (anc K d)) :
    gates (wCirc (n := n) C) = 2 * Circuit.size C + (K + 1) := by
  rw [wCirc, gates_append, gates_append, idxProg, idxProg, gates_ofCircuit, gates_ofCircuit,
    gates_selProg, MCGATE.size_mapWires, MCGATE.size_mapWires, MCGATE.size_inverse]
  ring

lemma calls_wCirc (C : Circuit Gate (anc K d)) (c : Call) :
    Program.calls Box.selH c (wCirc (n := n) C) = if c = .ctrl then K else 0 := by
  rw [wCirc, UNCOMPUTE.calls_append, UNCOMPUTE.calls_append, idxProg, idxProg,
    UNCOMPUTE.calls_ofCircuit, UNCOMPUTE.calls_ofCircuit, calls_selProg]
  simp

lemma queries_wCirc (C : Circuit Gate (anc K d)) : Program.queries (wCirc (n := n) C) = K := by
  rw [wCirc, UNCOMPUTE.queries_append, UNCOMPUTE.queries_append, idxProg, idxProg,
    UNCOMPUTE.queries_ofCircuit, UNCOMPUTE.queries_ofCircuit, queries_selProg]
  simp

lemma size_negCirc {N : ℕ} (w : Fin N) : Circuit.size (negCirc w) = 4 := rfl

/-- **(1) The calls of a segment.** -/
theorem calls_segOf (C : Circuit Gate (anc K d)) (i : Box) (c : Call) :
    Program.calls i c (segOf (n := n) C) = segCalls K i c := by
  cases i
  simp only [segOf, lift, reflProg, UNCOMPUTE.calls_append, calls_mapWires, UNCOMPUTE.calls_ofCircuit,
    calls_dagger, calls_wCirc]
  cases c <;> simp [segCalls, flipCall, two_mul]

theorem queries_segOf (C : Circuit Gate (anc K d)) : Program.queries (segOf (n := n) C) = 3 * K := by
  simp only [segOf, lift, reflProg, UNCOMPUTE.queries_append, queries_mapWires,
    UNCOMPUTE.queries_ofCircuit, queries_dagger, queries_wCirc]
  ring

/-- **(1) `Calls`.** -/
theorem calls : Calls := fun _ _ _ C => ⟨calls_segOf C, queries_segOf C⟩

/-- **The exact count**: `6|C| + 3(K + 1) + 4 + 2|R|`. -/
theorem gates_segOf (C : Circuit Gate (anc K d)) :
    gates (segOf (n := n) C) =
      6 * Circuit.size C + 3 * (K + 1) + 4 + 2 * Circuit.size (MCGATE.reflZeroCirc (anc K d)) := by
  simp only [segOf, lift, reflProg, gates_append, gates_mapWires, gates_ofCircuit, gates_dagger,
    gates_wCirc, MCGATE.size_mapWires, size_negCirc]
  ring

/-! ## Arity -/

lemma gateArity2_append {N : ℕ} {P Q : Prog d n N} (hP : GateArity2 P) (hQ : GateArity2 Q) :
    GateArity2 (P ++ Q) := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · exact hP i hi
  · exact hQ i hi

lemma gateArity2_mapWires {N M : ℕ} (e : Fin N ↪ Fin M) {P : Prog d n N} (hP : GateArity2 P) :
    GateArity2 (Circuit.mapWires e P) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact hP j hj

lemma gateArity2_ofCircuit {N : ℕ} {C : Circuit Gate N} (hC : MCGATE.TwoQubit C) :
    GateArity2 (Program.ofCircuit C : Prog d n N) := by
  intro i hi _
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact hC j hj

lemma gateArity2_dagger {N : ℕ} {P : Prog d n N} (hP : GateArity2 P) : GateArity2 (dagger P) := by
  intro i hi hl
  rw [dagger, Circuit.inverse, List.mem_reverse] at hi
  obtain ⟨⟨g, w⟩, hj, rfl⟩ := List.mem_map.1 hi
  refine hP ⟨g, w⟩ hj ?_
  rcases g with g | ⟨i, b⟩
  · rfl
  · exact absurd hl (by simp [symAdj])

lemma gateArity2_selProg : GateArity2 (selProg K d n) := by
  intro i hi hl
  simp only [selProg, List.mem_cons, List.mem_flatten, List.mem_reverse, List.mem_ofFn] at hi
  rcases hi with rfl | ⟨P, ⟨j, rfl⟩, hP⟩
  · show 1 ≤ 2
    omega
  · simp only [stepProg, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · show 1 ≤ 2
      omega
    · exact absurd hl (by simp [callInstr])

lemma gateArity2_wCirc {C : Circuit Gate (anc K d)} (hC : MCGATE.TwoQubit C) :
    GateArity2 (wCirc (n := n) C) :=
  gateArity2_append (gateArity2_append (gateArity2_ofCircuit (MCGATE.twoQubit_mapWires _ hC))
    gateArity2_selProg)
    (gateArity2_ofCircuit (MCGATE.twoQubit_mapWires _ (MCGATE.twoQubit_inverse _ hC)))

lemma twoQubit_negCirc {N : ℕ} (w : Fin N) : MCGATE.TwoQubit (negCirc w) := by
  intro i hi
  simp only [negCirc, MBU.oneC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> (show 1 ≤ 2; omega)

lemma gateArity2_segOf {C : Circuit Gate (anc K d)} (hC : MCGATE.TwoQubit C)
    (hR : MCGATE.TwoQubit (MCGATE.reflZeroCirc (anc K d))) : GateArity2 (segOf (n := n) C) := by
  have hW := gateArity2_mapWires (Fin.castAddEmb (work K d)) (gateArity2_wCirc (n := n) hC)
  have hRp : GateArity2 (reflProg (K := K) (d := d) (n := n)) :=
    gateArity2_ofCircuit (MCGATE.twoQubit_mapWires _ hR)
  exact gateArity2_append (gateArity2_append (gateArity2_append (gateArity2_append
    (gateArity2_append hW hRp) (gateArity2_mapWires _ (gateArity2_dagger (gateArity2_wCirc hC)))) hRp)
    hW) (gateArity2_mapWires _ (gateArity2_ofCircuit (twoQubit_negCirc _)))

/-! ## The operator of a segment -/

lemma eval_wCirc (O : Op (d + n)) (C : Circuit Gate (anc K d)) :
    Program.eval (boxes O) (wCirc (n := n) C) =
      LCUEXACT.lcuOp (MBU.gateOp C) (Program.eval (boxes O) (selProg K d n)) := by
  rw [wCirc, AA.Program.eval_append, AA.Program.eval_append, idxProg, idxProg,
    AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit, AE.eval_mapWires, AE.eval_mapWires,
    Circuit.eval_inverse _ _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).2),
    LCUEXACT.lcuOp, Matrix.mul_assoc]

lemma gateOp_oneC' {N : ℕ} (g : Gate 1) (w : Fin N) :
    MBU.gateOp (MBU.oneC g w) = embed (AA.wire w) g.mat := by
  rw [MBU.oneC, MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
  rfl

lemma phase_X_phase_X :
    phaseMat Real.pi * (pauliXMat * (phaseMat Real.pi * pauliXMat)) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_pi_mul_I]

/-- `R_π X R_π X = −1`. -/
lemma gateOp_negCirc {N : ℕ} (w : Fin N) : MBU.gateOp (negCirc w) = -1 := by
  rw [negCirc, gateOp_append, gateOp_append, gateOp_append]
  simp only [gateOp_oneC']
  rw [← embed_mul, ← embed_mul, ← embed_mul]
  simp only [Gate.mat]
  rw [← op1_mul, ← op1_mul, ← op1_mul, phase_X_phase_X]
  have h1 : op1 (-1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • (1 : Op 1) := by
    rw [← op1_one]
    ext x y
    simp [op1]
  rw [h1, embed_smul, embed_one, neg_one_smul]

/-- `Π = |0⟩⟨0| ⊗ I` on the first `m` wires (as item CASQLSP's `zeroProj_eq_embed`). -/
lemma zeroProj_eq_embed' (m S : ℕ) : BLOCKENC.zeroProj m S = embed (Fin.castAddEmb S) (proj 0) := by
  refine (Matrix.toEuclideanCLM (n := Qubits (m + S)) (𝕜 := ℂ)).injective ?_
  exact ContinuousLinearMap.ext fun φ => OAA2D.zeroProj_eq_measProj φ

/-- MCGATE's reflection on the index register is ROAA's `R = 1 − 2P`. -/
lemma embed_refl0 (a n : ℕ) : embed (Fin.castAddEmb n) (AA.refl0 a) = ROAA.reflP a n := by
  rw [AA.refl0, ROAA.reflP, zeroProj_eq_embed', sub_eq_add_neg, sub_eq_add_neg, embed_add, embed_one,
    ← neg_smul, ← neg_smul, embed_smul]

lemma cleanImpl_lift (O : Op (d + n)) (P : Prog d n (anc K d + n)) :
    MCGATE.CleanImpl (interp (boxes O)) (lift P) (Program.eval (boxes O) P) := by
  intro ψ
  show act (Circuit.eval (interp (boxes O)) (Circuit.mapWires (Fin.castAddEmb (work K d)) P)) _ = _
  rw [AE.eval_mapWires, FPAA.act_embed_castAdd]
  rfl

lemma cleanImpl_ofCircuit (O : Op (d + n)) {N w : ℕ} {C : Circuit Gate (N + w)} {V : Op N}
    (h : MCGATE.CleanImpl MCGATE.gateI C V) :
    MCGATE.CleanImpl (interp (boxes O)) (Program.ofCircuit C : Prog d n (N + w)) V := by
  intro ψ
  rw [show Circuit.eval (interp (boxes O)) (Program.ofCircuit C : Prog d n (N + w)) =
    Circuit.eval MCGATE.gateI C from AA.Program.eval_ofCircuit _ C]
  exact h ψ

lemma one_le_anc (K d : ℕ) : 1 ≤ anc K d := by
  unfold anc
  omega

/-- The operator of a segment as the product of its pieces. -/
lemma segOp_eq (O : Op (d + n)) (C : Circuit Gate (anc K d)) :
    segOp (MBU.gateOp C) O =
      Program.eval (boxes O)
          (Program.ofCircuit (negCirc (rotWire (K := K) (d := d) (n := n))) : Prog d n (anc K d + n)) *
        (Program.eval (boxes O) (wCirc (n := n) C) * (ROAA.reflP (anc K d) n *
          (Program.eval (boxes O) (dagger (wCirc (n := n) C)) * (ROAA.reflP (anc K d) n *
            Program.eval (boxes O) (wCirc (n := n) C))))) := by
  unfold segOp ROAA.ampA
  rw [AA.Program.eval_ofCircuit, show Circuit.eval (fun _ g => Gate.mat g) (negCirc (rotWire (K := K) (d := d) (n := n))) = -1 from gateOp_negCirc _, eval_dagger, eval_wCirc]
  simp only [neg_mul, one_mul, Matrix.mul_assoc]

/-- **The segment implements `A = −W R W† R W`**, given MCGATE's claim (3). -/
theorem cleanImpl_segOf (hR : MCGATE.Reflection) (O : Op (d + n)) (C : Circuit Gate (anc K d)) :
    MCGATE.CleanImpl (interp (boxes O)) (segOf (n := n) C) (segOp (MBU.gateOp C) O) := by
  have hRefl : MCGATE.CleanImpl (interp (boxes O)) (reflProg (K := K) (d := d) (n := n))
      (ROAA.reflP (anc K d) n) := by
    rw [← embed_refl0]
    exact cleanImpl_ofCircuit O (MCGATE.cleanImpl_place MCGATE.gateI (Fin.castAddEmb n)
      (Function.Embedding.refl _) (hR.2.2 (anc K d) (one_le_anc K d)).1)
  have hW := cleanImpl_lift O (wCirc (n := n) C)
  have hWd := cleanImpl_lift O (dagger (wCirc (n := n) C))
  have hN := cleanImpl_lift O
    (Program.ofCircuit (negCirc (rotWire (K := K) (d := d) (n := n))) : Prog d n (anc K d + n))
  have h := MCGATE.cleanImpl_append _ (MCGATE.cleanImpl_append _ (MCGATE.cleanImpl_append _
    (MCGATE.cleanImpl_append _ (MCGATE.cleanImpl_append _ hW hRefl) hWd) hRefl) hW) hN
  rw [segOp_eq]
  exact h

/-- `segOp B O` is the operator of TAYLORSIM's `segProg` for `B`. -/
theorem eval_segProg_eq (O : Op (d + n)) {C : Circuit Gate (anc K d)}
    (hB : DYSONSIM.Realizable (MBU.gateOp C)) :
    Program.eval (boxes O) (segProg (n := n) hB) = segOp (MBU.gateOp C) O := by
  rw [eval_segProg, eval_wProg]
  rfl

/-- **`Implements`**, given MCGATE's claim (3). -/
theorem implements_of (hR : MCGATE.Reflection) : Implements := fun _ _ _ C O =>
  ⟨cleanImpl_segOf hR O C, fun hB => eval_segProg_eq O hB⟩

/-- **(2) `Gates`**, given MCGATE's claim (3). -/
theorem gates_of (hR : MCGATE.Reflection) : Gates := by
  intro K d n C
  refine ⟨gates_segOf C, fun hK hC h2 => ?_⟩
  obtain ⟨-, hsz, h2R⟩ := hR.2.2 (anc K d) (one_le_anc K d)
  refine ⟨gateArity2_segOf h2 h2R, ?_, ?_⟩
  · rw [gates_segOf, hC]
    have e : 80 * (d + 1) * K + 80 = 80 * (K * d) + 80 * K + 80 := by ring
    rw [e]
    unfold anc at hsz ⊢
    generalize K * d = p at hsz ⊢
    omega
  · unfold work anc
    have e : (d + 1) * K + 1 = K * d + K + 1 := by ring
    rw [e]
    omega

end

end QCertBench.TAYLORGATES
