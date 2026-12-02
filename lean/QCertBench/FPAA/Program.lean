import QCertBench.FPAA.Eq1
import QCertBench.AA.Main

/-!
# FPAA: the program, its queries and its run

`fpaaProgram n l δ` calls `U` `2l = L − 1` times, `A` `l + 1` times and `A†` `l` times. Run from
`|0⋯0⟩|0⟩`, it leaves `(S_L|s⟩) ⊗ |0⟩` with `|s⟩ = A|0⟩` and `S_L` the product of BHMT's iterates
`Q(𝒜, χ, −α_j, β_j)` (`seqQ`), for every unitary `A` and every oracle `U` for `K` (`IsOracle`).

One iterate: `U`, `R_β` on the ancilla, `U` give `S_χ(β) ⊗ I` on states with the ancilla in `|0⟩`
(`oracle_step`); `A†`, `S₀(−α)` (`eval_zeroPhase`, on all wires, the ancilla being `|0⟩`), `A` give
`S_s(α) = I + (e^{−iα} − 1)|s⟩⟨s|`; and `−I`.
-/

namespace QCertBench.FPAA

open QCertBench.CIRCUIT QCertBench.Query QCertBench.PHASEREFL Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## Gates on part of the register -/

lemma act_embed_castAdd {m k : ℕ} (A : Op m) (v : State m) (u : State k) :
    act (embed (Fin.castAddEmb k) A) (tensor v u) = tensor (act A v) u := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

lemma act_embed_natAdd {m k : ℕ} (A : Op k) (v : State m) (u : State k) :
    act (embed (Fin.natAddEmb m) A) (tensor v u) = tensor v (act A u) := by
  rw [embed_natAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

lemma act_diagonal_apply {m : ℕ} (d : Qubits m → ℂ) (w : State m) (z : Qubits m) :
    act (Matrix.diagonal d) w z = d z * w z := by
  rw [act_apply]
  simp [Matrix.diagonal_apply]

lemma act_diagonal_ket {m : ℕ} (d : Qubits m → ℂ) (y : Qubits m) :
    act (Matrix.diagonal d) (ket y) = d y • ket y := by
  ext z
  rw [act_diagonal_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

lemma zero_eq_append (n : ℕ) : (0 : Qubits (n + 1)) = Fin.append (0 : Qubits n) ![0] := by
  rw [eq_append_iff]
  refine ⟨rfl, ?_⟩
  funext j
  fin_cases j
  rfl

lemma ket_zero_eq (n : ℕ) : (ket 0 : State (n + 1)) = tensor (ket 0 : State n) (ket ![0]) := by
  rw [tensor_ket, ← zero_eq_append]

/-! ## `S₀(ϕ)` from elementary gates -/

/-- `e^{iϕ}` on `|1⋯1⟩` and `1` on the other basis states. -/
def allOnesPhase (ϕ : ℝ) {a : ℕ} (z : Qubits a) : ℂ :=
  if ∀ i, z i = 1 then expI ϕ else 1

lemma act_phaseGate (ϕ : ℝ) (z : Qubits 1) :
    act (Gate.phase ϕ).mat (ket z) = allOnesPhase ϕ z • ket z := by
  have hz : z = ![z 0] := qubits1_eq z
  generalize z 0 = b at hz
  subst hz
  show act (op1 (phaseMat ϕ)) (ket ![b]) = _
  rw [act_op1_ket]
  fin_cases b <;> simp [phaseMat, allOnesPhase, expI]

lemma act_controlled_allOnesPhase (ϕ : ℝ) {a : ℕ} (U : Op a)
    (hU : ∀ t, act U (ket t) = allOnesPhase ϕ t • ket t) (z : Qubits (1 + a)) :
    act (controlled U) (ket z) = allOnesPhase ϕ z • ket z := by
  obtain ⟨b, t, rfl⟩ : ∃ (b : Fin 2) (t : Qubits a), z = Fin.append ![b] t := by
    refine ⟨z (Fin.castAdd a 0), fun j => z (Fin.natAdd 1 j), (eq_append_iff _ _ _).2 ⟨?_, rfl⟩⟩
    funext i
    fin_cases i
    rfl
  have hphase : allOnesPhase ϕ (Fin.append ![b] t) = if b = 1 then allOnesPhase ϕ t else 1 := by
    simp only [allOnesPhase, Fin.forall_fin_add, Fin.append_left, Fin.append_right,
      Fin.forall_fin_one]
    by_cases hb : b = 1 <;> simp [hb]
  rw [hphase, ← tensor_ket, act_controlled_tensor]
  fin_cases b
  · simp [act_one]
  · simp [hU, tensor_smul_right]

lemma act_mcPhase (ϕ : ℝ) :
    ∀ (k : ℕ) (z : Qubits (mcPhase ϕ k).1),
      act (mcPhase ϕ k).2.mat (ket z) = allOnesPhase ϕ z • ket z
  | 0, z => act_phaseGate ϕ z
  | k + 1, z => act_controlled_allOnesPhase ϕ (mcPhase ϕ k).2.mat (act_mcPhase ϕ k) z

lemma act_mcPhase_wires (ϕ : ℝ) (k : ℕ) (y : Qubits (k + 1)) :
    act (embed (finCongr (mcPhase_arity ϕ k)).toEmbedding (mcPhase ϕ k).2.mat) (ket y) =
      allOnesPhase ϕ y • ket y := by
  rw [AA.act_embed_ket_of_diag _ _ (act_mcPhase ϕ k)]
  congr 1
  unfold allOnesPhase
  congr 1
  apply propext
  constructor
  · intro h j
    have := h ((finCongr (mcPhase_arity ϕ k)).symm j)
    simpa using this
  · intro h i
    exact h _

/-- **`zeroPhase m ϕ` is `S₀(ϕ)`** on `m + 1` qubits. -/
theorem eval_zeroPhase (m : ℕ) (ϕ : ℝ) :
    Circuit.eval (fun _ g => g.mat) (zeroPhase m ϕ) = phaseZero (m + 1) ϕ := by
  refine AA.op_ext fun y => ?_
  rw [zeroPhase, Circuit.eval_append, Circuit.eval_append, AA.act_mul_apply, AA.act_mul_apply,
    AA.act_xLayer, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
  show act _ (act (embed (finCongr (mcPhase_arity ϕ m)).toEmbedding (mcPhase ϕ m).2.mat)
    (ket fun j => 1 - y j)) = _
  rw [act_mcPhase_wires, map_smul, AA.act_xLayer, phaseZero, act_diagonal_ket]
  have hflip : (fun j => 1 - (1 - y j)) = y := funext fun j => sub_sub_cancel 1 (y j)
  rw [hflip]
  congr 1
  unfold allOnesPhase
  have hall : (∀ j, 1 - y j = 1) ↔ y = 0 := by
    constructor
    · intro h
      funext j
      have := h j
      rw [sub_eq_self] at this
      exact this
    · rintro rfl j
      simp
  by_cases hy : y = 0
  · rw [ite_eq_left (hall.2 hy), ite_eq_left hy]
  · rw [ite_eq_right fun h => hy (hall.1 h), ite_eq_right hy]

/-- `S₀(ϕ)` on all `n + 1` wires acts as `S₀(ϕ)` on the system when the ancilla is `|0⟩`. -/
lemma act_phaseZero_tensor (n : ℕ) (ϕ : ℝ) (u : State n) :
    act (phaseZero (n + 1) ϕ) (tensor u (ket ![0])) =
      tensor (act (phaseZero n ϕ) u) (ket ![0]) := by
  ext z
  rw [phaseZero, act_diagonal_apply, tensor_apply, tensor_apply, phaseZero, act_diagonal_apply,
    ket_apply]
  by_cases hT : (fun j : Fin 1 => z (Fin.natAdd n j)) = ![0]
  · rw [ite_eq_left hT]
    have hiff : z = 0 ↔ (fun i : Fin n => z (Fin.castAdd 1 i)) = 0 := by
      rw [zero_eq_append, eq_append_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hT⟩⟩
    by_cases hz : z = 0
    · rw [ite_eq_left hz, ite_eq_left (hiff.1 hz)]; ring
    · rw [ite_eq_right hz, ite_eq_right fun h => hz (hiff.2 h)]; ring
  · rw [ite_eq_right hT]; ring

/-- `−I` acts as `−1`. -/
lemma act_neg_one_apply {m : ℕ} (x : State m) : act (-1 : Op m) x = -x := by
  rw [show (-1 : Op m) = (-1 : ℂ) • (1 : Op m) by simp, act_smul, act_one]
  simp

/-! ## The oracle step -/

variable {n : ℕ} {A : Op n} {O : Op (n + 1)} {K : Submodule ℂ (State n)}

lemma callU_eval : (callU n).eval (interp (boxes A O)) = O :=
  embed_refl O

/-- `U`, `R_β` on the ancilla, `U`: `|v⟩|0⟩ ↦ (S_χ(β)|v⟩)|0⟩`. -/
lemma oracle_step (hO : IsOracle K O) (β : ℝ) (v : State n) :
    act O (act (embed (Fin.natAddEmb n) (op1 (phaseMat β))) (act O (tensor v (ket ![0])))) =
      tensor (phaseSub K β v) (ket ![0]) := by
  set P := K.starProjection v with hP
  set Q := Kᗮ.starProjection v with hQ
  have hv : P + Q = v := Submodule.starProjection_add_starProjection_orthogonal (K := K) v
  have hPK : P ∈ K := Submodule.starProjection_apply_mem K v
  have hQK : Q ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ v
  have h01 : (0 : Fin 2) + 1 = 1 := rfl
  have h11 : (1 : Fin 2) + 1 = 0 := rfl
  have hph : ∀ (w : State n) (b : Fin 2),
      act (embed (Fin.natAddEmb n) (op1 (phaseMat β))) (tensor w (ket ![b])) =
        (if b = 1 then expI β else 1) • tensor w (ket ![b]) := by
    intro w b
    rw [act_embed_natAdd, act_op1_ket]
    fin_cases b <;> simp [phaseMat, expI, tensor_smul_right]
  rw [← hv, tensor_add_left, map_add, hO.1 P hPK 0, hO.2 Q hQK 0, h01, map_add, hph, hph, map_add,
    ite_eq_left rfl, ite_eq_right (by decide), one_smul, map_smul, hO.1 P hPK 1, hO.2 Q hQK 0, h11,
    ← tensor_smul_left, ← tensor_add_left]
  congr 1
  rw [phaseSub_apply, map_add, Submodule.starProjection_eq_self_iff.mpr hPK,
    (Submodule.starProjection_apply_eq_zero_iff K).mpr hQK, add_zero]
  module

/-- **One iterate** acts as BHMT's `Q(𝒜, χ, −α, β)` on the system, the ancilla staying `|0⟩`. -/
lemma run_iterate (hA : A ∈ unitaryGroup (Qubits n) ℂ) (hO : IsOracle K O) (α β : ℝ)
    (v : State n) :
    act ((iterate n α β).eval (boxes A O)) (tensor v (ket ![0])) =
      tensor (phaseIter K (act A (ket 0)) (-α) β v) (ket ![0]) := by
  have eAinv : (callAinv n).eval (interp (boxes A O)) = embed (Fin.castAddEmb 1) Aᴴ := rfl
  have eA : (callA n).eval (interp (boxes A O)) = embed (Fin.castAddEmb 1) A := rfl
  have eP : (ancPhase n β).eval (interp (boxes A O)) =
      embed (Fin.natAddEmb n) (op1 (phaseMat β)) := rfl
  have hfac := ((factors_proof (State n)).2.1 n A (fun _ => 0) (-α) β hA).1
  rw [iterate, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit, AA.eval_negOne, eval_zeroPhase]
  simp only [AA.Program.eval_cons, AA.Program.eval_nil, Matrix.one_mul, callU_eval, eAinv, eA, eP,
    AA.act_mul_apply]
  rw [oracle_step hO, act_embed_castAdd, act_phaseZero_tensor, act_embed_castAdd, act_neg_one_apply,
    phaseIter_apply, ← hfac, AA.act_mul_apply,
    AA.act_mul_apply, ← neg_one_smul ℂ, ← tensor_smul_left, neg_one_smul]

/-- `m` iterates with phases `α (i + 1)`, `β (i + 1)` act as `∏ Q(𝒜, χ, −α_j, β_j)`. -/
lemma run_rounds (hA : A ∈ unitaryGroup (Qubits n) ℂ) (hO : IsOracle K O) (α β : ℕ → ℝ) :
    ∀ (m : ℕ) (v : State n),
      act (Program.eval (boxes A O)
          ((List.range m).map fun i => iterate n (α (i + 1)) (β (i + 1))).flatten)
          (tensor v (ket ![0])) =
        tensor (descProd (fun j => phaseIter K (act A (ket 0)) (-α j) (β j)) m v) (ket ![0])
  | 0, v => by
    simp only [List.range_zero, List.map_nil, List.flatten_nil, descProd]
    rw [AA.Program.eval_nil, act_one]
    rfl
  | m + 1, v => by
    rw [List.range_succ, List.map_append, List.flatten_append, AA.Program.eval_append,
      AA.act_mul_apply, run_rounds hA hO α β m v, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, run_iterate hA hO, descProd]
    rfl

/-- **The run**: `(S_L|s⟩) ⊗ |0⟩`. -/
theorem run_fpaa (hA : A ∈ unitaryGroup (Qubits n) ℂ) (hO : IsOracle K O) (l : ℕ) (δ : ℝ) :
    (fpaaProgram n l δ).run (boxes A O) (ket 0) =
      tensor (seqQ K (act A (ket 0)) l δ (act A (ket 0))) (ket ![0]) := by
  rw [Program.run, fpaaProgram, AA.Program.eval_cons, AA.act_mul_apply, ket_zero_eq,
    show (callA n).eval (interp (boxes A O)) = embed (Fin.castAddEmb 1) A from rfl,
    act_embed_castAdd, run_rounds hA hO]
  rfl

/-! ## Query counts -/

section Count

variable {N : ℕ}

lemma calls_append' (i : Box) (c : Call) (P Q : FPProgram N) :
    Program.calls i c (P ++ Q) = Program.calls i c P + Program.calls i c Q :=
  List.countP_append

lemma queries_append' (P Q : FPProgram N) :
    Program.queries (P ++ Q) = Program.queries P + Program.queries Q :=
  List.countP_append

lemma calls_ofCircuit' (i : Box) (c : Call) (C : Circuit Gate (N + 1)) :
    Program.calls i c (Program.ofCircuit C : FPProgram N) = 0 := by
  unfold Program.calls Circuit.count Program.ofCircuit
  rw [List.countP_eq_zero]
  intro j hj
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hj
  simp

lemma queries_ofCircuit' (C : Circuit Gate (N + 1)) :
    Program.queries (Program.ofCircuit C : FPProgram N) = 0 := by
  unfold Program.queries Circuit.count Program.ofCircuit
  rw [List.countP_eq_zero]
  intro j hj
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hj
  simp

lemma calls_rounds (i : Box) (c : Call) (f : ℕ → FPProgram N) (k : ℕ)
    (hf : ∀ j, Program.calls i c (f j) = k) :
    ∀ m, Program.calls i c ((List.range m).map f).flatten = m * k
  | 0 => by rw [zero_mul]; rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, calls_append',
      calls_rounds i c f k hf m, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, hf]
    ring

lemma queries_rounds (f : ℕ → FPProgram N) (k : ℕ) (hf : ∀ j, Program.queries (f j) = k) :
    ∀ m, Program.queries ((List.range m).map f).flatten = m * k
  | 0 => by rw [zero_mul]; rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, queries_append',
      queries_rounds f k hf m, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, hf]
    ring

lemma calls_iterate (i : Box) (c : Call) (α β : ℝ) :
    Program.calls i c (iterate N α β) =
      Program.calls i c ([callU N, ancPhase N β, callU N, callAinv N] : FPProgram N) +
        Program.calls i c ([callA N] : FPProgram N) := by
  rw [iterate, calls_append', calls_append', calls_append', calls_ofCircuit', calls_ofCircuit',
    add_zero, add_zero]

lemma queries_iterate (α β : ℝ) : Program.queries (iterate N α β) = 4 := by
  rw [iterate, queries_append', queries_append', queries_append', queries_ofCircuit',
    queries_ofCircuit', add_zero, add_zero]
  rfl

lemma calls_fpaa (i : Box) (c : Call) (l : ℕ) (δ : ℝ) :
    Program.calls i c (fpaaProgram N l δ) =
      Program.calls i c ([callA N] : FPProgram N) +
        Program.calls i c (((List.range l).map fun j =>
          iterate N (alpha l δ (j + 1)) (beta l δ (j + 1))).flatten) := by
  rw [fpaaProgram, ← List.singleton_append, calls_append']

lemma queries_fpaa (l : ℕ) (δ : ℝ) :
    Program.queries (fpaaProgram N l δ) =
      Program.queries ([callA N] : FPProgram N) +
        Program.queries (((List.range l).map fun j =>
          iterate N (alpha l δ (j + 1)) (beta l δ (j + 1))).flatten) := by
  rw [fpaaProgram, ← List.singleton_append, queries_append']

end Count

lemma ket_zero_one : (ket (0 : Qubits 1) : State 1) = ket ![0] := by
  congr 1
  funext i
  fin_cases i
  rfl

/-- **Claim `ProgramClaim`.** -/
theorem programClaim_proof : ProgramClaim := by
  intro n l δ
  refine ⟨?_, ?_, ?_, ?_, fun A O K hA hO => ⟨?_, fun hδ0 hδ1 h0 => ?_⟩⟩
  · rw [calls_fpaa, calls_rounds _ _ _ 2 (fun j => by rw [calls_iterate]; rfl) l]
    show 0 + l * 2 = 2 * l
    ring
  · rw [calls_fpaa, calls_rounds _ _ _ 1 (fun j => by rw [calls_iterate]; rfl) l]
    show 1 + l * 1 = l + 1
    ring
  · rw [calls_fpaa, calls_rounds _ _ _ 1 (fun j => by rw [calls_iterate]; rfl) l]
    show 0 + l * 1 = l
    ring
  · rw [queries_fpaa, queries_rounds _ 4 (fun j => queries_iterate _ _) l]
    show 1 + l * 4 = 4 * l + 1
    ring
  · rw [run_fpaa hA hO l δ, ket_zero_one]
  · exact (eq1_proof (State n) K (act A (ket 0)) (AA.norm_act_ket_zero hA) h0 l δ hδ0 hδ1).2.2

end

end QCertBench.FPAA
