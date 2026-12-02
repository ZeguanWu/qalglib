import QCertBench.AGGWTOMO.Lemmas

/-!
# AGGWTOMO: Lemma 5 from item `QUBSIM`

QUBSIM's program (LC16 Theorem 1, accepted) calls the boxes `Ĝ` and `Û`. With `Ĝ := I` (so
`|G⟩ = |0⟩` and the standard form is a block-encoding, BLOCKENC's `isStandardForm_one_iff`), its calls
of `Ĝ` become fixed unitaries and the program is a query algorithm of HAMSIM's `QAlg` that calls only
`Û` (`qubProg`), with the same operator (`eval_qubProg`) and with QUBSIM's calls of `Û`
(`calls_qubProg`): `2Q` controlled `Û` and `2Q` controlled `Û†`.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- A box symbol of a unitary is unitary. -/
lemma boxSym_mat_mem {k j : ℕ} {acc : Access} (b : BoxSym k acc j) {U : Op k}
    (hU : U ∈ unitaryGroup (Qubits k) ℂ) : b.mat U ∈ unitaryGroup (Qubits j) ℂ := by
  cases b with
  | fwd => exact hU
  | inv _ => exact conjTranspose_mem_unitaryGroup hU
  | ctrl _ => exact controlled_mem_unitaryGroup hU
  | ctrlInv _ _ => exact controlled_mem_unitaryGroup (conjTranspose_mem_unitaryGroup hU)

/-- QUBSIM's symbols as symbols of a query algorithm calling `Û`, with `Ĝ := I`. -/
def qubSym {a s : ℕ} : ∀ j,
    QSym QUBITIZATION.Box (QUBITIZATION.size a s) QUBITIZATION.access j →
      FSym Unit (fun _ => a + s) (fun _ => fullAccess) j
  | _, .inl g => .inl ⟨g.mat, (gate_mat_mem_unitaryGroup_and_adjoint g).1⟩
  | _, .inr ⟨.G, b⟩ => .inl ⟨b.mat 1, boxSym_mat_mem b (one_mem _)⟩
  | _, .inr ⟨.U, b⟩ => .inr ⟨(), b⟩

/-- QUBSIM's program as a query algorithm calling `Û`, with `Ĝ := I`. -/
def qubProg {a s N : ℕ}
    (P : Program QUBITIZATION.Box (QUBITIZATION.size a s) QUBITIZATION.access N) :
    Prog (a + s) N :=
  P.map fun i => ⟨qubSym _ i.gate, i.wires⟩

variable {a s N : ℕ}

lemma eval_qubProg (P : Program QUBITIZATION.Box (QUBITIZATION.size a s) QUBITIZATION.access N)
    (W : Op (a + s)) : QAlg.eval (fun _ => W) (qubProg P) = P.eval (QUBITIZATION.boxes 1 W) := by
  unfold QAlg.eval Program.eval qubProg
  induction P with
  | nil => rfl
  | cons i P ih =>
    rw [List.map_cons, Circuit.eval, Circuit.eval, ih]
    congr 1
    obtain ⟨g, w⟩ := i
    simp only [Instr.eval]
    congr 1
    rcases g with g | ⟨bx, b⟩
    · rfl
    · cases bx <;> rfl

lemma calls_qubProg (c : Call)
    (P : Program QUBITIZATION.Box (QUBITIZATION.size a s) QUBITIZATION.access N) :
    Prog.calls c (qubProg P) = P.calls .U c := by
  unfold Prog.calls Program.calls qubProg Circuit.count
  induction P with
  | nil => rfl
  | cons i P ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons, ih]
    obtain ⟨g, w⟩ := i
    congr 1
    rcases g with g | ⟨bx, b⟩
    · rfl
    · cases bx <;> rfl

lemma queries_qubProg
    (P : Program QUBITIZATION.Box (QUBITIZATION.size a s) QUBITIZATION.access N) :
    QAlg.queries (qubProg P) =
      P.calls .U .fwd + P.calls .U .inv + P.calls .U .ctrl + P.calls .U .ctrlInv := by
  unfold QAlg.queries Program.calls qubProg Circuit.count
  induction P with
  | nil => rfl
  | cons i P ih =>
    simp only [List.map_cons, List.countP_cons, ih]
    obtain ⟨g, w⟩ := i
    rcases g with g | ⟨bx, b⟩
    · simp [qubSym]
    · cases bx
      · simp [qubSym]
      · cases b <;> simp [qubSym, BoxSym.call] <;> omega

/-- An operator bound from the unit vectors. -/
lemma opNorm_le_of_unit {n : ℕ} (X : Op n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : State n, ‖u‖ = 1 → ‖act X u‖ ≤ c) : ‖X‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun ψ => ?_
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  · have hn : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
    have hu : ‖(‖ψ‖⁻¹ : ℂ) • ψ‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']
    have h1 := h _ hu
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le] at h1
    have h2 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n) X) ψ‖ = ‖act X ψ‖ := rfl
    rw [h2]
    calc ‖act X ψ‖ = ‖ψ‖ * (‖ψ‖⁻¹ * ‖act X ψ‖) := by field_simp
      _ ≤ ‖ψ‖ * c := mul_le_mul_of_nonneg_left h1 hn.le
      _ = c * ‖ψ‖ := mul_comm _ _

lemma interp_boxes_mem {W : Op (a + s)} (hW : W ∈ unitaryGroup (Qubits (a + s)) ℂ) (k : ℕ)
    (g : QSym QUBITIZATION.Box (QUBITIZATION.size a s) QUBITIZATION.access k) :
    Query.interp (QUBITIZATION.boxes 1 W) k g ∈ unitaryGroup (Qubits k) ℂ := by
  rcases g with g | ⟨bx, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · cases bx
    · exact boxSym_mat_mem b (one_mem _)
    · exact boxSym_mat_mem b hW

theorem lemma5 : Lemma5 := by
  obtain ⟨CQ, hCQ, hQB⟩ := QUBSIM.statement.2.1.1
  refine ⟨16 * CQ, by positivity, fun a s t ε hε hε1 => ?_⟩
  obtain ⟨P, hcalls, -, hsim⟩ := QUBSIM.statement.2.2.2.1 a s (-t) (ε / 8) (by positivity)
  refine ⟨qubProg P, ?_, ?_, ?_, fun A W hW hA => ?_⟩
  · rw [queries_qubProg, hcalls, hcalls, hcalls, hcalls]
    simp only [QUBSIM.simCalls, zero_add]
    have hQ := hQB (-t) (ε / 8) (by positivity) (by linarith)
    have hlog : Real.log (1 / (ε / 8)) = Real.log 8 + Real.log (1 / ε) := by
      rw [show 1 / (ε / 8) = 8 * (1 / ε) by field_simp]
      rw [Real.log_mul (by norm_num) (by positivity)]
    have hl8 : Real.log 8 < 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / Real.exp 1 by positivity)
      rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
      have he : 2.7 < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have : 8 / Real.exp 1 < 3 := by
        rw [div_lt_iff₀ (Real.exp_pos 1)]
        linarith
      linarith
    have hl0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    rw [abs_neg, hlog] at hQ
    push_cast
    have hX : 0 ≤ |t| + Real.log (1 / ε) + 1 := by positivity
    nlinarith [abs_nonneg t]
  · rw [calls_qubProg, hcalls]
    rfl
  · rw [calls_qubProg, hcalls]
    rfl
  · have hSF : IsStandardForm A 1 W := (isStandardForm_one_iff A W).2 hW
    have hS := hsim A 1 W hSF hA
    rw [eval_qubProg]
    refine ⟨Circuit.eval_mem_unitaryGroup _ (interp_boxes_mem hW.1) P, one_pos, hε.le, ?_⟩
    have hev : NormedSpace.exp ((Complex.I * (t : ℂ)) • A) = QUBSIM.evolution A (-t) := by
      rw [QUBSIM.evolution]
      congr 2
      push_cast
      ring
    rw [hev, Complex.ofReal_one, one_smul, norm_sub_rev]
    refine opNorm_le_of_unit _ hε.le fun u hu => ?_
    have := (hS u hu).2.2
    rw [act_sub'] at this ⊢
    linarith

end

end QCertBench.AGGWTOMO
