import QCertBench.CASQLSP.RoundAnalysis

/-!
# CASQLSP: the round on the register of the statement, and its cost

The statement's register has the `n` system wires first and `m = Mf s` other wires. `Efin` renames
the wires of the natural register `q | f | a₂, a₃, anc | a₄, a₁, sys` so that `sys` comes first and
the rest keep their order (`relab_target`); `progF` is `roundN` on the renamed wires. Its success is
measured on the wires `wF` (`q`, `f`, the ancillas), outcome `aM`.

* `round_guarantee`: one round succeeds with probability at least `1/2`, and after success the
  register is within `ε` of `|x⟩ ⊗ |γ⟩` for a unit `γ` (QLSP's `IsApproxOutput`), `x = A⁻¹b/‖A⁻¹b‖`.
* `queries_progF`: `1 + 6T + 12ℓ` oracle calls (`T = 2⌈8·2²⁴κ⌉`, `ℓ = ⌈3κ log(6/ε)⌉`), and
  `queries_le`: at most `2³² κ log(1/ε)` for `κ ≥ 1`, `0 < ε ≤ 1/2`.
-/

namespace QCertBench.CASQLSP

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.Query QCertBench.QLSP QCertBench.BLOCKENC
  QCertBench.StatePrep QCertBench.DISCADIAB
open QCertBench.QSP (anc)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The number of wires besides the system: `q, f, a₂, a₃, anc, a₄, a₁`. -/
abbrev Mf (s : ℕ) : ℕ := 1 + 1 + Ma s + 1 + 1

variable (s n)

/-- The renaming: regroup the natural register into `(q, f, a₂, a₃, anc, a₄, a₁) | sys`, then swap. -/
def Efin : Fin (NR s n) ≃ Fin (n + Mf s) :=
  (assocE 1 1 (Ma s + (1 + (1 + n)))).trans ((assocE (1 + 1) (Ma s) (1 + (1 + n))).trans
    ((assocE (1 + 1 + Ma s) 1 (1 + n)).trans ((assocE (1 + 1 + Ma s + 1) 1 n).trans finAddFlip)))

/-- **The program of one round** on the statement's register. -/
def progF (κ ε : ℝ) : Prog s n (n + Mf s) :=
  Circuit.mapWires (Efin s n).toEmbedding (roundN s n κ ε)

/-- The measured wires. -/
def wF : Fin (1 + (1 + Ma s)) ↪ Fin (n + Mf s) := (wM s n).trans (Efin s n).toEmbedding

/-- The other wires after success: `|1⟩|0⟩|0^m⟩|0⟩|0⟩`. -/
def γ0 : State (Mf s) :=
  tensor (tensor (tensor (tensor (ket ![1]) (ket ![0])) (ket (0 : Qubits (Ma s)))) (ket ![0])) (ket ![0])

variable {s n}

lemma norm_γ0 : ‖γ0 s‖ = 1 := by
  simp only [γ0, norm_tensor, norm_ket, mul_one]

lemma relab_target (x : State n) :
    relab (Efin s n) (tensor (ket ![1]) (tensor (ket ![0]) (lift0 (s := s)
      (tensor (ket ![0]) (tensor (ket ![0]) x))))) = tensor x (γ0 s) := by
  rw [Efin, relab_trans, relab_trans, relab_trans, relab_trans, lift0, relab_assoc, relab_assoc,
    relab_assoc, relab_assoc, relab_flip]
  rfl

section Eval

variable (B : Op n) (UA : Unit → Op (s + n))

lemma run_progF (κ ε : ℝ) :
    (progF s n κ ε).run (QLSP.boxes (n := n) (g := 0) B UA) (ket 0) =
      relab (Efin s n) (act ((roundN s n κ ε).eval (bx B UA)) (ket 0)) := by
  rw [Program.run, progF, Program.eval, AE.eval_mapWires, ← Program.eval, ← relab_ket_zero (Efin s n),
    act_embed_relab]

lemma interp_mem (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) :
    ∀ k (g : QSym ABox (boxSizes n s) boxAccess k), interp (bx B UA) k g ∈ unitaryGroup (Qubits k) ℂ := by
  intro k g
  rcases g with g | ⟨i, sym⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · have hU : bx B UA i ∈ unitaryGroup (Qubits (boxSizes n s i)) ℂ := by
      rcases i with ⟨⟩ | ⟨⟩
      · exact hBu
      · exact hUA
    cases sym with
    | fwd => exact hU
    | inv _ => exact Unitary.star_mem hU
    | ctrl _ => exact controlled_mem_unitaryGroup hU
    | ctrlInv _ _ => exact controlled_mem_unitaryGroup (Unitary.star_mem hU)

lemma norm_run (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (κ ε : ℝ) : ‖(progF s n κ ε).run (bx B UA) (ket 0)‖ = 1 :=
  AA.norm_act_ket_zero (Circuit.eval_mem_unitaryGroup _ (interp_mem B UA hBu hUA) _)

end Eval

/-- `U_b|0⟩ = c|b⟩` for a phase `c`, when `U_b` prepares the unit `|b⟩` with no garbage. -/
lemma prep_phase {b : State n} {B : Op (n + 0)} (hB : IsStatePrep b B) (hb : ‖b‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (act B (ket 0) : State n) = c • b := by
  obtain ⟨γ, hγ0⟩ := hB.2
  have hγ : (act B (ket 0) : State n) = (tensor b γ : State n) := hγ0
  have hγ1 : ‖γ‖ = 1 := by
    have h1 : ‖(act B (ket 0) : State n)‖ = 1 := AA.norm_act_ket_zero hB.1
    rw [hγ, norm_tensor, hb, one_mul] at h1
    exact h1
  set e0 : Qubits 0 := fun i => i.elim0 with he0
  have hall : ∀ z : Qubits 0, z = e0 := fun z => Subsingleton.elim _ _
  refine ⟨γ e0, ?_, ?_⟩
  · have h2 : ‖γ‖ ^ 2 = ‖γ e0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]
      exact congrArg (fun z => ‖γ.ofLp z‖ ^ 2) (hall _)
    rw [hγ1, one_pow] at h2
    have := norm_nonneg (γ e0)
    nlinarith
  · rw [hγ]
    ext x
    simp only [tensor_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hall (fun j : Fin 0 => x (Fin.natAdd n j)), mul_comm]
    rfl

lemma xhat_smul (A : Op n) (b : State n) {c : ℂ} (hc : ‖c‖ = 1) : xhat A (c • b) = c • xhat A b := by
  unfold xhat
  rw [map_smul, norm_smul, hc, one_mul, smul_comm]

lemma xhat_eq_solState (A : Op n) (b : State n) : xhat A b = solState A b := rfl

/-- **One round on the statement's register.** -/
theorem round_guarantee {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {A : Op n} {b : State n}
    {B : Op (n + 0)} {UA : Unit → Op (s + n)} (hA : IsCondMatrix κ A) (hb : ‖b‖ = 1)
    (hB : IsStatePrep b B) (hBE : HasBlockEnc s A UA) :
    1 / 2 ≤ prob (measProj (wF s n)) ((progF s n κ ε).run (QLSP.boxes B UA) (ket 0)) (aM s) ∧
      IsApproxOutput ε (solState A b)
        (post (measProj (wF s n)) ((progF s n κ ε).run (QLSP.boxes B UA) (ket 0)) (aM s)) := by
  have hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ := hBE.1
  have hBu : (B : Op n) ∈ unitaryGroup (Qubits n) ℂ := hB.1
  have hAeq : A = block (UA ()) := by
    have h := hBE.2.2.2
    rw [Complex.ofReal_one, one_smul] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  obtain ⟨-, hAu, -, hAinv⟩ := hA
  rw [hAeq] at hAu hAinv ⊢
  obtain ⟨hp, u, hu, hd⟩ := round_analysis (n := n) B UA hBu hUA hκ hε hε1 hAu hAinv
  have hrun := run_progF (n := n) B UA κ ε
  refine ⟨?_, ?_⟩
  · show 1 / 2 ≤ prob (measProj ((wM s n).trans (Efin s n).toEmbedding)) _ (aM s)
    rw [hrun, prob_relab]
    exact hp
  · obtain ⟨c, hc, hbc⟩ := prep_phase hB hb
    refine ⟨(u * c) • γ0 s, by rw [norm_smul, norm_mul, hu, hc, norm_γ0]; norm_num, ?_⟩
    show ‖post (measProj ((wM s n).trans (Efin s n).toEmbedding)) _ (aM s) - _‖ ≤ ε
    rw [hrun, post_relab]
    have hT : tensor (solState (block (UA ())) b) ((u * c) • γ0 s) =
        relab (Efin s n) (tensor (ket ![1]) (tensor (ket ![0])
          (lift0 (u • kEnd (block (UA ())) (act (B : Op n) (ket 0)))))) := by
      rw [kEnd, ← tensor_smul_right, ← tensor_smul_right, relab_target, hbc, xhat_smul _ _ hc,
        xhat_eq_solState, smul_smul, tensor_smul_right, tensor_smul_left]
    rw [hT, ← relab_sub, norm_relab]
    exact hd

/-! ## Queries -/

lemma queries_progF (κ ε : ℝ) : (progF s n κ ε).queries = 1 + 6 * Tad κ + 6 * (2 * ellF κ ε) := by
  have hw : (walkC s n κ).queries = 1 + 6 * Tad κ := by
    rw [walkC, QUBITIZATION.queries_append', queries_prepC, queries_evoC]
  have hf : (flagC s n).queries = 0 := by
    rw [flagC, Program.queries, AE.count_mapWires, ← Program.queries, queries_cnotPiC]
  rw [progF, Program.queries, AE.count_mapWires, ← Program.queries, roundN,
    QUBITIZATION.queries_append', QUBITIZATION.queries_append', hf, Program.queries, AE.count_mapWires,
    ← Program.queries, hw, Program.queries, AE.count_mapWires, ← Program.queries, queries_coreC]
  ring

/-- The constant of the query bound. -/
def Cq : ℝ := 2 ^ 32

lemma queries_le {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ((progF s n κ ε).queries : ℝ) ≤ Cq * κ * Real.log (1 / ε) := by
  rw [queries_progF]
  push_cast
  set L := Real.log (1 / ε) with hL
  have hl2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hlog2 := Real.log_two_gt_d9
  have hL0 : 1 / 2 ≤ L := by linarith
  have h6 : Real.log (6 / ε) = Real.log 6 + L := by
    rw [hL, show (6 : ℝ) / ε = 6 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hlog6 : Real.log 6 ≤ 3 * L := by
    have : Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith
  have hT := Tad_le hκ
  have hℓ : (ellF κ ε : ℝ) ≤ 3 * κ * Real.log (6 / ε) + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * κ * Real.log (6 / ε) by
      have : 0 ≤ Real.log (6 / ε) := by rw [h6]; have := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num); linarith
      positivity)
    unfold ellF; linarith
  have hκL : κ ≤ 2 * (κ * L) := by nlinarith
  have hKb : Kb = 2 ^ 24 := rfl
  unfold Cq
  rw [h6] at hℓ
  nlinarith

end

end QCertBench.CASQLSP
