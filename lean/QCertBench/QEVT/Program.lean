import QCertBench.QEVT.Circuit

/-!
# QEVT: the whole circuit, its block and its counts (`ITEM.md`, D2)

* `full φN L`: Hadamards on `c` and `b`, the core, Hadamards (the proof's `(H ⊗ H ⊗ I)U_{Φ^{(c)}}(H ⊗ H ⊗ I)`).
* `prog a s φN L`: the same circuit on `1 + (1 + a) + s` qubits, the register order of the encoding.
* `block_prog`: its block is `¼∑_{c,b} ⟨0|W_{c,b}|0⟩`.
* `counts_prog`, `prog_mem_unitaryGroup`.
-/

namespace QCertBench.QEVT

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QSVT
open scoped InnerProductSpace Kronecker Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

variable {a s : ℕ}

/-- Hadamard gates on `c` and on `b`. -/
def hads : Circuit (Sym a s) (1 + (1 + (a + s))) :=
  [⟨Sym.H, wC a s⟩, ⟨Sym.H, wB a s⟩]

/-- The proof's circuit `(H ⊗ H ⊗ I)U_{Φ^{(c)}}(H ⊗ H ⊗ I)` on `1 + (1 + (a + s))` qubits. -/
def full (φN : ℝ) (L : List (ℝ × ℝ)) : Circuit (Sym a s) (1 + (1 + (a + s))) :=
  hads ++ core φN L ++ hads

/-- The wires of `1 + (1 + (a + s))` qubits as those of `1 + (1 + a) + s` qubits, in the same order. -/
def regroup (a s : ℕ) : Fin (1 + (1 + (a + s))) ↪ Fin (1 + (1 + a) + s) :=
  (finCongr (by omega)).toEmbedding

/-- **The circuit of Theorem 56** on `1 + (1 + a) + s` qubits. -/
def prog (a s : ℕ) (φN : ℝ) (L : List (ℝ × ℝ)) : Circuit (Sym a s) (1 + (1 + a) + s) :=
  Circuit.mapWires (regroup a s) (full φN L)

/-! ### The Hadamards -/

theorem act_hads (U : Op (a + s)) (u u' : State 1) (v : State (a + s)) :
    act (Circuit.eval (Sym.mat U) hads) (tensor u (tensor u' v)) =
      tensor (act Gate.H.mat u) (tensor (act Gate.H.mat u') v) := by
  simp only [hads, Circuit.eval_cons, Circuit.eval_nil, one_mul, act_mul, mul_apply_eq_comp]
  show act (embed (wB a s) Gate.H.mat) (act (embed (wC a s) Gate.H.mat) (tensor u (tensor u' v))) = _
  rw [act_wC, act_wB]

/-- `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
theorem ketPlus_eq : ketPlus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![0] + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![1] := by
  ext x
  obtain ⟨b, rfl⟩ : ∃ b, x = ![b] := ⟨x 0, qubits1_eq x⟩
  rw [ketPlus_apply]
  fin_cases b <;> simp [ket_apply]

theorem tensor_plus_plus (v : State (a + s)) :
    tensor ketPlus (tensor ketPlus v) = (1 / 2 : ℂ) • ∑ c : Fin 2, ∑ b : Fin 2, st c b v := by
  have h2 := inv_sqrt_two_mul_self
  rw [ketPlus_eq]
  simp only [tensor_add_left, tensor_smul_left, tensor_add_right, tensor_smul_right, Fin.sum_univ_two,
    st, smul_add, smul_smul, h2]
  abel

theorem inner_H_ket (c : Fin 2) :
    ⟪(ket ![0] : State 1), act Gate.H.mat (ket ![c])⟫_ℂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [inner_ket_act]
  fin_cases c <;> simp [Gate.mat, op1_apply, hadamardMat]

/-- **The entries of the circuit's block**, as inner products. -/
theorem inner_full (U : Op (a + s)) (φN : ℝ) (L : List (ℝ × ℝ)) (u v : State (a + s)) :
    ⟪st 0 0 u, act (Circuit.eval (Sym.mat U) (full φN L)) (st 0 0 v)⟫_ℂ =
      (1 / 4 : ℂ) * ∑ c : Fin 2, ∑ b : Fin 2, ⟪u, W U φN L c b v⟫_ℂ := by
  have h2 := inv_sqrt_two_mul_self
  rw [full, Circuit.eval_append, Circuit.eval_append, act_mul, act_mul, mul_apply_eq_comp,
    mul_apply_eq_comp]
  have hin : act (Circuit.eval (Sym.mat U) hads) (st 0 0 v) = (1 / 2 : ℂ) • ∑ c : Fin 2, ∑ b : Fin 2, st c b v := by
    rw [st, act_hads]
    exact tensor_plus_plus v
  rw [hin]
  simp only [map_smul, map_sum, act_core]
  simp only [st, act_hads, inner_smul_right, inner_sum, QUBITIZATION.inner_tensor, inner_H_ket,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show (1 / 4 : ℂ) = (1 / 2) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) by
    rw [h2]; norm_num]
  ring

/-! ### The labels and the block -/

theorem regroup_val (i : Fin (1 + (1 + (a + s)))) : ((regroup a s i : Fin _) : ℕ) = i := rfl

/-- The label `0^{a+2} y` read on `1 + (1 + (a + s))` qubits. -/
theorem lab_eq (y : Qubits s) :
    (Fin.append (0 : Qubits (1 + (1 + a))) y) ∘ regroup a s =
      Fin.append ![0] (Fin.append ![0] (Fin.append (0 : Qubits a) y)) := by
  funext i
  simp only [Function.comp_apply]
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · have h : regroup a s (Fin.castAdd (1 + (a + s)) j) = Fin.castAdd s (Fin.castAdd (1 + a) j) :=
      Fin.ext (by rw [regroup_val]; simp)
    rw [h, Fin.append_left, Fin.append_left, Fin.fin_one_eq_zero j]
    rfl
  · refine Fin.addCases (fun j => ?_) (fun m => ?_) k
    · have h : regroup a s (Fin.natAdd 1 (Fin.castAdd (a + s) j)) =
          Fin.castAdd s (Fin.natAdd 1 (Fin.castAdd a j)) :=
        Fin.ext (by rw [regroup_val]; simp)
      rw [h, Fin.append_left, Fin.append_right, Fin.append_left, Fin.fin_one_eq_zero j]
      rfl
    · refine Fin.addCases (fun t => ?_) (fun u => ?_) m
      · have h : regroup a s (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd s t))) =
            Fin.castAdd s (Fin.natAdd 1 (Fin.natAdd 1 t)) :=
          Fin.ext (by rw [regroup_val]; simp)
        rw [h, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
        rfl
      · have h : regroup a s (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd a u))) =
            Fin.natAdd (1 + (1 + a)) u :=
          Fin.ext (by rw [regroup_val]; simp; omega)
        rw [h, Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]

theorem ket_lab (y : Qubits s) :
    ket (Fin.append ![0] (Fin.append ![0] (Fin.append (0 : Qubits a) y))) = st 0 0 (ketZ y) := by
  rw [st, ketZ, tensor_ket, tensor_ket]

theorem agree_regroup (x x' : Qubits (1 + (1 + a) + s)) : Agree (regroup a s) x x' := by
  intro j hj
  exact absurd (hj ⟨j, by have := j.isLt; omega⟩) (by intro h; exact h (Fin.ext rfl))

/-- **The block of the circuit**: `¼∑_{c,b} ⟨0|W_{c,b}|0⟩`. -/
theorem block_prog (U : Op (a + s)) (φN : ℝ) (L : List (ℝ × ℝ)) :
    block (Circuit.eval (Sym.mat U) (prog a s φN L)) =
      (1 / 4 : ℂ) • ∑ c : Fin 2, ∑ b : Fin 2, compress (W U φN L c b) := by
  ext y y'
  rw [block_apply, prog, AE.eval_mapWires, embed_apply, ite_eq_left (agree_regroup _ _), lab_eq, lab_eq,
    ← inner_ket_act (Circuit.eval (Sym.mat U) (full φN L)), ket_lab, ket_lab, inner_full]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, compress, of_apply]

/-! ### Counts and unitarity -/

theorem count_append' (p : ∀ k, Sym a s k → Bool) {n : ℕ} (C₁ C₂ : Circuit (Sym a s) n) :
    Circuit.count p (C₁ ++ C₂) = Circuit.count p C₁ + Circuit.count p C₂ :=
  List.countP_append

/-- One step of the core after step `0`. -/
def step (h : Prop) [Decidable h] (φ₀ φ₁ : ℝ) : Circuit (Sym a s) (1 + (1 + (a + s))) :=
  ⟨if h then Sym.U else Sym.Udag, wR a s⟩ :: gadget φ₀ φ₁

theorem core_cons (φN : ℝ) (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    core (a := a) (s := s) φN (p :: L) = core φN L ++ step (Even (L.length + 1)) p.1 p.2 := rfl

theorem counts_step (h : Prop) [Decidable h] (φ₀ φ₁ : ℝ) :
    countU (step (a := a) (s := s) h φ₀ φ₁) + countUdag (step (a := a) (s := s) h φ₀ φ₁) = 1 ∧
    countCU (step (a := a) (s := s) h φ₀ φ₁) = 0 ∧ countPi (step (a := a) (s := s) h φ₀ φ₁) = 2 ∧
    countCrz (step (a := a) (s := s) h φ₀ φ₁) = 1 ∧ countH (step (a := a) (s := s) h φ₀ φ₁) = 0 ∧
    Circuit.size (step (a := a) (s := s) h φ₀ φ₁) = 4 := by
  by_cases hh : h <;>
    simp [step, hh, gadget, countU, countUdag, countCU, countPi, countCrz, countH, Circuit.count,
      Circuit.size]

theorem counts_core0 (φN : ℝ) :
    countU (core (a := a) (s := s) φN []) + countUdag (core (a := a) (s := s) φN []) = 0 ∧
    countCU (core (a := a) (s := s) φN []) = 1 ∧ countPi (core (a := a) (s := s) φN []) = 2 ∧
    countCrz (core (a := a) (s := s) φN []) = 1 ∧ countH (core (a := a) (s := s) φN []) = 0 ∧
    Circuit.size (core (a := a) (s := s) φN []) = 4 := by
  simp [core, gadget, countU, countUdag, countCU, countPi, countCrz, countH, Circuit.count,
    Circuit.size]

theorem counts_core (φN : ℝ) (L : List (ℝ × ℝ)) :
    countU (core (a := a) (s := s) φN L) + countUdag (core (a := a) (s := s) φN L) = L.length ∧
    countCU (core (a := a) (s := s) φN L) = 1 ∧
    countPi (core (a := a) (s := s) φN L) = 2 * (L.length + 1) ∧
    countCrz (core (a := a) (s := s) φN L) = L.length + 1 ∧
    countH (core (a := a) (s := s) φN L) = 0 ∧
    Circuit.size (core (a := a) (s := s) φN L) = 4 * (L.length + 1) := by
  induction L with
  | nil => simpa using counts_core0 (a := a) (s := s) φN
  | cons p L ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := counts_step (a := a) (s := s) (Even (L.length + 1)) p.1 p.2
    have e : ∀ q : ∀ k, Sym a s k → Bool, Circuit.count q (core φN (p :: L)) =
        Circuit.count q (core φN L) + Circuit.count q (step (Even (L.length + 1)) p.1 p.2) :=
      fun q => by rw [core_cons, count_append']
    have es : Circuit.size (core (a := a) (s := s) φN (p :: L)) = Circuit.size (core (a := a) (s := s) φN L) +
        Circuit.size (step (a := a) (s := s) (Even (L.length + 1)) p.1 p.2) := by
      rw [core_cons]
      exact List.length_append
    simp only [countU, countUdag, countCU, countPi, countCrz, countH] at h1 h2 h3 h4 h5 k1 k2 k3 k4 k5 ⊢
    simp only [e, es, List.length_cons]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem counts_hads :
    countU (hads (a := a) (s := s)) + countUdag (hads (a := a) (s := s)) = 0 ∧
    countCU (hads (a := a) (s := s)) = 0 ∧ countPi (hads (a := a) (s := s)) = 0 ∧
    countCrz (hads (a := a) (s := s)) = 0 ∧ countH (hads (a := a) (s := s)) = 2 ∧
    Circuit.size (hads (a := a) (s := s)) = 2 := by
  simp [hads, countU, countUdag, countCU, countPi, countCrz, countH, Circuit.count, Circuit.size]

theorem counts_prog (φN : ℝ) (L : List (ℝ × ℝ)) :
    countU (prog a s φN L) + countUdag (prog a s φN L) = L.length ∧ countCU (prog a s φN L) = 1 ∧
    countPi (prog a s φN L) = 2 * (L.length + 1) ∧ countCrz (prog a s φN L) = L.length + 1 ∧
    countH (prog a s φN L) = 4 ∧ Circuit.size (prog a s φN L) = 4 * (L.length + 1) + 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := counts_core (a := a) (s := s) φN L
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := counts_hads (a := a) (s := s)
  have e : ∀ q : ∀ k, Sym a s k → Bool, Circuit.count q (prog a s φN L) =
      Circuit.count q (hads (a := a) (s := s)) + (Circuit.count q (core (a := a) (s := s) φN L) +
        Circuit.count q (hads (a := a) (s := s))) :=
    fun q => by rw [prog, AE.count_mapWires, full, count_append', count_append', add_assoc]
  have es : Circuit.size (prog a s φN L) = Circuit.size (hads (a := a) (s := s)) +
      (Circuit.size (core (a := a) (s := s) φN L) + Circuit.size (hads (a := a) (s := s))) := by
    simp only [prog, full, Circuit.size, Circuit.mapWires, List.length_map, List.length_append]
    omega
  simp only [countU, countUdag, countCU, countPi, countCrz, countH] at h1 h2 h3 h4 h5 k1 k2 k3 k4 k5 ⊢
  simp only [e, es]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sym_unitary {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    ∀ (k : ℕ) (g : Sym a s k), Sym.mat U k g ∈ unitaryGroup (Qubits k) ℂ
  | _, .U => hU
  | _, .Udag => by
    show Uᴴ ∈ _
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  | _, .cU => controlled_mem_unitaryGroup hU
  | _, .cPi => cNot_mem_unitaryGroup isProjOp_zeroProj
  | _, .H => (gates_unitary 1 Gate.H).1
  | _, .crz φ₀ φ₁ => crzMat_mem_unitaryGroup φ₀ φ₁

theorem prog_mem_unitaryGroup {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ)
    (φN : ℝ) (L : List (ℝ × ℝ)) :
    Circuit.eval (Sym.mat U) (prog a s φN L) ∈ unitaryGroup (Qubits (1 + (1 + a) + s)) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (sym_unitary hU) _

end

end QCertBench.QEVT
