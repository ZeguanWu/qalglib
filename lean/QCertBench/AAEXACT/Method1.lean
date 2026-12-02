import QCertBench.AAEXACT.Real
import QCertBench.AAUNK.Basic

/-!
# AAEXACT: Method 1 and Theorem 4

* `certainAfter_proof`, `integerCase_proof`: item `AA`'s `measureAfter_proof` (BHMT p. 7, from
  Eq. (8)) at `θ = π/(4m + 2)`, where `(2m + 1)θ = π/2`.
* The program `method1Prog n a` computes item `AA`'s `Q^{m̄}𝒜'` for `𝒜' = 𝒜 ⊗ ℬ` (`aPrime`) and
  the good outcomes `chiB χ`: `controlled S_χ` is the phase oracle of `chiB χ`
  (`controlled_phaseOracle`), `ℬ⁻¹ 𝒜⁻¹` is `𝒜'†`, and `zeroRefl` is `−S₀`
  (`eval_method1Prog`).
* `modified_proof`: `𝒜'|0⟩ = ℬ|0⟩ ⊗ 𝒜|0⟩`, whose probability for `chiB χ` is `(ā/a) · a = ā`.
* `method1_proof`, `theorem4_proof`: `ā = sin²(π/(4m̄ + 2))`, so `CertainAfter` applies to `𝒜'`;
  the counts are read from the program, and `CountBounds` gives the constants `1` and `4`.
-/

namespace QCertBench.AAEXACT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix
open scoped Kronecker

noncomputable section

variable {n : ℕ}

/-! ## `CertainAfter` and `IntegerCase` -/

/-- **`CertainAfter`**. -/
theorem certainAfter_proof : CertainAfter := by
  intro n m U χ hU hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [run_aaProgram hU, pow_zero, one_apply_eq_self, hA]
    norm_num
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hθ0 : 0 < Real.pi / (4 * (m : ℝ) + 2) := by positivity
    have hθ1 : Real.pi / (4 * (m : ℝ) + 2) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hs0 : 0 < Real.sin (Real.pi / (4 * (m : ℝ) + 2)) :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    have hs1 : Real.sin (Real.pi / (4 * (m : ℝ) + 2)) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hθ1
    have h := measureAfter_proof n U χ hU (by rw [hA]; positivity) (by rw [hA]; nlinarith)
      (Real.pi / (4 * (m : ℝ) + 2)) hA.symm hθ0.le hθ1.le m
    have hπ : (2 * (m : ℝ) + 1) * (Real.pi / (4 * (m : ℝ) + 2)) = Real.pi / 2 := by
      have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
    rw [h, hπ, Real.sin_pi_div_two, one_pow]

/-- **`IntegerCase`**. -/
theorem integerCase_proof : IntegerCase := by
  intro n U χ k hU h0 hk
  have h1 : goodProb χ (act U (ket 0)) ≤ 1 := AAUNK.goodProb_le_one (norm_act_ket_zero hU) χ
  refine certainAfter_proof n k U χ hU ?_
  have key := two_mTilde_mul h0
  rw [hk] at key
  have hθ : thetaA (goodProb χ (act U (ket 0))) = Real.pi / (4 * (k : ℝ) + 2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination 2 * key
  rw [← hθ, sin_sq_thetaA h0.le h1]

/-! ## Method 1's register -/

lemma zero_eq_vec : (0 : Qubits 1) = ![0] := by
  funext i
  fin_cases i
  rfl

/-- `|0⟩` on `1 + n` qubits is `|0⟩ ⊗ |0⟩`. -/
lemma ket_zero_eq : (ket (0 : Qubits (1 + n)) : State (1 + n)) =
    tensor (ket (0 : Qubits 1)) (ket (0 : Qubits n)) := by
  rw [tensor_ket]
  congr 1
  exact (eq_append_iff _ _ _).2 ⟨rfl, rfl⟩

/-- `|y⟩ = |b⟩ ⊗ |x⟩` with `b` the bit on wire `0` and `x` the system part. -/
lemma ket_split (y : Qubits (1 + n)) : ket y = tensor (ket ![bBit y]) (ket (sysPart y)) := by
  rw [tensor_ket]
  congr 1
  refine (eq_append_iff _ _ _).2 ⟨?_, rfl⟩
  funext i
  fin_cases i
  rfl

/-- Controlled `S_χ`, with the control on `ℬ`'s wire, is the phase oracle of `chiB χ`. -/
lemma controlled_phaseOracle (χ : Qubits n → Fin 2) :
    controlled (phaseOracle χ) = phaseOracle (chiB χ) := by
  refine op_ext fun y => ?_
  have hy := ket_split y
  rw [act_phaseOracle_ket]
  conv_lhs => rw [hy]
  rw [act_controlled_tensor]
  rcases Fin.exists_fin_two.mp ⟨bBit y, rfl⟩ with h | h
  · have hc : chiB χ y = 0 := by
      rw [chiB, ite_eq_right (by rw [h]; decide)]
    rw [hc, h, hy, h]
    simp [act_one]
  · have hc : chiB χ y = χ (sysPart y) := by
      rw [chiB, ite_eq_left h]
    rw [hc, h, hy, h]
    simp only [Fin.val_one, pow_one]
    rw [act_phaseOracle_ket, tensor_smul_right]

/-! ## The modified algorithm `𝒜 ⊗ ℬ` -/

/-- `𝒜' = 𝒜 ⊗ ℬ` on `1 + n` qubits: `U` on wires `1, …, n`, then `R_y(t)` on wire `0`. -/
def aPrime (U : Op n) (t : ℝ) : Op (1 + n) :=
  embed (Fin.castAddEmb n) (op1 (ryMat t)) * embed (Fin.natAddEmb 1) U

lemma aPrime_eq (U : Op n) (t : ℝ) :
    aPrime U t = reindex (Fin.appendEquiv 1 n) (Fin.appendEquiv 1 n) (op1 (ryMat t) ⊗ₖ U) := by
  rw [aPrime, embed_castAddEmb, embed_natAddEmb, reindex_mul_reindex, ← mul_kronecker_mul,
    mul_one, one_mul]

lemma ry_mem (t : ℝ) : op1 (ryMat t) ∈ unitaryGroup (Qubits 1) ℂ :=
  (gate_mat_mem_unitaryGroup_and_adjoint (Gate.Ry t)).1

lemma aPrime_mem {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (t : ℝ) :
    aPrime U t ∈ unitaryGroup (Qubits (1 + n)) ℂ :=
  mul_mem (embed_mem_unitaryGroup _ (ry_mem t)) (embed_mem_unitaryGroup _ hU)

lemma aPrime_conjTranspose (U : Op n) (t : ℝ) :
    (aPrime U t)ᴴ = embed (Fin.natAddEmb 1) Uᴴ * embed (Fin.castAddEmb n) (op1 (ryMat (-t))) := by
  rw [aPrime, conjTranspose_mul, ← embed_conjTranspose, ← embed_conjTranspose,
    ← op1_conjTranspose, ryMat_conjTranspose]

lemma act_aPrime_tensor (U : Op n) (t : ℝ) (u : State 1) (v : State n) :
    act (aPrime U t) (tensor u v) = tensor (act (op1 (ryMat t)) u) (act U v) := by
  rw [aPrime_eq, act_reindex_kronecker]

/-! ## The program computes `Q^{m̄}𝒜'` -/

section Eval

variable (U : Op n) (χ : Qubits n → Fin 2) (t : ℝ)

lemma eval_callA' : (AAEXACT.callA n).eval (interp (boxes U χ)) = embed (Fin.natAddEmb 1) U :=
  rfl

lemma eval_callAinv' :
    (AAEXACT.callAinv n).eval (interp (boxes U χ)) = embed (Fin.natAddEmb 1) Uᴴ :=
  rfl

lemma eval_rotB : (rotB n t).eval (interp (boxes U χ)) = embed (Fin.castAddEmb n) (op1 (ryMat t)) :=
  rfl

lemma eval_callCtrlChi : (callCtrlChi n).eval (interp (boxes U χ)) = phaseOracle (chiB χ) := by
  rw [← controlled_phaseOracle]
  exact embed_refl _

lemma eval_prefixProg : (prefixProg n t).eval (boxes U χ) = aPrime U t := by
  simp only [prefixProg, Program.eval_cons, Program.eval_nil, one_mul, eval_callA', eval_rotB,
    aPrime]

/-- One round is item `AA`'s round of `Q` for `𝒜' = 𝒜 ⊗ ℬ` and the good outcomes `chiB χ`. -/
lemma eval_roundProg :
    (roundProg n t).eval (boxes U χ) = (iterProg (1 + n)).eval (boxes (aPrime U t) (chiB χ)) := by
  rw [eval_iterProg, roundProg, Program.eval_append, Program.eval_append, Program.eval_ofCircuit,
    eval_zeroRefl]
  simp only [Program.eval_cons, Program.eval_nil, one_mul, eval_callA', eval_rotB, eval_callAinv',
    eval_callCtrlChi]
  rw [aPrime_conjTranspose, refl0, aPrime]
  noncomm_ring

/-- **Method 1's program computes `Q^{m̄}𝒜'`**: the same operator as item `AA`'s `aaProgram` for
`𝒜' = 𝒜 ⊗ ℬ` and `chiB χ`. -/
theorem eval_method1Prog (a : ℝ) :
    (method1Prog n a).eval (boxes U χ) =
      (aaProgram (1 + n) (mBar a)).eval (boxes (aPrime U (rotAngle a)) (chiB χ)) := by
  rw [method1Prog, Program.eval_append, Program.eval_flatten_replicate, eval_roundProg,
    eval_prefixProg, eval_aaProgram]

end Eval

/-! ## Probabilities on `1 + n` qubits -/

/-- The probability of `chiB χ` on `u ⊗ v` is `|u₁|²` times the probability of `χ` on `v`. -/
lemma goodProb_chiB_tensor (χ : Qubits n → Fin 2) (u : State 1) (v : State n) :
    goodProb (chiB χ) (tensor u v) = ‖u ![1]‖ ^ 2 * goodProb χ v := by
  have hc : ∀ (x : Qubits 1) (z : Qubits n),
      chiB χ (Fin.append x z) = if x 0 = 1 then χ z else 0 := by
    intro x z
    have hb : bBit (Fin.append x z) = x 0 := Fin.append_left x z 0
    have hs : sysPart (Fin.append x z) = z := funext fun j => Fin.append_right x z j
    rw [chiB, hb, hs]
  have ht : ∀ (x : Qubits 1) (z : Qubits n), tensor u v (Fin.append x z) = u x * v z := by
    intro x z
    simp [tensor_apply]
  have he : ∀ (x : Qubits 1) (z : Qubits n), Fin.appendEquiv 1 n (x, z) = Fin.append x z :=
    fun x z => funext fun i => by rw [Fin.appendEquiv_apply]
  rw [goodProb_eq_sum, goodProb_eq_sum, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
    ← (Fin.appendEquiv 1 n).sum_comp, Fintype.sum_prod_type, ← qubit1Equiv.sum_comp,
    Fin.sum_univ_two]
  simp only [he, hc, ht, qubit1Equiv_apply]
  have h0 : (![0] : Qubits 1) 0 = 0 := rfl
  have h1 : (![1] : Qubits 1) 0 = 1 := rfl
  simp only [h0, h1, ↓reduceIte, zero_ne_one, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [mul_pow]

/-- A good outcome for `chiB χ` is good for `chiSys χ`. -/
lemma goodProb_chiB_le (χ : Qubits n → Fin 2) (φ : State (1 + n)) :
    goodProb (chiB χ) φ ≤ goodProb (chiSys χ) φ := by
  rw [goodProb_eq_sum, goodProb_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have h := hy.2
  rw [chiB] at h
  split_ifs at h with hb
  · exact h
  · exact absurd h (by decide)

/-! ## The claims -/

/-- **`Modified`**. -/
theorem modified_proof : Modified := by
  intro n a h0 h1
  have hq0 : (0 : ℝ) ≤ aBar a / a := div_nonneg (aBar_pos a).le h0.le
  have hq1 : aBar a / a ≤ 1 := (div_le_one h0).2 (aBar_le h0 h1)
  have hc : Real.cos (rotAngle a / 2) = Real.sqrt (1 - aBar a / a) := by
    rw [rotAngle, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arcsin, Real.sq_sqrt hq0]
  have hs : Real.sin (rotAngle a / 2) = Real.sqrt (aBar a / a) := by
    rw [rotAngle, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (aBar a / a)]) (Real.sqrt_le_one.mpr hq1)]
  have hrot : act (Gate.Ry (rotAngle a)).mat (ket ![0]) =
      (Real.sqrt (1 - aBar a / a) : ℂ) • ket ![0] + (Real.sqrt (aBar a / a) : ℂ) • ket ![1] := by
    rw [Gate.mat, act_op1_ket]
    have e0 : ryMat (rotAngle a) 0 0 = (Real.cos (rotAngle a / 2) : ℂ) := rfl
    have e1 : ryMat (rotAngle a) 1 0 = (Real.sin (rotAngle a / 2) : ℂ) := rfl
    rw [e0, e1, hc, hs]
  refine ⟨hrot, fun U χ hU hA => ?_⟩
  have hrot' : act (op1 (ryMat (rotAngle a))) (ket (0 : Qubits 1)) =
      (Real.sqrt (1 - aBar a / a) : ℂ) • ket ![0] + (Real.sqrt (aBar a / a) : ℂ) • ket ![1] := by
    rw [zero_eq_vec]
    exact hrot
  have hv : ((Real.sqrt (1 - aBar a / a) : ℂ) • ket ![0] + (Real.sqrt (aBar a / a) : ℂ) • ket ![1] :
      State 1) ![1] = (Real.sqrt (aBar a / a) : ℂ) := by
    simp [ket_apply, vec1_zero_ne_one.symm]
  rw [Program.run_eq, eval_prefixProg, ket_zero_eq, act_aPrime_tensor, goodProb_chiB_tensor, hA,
    hrot', hv, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hq0,
    div_mul_cancel₀ _ h0.ne']

/-- The final state of Method 1 is a unit vector. -/
lemma norm_run_method1 {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (a : ℝ) : ‖(method1Prog n a).run (boxes U χ) (ket 0)‖ = 1 := by
  have hA := aPrime_mem hU (rotAngle a)
  rw [Program.run_eq, eval_method1Prog, eval_aaProgram, act_mul_apply,
    norm_act_unitary (pow_mem (AAUNK.iterProg_mem_unitaryGroup hA (chiB χ)) _),
    norm_act_ket_zero hA]

/-- Method 1 finds a good solution with certainty. -/
theorem method1_success {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) (hA : goodProb χ (act U (ket 0)) = a) :
    goodProb (chiB χ) ((method1Prog n a).run (boxes U χ) (ket 0)) = 1 ∧
      goodProb (chiSys χ) ((method1Prog n a).run (boxes U χ) (ket 0)) = 1 := by
  have hmod := ((modified_proof n a h0 h1).2 U χ hU hA)
  rw [Program.run_eq, eval_prefixProg] at hmod
  have hB : goodProb (chiB χ) ((method1Prog n a).run (boxes U χ) (ket 0)) = 1 := by
    rw [Program.run_eq, eval_method1Prog, ← Program.run_eq]
    exact certainAfter_proof (1 + n) (mBar a) _ _ (aPrime_mem hU _) (hmod.trans (aBar_eq a))
  refine ⟨hB, le_antisymm (AAUNK.goodProb_le_one (norm_run_method1 hU χ a) _) ?_⟩
  rw [← hB]
  exact goodProb_chiB_le χ _

/-! ## Counts -/

/-- The calls of Method 1's program: those of `𝒜` and `ℬ`, then `m̄` times those of a round. -/
lemma count_method1Prog (p : ∀ k, QSym Box (size n) access k → Bool)
    (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false) (a : ℝ) :
    Circuit.count p (method1Prog n a) =
      (if p _ (AAEXACT.callA n).gate then 1 else 0) +
        mBar a * ((if p _ (callCtrlChi n).gate then 1 else 0) +
          (if p _ (AAEXACT.callAinv n).gate then 1 else 0) +
            (if p _ (AAEXACT.callA n).gate then 1 else 0)) := by
  have hr : ∀ t, p _ (rotB n t).gate = false := fun t => hp _ _
  rw [method1Prog, count_append, count_flatten_replicate, prefixProg, roundProg, count_append,
    count_append, count_ofCircuit p hp]
  have h0 : Circuit.count p ([] : Circuit (QSym Box (size n) access) (1 + n)) = 0 := rfl
  simp only [count_cons, hr, h0, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  ring

lemma calls_A_fwd (a : ℝ) : (method1Prog n a).calls Box.A Call.fwd = mBar a + 1 := by
  rw [Program.calls, count_method1Prog _ (fun _ _ => rfl)]
  simp [AAEXACT.callA, AAEXACT.callAinv, callCtrlChi, BoxSym.call]
  ring

lemma calls_A_inv (a : ℝ) : (method1Prog n a).calls Box.A Call.inv = mBar a := by
  rw [Program.calls, count_method1Prog _ (fun _ _ => rfl)]
  simp [AAEXACT.callA, AAEXACT.callAinv, callCtrlChi, BoxSym.call]

lemma calls_chi_ctrl (a : ℝ) : (method1Prog n a).calls Box.chi Call.ctrl = mBar a := by
  rw [Program.calls, count_method1Prog _ (fun _ _ => rfl)]
  simp [AAEXACT.callA, AAEXACT.callAinv, callCtrlChi, BoxSym.call]

lemma queries_method1 (a : ℝ) : (method1Prog n a).queries = 3 * mBar a + 1 := by
  rw [Program.queries, count_method1Prog _ (fun _ _ => rfl)]
  simp [AAEXACT.callA, AAEXACT.callAinv, callCtrlChi]
  ring

/-- **`Method1`**. -/
theorem method1_proof : Method1 := fun _ _ h0 h1 =>
  ⟨calls_A_fwd _, calls_A_inv _, calls_chi_ctrl _, queries_method1 _,
    fun _ χ hU hA => method1_success hU χ h0 h1 hA⟩

/-- **`Theorem4`**: BHMT Theorem 4, with `c = 1`, `C = 4` and Method 1. -/
theorem theorem4_proof : Theorem4 := by
  refine ⟨1, 4, one_pos, by norm_num, fun n => ⟨method1Prog n, fun a h0 h1 => ?_⟩⟩
  have hc : (((method1Prog n a).calls Box.A Call.fwd + (method1Prog n a).calls Box.A Call.inv :
      ℕ) : ℝ) = 2 * (mBar a : ℝ) + 1 := by
    rw [calls_A_fwd, calls_A_inv]
    push_cast
    ring
  rw [hc]
  exact ⟨count_lower h0 h1, count_upper h0 h1, fun U χ hU hA => (method1_success hU χ h0 h1 hA).2⟩

end

end QCertBench.AAEXACT
