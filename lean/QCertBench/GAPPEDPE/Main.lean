import QCertBench.GAPPEDPE.Cost

/-!
# GAPPEDPE: the main theorem

`QCertBench.GAPPEDPE.statement : Statement`, CKS Lemma 22 (arXiv:1511.02306v2, §5, p. 24):

* `eval_gpe_mem`: the program's operator is unitary.
* `run_gpe`: the runs (`run_runs`) and the vote (`act_voteCircuit`) leave `|0⟩_C ⊗ Γ₀ ⊗ ψ + |1⟩_C ⊗ Γ₁ ⊗ ψ`; with
  `β_c = ‖Γ_c‖` and `γ_c = Γ_c/‖Γ_c‖` this is CKS's form, and `β₀² + β₁² = ‖Γ‖² = 1` (`sum_norm_Gam`).
* `beta_one_le`, `beta_zero_le`: a wrong vote has weight at most `exp(−R/8) ≤ ε²` (`vote_tail`, `fail_le`, the
  decision lemmas), so `β ≤ ε`.
* `cost_proof`: the queries and the qubits.
-/

namespace QCertBench.GAPPEDPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE Matrix

noncomputable section

/-! ## A unitary procedure -/

lemma interp_mem {q : ℕ} {U : Op q} (hU : U ∈ unitaryGroup (Qubits q) ℂ) :
    ∀ k (s : QSym Unit (fun _ => q) uAccess k), interp (fun _ => U) k s ∈ unitaryGroup (Qubits k) ℂ
  | _, Sum.inl g => (gate_mat_mem_unitaryGroup_and_adjoint g).1
  | _, Sum.inr ⟨(), BoxSym.fwd⟩ => hU
  | _, Sum.inr ⟨(), BoxSym.inv h⟩ => absurd h Bool.false_ne_true
  | _, Sum.inr ⟨(), BoxSym.ctrl _⟩ => controlled_mem_unitaryGroup hU
  | _, Sum.inr ⟨(), BoxSym.ctrlInv h _⟩ => absurd h Bool.false_ne_true

/-- **GPE is a unitary procedure**: its operator is unitary for every unitary `U`. -/
theorem eval_gpe_mem {φ ε : ℝ} {q : ℕ} {U : Op q} (hU : U ∈ unitaryGroup (Qubits q) ℂ) :
    (gpeProgram φ ε q).eval (fun _ => U) ∈ unitaryGroup (Qubits (1 + (reps ε * estBits φ + q))) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (interp_mem hU) _

/-! ## The state -/

/-- **The state GPE leaves**: `|0⟩_C ⊗ Γ₀ ⊗ ψ + |1⟩_C ⊗ Γ₁ ⊗ ψ`. -/
theorem run_gpe {φ ε θ : ℝ} {q : ℕ} {U : Op q} {ψ : State q} (hU : U ∈ unitaryGroup (Qubits q) ℂ)
    (hψ : act U ψ = Complex.exp ((θ : ℂ) * Complex.I) • ψ) :
    (gpeProgram φ ε q).run (fun _ => U) (tensor (ket 0) (tensor (ket 0) ψ)) =
      tensor (ket ![0]) (tensor (Gsel φ (Gam (reps ε) (estBits φ) (turn θ)) 0) ψ) +
        tensor (ket ![1]) (tensor (Gsel φ (Gam (reps ε) (estBits φ) (turn θ)) 1) ψ) := by
  have hψ' : act U ψ = Complex.exp (2 * Real.pi * Complex.I * (turn θ : ℂ)) • ψ := by
    rw [hψ, exp_turn]
  have hr := run_runs (R := reps ε) (m := estBits φ) hU hψ'
  rw [AA.Program.run_eq] at hr
  rw [AA.Program.run_eq, gpeProgram, AA.Program.eval_append, AA.act_mul_apply, hr,
    AA.Program.eval_ofCircuit, act_voteCircuit]

/-- `v` normalized, or `|0⟩` when `v = 0`. -/
def unitOf {n : ℕ} (v : State n) : State n :=
  if v = 0 then ket 0 else ((‖v‖ : ℂ))⁻¹ • v

lemma norm_unitOf {n : ℕ} (v : State n) : ‖unitOf v‖ = 1 := by
  unfold unitOf
  split_ifs with h
  · exact norm_ket 0
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma smul_unitOf {n : ℕ} (v : State n) : ((‖v‖ : ℝ) : ℂ) • unitOf v = v := by
  unfold unitOf
  split_ifs with h
  · rw [h, norm_zero, Complex.ofReal_zero, zero_smul]
  · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)), one_smul]

/-! ## Norms -/

lemma norm_sq_Gsel {R m : ℕ} (φ : ℝ) (Γ : State (R * m)) (c : Fin 2) :
    ‖Gsel φ Γ c‖ ^ 2 = ∑ w ∈ Finset.univ.filter (fun w : Qubits (R * m) => vote φ w = c), ‖Γ w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  show ‖(if vote φ w = c then Γ w else 0)‖ ^ 2 = _
  split_ifs <;> simp

/-- Sums over `P`'s labels are sums over the `R` estimates. -/
lemma sum_blocks {R m : ℕ} (g : (Fin R → Qubits m) → ℝ) :
    ∑ w : Qubits (R * m), g (fun r => block r w) = ∑ ω : Fin R → Qubits m, g ω := by
  refine Fintype.sum_equiv (blocksEquiv R m) _ _ fun w => ?_
  congr 1
  funext r
  exact (blocksEquiv_apply w r).symm

lemma norm_sq_Gam {R m : ℕ} (ϑ : ℝ) (w : Qubits (R * m)) :
    ‖Gam R m ϑ w‖ ^ 2 = ∏ r : Fin R, ‖amp m ϑ (toNat (block r w))‖ ^ 2 := by
  show ‖∏ r : Fin R, amp m ϑ (toNat (block r w))‖ ^ 2 = _
  rw [norm_prod, Finset.prod_pow]

lemma sum_norm_Gam (R m : ℕ) (ϑ : ℝ) : ∑ w, ‖Gam R m ϑ w‖ ^ 2 = 1 := by
  simp_rw [norm_sq_Gam]
  rw [sum_blocks (fun ω => ∏ r : Fin R, ‖amp m ϑ (toNat (ω r))‖ ^ 2), ← Fintype.piFinset_univ,
    Finset.sum_prod_piFinset Finset.univ (fun _ x => ‖amp m ϑ (toNat x)‖ ^ 2)]
  simp [sum_norm_amp_sq]

/-- The weight of the labels of `P` whose estimates satisfy `Q`. -/
lemma sum_Gam_filter {R m : ℕ} (ϑ : ℝ) (Q : (Fin R → Qubits m) → Prop) [DecidablePred Q] :
    ∑ w ∈ Finset.univ.filter (fun w : Qubits (R * m) => Q fun r => block r w), ‖Gam R m ϑ w‖ ^ 2 =
      ∑ ω ∈ Finset.univ.filter Q, ∏ r : Fin R, ‖amp m ϑ (toNat (ω r))‖ ^ 2 := by
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [norm_sq_Gam]
  exact sum_blocks (fun ω => if Q ω then ∏ r : Fin R, ‖amp m ϑ (toNat (ω r))‖ ^ 2 else 0)

/-! ## The bounds -/

lemma exp_reps_le {ε : ℝ} (hε : 0 < ε) : Real.exp (-(reps ε : ℝ) / 8) ≤ ε ^ 2 := by
  have hc : 16 * Real.log (1 / ε) ≤ (reps ε : ℝ) := by
    unfold reps
    push_cast
    linarith [Nat.le_ceil (16 * Real.log (1 / ε))]
  have hl : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  rw [hl] at hc
  calc Real.exp (-(reps ε : ℝ) / 8) ≤ Real.exp (Real.log (ε ^ 2)) := by
        apply Real.exp_le_exp.2
        rw [Real.log_pow]
        push_cast
        linarith
    _ = ε ^ 2 := Real.exp_log (by positivity)

open Classical in
lemma vote_eq_one_iff {R m : ℕ} (φ : ℝ) (w : Qubits (R * m)) :
    vote φ w = 1 ↔ R ≤ 2 * (Finset.univ.filter fun r : Fin R => isLarge φ (block r w)).card := by
  classical
  unfold vote largeCount
  split_ifs with h
  · simp only [true_iff]
    convert h using 3
  · simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, false_iff]
    intro h'
    exact h (by convert h' using 3)

/-- **A small phase**: the vote says "large" with weight at most `ε²`. -/
theorem beta_one_le {φ ε θ : ℝ} {q : ℕ} {U : Op q} {ψ : State q} (hφ : 0 < φ) (hε : 0 < ε)
    (hU : U ∈ unitaryGroup (Qubits q) ℂ) (hψ1 : ‖ψ‖ = 1)
    (hψ : act U ψ = Complex.exp ((θ : ℂ) * Complex.I) • ψ) (h1 : -1 ≤ θ) (h2 : θ ≤ 1) (hθ : |θ| ≤ φ) :
    ‖Gsel φ (Gam (reps ε) (estBits φ) (turn θ)) 1‖ ≤ ε := by
  classical
  have hsq : ‖Gsel φ (Gam (reps ε) (estBits φ) (turn θ)) 1‖ ^ 2 ≤ ε ^ 2 := by
    rw [norm_sq_Gsel, Finset.filter_congr fun w _ => vote_eq_one_iff φ w,
      sum_Gam_filter (turn θ) (fun ω => reps ε ≤ 2 * (Finset.univ.filter fun r => isLarge φ (ω r)).card)]
    refine le_trans ?_ (exp_reps_le hε)
    refine vote_tail (Nat.succ_pos _) _ (sum_norm_amp_sq _) (isLarge φ) ?_
    refine fail_le hU hψ1 hψ h1 h2 (isLarge φ) fun x hx => ?_
    by_contra hc
    exact not_isLarge_of_small hφ h1 h2 hθ x (not_lt.1 hc) hx
  nlinarith [norm_nonneg (Gsel φ (Gam (reps ε) (estBits φ) (turn θ)) 1)]

/-- **A large phase**: the vote says "small" with weight at most `ε²`. -/
theorem beta_zero_le {φ ε θ : ℝ} {q : ℕ} {U : Op q} {ψ : State q} (hφ : 0 < φ) (hε : 0 < ε)
    (hU : U ∈ unitaryGroup (Qubits q) ℂ) (hψ1 : ‖ψ‖ = 1)
    (hψ : act U ψ = Complex.exp ((θ : ℂ) * Complex.I) • ψ) (h1 : -1 ≤ θ) (h2 : θ ≤ 1)
    (hθ : 2 * φ ≤ |θ|) :
    ‖Gsel φ (Gam (reps ε) (estBits φ) (turn θ)) 0‖ ≤ ε := by
  classical
  have hsq : ‖Gsel φ (Gam (reps ε) (estBits φ) (turn θ)) 0‖ ^ 2 ≤ ε ^ 2 := by
    rw [norm_sq_Gsel]
    have hsub : Finset.univ.filter (fun w : Qubits (reps ε * estBits φ) => vote φ w = 0) ⊆
        Finset.univ.filter (fun w : Qubits (reps ε * estBits φ) =>
          reps ε ≤ 2 * (Finset.univ.filter fun r => ¬ isLarge φ (block r w)).card) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      have hv : ¬ reps ε ≤ 2 * (Finset.univ.filter fun r : Fin (reps ε) => isLarge φ (block r w)).card := by
        intro h
        have := (vote_eq_one_iff φ w).2 h
        rw [hw.2] at this
        exact absurd this (by decide)
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun r : Fin (reps ε) => isLarge φ (block r w))
      rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) ?_
    refine le_trans (le_of_eq (sum_Gam_filter (turn θ)
      (fun ω => reps ε ≤ 2 * (Finset.univ.filter fun r => ¬ isLarge φ (ω r)).card))) ?_
    refine le_trans ?_ (exp_reps_le hε)
    refine vote_tail (Nat.succ_pos _) _ (sum_norm_amp_sq _) (fun x => ¬ isLarge φ x) ?_
    refine fail_le hU hψ1 hψ h1 h2 (fun x => ¬ isLarge φ x) fun x hx => ?_
    by_contra hc
    exact hx (isLarge_of_large hφ h1 h2 hθ x (not_lt.1 hc))
  nlinarith [norm_nonneg (Gsel φ (Gam (reps ε) (estBits φ) (turn θ)) 0)]

/-! ## Lemma 22 -/

/-- **CKS Lemma 22**, the state. -/
theorem lemma22_proof : Lemma22 := by
  intro φ ε hφ hφ4 hε q U θ ψ hU hψ1 hψ h1 h2
  refine ⟨eval_gpe_mem hU, ?_⟩
  set Γ := Gam (reps ε) (estBits φ) (turn θ) with hΓ
  have h0 : (ket (0 : Qubits 1)) = ket ![0] := congrArg ket (funext fun i => by fin_cases i; rfl)
  have e : ∀ (c : Fin 2), ((‖Gsel φ Γ c‖ : ℝ) : ℂ) • tensor (ket ![c]) (tensor (unitOf (Gsel φ Γ c)) ψ) =
      tensor (ket ![c]) (tensor (Gsel φ Γ c) ψ) := fun c => by
    rw [← tensor_smul_right, ← tensor_smul_left, smul_unitOf]
  refine ⟨‖Gsel φ Γ 0‖, ‖Gsel φ Γ 1‖, unitOf (Gsel φ Γ 0), unitOf (Gsel φ Γ 1), norm_nonneg _,
    norm_nonneg _, norm_unitOf _, norm_unitOf _, ?_, ?_, fun hθ => beta_one_le hφ hε hU hψ1 hψ h1 h2 hθ,
    fun hθ => beta_zero_le hφ hε hU hψ1 hψ h1 h2 hθ⟩
  · rw [norm_sq_Gsel, norm_sq_Gsel, ← sum_norm_Gam (reps ε) (estBits φ) (turn θ),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => vote φ w = 0)]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun w _ => ?_) fun _ _ => rfl
    constructor
    · intro h h'
      rw [h'] at h
      exact absurd h (by decide)
    · intro h
      generalize vote φ w = v at h ⊢
      fin_cases v
      · exact absurd rfl h
      · rfl
  · rw [run_gpe hU hψ, h0, e 0, e 1]

/-- **The statement of item `GAPPEDPE`.** -/
theorem statement : Statement :=
  ⟨lemma22_proof, cost_proof⟩

end

end QCertBench.GAPPEDPE
