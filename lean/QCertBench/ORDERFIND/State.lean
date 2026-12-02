import QCertBench.ORDERFIND.Basic

/-!
# ORDERFIND: the state (5.4)

The circuit run on `|0⟩`, instruction block by instruction block:
* the Hadamards give `q^{−1/2} ∑_a |a⟩|0⟩` (5.1) (`act_hLayer_zero`, `step_h`);
* MODEXP's network gives `q^{−1/2} ∑_a |a⟩|x^a mod n⟩` (5.2) (`step_modexp`, MODEXP's `Superposition`);
* the QFT on the first register gives (5.4) (`step_qft`, QFT's `eval_qftCircuit`).
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP
open scoped Matrix

noncomputable section

variable {L ℓ : ℕ}

/-- A layer of Hadamards on distinct wires, on a product state. -/
theorem act_hLayer_list (l : List (Fin L)) (hl : l.Nodup) (w : Fin L → Fin 2 → ℂ) :
    act (Circuit.eval (fun _ g => g.mat) (l.map QFT.hInstr)) (QFT.prodState w) =
      QFT.prodState (fun t => if t ∈ l then hadamardMat *ᵥ w t else w t) := by
  induction l generalizing w with
  | nil => simp [act_one]
  | cons t l ih =>
    rw [List.map_cons]
    show act (Circuit.eval (fun _ g => g.mat) (l.map QFT.hInstr) *
      (QFT.hInstr t).eval (fun _ g => g.mat)) (QFT.prodState w) = _
    rw [QFT.act_mul_apply, QFT.act_hInstr, ih (List.nodup_cons.1 hl).2]
    congr 1
    funext s
    by_cases hs : s = t
    · subst hs
      have hn : s ∉ l := (List.nodup_cons.1 hl).1
      simp [hn]
    · simp [hs]

/-- The amplitude of each basis state after the Hadamard layer on `|0⟩`. -/
theorem act_hLayer_zero :
    act (Circuit.eval (fun _ g => g.mat) (hLayer L)) (ket 0) =
      ∑ v : Qubits L, ((Real.sqrt (2 ^ L) : ℝ) : ℂ)⁻¹ • ket v := by
  rw [hLayer, QFT.ket_eq_prodState, act_hLayer_list _ (List.nodup_finRange L)]
  ext v
  simp only [List.mem_finRange, ite_true, QFT.prodState_apply, Pi.zero_apply]
  rw [show (∑ v' : Qubits L, ((Real.sqrt (2 ^ L) : ℝ) : ℂ)⁻¹ • ket v') v =
      ((Real.sqrt (2 ^ L) : ℝ) : ℂ)⁻¹ by simp [ket_apply]]
  have hH : ∀ b : Fin 2, (hadamardMat *ᵥ QFT.basisVec 0) b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    intro b
    fin_cases b <;> simp [hadamardMat, QFT.basisVec, Matrix.mulVec, dotProduct]
  simp only [hH, Finset.prod_const, Finset.card_univ, Fintype.card_fin, QFT.sqrt_two_pow,
    Complex.ofReal_pow, inv_pow]

/-- (5.1): the Hadamards on the first register. -/
theorem step_h :
    act (Circuit.eval (fun _ g => g.mat) (Circuit.mapWires (firstW L ℓ) (hLayer L)))
        (ket (label 0 0 0 0 0 0 0)) =
      ∑ v : Qubits L, ((Real.sqrt (2 ^ L) : ℝ) : ℂ)⁻¹ • ket (label v 0 0 0 0 0 0) := by
  rw [AE.eval_mapWires, QPE.act_embed_ket, label_comp_firstW]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [fill_firstW_label]
  congr 1
  have h := congrArg (fun φ : State L => φ v) (act_hLayer_zero (L := L))
  simp only [act_ket] at h
  rw [show (0 : Qubits L) = (0 : Qubits L) from rfl]
  simpa [ket_apply] using h

/-- (5.2): MODEXP's network computes `x^a mod n` in the second register. -/
theorem step_modexp (N : Qubits ℓ) (x b : ℕ) (hN : 2 ≤ toNat N) (hxb : x * b ≡ 1 [MOD toNat N])
    (ψ : Qubits L → ℂ) :
    act (Circuit.eval (fun _ g => g.mat) (modExpZero ℓ L N x b))
        (∑ v, ψ v • ket (label v 0 0 0 0 0 0)) =
      ∑ v, ψ v • ket (label v (bits ℓ (x ^ toNat v % toNat N)) 0 0 0 0 0) := by
  obtain ⟨-, f, hf, he⟩ := MODEXP.superposition ℓ L N x b hN hxb
  rw [he ψ]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← hf v, bits_toNat]

/-- (5.3): the QFT on the first register of `|a⟩|y⟩|0⟩`. -/
theorem step_qft (a : Qubits L) (y : Qubits ℓ) :
    act (Circuit.eval (fun _ g => g.mat) (Circuit.mapWires (firstW L ℓ) (QFT.qftCircuit L)))
        (ket (label a y 0 0 0 0 0)) =
      ∑ c : Qubits L, (((Real.sqrt (2 ^ L) : ℝ) : ℂ)⁻¹ *
        DFT.root (2 ^ L) ^ (toNat c * toNat a)) • ket (label c y 0 0 0 0 0) := by
  rw [AE.eval_mapWires, QPE.act_embed_ket, label_comp_firstW]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [fill_firstW_label, QFT.eval_qftCircuit, QFT.qftOp_apply]

theorem root_pow_eq_ePhase (L a c : ℕ) :
    DFT.root (2 ^ L) ^ (c * a) = ePhase (2 ^ L) ((a * c : ℕ) : ℤ) := by
  rw [DFT.root, ← Complex.exp_nat_mul, ePhase]
  congr 1
  push_cast
  ring

/-- **(5.4).** -/
theorem finalState_eq (N : Qubits ℓ) (x b : ℕ) (hN : 2 ≤ toNat N)
    (hxb : x * b ≡ 1 [MOD toNat N]) :
    finalState ℓ L N x b =
      ∑ a : Qubits L, ∑ c : Qubits L,
        (((2 ^ L : ℕ) : ℂ)⁻¹ * ePhase (2 ^ L) ((toNat a * toNat c : ℕ) : ℤ)) •
          ket (label c (bits ℓ (x ^ toNat a % toNat N)) 0 0 0 0 0) := by
  rw [finalState, program, Circuit.eval_append, Circuit.eval_append,
    QFT.act_mul_apply, QFT.act_mul_apply, zero_eq_label, step_h,
    step_modexp N x b hN hxb, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, step_qft, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul, root_pow_eq_ePhase]
  congr 1
  have hq : ((Real.sqrt (2 ^ L) : ℝ) : ℂ) * ((Real.sqrt (2 ^ L) : ℝ) : ℂ) = ((2 ^ L : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  rw [← hq, mul_inv]
  ring

end

end QCertBench.ORDERFIND
