import QCertBench.BSSDP.Statement
import QCertBench.MMW.Sanity2
import QCertBench.DIAMOND.TraceNorm

/-!
# BSSDP: sanity checks

Not part of the proof. They show that the hypotheses of each claim can hold together.

* **`Theorem4Dual`** (`theorem4Dual_hypotheses`): item MMW's `sdpRun` (`max Tr(0·X)` subject to `Tr X ≤ 1` on
  `ℂ²`; `A₀ = I`, `b₀ = R = 1`), `δ = 1` (`ε = 1/28`), `α = 2`, `M = Q = 1`, and the run with the maximally
  mixed state in every round, `N_t = 1`, `q^{(t)} = e₀`, the estimates `e = 1`, `f = 0`: every event of
  `Run.Succeeds` holds (the losses are multiples of `I`, so every iterate is `I/2`, and `M^{(t)} = M̂^{(t)}`).
* **`Theorem4Time`** (`theorem4Time_hypotheses`): `n = m = 2`, `R = α = δ = ξ = 1`, `G_h̄ = G_M = 1`,
  `T_Meas = 0`.
-/

namespace QCertBench.BSSDP.Sanity

open Matrix QCertBench.MMW QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.BSSDP
open scoped ComplexOrder

noncomputable section

/-- **The iterates of scalar losses are `I/n`.** -/
theorem mmwIterate_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (η : ℝ) (c : ℂ)
    (t : ℕ) :
    mmwIterate η (fun _ => c • (1 : Matrix ι ι ℂ)) t = ((Fintype.card ι : ℂ))⁻¹ • (1 : Matrix ι ι ℂ) := by
  have hacc : accLoss (fun _ => c • (1 : Matrix ι ι ℂ)) t = ((t : ℂ) * c) • (1 : Matrix ι ι ℂ) := by
    simp [accLoss, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  set s : ℂ := -(η : ℂ) * ((t : ℂ) * c) with hs
  have hd : s • (1 : Matrix ι ι ℂ) = diagonal fun _ => s := by
    ext i j
    by_cases h : i = j <;> simp [diagonal, one_apply, h]
  have hW : mmwWeight η (fun _ => c • (1 : Matrix ι ι ℂ)) t = Complex.exp s • (1 : Matrix ι ι ℂ) := by
    rw [mmwWeight, hacc, smul_smul, ← hs, hd, Matrix.exp_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [diagonal, Complex.exp_eq_exp_ℂ]
    · simp [diagonal, one_apply, h]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mmwIterate, hW, trace_smul, trace_one, smul_smul]
  congr 1
  rw [smul_eq_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero s), one_mul]

/-- The run of the check: `ρ^{(t)} = I/2`, `N_t = 1`, `q^{(t)} = e₀`, `e = 1`, `f = 0`. -/
def run : Run (Fin 2) (Fin 1) 1 1 where
  ρ := fun _ => ((1 / 2 : ℝ) : ℂ) • 1
  N := fun _ => 1
  q := fun _ _ => 1
  smp := fun _ _ => 0
  est := fun _ _ => 1
  f := fun _ => 0
  smp' := fun _ _ => 0

theorem eps_one : eps 1 1 = 1 / 28 := by norm_num [eps]

theorem run_loss (t : ℕ) :
    run.loss sdpRun (eps 1 1) 2 t = ((((1 / 28 + 4) / 8 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [Run.loss, run, sdpRun, eps_one, Fin.sum_univ_one, sub_zero, smul_add, smul_smul]
  push_cast
  rw [← add_smul]
  congr 1
  norm_num

theorem run_lossHat (t : ℕ) :
    run.lossHat sdpRun (eps 1 1) 2 t = ((((1 / 28 + 4) / 8 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [Run.lossHat, Run.y, run, sdpRun_slack, eps_one, Pi.smul_apply, smul_eq_mul, smul_add,
    smul_smul]
  push_cast
  rw [← add_smul]
  congr 1
  norm_num

theorem isDensity_half : IsDensity (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨PosSemidef.one.smul (Complex.zero_le_real.2 (by norm_num)), ?_⟩
  rw [trace_smul, trace_one]
  simp

theorem run_iterate (t : ℕ) :
    mmwIterate (epsP 1 1) (run.loss sdpRun (eps 1 1) 2) t =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : run.loss sdpRun (eps 1 1) 2 =
      fun _ => ((((1 / 28 + 4) / 8 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := funext run_loss
  rw [h, mmwIterate_scalar]
  congr 1
  simp

/-- **The hypotheses of `Theorem4Dual` hold together.** -/
theorem theorem4Dual_hypotheses :
    sdpRun.IsHermitianData ∧ (∀ j, NormLE (sdpRun.A j) 1) ∧ NormLE sdpRun.C 1 ∧
      (∀ j, 1 ≤ sdpRun.b j) ∧ (∀ j, sdpRun.b j ≤ 1) ∧ sdpRun.A 0 = 1 ∧ sdpRun.b 0 = 1 ∧
      2 ≤ Fintype.card (Fin 2) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ 1 + eps 1 1 ≤ 2 ∧ 1 ≤ 1 ∧ 1 ≤ 1 ∧
      run.Succeeds sdpRun 1 2 1 (rounds (Fintype.card (Fin 2)) 1 1) := by
  have hA : NormLE (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
    simpa using normLE_smul_one 1 1 le_rfl (by norm_num)
  have hC : NormLE (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
    simpa using normLE_smul_one 0 1 (by norm_num) (by norm_num)
  refine ⟨sdpRun_hermitian, fun _ => hA, hC, fun _ => le_rfl, fun _ => le_rfl, rfl, rfl, le_rfl,
    one_pos, le_rfl, by rw [eps_one]; norm_num, le_rfl, le_rfl, ?_, ?_⟩
  · simp [run]
  · intro t _
    have hN : 1 ≤ nMax 1 2 1 := by
      rw [nMax, eps_one, Nat.one_le_ceil_iff]
      norm_num
    refine ⟨isDensity_half, fun _ => ?_, le_rfl, hN, fun _ => zero_le_one, by simp [run], ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · rw [run_iterate, show run.ρ t = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl,
        sub_self, DIAMOND.traceNorm_zero, eps_one]
      norm_num
    · simp [run, eps_one]
      norm_num
    · simp [run, sdpRun, eps_one]
      norm_num
    · simp [run, sdpRun, ip, eps_one]
      positivity
    · have h1 : ip (1 : Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ)⁻¹ • 1) = 1 := by
        simp [ip, trace_smul, trace_one]
      simp [run, sdpRun, h1, eps_one]
    · simp [run, sdpRun, eps_one]
    · rw [run_lossHat, run_loss, sub_self]
      refine ⟨?_, ?_⟩ <;> simp only [sub_zero, zero_add] <;>
        exact PosSemidef.one.smul (Complex.zero_le_real.2 (by positivity))

/-- **The hypotheses of `Theorem4Time` hold together.** -/
theorem theorem4Time_hypotheses :
    2 ≤ (2 : ℕ) ∧ 2 ≤ (2 : ℕ) ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, one_pos, le_rfl, one_pos, le_rfl, le_rfl, le_rfl⟩

end

end QCertBench.BSSDP.Sanity
