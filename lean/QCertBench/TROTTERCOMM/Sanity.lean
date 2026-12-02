import QCertBench.TROTTERCOMM.Statement
import QCertBench.TROTTER.Sanity

/-!
# TROTTERCOMM: sanity checks

1. **The hypotheses hold together, with `α̃_comm > 0`** (`hypotheses`): for the Lie–Trotter formula
   (`p = 1`, `Υ = 1`, coefficients `1`) with the non-commuting anti-Hermitian summands `iσ_x`, `iσ_z`
   (item `TROTTER`'s `lieTrotter_hyps`), `|a| ≤ 1`, the summands are anti-Hermitian, the formula is
   of order `1`, and `α̃_comm = ∑ ‖[H_{γ_2}, H_{γ_1}]‖ > 0`, so neither bound is trivially `0`. The
   times `t ≥ 0`, accuracies `ε > 0` and step counts are free; `r = ⌈C α̃^{1/p} t^{1+1/p}/ε^{1/p}⌉`
   (at least `1`) meets the threshold of `Corollary12` (`threshold_ceil`).
2. **`p ≥ 1` is needed** (`p_zero_fails`): with no stages (`Υ = 0`, so `𝒮(t) = I`), one summand
   `H₁ = 1` on `ℂ¹` and `p = 0`, the formula is of order `0`, but `‖𝒮(1) − e^{H}‖ > 0` while the
   bound of (54) with `p = 0` is `0` (its constant has the factor `Υ^{p+1} = 0`).
-/

namespace QCertBench.TROTTERCOMM.Sanity

open Matrix Filter Topology Asymptotics QCertBench.TROTTER QCertBench.TROTTER.Sanity
open scoped Matrix.Norms.L2Operator

/-- The summands `iσ_x`, `iσ_z`. -/
noncomputable abbrev Hex : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Complex.I • σx, Complex.I • σz]

theorem nestedComm_two {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : ℕ}
    (H : Fin Γ → Matrix ι ι ℂ) (g : Fin 2 → Fin Γ) :
    nestedComm H g = H (g 1) * H (g 0) - H (g 0) * H (g 1) :=
  rfl

/-- `α̃_comm > 0` for `iσ_x`, `iσ_z` and `p = 1`. -/
theorem alphaTilde_pos : 0 < alphaTilde Hex 1 := by
  have hne := lieTrotter_hyps.2.2.2
  have h : 0 < ‖nestedComm Hex ![0, 1]‖ := by
    rw [norm_pos_iff, nestedComm_two]
    simpa [sub_ne_zero] using hne.symm
  exact lt_of_lt_of_le h
    (Finset.single_le_sum (f := fun g => ‖nestedComm Hex g‖) (fun g _ => norm_nonneg _)
      (Finset.mem_univ _))

/-- **The hypotheses of `Theorem11` and `Corollary12` hold together**, with `α̃_comm > 0`. -/
theorem hypotheses :
    (∀ (υ : Fin 1) (γ : Fin 2), |(fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) υ γ| ≤ 1) ∧
    (∀ γ, (Hex γ)ᴴ = -(Hex γ)) ∧
    IsOrder 1 (productFormula (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1) Hex)
      (∑ γ, Hex γ) ∧
    0 < alphaTilde Hex 1 :=
  ⟨lieTrotter_hyps.1, lieTrotter_hyps.2.1, lieTrotter_hyps.2.2.1, alphaTilde_pos⟩

/-- `r = ⌈C α̃^{1/p} t^{1+1/p}/ε^{1/p}⌉` (at least `1`) meets the threshold of `Corollary12`. -/
theorem threshold_ceil (C α t ε : ℝ) (p : ℕ) :
    C * α ^ ((1 : ℝ) / p) * t ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p) ≤
      (max 1 ⌈C * α ^ ((1 : ℝ) / p) * t ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p)⌉₊ : ℕ) ∧
    1 ≤ max 1 ⌈C * α ^ ((1 : ℝ) / p) * t ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p)⌉₊ := by
  refine ⟨?_, le_max_left _ _⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

/-- The one summand `1` on `ℂ¹`. -/
noncomputable abbrev H1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1

theorem productFormula_zero_stages (t : ℝ) :
    productFormula (fun (_ : Fin 0) (_ : Fin 1) => (1 : ℝ)) (fun _ => 1) H1 t = 1 := by
  simp [productFormula]

/-- With no stages, the formula `𝒮(t) = I` is of order `0` for `H = 1`. -/
theorem isOrder_zero :
    IsOrder 0 (productFormula (fun (_ : Fin 0) (_ : Fin 1) => (1 : ℝ)) (fun _ => 1) H1)
      (∑ γ, H1 γ) := by
  unfold IsOrder
  have h := (hasDerivAt_expPath (∑ γ, H1 γ) 0).isBigO_sub
  simp only [expPath, zero_smul, NormedSpace.exp_zero, sub_zero] at h
  have h' := h.neg_left
  refine (h'.congr_left fun t => ?_).congr_right fun t => by simp
  rw [productFormula_zero_stages, neg_sub]

/-- `e^{1} − 1 ≠ 0` on `ℂ¹`. -/
theorem one_sub_exp_ne : (1 : Matrix (Fin 1) (Fin 1) ℂ) -
    NormedSpace.exp ((1 : ℝ) • ∑ γ, H1 γ) ≠ 0 := by
  have hd : (1 : ℝ) • ∑ γ, H1 γ = diagonal fun _ => (1 : ℂ) := by
    simp [H1, diagonal_one]
  rw [hd, exp_diagonal]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.sub_apply, one_apply_eq, diagonal_apply_eq, Matrix.zero_apply] at h00
  have hexp : NormedSpace.exp (fun _ : Fin 1 => (1 : ℂ)) 0 = Complex.exp 1 := by
    rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rw [hexp] at h00
  have : Complex.exp 1 = 1 := (sub_eq_zero.1 h00).symm
  have h1 : Real.exp 1 = 1 := by exact_mod_cast (Complex.ofReal_exp 1).trans this
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

/-- **`p ≥ 1` is needed**: for `p = 0`, no stages and `H = 1` on `ℂ¹`, the formula is of order `0`
and `|a| ≤ 1` holds vacuously, but (54) fails at `t = 1`. -/
theorem p_zero_fails :
    (∀ (υ : Fin 0) (γ : Fin 1), |(fun (_ : Fin 0) (_ : Fin 1) => (1 : ℝ)) υ γ| ≤ 1) ∧
    IsOrder 0 (productFormula (fun (_ : Fin 0) (_ : Fin 1) => (1 : ℝ)) (fun _ => 1) H1)
      (∑ γ, H1 γ) ∧
    ¬ ‖productFormula (fun (_ : Fin 0) (_ : Fin 1) => (1 : ℝ)) (fun _ => 1) H1 1 -
        NormedSpace.exp ((1 : ℝ) • ∑ γ, H1 γ)‖ ≤
      2 * ((0 : ℕ) : ℝ) ^ (0 + 1) / (0 + 1) * alphaTilde H1 0 * (1 : ℝ) ^ (0 + 1) *
        Real.exp (2 * 1 * ((0 : ℕ) : ℝ) * ∑ γ, ‖H1 γ‖) := by
  refine ⟨fun υ => υ.elim0, isOrder_zero, fun h => ?_⟩
  rw [productFormula_zero_stages] at h
  have hpos : 0 < ‖(1 : Matrix (Fin 1) (Fin 1) ℂ) - NormedSpace.exp ((1 : ℝ) • ∑ γ, H1 γ)‖ :=
    norm_pos_iff.2 one_sub_exp_ne
  have hr : 2 * ((0 : ℕ) : ℝ) ^ (0 + 1) / (0 + 1) * alphaTilde H1 0 * (1 : ℝ) ^ (0 + 1) *
      Real.exp (2 * 1 * ((0 : ℕ) : ℝ) * ∑ γ, ‖H1 γ‖) = 0 := by simp
  rw [hr] at h
  linarith

end QCertBench.TROTTERCOMM.Sanity
