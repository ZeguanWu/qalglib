import QCertBench.DUHAMEL.Statement
import QCertBench.HYBRID.Basic

/-!
# DUHAMEL: the free evolution `e^{−irH}`

`evol H r = e^{−irH}` is the solution of `i∂ᵣU = HU`, `U(0) = I` (block `matexp`; LL's `U(t)` and
`U(t − s)` in Eq. (1.70)). The facts the proof uses:
* its derivative is `−iH e^{−irH}` (`hasDerivAt_evol`);
* the group law `e^{−i(a+b)H} = e^{−iaH} e^{−ibH}` (`evol_add`), so `e^{irH} e^{−irH} = I`;
* it commutes with `H` (`commute_evol`);
* for Hermitian `H` it is unitary, so `‖e^{−irH}‖ ≤ 1` (`norm_evol_le_one`; block `opnorm`, LL's
  `‖U(t − s)‖ = 1` in (1.71)).
-/

namespace QCertBench.DUHAMEL

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `evol H r = e^{−irH}`. -/
noncomputable def evol (H : Matrix ι ι ℂ) (r : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (r • -(Complex.I • H))

theorem hasDerivAt_evol (H : Matrix ι ι ℂ) (r : ℝ) :
    HasDerivAt (evol H) (-(Complex.I • H) * evol H r) r :=
  hasDerivAt_exp_smul_const' (-(Complex.I • H)) r

theorem continuous_evol (H : Matrix ι ι ℂ) : Continuous (evol H) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_evol H r).continuousAt

theorem evol_zero (H : Matrix ι ι ℂ) : evol H 0 = 1 := by
  simp [evol]

theorem evol_add (H : Matrix ι ι ℂ) (a b : ℝ) : evol H (a + b) = evol H a * evol H b := by
  unfold evol
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left a).smul_right b)

theorem evol_mul_neg (H : Matrix ι ι ℂ) (r : ℝ) : evol H r * evol H (-r) = 1 := by
  rw [← evol_add, add_neg_cancel, evol_zero]

theorem evol_neg_mul (H : Matrix ι ι ℂ) (r : ℝ) : evol H (-r) * evol H r = 1 := by
  rw [← evol_add, neg_add_cancel, evol_zero]

theorem commute_evol (H : Matrix ι ι ℂ) (r : ℝ) : Commute H (evol H r) := by
  unfold evol
  exact Commute.exp_right ((((Commute.refl H).smul_right Complex.I).neg_right).smul_right r)

theorem conjTranspose_evol {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    (evol H r)ᴴ = evol H (-r) := by
  unfold evol
  rw [← Matrix.exp_conjTranspose]
  congr 1
  simp [conjTranspose_smul, hH.eq, Complex.conj_I]

/-- For Hermitian `H`, `e^{−irH}` is unitary: `(e^{−irH})† e^{−irH} = e^{irH} e^{−irH} = I`. -/
theorem evol_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    evol H r ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_evol hH, evol_neg_mul]

theorem norm_evol_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) : ‖evol H r‖ ≤ 1 :=
  QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup (evol_mem_unitaryGroup hH r)

end QCertBench.DUHAMEL
