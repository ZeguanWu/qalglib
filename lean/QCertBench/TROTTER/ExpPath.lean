import QCertBench.TROTTER.Statement
import QCertBench.HYBRID.Basic

/-!
# TROTTER: derivatives of products of exponentials

`expPath B τ = e^{τB}` and the ordered product `listExp L τ = e^{τB₁} ⋯ e^{τBₙ}` of a list
`L = [B₁, …, Bₙ]` (block `matexp`). These are the facts the Taylor route of CSTWZ Lemma 6 uses,
Eqs. (20)–(21):
* `dᵏ/dτᵏ e^{τB} = Bᵏ e^{τB}` (`iteratedDeriv_expPath`), and both functions are smooth;
* `‖dᵏ/dτᵏ listExp L τ‖ ≤ (∑ᵢ ‖Bᵢ‖)ᵏ ∏ᵢ ‖e^{τBᵢ}‖` (`norm_iteratedDeriv_listExp_le`), the
  multinomial bound (21), obtained from the Leibniz rule one factor at a time;
* `‖e^X‖ ≤ e^{‖X‖}` (`norm_exp_le`), and `‖e^{τB}‖ ≤ 1` for anti-Hermitian `B`
  (`norm_expPath_le_one`).
-/

namespace QCertBench.TROTTER

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `expPath B τ = e^{τB}`. -/
noncomputable def expPath (B : Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (τ • B)

theorem hasDerivAt_expPath (B : Matrix ι ι ℂ) (τ : ℝ) :
    HasDerivAt (expPath B) (B * expPath B τ) τ :=
  hasDerivAt_exp_smul_const' B τ

theorem expPath_zero (B : Matrix ι ι ℂ) : expPath B 0 = 1 := by
  simp [expPath]

theorem iteratedDeriv_expPath (B : Matrix ι ι ℂ) :
    ∀ k : ℕ, iteratedDeriv k (expPath B) = fun τ => B ^ k * expPath B τ
  | 0 => by funext τ; simp
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_expPath B k]
    funext τ
    rw [((hasDerivAt_expPath B τ).const_mul (B ^ k)).deriv, pow_succ, mul_assoc]

theorem contDiff_expPath (B : Matrix ι ι ℂ) : ContDiff ℝ ∞ (expPath B) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_expPath]
  exact fun τ => ((hasDerivAt_expPath B τ).const_mul (B ^ m)).differentiableAt

theorem norm_pow_le_pow_norm (B : Matrix ι ι ℂ) (k : ℕ) : ‖B ^ k‖ ≤ ‖B‖ ^ k := by
  rcases k with _ | k
  · simpa using QCertBench.HYBRID.norm_one_le
  · exact norm_pow_le' B k.succ_pos

theorem norm_iteratedDeriv_expPath_le (B : Matrix ι ι ℂ) (k : ℕ) (τ : ℝ) :
    ‖iteratedDeriv k (expPath B) τ‖ ≤ ‖B‖ ^ k * ‖expPath B τ‖ := by
  rw [iteratedDeriv_expPath]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_pow_le_pow_norm B k) (norm_nonneg _))

/-- `listExp L τ = e^{τB₁} ⋯ e^{τBₙ}` for `L = [B₁, …, Bₙ]`. -/
noncomputable def listExp (L : List (Matrix ι ι ℂ)) (τ : ℝ) : Matrix ι ι ℂ :=
  (L.map fun B => expPath B τ).prod

theorem listExp_nil : listExp ([] : List (Matrix ι ι ℂ)) = fun _ => 1 := by
  funext τ; simp [listExp]

theorem listExp_cons (B : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ)) :
    listExp (B :: L) = fun τ => expPath B τ * listExp L τ := by
  funext τ; simp [listExp]

theorem listExp_zero (L : List (Matrix ι ι ℂ)) : listExp L 0 = 1 := by
  simp [listExp, expPath_zero]

theorem contDiff_listExp (L : List (Matrix ι ι ℂ)) : ContDiff ℝ ∞ (listExp L) := by
  induction L with
  | nil => rw [listExp_nil]; exact contDiff_const
  | cons B L ih => rw [listExp_cons]; exact (contDiff_expPath B).mul ih

/-- The multinomial bound (21): `‖dᵏ/dτᵏ (e^{τB₁} ⋯ e^{τBₙ})‖ ≤ (∑ᵢ ‖Bᵢ‖)ᵏ ∏ᵢ ‖e^{τBᵢ}‖`. -/
theorem norm_iteratedDeriv_listExp_le (L : List (Matrix ι ι ℂ)) (k : ℕ) (τ : ℝ) :
    ‖iteratedDeriv k (listExp L) τ‖ ≤
      (L.map fun B => ‖B‖).sum ^ k * (L.map fun B => ‖expPath B τ‖).prod := by
  induction L generalizing k with
  | nil =>
    rw [listExp_nil, iteratedDeriv_const]
    rcases k with _ | k
    · simpa using QCertBench.HYBRID.norm_one_le
    · simp
  | cons B L ih =>
    rw [listExp_cons]
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (contDiff_infty.1 (contDiff_expPath B) k)
      (contDiff_infty.1 (contDiff_listExp L) k) τ (n := k) le_rfl
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hmul
    set s := (L.map fun B => ‖B‖).sum
    set M := (L.map fun B => ‖expPath B τ‖).prod
    calc ‖iteratedDeriv k (fun τ => expPath B τ * listExp L τ) τ‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedDeriv i (expPath B) τ‖ *
            ‖iteratedDeriv (k - i) (listExp L) τ‖ := hmul
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (‖B‖ ^ i * ‖expPath B τ‖) *
            (s ^ (k - i) * M) := by
          gcongr with i hi
          · exact norm_iteratedDeriv_expPath_le B i τ
          · exact ih (k - i)
      _ = (‖B‖ + s) ^ k * (‖expPath B τ‖ * M) := by
          rw [add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ((B :: L).map fun B => ‖B‖).sum ^ k * ((B :: L).map fun B => ‖expPath B τ‖).prod := by
          simp [s, M]

/-- `‖e^X‖ ≤ e^{‖X‖}`, from the exponential series and `‖Xⁿ‖ ≤ ‖X‖ⁿ`. -/
theorem norm_exp_le (X : Matrix ι ι ℂ) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' X)).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) (NormedSpace.norm_expSeries_summable' X)
    (NormedSpace.expSeries_summable' ‖X‖)
  rw [norm_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_pow_norm X n) (norm_nonneg _) |>.trans
    (le_of_eq (by rw [Real.norm_of_nonneg (by positivity)]))

/-- For anti-Hermitian `B`, `e^{τB}` is unitary: it is `e^{−iτ(iB)}` with `iB` Hermitian
(`QCertBench.DUHAMEL`'s argument, here through the star algebra). -/
theorem expPath_mem_unitaryGroup {B : Matrix ι ι ℂ} (hB : Bᴴ = -B) (τ : ℝ) :
    expPath B τ ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, expPath, ← Matrix.exp_conjTranspose,
    conjTranspose_smul, hB, star_trivial, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (τ • B)).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

theorem norm_expPath_le_one {B : Matrix ι ι ℂ} (hB : Bᴴ = -B) (τ : ℝ) : ‖expPath B τ‖ ≤ 1 :=
  QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup (expPath_mem_unitaryGroup hB τ)

end QCertBench.TROTTER
