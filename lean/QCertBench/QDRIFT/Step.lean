import QCertBench.QDRIFT.Series
import QCertBench.QDRIFT.Norms
import QCertBench.QDRIFT.Tail

/-!
# QDRIFT: one step (claim `StepBound`, Eq. (10), (B10), (B12))

With a reference system `X`, (B1) holds entry by entry, so `(𝒰_N ⊗ 1)(M)` and `(e^{iτH_j}·e^{−iτH_j} ⊗ 1)(M)`
are the series of `(ℒ ⊗ 1)` and `(ℒ_j ⊗ 1)`. By `FirstOrder` the orders `0` and `1` cancel, so
`((𝒰_N − ℰ) ⊗ 1)(M)` is the tail of `𝒰_N` minus the average of the tails of the `e^{iτH_j}`. Each tail is
at most `∑_{n≥2}(2λt/N)ⁿ/n! ‖M‖₁` (`traceNorm_tail_le` with `‖ℒ‖_⋄ ≤ 2λ`, `‖ℒ_j‖_⋄ ≤ 2`), so
`‖𝒰_N − ℰ‖_⋄ ≤ 2 ∑_{n≥2}(2λt/N)ⁿ/n!`, and the `½` of `d_⋄` gives (B10). (B11) gives (B12).
-/

namespace QCertBench.QDRIFT

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.DIAMOND
open scoped Matrix.Norms.L2Operator

noncomputable section

section Tensor

variable {X : Type*} [Fintype X] [DecidableEq X] {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma tensorId_id' : tensorId (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) Z = LinearMap.id :=
  LinearMap.ext fun _ => Matrix.ext fun _ _ => rfl

lemma tensorId_smul' (c : ℂ) (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    tensorId (c • Φ) Z = c • tensorId Φ Z :=
  LinearMap.ext fun _ => Matrix.ext fun _ _ => rfl

lemma tensorId_sum' {κ : Type*} (s : Finset κ) (Φ : κ → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)) :
    tensorId (∑ i ∈ s, Φ i) Z = ∑ i ∈ s, tensorId (Φ i) Z := by
  induction s using Finset.cons_induction with
  | empty => exact LinearMap.ext fun _ => Matrix.ext fun _ _ => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, tensorId_add, ih]

lemma tensorId_pow (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    ∀ n : ℕ, tensorId (T ^ n) Z = tensorId T Z ^ n
  | 0 => tensorId_id'
  | n + 1 => by
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp, tensorId_comp,
      tensorId_pow T n]

end Tensor

/-- **(B1) with a reference system**, entry by entry. -/
lemma hasSum_tensorId {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {K : Matrix X X ℂ} (hK : K.IsHermitian) (s : ℝ) (M : Matrix (X × Z) (X × Z) ℂ) :
    HasSum (fun n : ℕ => ((s ^ n / n.factorial : ℝ) : ℂ) • (tensorId (liou K) Z ^ n) M)
      (tensorId (conjMap (expI K s)) Z M) := by
  refine Pi.hasSum.2 fun p => Pi.hasSum.2 fun q => ?_
  have h := liouville X K hK s (Matrix.of fun x x' => M (x, p.2) (x', q.2))
  have h' := Pi.hasSum.1 (Pi.hasSum.1 h p.1) q.1
  convert h' using 1
  · funext n
    rw [← tensorId_pow]
    rfl
  · rfl

/-- `‖𝒰_N − ℰ‖_⋄ ≤ 2 ∑_{n≥2}(2λt/N)ⁿ/n!`. -/
lemma diamondNorm_step_le {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι]
    {h : ι → ℝ} {Hs : ι → Matrix X X ℂ} (hd : IsDecomposition h Hs) {t : ℝ} (ht : 0 ≤ t)
    {N : ℕ} (hN : 0 < N) :
    diamondNorm (stepChannel h Hs t N - qdriftChannel h Hs t N) ≤
      2 * tail (2 * lam h * t / N) := by
  have hl := lam_pos hd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set x := 2 * lam h * t / N with hxdef
  have hx : 0 ≤ x := by positivity
  set τ := tau h t N with hτdef
  have hτ : 0 ≤ τ := by rw [hτdef, tau]; positivity
  have hsN : 0 ≤ t / N := by positivity
  have h2τ : τ * (2 * 1) = x := by rw [hτdef, hxdef, tau]; ring
  have hHx : t / N * (2 * ‖ham h Hs‖) ≤ x := by
    rw [hxdef]
    calc t / N * (2 * ‖ham h Hs‖) ≤ t / N * (2 * lam h) := by gcongr; exact norm_ham_le hd
      _ = 2 * lam h * t / N := by ring
  have hp : ∀ j, 0 ≤ h j / lam h := fun j => div_nonneg (hd.1 j).le hl.le
  have hsum := sum_prob hl.ne'
  refine inducedTraceNorm_le (by have := tail_nonneg hx; positivity) fun M => ?_
  show traceNorm (tensorId (stepChannel h Hs t N - qdriftChannel h Hs t N) X M) ≤ _
  -- the pieces
  set T0 := tensorId (liou (ham h Hs)) X
  set T : ι → _ := fun j => tensorId (liou (Hs j)) X
  set W0 := tensorId (stepChannel h Hs t N) X M
  set W : ι → _ := fun j => tensorId (conjMap (expI (Hs j) τ)) X M
  have hFO : M + ((t / N : ℝ) : ℂ) • T0 M = ∑ j, ((h j / lam h : ℝ) : ℂ) • (M + (τ : ℂ) • T j M) := by
    have e := congrArg (fun Φ => tensorId Φ X M) (firstOrder X ι h Hs hd t N hN)
    simpa only [tensorId_add, tensorId_smul', tensorId_id', tensorId_sum', LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sum_apply] using e
  have hdiff : tensorId (stepChannel h Hs t N - qdriftChannel h Hs t N) X M =
      (W0 - M - ((t / N : ℝ) : ℂ) • T0 M) -
        ∑ j, ((h j / lam h : ℝ) : ℂ) • (W j - M - (τ : ℂ) • T j M) := by
    simp only [sub_sub, smul_sub, Finset.sum_sub_distrib]
    rw [← hFO, tensorId_sub, LinearMap.sub_apply, qdriftChannel, tensorId_sum',
      LinearMap.sum_apply]
    simp only [tensorId_smul', LinearMap.smul_apply]
    abel
  have hM := traceNorm_nonneg M
  have hR0 : traceNorm (W0 - M - ((t / N : ℝ) : ℂ) • T0 M) ≤ tail x * traceNorm M := by
    have h0 := traceNorm_tail_le T0 (by positivity) (traceNorm_tensorId_liou_le (ham h Hs) X)
      hsN M W0 (hasSum_tensorId (ham_isHermitian hd) (t / N) M)
    exact h0.trans (mul_le_mul_of_nonneg_right (tail_mono (by positivity) hHx) hM)
  have hRj : ∀ j, traceNorm (W j - M - (τ : ℂ) • T j M) ≤ tail x * traceNorm M := by
    intro j
    have h0 := traceNorm_tail_le (T j) (by positivity) (traceNorm_tensorId_liou_le (Hs j) X)
      hτ M (W j) (hasSum_tensorId (hd.2 j).1 τ M)
    rwa [(hd.2 j).2, h2τ] at h0
  rw [hdiff]
  calc traceNorm ((W0 - M - ((t / N : ℝ) : ℂ) • T0 M) -
        ∑ j, ((h j / lam h : ℝ) : ℂ) • (W j - M - (τ : ℂ) • T j M))
      ≤ traceNorm (W0 - M - ((t / N : ℝ) : ℂ) • T0 M) +
          traceNorm (∑ j, ((h j / lam h : ℝ) : ℂ) • (W j - M - (τ : ℂ) • T j M)) := by
        rw [sub_eq_add_neg]
        exact (traceNorm_add_le _ _).trans_eq (by rw [traceNorm_neg])
    _ ≤ tail x * traceNorm M + ∑ j, h j / lam h * (tail x * traceNorm M) := by
        refine add_le_add hR0 ((traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hp j)]
        exact mul_le_mul_of_nonneg_left (hRj j) (hp j)
    _ = 2 * tail x * traceNorm M := by
        rw [← Finset.sum_mul, hsum]
        ring

/-- **The claim `StepBound`.** -/
theorem stepBound : StepBound := by
  intro X ι _ _ _ _ h Hs hd t ht N hN
  have hl := lam_pos hd
  have hmain := diamondNorm_step_le hd ht hN
  have h1 : diamondDist (stepChannel h Hs t N) (qdriftChannel h Hs t N) ≤
      tail (2 * lam h * t / N) := by
    rw [diamondDist]
    linarith
  refine ⟨h1, h1.trans ?_⟩
  have hx : 0 ≤ 2 * lam h * t / N := by positivity
  calc tail (2 * lam h * t / N) ≤ (2 * lam h * t / N) ^ 2 / 2 * Real.exp (2 * lam h * t / N) :=
        (tailBound _ hx).2
    _ = 2 * lam h ^ 2 * t ^ 2 / N ^ 2 * Real.exp (2 * lam h * t / N) := by ring

end

end QCertBench.QDRIFT
