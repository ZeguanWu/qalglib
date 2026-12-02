import QCertBench.TROTTER.Lemma6
import QCertBench.HYBRID.Telescope

/-!
# TROTTER: CSTWZ Eq. (23) and Corollary 7

CSTWZ's route: `e^{tH} = (e^{(t/r)H})^r`; the factors `𝒮(t/r)` and `e^{(t/r)H}` are unitary
for anti-Hermitian `H_γ`, so the errors of the `r` steps add up (block `hybrid`, item `HYBRID`,
LL Proposition 1.12): `‖𝒮(t/r)^r − e^{tH}‖ ≤ r ‖𝒮(t/r) − e^{(t/r)H}‖`; Lemma 6 (18) at time
`t/r` gives `r · C₀ (∑_γ ‖H_γ‖ t/r)^{p+1} = C₀ (∑_γ ‖H_γ‖ t)^{p+1}/r^p`. For (25), a number of
steps `r ≥ C (∑_γ ‖H_γ‖ t)^{1+1/p}/ε^{1/p}` with `C = max 1 C₀` makes this at most `ε`.
-/

namespace QCertBench.TROTTER

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem orderedProd_const (X : Matrix ι ι ℂ) :
    ∀ r : ℕ, QCertBench.HYBRID.orderedProd (fun _ => X) r = X ^ r
  | 0 => by simp [QCertBench.HYBRID.orderedProd]
  | r + 1 => by rw [QCertBench.HYBRID.orderedProd, orderedProd_const X r, pow_succ']

theorem listExp_mem_unitaryGroup (L : List (Matrix ι ι ℂ)) (hL : ∀ B ∈ L, Bᴴ = -B) (τ : ℝ) :
    listExp L τ ∈ unitaryGroup ι ℂ := by
  induction L with
  | nil => rw [listExp_nil]; exact one_mem _
  | cons B L ih =>
    rw [listExp_cons]
    exact mul_mem (expPath_mem_unitaryGroup (hL B (by simp)) τ)
      (ih fun B' hB' => hL B' (by simp [hB']))

/-- The hybrid step of (23): `‖Xʳ − Yʳ‖ ≤ r ‖X − Y‖` for unitaries `X, Y`, by LL Proposition
1.12 (item `HYBRID`). -/
theorem norm_pow_sub_pow_le {X Y : Matrix ι ι ℂ} (hX : X ∈ unitaryGroup ι ℂ)
    (hY : Y ∈ unitaryGroup ι ℂ) (r : ℕ) : ‖X ^ r - Y ^ r‖ ≤ r * ‖X - Y‖ := by
  have := QCertBench.HYBRID.prop112 ι r (fun _ => X) (fun _ => Y) ‖X - Y‖
    (fun _ _ => ⟨hX, hY⟩) (fun _ _ => le_rfl)
  simpa [orderedProd_const] using this

theorem exp_smul_eq_pow (A : Matrix ι ι ℂ) (t : ℝ) {r : ℕ} (hr : r ≠ 0) :
    NormedSpace.exp (t • A) = NormedSpace.exp ((t / r) • A) ^ r := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 2
  field_simp

/-- The arithmetic of (24)–(25): if `r ≥ C X^{1+1/p}/ε^{1/p}` with `C ≥ max 1 C₀`, then
`C₀ X^{p+1}/r^p ≤ ε`. -/
theorem steps_bound {p : ℕ} (hp : 1 ≤ p) {C C₀ X ε r : ℝ} (hC : 1 ≤ C) (hC₀ : C₀ ≤ C)
    (hX : 0 ≤ X) (hε : 0 < ε) (hr : 0 < r)
    (h : C * X ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p) ≤ r) :
    C₀ * X ^ (p + 1) / r ^ p ≤ ε := by
  have hrp : 0 < r ^ p := pow_pos hr p
  have hXp : 0 ≤ X ^ (p + 1) / r ^ p := by positivity
  have h1 : C₀ * X ^ (p + 1) / r ^ p ≤ C * X ^ (p + 1) / r ^ p := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hC₀ hXp
  refine h1.trans ?_
  rcases hX.eq_or_lt with rfl | hX
  · simp [hε.le]
  have hp0 : (p : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ p := by exact_mod_cast hp
                               linarith
  set A := C * X ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p) with hA
  have hA0 : 0 < A := by positivity
  have hAp : A ^ p = C ^ p * X ^ (p + 1) / ε := by
    rw [hA, div_pow, mul_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_natCast (ε ^ _),
      ← Real.rpow_mul hX.le, ← Real.rpow_mul hε.le]
    have e1 : (1 + 1 / (p : ℝ)) * p = ((p + 1 : ℕ) : ℝ) := by push_cast; field_simp
    have e2 : 1 / (p : ℝ) * p = 1 := by field_simp
    rw [e1, e2, Real.rpow_natCast, Real.rpow_one]
  have hle : A ^ p ≤ r ^ p := pow_le_pow_left₀ hA0.le h p
  have hCp : C ≤ C ^ p := le_self_pow₀ hC (by omega)
  have hCp0 : 0 < C ^ p := by positivity
  calc C * X ^ (p + 1) / r ^ p ≤ C * X ^ (p + 1) / A ^ p :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = C / C ^ p * ε := by rw [hAp]; field_simp
    _ ≤ 1 * ε := by
        gcongr
        rw [div_le_one hCp0]; exact hCp
    _ = ε := one_mul ε

/-- **CSTWZ Eq. (23) and Corollary 7**, with `C = max 1 C₀` for the constant `C₀` of Lemma 6. -/
theorem corollary7 : Corollary7 := by
  intro p Υ hp
  obtain ⟨C₀, hC₀⟩ := lemma6 p Υ
  refine ⟨max 1 C₀, ?_⟩
  intro ι _ _ Γ a π H ha hanti hord t ht r hr
  set Hs := ∑ γ, H γ with hHs
  set Λ := ∑ γ, ‖H γ‖ with hΛdef
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have htr : 0 ≤ t / r := div_nonneg ht hrpos.le
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun γ _ => norm_nonneg (H γ)
  have hantiHs : Hsᴴ = -Hs := by
    rw [hHs, conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun γ _ => hanti γ
  have hS : productFormula a π H (t / r) ∈ unitaryGroup ι ℂ := by
    rw [productFormula_eq_listExp]
    exact listExp_mem_unitaryGroup _ (antiHermitian_of_mem_pfList a π H hanti) _
  have hE : NormedSpace.exp ((t / r) • Hs) ∈ unitaryGroup ι ℂ :=
    expPath_mem_unitaryGroup hantiHs (t / r)
  have h23a : ‖productFormula a π H (t / r) ^ r - NormedSpace.exp (t • Hs)‖ ≤
      r * ‖productFormula a π H (t / r) - NormedSpace.exp ((t / r) • Hs)‖ := by
    rw [exp_smul_eq_pow Hs t (r := r) (by omega)]
    exact norm_pow_sub_pow_le hS hE r
  have hstep : ‖productFormula a π H (t / r) - NormedSpace.exp ((t / r) • Hs)‖ ≤
      C₀ * (Λ * (t / r)) ^ (p + 1) :=
    (hC₀ ι Γ a π H ha hord (t / r) htr).2 hanti
  have h23b0 : r * ‖productFormula a π H (t / r) - NormedSpace.exp ((t / r) • Hs)‖ ≤
      C₀ * (Λ * t) ^ (p + 1) / r ^ p := by
    calc _ ≤ r * (C₀ * (Λ * (t / r)) ^ (p + 1)) := by gcongr
      _ = C₀ * (Λ * t) ^ (p + 1) / r ^ p := by
        rw [mul_div_assoc', div_pow, pow_succ (r : ℝ) p]
        field_simp
  have hX : 0 ≤ (Λ * t) ^ (p + 1) / r ^ p := by positivity
  refine ⟨h23a, h23b0.trans ?_, fun ε hε hrε => ?_⟩
  · rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hX
  · exact h23a.trans (h23b0.trans (steps_bound hp (le_max_left _ _) (le_max_right _ _)
      (mul_nonneg hΛ ht) hε hrpos hrε))

end QCertBench.TROTTER
