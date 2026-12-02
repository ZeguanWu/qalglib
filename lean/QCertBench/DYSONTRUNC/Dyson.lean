import QCertBench.DYSONTRUNC.Tail
import QCertBench.TORDERED.Basic

/-!
# DYSONTRUNC: the Dyson series

For `H` continuous on `ℝ`, with `‖H‖ ≤ α` on `[0, t]`:
* `D H k s` is the iterated integral `∫_{s ≥ t_k ≥ ⋯ ≥ t₁ ≥ 0} H(t_k)⋯H(t₁)`, which is LW18's
  `D_k = (1/k!)∫⋯∫ 𝒯[H(t₁)⋯H(t_k)]`, written by recursion: `D₀ = I`,
  `D_{k+1}(s) = ∫₀^s H(r) D_k(r) dr`;
* `norm_D_le`: `‖D_k(s)‖ ≤ (αs)^k/k!`, LW18 (A2);
* `norm_texp_le`: `‖U(s)‖ ≤ e^{αs}`, from Mathlib's Gronwall bound (rule 4: `TORDERED` excludes
  CSTWZ Lemma 4, TORD-3);
* `norm_texp_sub_le`: `‖U(s) − ∑_{k<n} (−i)^k D_k(s)‖ ≤ ∑_{k≥n} (αs)^k/k!`, which is LW18 (A1) and
  the first line of (A3), as the source's proof uses them (rule 4). The induction runs through
  `E_{n+1}' = −iH E_n`, so no limit of the series is needed.
-/

namespace QCertBench.DYSONTRUNC

open Matrix MeasureTheory Set Finset
open scoped Matrix.Norms.L2Operator Nat
open QCertBench.TORDERED

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℝ → Matrix ι ι ℂ}

theorem norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · have : (1 : Matrix ι ι ℂ) = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    exact zero_le_one
  · exact norm_one.le

/-- `D₀ = I`, `D_{k+1}(s) = ∫₀^s H(r) D_k(r) dr`. -/
noncomputable def D (H : ℝ → Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0, _ => 1
  | k + 1, s => ∫ r in (0 : ℝ)..s, H r * D H k r

@[simp] theorem D_zero (s : ℝ) : D H 0 s = 1 := rfl

theorem D_succ (k : ℕ) (s : ℝ) : D H (k + 1) s = ∫ r in (0 : ℝ)..s, H r * D H k r := rfl

theorem D_succ_zero (k : ℕ) : D H (k + 1) 0 = 0 := by
  simp [D_succ]

theorem continuous_D_and_deriv (hH : Continuous H) (k : ℕ) :
    Continuous (D H k) ∧ ∀ s, HasDerivAt (D H (k + 1)) (H s * D H k s) s := by
  induction k with
  | zero =>
    have hc : Continuous fun r => H r * D H 0 r := hH.mul continuous_const
    exact ⟨continuous_const, fun s => intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt⟩
  | succ k ih =>
    have hck : Continuous (D H (k + 1)) :=
      continuous_iff_continuousAt.2 fun s => (ih.2 s).continuousAt
    have hc : Continuous fun r => H r * D H (k + 1) r := hH.mul hck
    exact ⟨hck, fun s => intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt⟩

theorem continuous_D (hH : Continuous H) (k : ℕ) : Continuous (D H k) :=
  (continuous_D_and_deriv hH k).1

theorem hasDerivAt_D (hH : Continuous H) (k : ℕ) (s : ℝ) :
    HasDerivAt (D H (k + 1)) (H s * D H k s) s :=
  (continuous_D_and_deriv hH k).2 s

/-- `d/ds (αs)^{k+1}/(k+1)! = α (αs)^k/k!`. -/
theorem hasDerivAt_powDiv (α s : ℝ) (k : ℕ) :
    HasDerivAt (fun s : ℝ => (α * s) ^ (k + 1) / ((k + 1)! : ℝ))
      (α * ((α * s) ^ k / (k ! : ℝ))) s := by
  have h := (((hasDerivAt_id s).const_mul α).pow (k + 1)).div_const (((k + 1)! : ℕ) : ℝ)
  refine h.congr_deriv ?_
  simp only [id, mul_one, Nat.add_sub_cancel]
  rw [Nat.factorial_succ]
  push_cast
  have hk : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- LW18 (A2): `‖D_k(s)‖ ≤ (αs)^k/k!` on `[0, t]`. -/
theorem norm_D_le (hH : Continuous H) {α t : ℝ} (hα : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ α) (hα0 : 0 ≤ α)
    (k : ℕ) : ∀ s ∈ Icc 0 t, ‖D H k s‖ ≤ (α * s) ^ k / (k ! : ℝ) := by
  induction k with
  | zero =>
    intro s _
    simpa using norm_one_le (ι := ι)
  | succ k ih =>
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f' := fun s => H s * D H k s) (B := fun s => (α * s) ^ (k + 1) / ((k + 1)! : ℝ))
      (B' := fun s => α * ((α * s) ^ k / (k ! : ℝ)))
      (continuous_D hH (k + 1)).continuousOn
      (fun x _ => (hasDerivAt_D hH k x).hasDerivWithinAt) ?_ (fun x => hasDerivAt_powDiv α x k) ?_
    · simp [D_succ_zero]
    · intro x hx
      have hx' : x ∈ Icc 0 t := Ico_subset_Icc_self hx
      refine (norm_mul_le _ _).trans ?_
      have hpos : 0 ≤ (α * x) ^ k / (k ! : ℝ) := by
        have : 0 ≤ α * x := mul_nonneg hα0 hx'.1
        positivity
      exact mul_le_mul (hα x hx') (ih x hx') (norm_nonneg _) hα0

/-- The generator `−iH` of `Statement.lean` has the norm of `H`. -/
theorem norm_generator (H : ℝ → Matrix ι ι ℂ) (s : ℝ) : ‖generator H s‖ = ‖H s‖ := by
  simp [generator, norm_smul]

theorem continuous_generator (hH : Continuous H) : Continuous (generator H) :=
  hH.const_smul (-Complex.I)

/-- `‖U(s)‖ ≤ e^{αs}` on `[0, t]`, from Gronwall. -/
theorem norm_texp_le (hH : Continuous H) {α t : ℝ} (hα : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ α) :
    ∀ s ∈ Icc 0 t, ‖texp (generator H) 0 s‖ ≤ Real.exp (α * s) := by
  have hG := continuous_generator hH
  intro s hs
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 1) (K := α) (ε := 0) (a := 0) (b := t)
    (f := texp (generator H) 0) (f' := fun s => generator H s * texp (generator H) 0 s)
    (continuous_texp hG 0).continuousOn
    (fun x _ => (hasDerivAt_texp hG 0 x).hasDerivWithinAt)
    (by rw [texp_self hG]; exact norm_one_le)
    (fun x hx => by
      rw [add_zero]
      refine (norm_mul_le _ _).trans ?_
      rw [norm_generator]
      exact mul_le_mul_of_nonneg_right (hα x (Ico_subset_Icc_self hx)) (norm_nonneg _))
    s hs
  simpa [gronwallBound_ε0] using h

/-- The partial sum `∑_{k<n} (−i)^k D_k(s)`. -/
noncomputable def S (H : ℝ → Matrix ι ι ℂ) (n : ℕ) (s : ℝ) : Matrix ι ι ℂ :=
  ∑ k ∈ range n, (-Complex.I) ^ k • D H k s

theorem hasDerivAt_S (hH : Continuous H) (n : ℕ) (s : ℝ) :
    HasDerivAt (S H (n + 1)) (generator H s * S H n s) s := by
  induction n with
  | zero =>
    have h : S H 1 = fun _ => (1 : Matrix ι ι ℂ) := by
      funext r
      simp [S]
    rw [h]
    simpa [S] using hasDerivAt_const s (1 : Matrix ι ι ℂ)
  | succ n ih =>
    have h : S H (n + 1 + 1) = fun r => S H (n + 1) r + (-Complex.I) ^ (n + 1) • D H (n + 1) r := by
      funext r
      simp only [S]
      rw [Finset.sum_range_succ]
    rw [h]
    have hd := (ih).add ((hasDerivAt_D hH n s).const_smul ((-Complex.I) ^ (n + 1)))
    refine hd.congr_deriv ?_
    have hS : S H (n + 1) s = S H n s + (-Complex.I) ^ n • D H n s := by
      simp only [S]
      rw [Finset.sum_range_succ]
    rw [hS, generator, Matrix.mul_add, pow_succ']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- **The series form, as the proof uses it**: `‖U(s) − ∑_{k<n} (−i)^k D_k(s)‖ ≤ ∑_{k≥n} (αs)^k/k!`. -/
theorem norm_texp_sub_le (hH : Continuous H) {α t : ℝ} (hα : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ α)
    (hα0 : 0 ≤ α) (n : ℕ) :
    ∀ s ∈ Icc 0 t, ‖texp (generator H) 0 s - S H n s‖ ≤ expTail n (α * s) := by
  have hG := continuous_generator hH
  induction n with
  | zero =>
    intro s hs
    simpa [S, expTail] using norm_texp_le hH hα s hs
  | succ n ih =>
    have hd : ∀ x, HasDerivAt (fun x => texp (generator H) 0 x - S H (n + 1) x)
        (generator H x * (texp (generator H) 0 x - S H n x)) x := fun x => by
      refine ((hasDerivAt_texp hG 0 x).sub (hasDerivAt_S hH n x)).congr_deriv ?_
      rw [Matrix.mul_sub]
    have hB : ∀ x, HasDerivAt (fun x => expTail (n + 1) (α * x)) (α * expTail n (α * x)) x := by
      intro x
      have hsum : ∀ y : ℝ, expTail (n + 1) y = Real.exp y -
          (∑ k ∈ range n, y ^ (k + 1) / ((k + 1)! : ℝ) + 1) := by
        intro y
        simp only [expTail]
        rw [Finset.sum_range_succ']
        simp
      simp only [hsum]
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (α * x)) (Real.exp (α * x) * α) x := by
        simpa using ((hasDerivAt_id x).const_mul α).exp
      have h2 : HasDerivAt (fun x : ℝ => ∑ k ∈ range n, (α * x) ^ (k + 1) / ((k + 1)! : ℝ))
          (∑ k ∈ range n, α * ((α * x) ^ k / (k ! : ℝ))) x :=
        HasDerivAt.fun_sum fun k _ => hasDerivAt_powDiv α x k
      refine (h1.sub (h2.add_const 1)).congr_deriv ?_
      simp only [expTail]
      rw [← Finset.mul_sum]
      ring
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f' := fun x => generator H x * (texp (generator H) 0 x - S H n x))
      (B := fun x => expTail (n + 1) (α * x)) (B' := fun x => α * expTail n (α * x))
      ((continuous_texp hG 0).sub ?_).continuousOn (fun x _ => (hd x).hasDerivWithinAt) ?_ hB ?_
    · exact continuous_iff_continuousAt.2 fun x => (hasDerivAt_S hH n x).continuousAt
    · have h0 : S H (n + 1) 0 = 1 := by
        simp only [S]
        rw [Finset.sum_range_succ']
        simp [D_succ_zero]
      change ‖texp (generator H) 0 0 - S H (n + 1) 0‖ ≤ _
      rw [texp_self hG, h0, sub_self, norm_zero]
      simpa using expTail_nonneg (n + 1) (le_refl (0 : ℝ))
    · intro x hx
      have hx' : x ∈ Icc 0 t := Ico_subset_Icc_self hx
      refine (norm_mul_le _ _).trans ?_
      rw [norm_generator]
      exact mul_le_mul (hα x hx') (ih x hx') (norm_nonneg _) hα0

end QCertBench.DYSONTRUNC
