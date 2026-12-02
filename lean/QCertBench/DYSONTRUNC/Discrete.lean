import QCertBench.DYSONTRUNC.Dyson

/-!
# DYSONTRUNC: the Riemann sums

LW18 Lemma 12 by a recursion on the grid, not by counting hypercubes. With `a = nΔ`, `b = (n+1)Δ`:
* `gridB H Δ k n` is `∑_{0≤m₁<⋯<m_k<n} H(m_kΔ)⋯H(m₁Δ)`; `gridB_succ_succ` is the recursion
  `B_{k+1}(n+1) = B_{k+1}(n) + H(nΔ) B_k(n)` (a tuple either avoids the index `n` or has `m_{k+1} = n`);
* `D_{k+1}(b) = D_{k+1}(a) + ∫_a^b H D_k`, so the error `e_{k+1}(n+1)` is at most
  `e_{k+1}(n) + αΔ e_k(n)` plus the local term `‖∫_a^b (H(r)D_k(r) − H(a)D_k(a)) dr‖`
  (`error_step`);
* the local term splits into `‖H(r) − H(a)‖‖D_k(r)‖`, the source's bulk (A11), and
  `α‖D_k(r) − D_k(a)‖`, which accounts for its boundary (A16) (`local_le`);
* `sum_error_le`: `∑_{k<K} e_k(M) ≤ e^{αt} Δ (∫‖Ḣ‖ + t α²)`, which is (A19) with constant 1 for the
  source's 4, and without `M ≥ K²` (DYST-4). Summing over `k` first turns (A14)–(A18) into one
  induction on `n`.
-/

namespace QCertBench.DYSONTRUNC

open Matrix MeasureTheory Set Finset
open scoped Matrix.Norms.L2Operator Nat Interval

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℝ → Matrix ι ι ℂ}

/-- `∑_{0≤m₁<⋯<m_k<n} H(m_kΔ)⋯H(m₁Δ)`. -/
noncomputable def gridB (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ) (k n : ℕ) : Matrix ι ι ℂ :=
  ∑ s ∈ (Finset.range n).powersetCard k,
    ((s.sort (· ≥ ·)).map fun m : ℕ => H ((m : ℝ) * Δ)).prod

theorem gridB_zero (Δ : ℝ) (n : ℕ) : gridB H Δ 0 n = 1 := by
  simp [gridB]

theorem gridB_succ_zero (Δ : ℝ) (k : ℕ) : gridB H Δ (k + 1) 0 = 0 := by
  unfold gridB
  rw [Finset.powersetCard_eq_empty.2 (by simp), Finset.sum_empty]

/-- `B_{k+1}(n+1) = B_{k+1}(n) + H(nΔ) B_k(n)`. -/
theorem gridB_succ_succ (Δ : ℝ) (k n : ℕ) :
    gridB H Δ (k + 1) (n + 1) = gridB H Δ (k + 1) n + H ((n : ℝ) * Δ) * gridB H Δ k n := by
  have hn : n ∉ Finset.range n := Finset.notMem_range_self
  have hsub : ∀ s ∈ (Finset.range n).powersetCard k, n ∉ s := fun s hs hmem =>
    hn ((Finset.mem_powersetCard.1 hs).1 hmem)
  unfold gridB
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert hn, Finset.sum_union, Finset.sum_image,
    Finset.mul_sum]
  · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun s hs => ?_)
    have hsort : (insert n s).sort (· ≥ ·) = n :: s.sort (· ≥ ·) :=
      Finset.sort_insert (r := fun x1 x2 : ℕ => x1 ≥ x2) (a := n) (s := s)
        (fun b hb => (Finset.mem_range.1 ((Finset.mem_powersetCard.1 hs).1 hb)).le) (hsub s hs)
    rw [hsort, List.map_cons, List.prod_cons]
  · intro s hs s₂ hs₂ h
    have := congrArg (fun u => Finset.erase u n) h
    simpa [Finset.erase_insert (hsub s hs), Finset.erase_insert (hsub s₂ hs₂)] using this
  · rw [Finset.disjoint_left]
    intro x hx hx₂
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx₂
    exact hn ((Finset.mem_powersetCard.1 hx).1 (Finset.mem_insert_self n s))

/-- The bound on `‖D_k(r) − D_k(a)‖`: `w y 0 = 0`, `w y (k+1) = y^k/k!`. -/
noncomputable def w (y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => y ^ k / (k ! : ℝ)

theorem w_nonneg {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : 0 ≤ w y k := by
  cases k with
  | zero => exact le_rfl
  | succ k => simp only [w]; positivity

theorem sum_w_le {y : ℝ} (hy : 0 ≤ y) (K : ℕ) : ∑ k ∈ range K, w y k ≤ Real.exp y := by
  cases K with
  | zero => simpa using (Real.exp_pos y).le
  | succ K =>
    rw [Finset.sum_range_succ']
    simpa [w] using Real.sum_le_exp_of_nonneg hy K

section Grid

variable {α t Δ : ℝ} {V : ℝ → ℝ}

/-- `‖D_k(r) − D_k(a)‖ ≤ (r − a) α w_k`, with `y = αb` and `0 ≤ a ≤ r ≤ b ≤ t`. -/
theorem norm_D_sub_le (hH : Continuous H) (hα : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ α) (hα0 : 0 ≤ α) {a r b : ℝ}
    (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b) (hb : b ≤ t) (k : ℕ) :
    ‖D H k r - D H k a‖ ≤ (r - a) * (α * w (α * b) k) := by
  cases k with
  | zero => simp [w]
  | succ k =>
    have hc : Continuous fun x => H x * D H k x := hH.mul (continuous_D hH k)
    have heq : D H (k + 1) r - D H (k + 1) a = ∫ x in a..r, H x * D H k x := by
      simp only [D_succ]
      exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
    rw [heq]
    have hbound : ∀ x ∈ Ι a r, ‖H x * D H k x‖ ≤ α * w (α * b) (k + 1) := by
      intro x hx
      rw [uIoc_of_le har] at hx
      have hx0 : 0 ≤ x := ha.trans hx.1.le
      have hxb : x ≤ b := hx.2.trans hrb
      have hxt : x ∈ Icc 0 t := ⟨hx0, hxb.trans hb⟩
      refine (norm_mul_le _ _).trans (mul_le_mul (hα x hxt) ?_ (norm_nonneg _) hα0)
      refine (norm_D_le hH hα hα0 k x hxt).trans ?_
      simp only [w]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (mul_nonneg hα0 hx0) (mul_le_mul_of_nonneg_left hxb hα0) k
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [abs_of_nonneg (sub_nonneg.2 har)] at h
    linarith

/-- The local term, on the cell `[a, a + Δ]`. -/
theorem local_le (hH : Continuous H) (hα : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ α) (hα0 : 0 ≤ α)
    (hV : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → ‖H b - H a‖ ≤ V b - V a) {a Δ : ℝ} (hΔ : 0 ≤ Δ)
    (ha : 0 ≤ a) (hb : a + Δ ≤ t) (k : ℕ) :
    ‖(∫ r in a..(a + Δ), H r * D H k r) - Δ • (H a * D H k a)‖ ≤
      Δ * ((V (a + Δ) - V a) * ((α * (a + Δ)) ^ k / (k ! : ℝ)) +
        α * (Δ * (α * w (α * (a + Δ)) k))) := by
  have hab : a ≤ a + Δ := by linarith
  have hc : Continuous fun x => H x * D H k x := hH.mul (continuous_D hH k)
  have heq : (∫ r in a..(a + Δ), H r * D H k r) - Δ • (H a * D H k a) =
      ∫ r in a..(a + Δ), (H r * D H k r - H a * D H k a) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left]
  rw [heq]
  have hy : 0 ≤ α * (a + Δ) := mul_nonneg hα0 (ha.trans hab)
  have hbound : ∀ r ∈ Ι a (a + Δ), ‖H r * D H k r - H a * D H k a‖ ≤
      (V (a + Δ) - V a) * ((α * (a + Δ)) ^ k / (k ! : ℝ)) +
        α * (Δ * (α * w (α * (a + Δ)) k)) := by
    intro r hr
    rw [uIoc_of_le hab] at hr
    have har : a ≤ r := hr.1.le
    have hrb : r ≤ a + Δ := hr.2
    have hr0 : 0 ≤ r := ha.trans har
    have hrt : r ∈ Icc 0 t := ⟨hr0, hrb.trans hb⟩
    have hat : a ∈ Icc 0 t := ⟨ha, hab.trans hb⟩
    have hsplit : H r * D H k r - H a * D H k a =
        (H r - H a) * D H k r + H a * (D H k r - D H k a) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      have h1 : ‖H r - H a‖ ≤ V (a + Δ) - V a := by
        have h2 := hV a r ha har hrt.2
        have h3 := hV r (a + Δ) hr0 hrb hb
        linarith [norm_nonneg (H (a + Δ) - H r)]
      have h4 : ‖D H k r‖ ≤ (α * (a + Δ)) ^ k / (k ! : ℝ) := by
        refine (norm_D_le hH hα hα0 k r hrt).trans ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_left₀ (mul_nonneg hα0 hr0) (mul_le_mul_of_nonneg_left hrb hα0) k
      exact mul_le_mul h1 h4 (norm_nonneg _) ((norm_nonneg _).trans h1)
    · refine (norm_mul_le _ _).trans (mul_le_mul (hα a hat) ?_ (norm_nonneg _) hα0)
      refine (norm_D_sub_le hH hα hα0 ha har hrb hb k).trans ?_
      have hnn : 0 ≤ α * w (α * (a + Δ)) k := mul_nonneg hα0 (w_nonneg hy k)
      exact mul_le_mul_of_nonneg_right (by linarith) hnn
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [add_sub_cancel_left, abs_of_nonneg hΔ] at h
  rw [mul_comm Δ]
  exact h

/-- The error at order `k` and grid index `n`. -/
noncomputable def err (H : ℝ → Matrix ι ι ℂ) (Δ : ℝ) (k n : ℕ) : ℝ :=
  ‖D H k ((n : ℝ) * Δ) - (Δ ^ k : ℝ) • gridB H Δ k n‖

theorem err_nonneg (k n : ℕ) : 0 ≤ err H Δ k n := norm_nonneg _

theorem err_zero_left (n : ℕ) : err H Δ 0 n = 0 := by
  simp [err, gridB_zero]

theorem err_zero_right (k : ℕ) : err H Δ k 0 = 0 := by
  cases k with
  | zero => simp [err, gridB_zero]
  | succ k => simp [err, gridB_succ_zero, D_succ_zero]

/-- The algebra of the step. -/
theorem step_alg (A I B G E F : Matrix ι ι ℂ) (Δ c : ℝ) :
    (A + I) - (c * Δ) • (B + G * F) =
      (A - (c * Δ) • B) + (I - Δ • (G * E)) + Δ • (G * (E - c • F)) := by
  simp only [smul_add, Matrix.mul_sub, smul_sub, Matrix.mul_smul, smul_smul]
  rw [mul_comm Δ c]
  abel

/-- `e_{k+1}(n+1) ≤ e_{k+1}(n) + αΔ e_k(n) +` the local term. -/
theorem error_step (hH : Continuous H) (hα : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ α) (hα0 : 0 ≤ α)
    (hV : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → ‖H b - H a‖ ≤ V b - V a) (hΔ : 0 ≤ Δ) {n : ℕ}
    (hn : ((n : ℝ) + 1) * Δ ≤ t) (k : ℕ) :
    err H Δ (k + 1) (n + 1) ≤ err H Δ (k + 1) n + α * Δ * err H Δ k n +
      Δ * ((V ((n : ℝ) * Δ + Δ) - V ((n : ℝ) * Δ)) *
          ((α * ((n : ℝ) * Δ + Δ)) ^ k / (k ! : ℝ)) +
        α * (Δ * (α * w (α * ((n : ℝ) * Δ + Δ)) k))) := by
  set a := (n : ℝ) * Δ with ha
  have ha0 : 0 ≤ a := by positivity
  have hb : a + Δ = ((n + 1 : ℕ) : ℝ) * Δ := by rw [ha]; push_cast; ring
  have hbt : a + Δ ≤ t := by rw [ha]; linarith
  have hat : a ∈ Icc 0 t := ⟨ha0, by linarith⟩
  have hc : Continuous fun x => H x * D H k x := hH.mul (continuous_D hH k)
  have hDb : D H (k + 1) (a + Δ) = D H (k + 1) a + ∫ r in a..(a + Δ), H r * D H k r := by
    simp only [D_succ]
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have halg := step_alg (D H (k + 1) a) (∫ r in a..(a + Δ), H r * D H k r) (gridB H Δ (k + 1) n)
    (H a) (D H k a) (gridB H Δ k n) Δ (Δ ^ k)
  have hkey : err H Δ (k + 1) (n + 1) =
      ‖(D H (k + 1) a - (Δ ^ k * Δ) • gridB H Δ (k + 1) n) +
        ((∫ r in a..(a + Δ), H r * D H k r) - Δ • (H a * D H k a)) +
        Δ • (H a * (D H k a - (Δ ^ k : ℝ) • gridB H Δ k n))‖ := by
    rw [← halg, err, ← hb, hDb, gridB_succ_succ, pow_succ]
  rw [hkey]
  have h1 : ‖D H (k + 1) a - (Δ ^ k * Δ) • gridB H Δ (k + 1) n‖ = err H Δ (k + 1) n := by
    rw [err, pow_succ]
  have h2 := local_le hH hα hα0 hV hΔ ha0 hbt k
  have h3 : ‖Δ • (H a * (D H k a - (Δ ^ k : ℝ) • gridB H Δ k n))‖ ≤ α * Δ * err H Δ k n := by
    rw [norm_smul, Real.norm_of_nonneg hΔ]
    have h4 : ‖H a * (D H k a - (Δ ^ k : ℝ) • gridB H Δ k n)‖ ≤ α * err H Δ k n :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hα a hat) (norm_nonneg _))
    calc Δ * ‖H a * (D H k a - (Δ ^ k : ℝ) • gridB H Δ k n)‖ ≤ Δ * (α * err H Δ k n) :=
          mul_le_mul_of_nonneg_left h4 hΔ
      _ = α * Δ * err H Δ k n := by ring
  refine norm_add₃_le.trans ?_
  linarith

/-- **LW18 (A19), with constant 1 and without `M ≥ K²`**, along the grid. -/
theorem sum_error_le (hH : Continuous H) (hα : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ α) (hα0 : 0 ≤ α)
    (hV : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → ‖H b - H a‖ ≤ V b - V a) (hΔ : 0 ≤ Δ) (K : ℕ) (n : ℕ)
    (hn : (n : ℝ) * Δ ≤ t) :
    ∑ k ∈ range K, err H Δ k n ≤
      Real.exp (α * ((n : ℝ) * Δ)) * (Δ * (V ((n : ℝ) * Δ) - V 0) + n * (α ^ 2 * Δ ^ 2)) := by
  induction n with
  | zero =>
    simp [err_zero_right]
  | succ n ih =>
    have hn1 : ((n : ℝ) + 1) * Δ ≤ t := by push_cast at hn; exact hn
    have hnt : (n : ℝ) * Δ ≤ t := by nlinarith
    have ih' := ih hnt
    set a := (n : ℝ) * Δ with ha
    have ha0 : 0 ≤ a := by positivity
    have hb : ((n + 1 : ℕ) : ℝ) * Δ = a + Δ := by rw [ha]; push_cast; ring
    have hbt : a + Δ ≤ t := by rw [← hb]; push_cast; exact hn1
    set y := α * (a + Δ) with hy
    have hy0 : 0 ≤ y := mul_nonneg hα0 (by linarith)
    set Vn := V (a + Δ) - V a with hVn
    have hVn0 : 0 ≤ Vn := by
      have := hV a (a + Δ) ha0 (by linarith) hbt
      linarith [norm_nonneg (H (a + Δ) - H a)]
    have hVa : 0 ≤ V a - V 0 := by
      have := hV 0 a le_rfl ha0 (by linarith)
      linarith [norm_nonneg (H a - H 0)]
    set F := ∑ k ∈ range K, err H Δ k n with hF
    have hF0 : 0 ≤ F := Finset.sum_nonneg fun k _ => err_nonneg k n
    set G := Δ * (V a - V 0) + n * (α ^ 2 * Δ ^ 2) with hG
    have hG0 : 0 ≤ G := by positivity
    -- the sum over `k`
    have hsum : ∑ k ∈ range K, err H Δ k (n + 1) ≤
        (1 + α * Δ) * F + Real.exp y * (Δ * Vn + α ^ 2 * Δ ^ 2) := by
      cases K with
      | zero =>
        simp only [Finset.sum_range_zero] at hF ⊢
        have : F = 0 := hF
        rw [this]
        have hnn : 0 ≤ Δ * Vn + α ^ 2 * Δ ^ 2 := by positivity
        have := mul_nonneg (Real.exp_pos y).le hnn
        linarith
      | succ K =>
        rw [Finset.sum_range_succ', err_zero_left, add_zero]
        have hstep : ∀ k ∈ range K, err H Δ (k + 1) (n + 1) ≤
            err H Δ (k + 1) n + α * Δ * err H Δ k n +
              (Δ * Vn * (y ^ k / (k ! : ℝ)) + α ^ 2 * Δ ^ 2 * w y k) := by
          intro k _
          refine (error_step hH hα hα0 hV hΔ hn1 k).trans (le_of_eq ?_)
          rw [← ha, ← hy, ← hVn]
          ring
        refine (Finset.sum_le_sum hstep).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : ∑ k ∈ range K, err H Δ (k + 1) n ≤ F := by
          rw [hF, Finset.sum_range_succ', err_zero_left, add_zero]
        have h2 : ∑ k ∈ range K, err H Δ k n ≤ F := by
          rw [hF, Finset.sum_range_succ]
          linarith [err_nonneg (H := H) (Δ := Δ) K n]
        have h3 : ∑ k ∈ range K, y ^ k / (k ! : ℝ) ≤ Real.exp y :=
          Real.sum_le_exp_of_nonneg hy0 K
        have h4 := sum_w_le hy0 K
        have hαΔ : 0 ≤ α * Δ := by positivity
        have h5 := mul_le_mul_of_nonneg_left h2 hαΔ
        have h6 : Δ * Vn * ∑ k ∈ range K, y ^ k / (k ! : ℝ) ≤ Δ * Vn * Real.exp y :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h7 : α ^ 2 * Δ ^ 2 * ∑ k ∈ range K, w y k ≤ α ^ 2 * Δ ^ 2 * Real.exp y :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        have hsum2 : F + α * Δ * F = (1 + α * Δ) * F := by ring
        have hsum3 : Real.exp y * (Δ * Vn + α ^ 2 * Δ ^ 2) =
            Δ * Vn * Real.exp y + α ^ 2 * Δ ^ 2 * Real.exp y := by ring
        linarith
    -- the induction on `n`
    have hexp : (1 + α * Δ) * Real.exp (α * a) ≤ Real.exp y := by
      have h1 : 1 + α * Δ ≤ Real.exp (α * Δ) := by linarith [Real.add_one_le_exp (α * Δ)]
      have h2 : Real.exp y = Real.exp (α * Δ) * Real.exp (α * a) := by
        rw [← Real.exp_add, hy]
        congr 1
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hfin : (1 + α * Δ) * F ≤ Real.exp y * G := by
      have hαΔ : 0 ≤ 1 + α * Δ := by positivity
      calc (1 + α * Δ) * F ≤ (1 + α * Δ) * (Real.exp (α * a) * G) :=
            mul_le_mul_of_nonneg_left ih' hαΔ
        _ = (1 + α * Δ) * Real.exp (α * a) * G := by ring
        _ ≤ Real.exp y * G := mul_le_mul_of_nonneg_right hexp hG0
    rw [hb, ← hy]
    refine hsum.trans ?_
    have hGn : Δ * (V (a + Δ) - V 0) + ((n + 1 : ℕ) : ℝ) * (α ^ 2 * Δ ^ 2) =
        G + (Δ * Vn + α ^ 2 * Δ ^ 2) := by
      rw [hG, hVn]
      push_cast
      ring
    rw [hGn, mul_add]
    linarith

end Grid

end QCertBench.DYSONTRUNC
