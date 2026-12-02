import QCertBench.APPROXERF.Bessel
import QCertBench.APPROXMONO.Pattern

/-!
# APPROXERF: the Taylor series of `e^{βy}` regrouped into Bessel coefficients

The key identity of the proofs of (61) and of Lemma 14 (`LC17a`, the proof of Lemma 14 and Eqs. (67)–(68)):
writing `x^s` as the average of `T_D(x)` over the `2^s` sign patterns (`SV14` Theorem 3.1), the Taylor
series `∑_s β^s/s! · x^s` regroups by the value `D = k` of the pattern sum into `∑_k I_{|k|}(β) T_k(x)`. Here
it is proved for any bounded `g : ℤ → ℝ` in place of `k ↦ T_k(x)`:
`∑_s β^s/s! · 2^{−s} ∑_σ g(D_σ) = ∑_j I_j(β) g(j) + ∑_j I_{j+1}(β) g(−(j+1))` (`regroup`).

The route: count the patterns by their number `a` of `+1`s (`sum_pattern_antidiagonal`); then
`β^s/s! · 2^{−s} · C(s, a) = u_a u_b` with `u_a = (β/2)^a / a!` and `a + b = s`; the family
`u_a u_b g(a − b)` on `ℕ × ℕ` is summable; summed along antidiagonals it gives the left side, and summed
along the lines `a − b = j` and `b − a = j + 1` it gives the right side.
-/

namespace QCertBench.APPROXERF

open Polynomial QCertBench.APPROXMONO
open scoped Nat

noncomputable section

/-- **Counting the patterns by their number of `+1`s:** `∑_σ g(D_σ) = ∑_{a+b=s} C(s, a) g(a − b)`. -/
theorem sum_pattern_antidiagonal (s : ℕ) (g : ℤ → ℝ) :
    ∑ σ : Fin s → Bool, g (patternSum σ) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s, (s.choose ab.1 : ℝ) * g ((ab.1 : ℤ) - ab.2) := by
  induction s generalizing g with
  | zero => simp [patternSum]
  | succ s ih =>
    have h1 : ∑ τ : Fin s → Bool, g (patternSum τ + 1) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s, (s.choose ab.1 : ℝ) * g ((ab.1 : ℤ) - ab.2 + 1) :=
      ih (fun d => g (d + 1))
    have h2 : ∑ τ : Fin s → Bool, g (patternSum τ - 1) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s, (s.choose ab.1 : ℝ) * g ((ab.1 : ℤ) - ab.2 - 1) :=
      ih (fun d => g (d - 1))
    rw [sum_pattern_succ, Finset.sum_add_distrib, h1, h2,
      Finset.sum_antidiagonal_choose_succ_mul (fun i j => g ((i : ℤ) - j)) s, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun ab _ => ?_
      congr 2
      push_cast
      ring
    · refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have hc : (s.choose ab.1 : ℝ) = (s.choose ab.2 : ℝ) := by
        rw [← hab, Nat.choose_symm_add]
      rw [hc]
      congr 2
      push_cast
      ring

/-- `u_a = (β/2)^a / a!`. -/
def u (β : ℝ) (a : ℕ) : ℝ := (β / 2) ^ a / (a ! : ℝ)

theorem abs_u (β : ℝ) (a : ℕ) : |u β a| = u |β| a := by
  unfold u
  rw [abs_div, abs_pow, abs_div, abs_two, Nat.abs_cast]

theorem u_nonneg {β : ℝ} (hβ : 0 ≤ β) (a : ℕ) : 0 ≤ u β a := by
  unfold u
  positivity

theorem summable_u (β : ℝ) : Summable (u β) :=
  Real.summable_pow_div_factorial (β / 2)

/-- `β^{a+b}/(a+b)! · 2^{−(a+b)} · C(a+b, a) = u_a u_b`. -/
theorem term_choose (β : ℝ) (a b : ℕ) :
    β ^ (a + b) / ((a + b) ! : ℝ) * (((2 : ℝ) ^ (a + b))⁻¹ * ((a + b).choose a : ℝ)) =
      u β a * u β b := by
  have hc : ((a + b).choose a : ℝ) * (a ! : ℝ) * (b ! : ℝ) = ((a + b) ! : ℝ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a b
  have ha : (0 : ℝ) < (a ! : ℝ) := by positivity
  have hb : (0 : ℝ) < (b ! : ℝ) := by positivity
  have hab : (0 : ℝ) < ((a + b) ! : ℝ) := by positivity
  have hC : (0 : ℝ) < ((a + b).choose a : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold u
  rw [← hc, div_pow, div_pow, pow_add, pow_add]
  field_simp

/-- The family `F(a, b) = u_a u_b g(a − b)` on `ℕ × ℕ`. -/
def famF (β : ℝ) (g : ℤ → ℝ) (p : ℕ × ℕ) : ℝ := u β p.1 * u β p.2 * g ((p.1 : ℤ) - p.2)

theorem summable_famF (β : ℝ) (g : ℤ → ℝ) (M : ℝ) (hg : ∀ k, |g k| ≤ M) :
    Summable (famF β g) := by
  have hprod : Summable fun p : ℕ × ℕ => u |β| p.1 * u |β| p.2 :=
    (summable_u |β|).mul_of_nonneg (summable_u |β|) (u_nonneg (abs_nonneg β))
      (u_nonneg (abs_nonneg β))
  refine Summable.of_norm_bounded (hprod.mul_left M) fun p => ?_
  rw [Real.norm_eq_abs, famF, abs_mul, abs_mul, abs_u, abs_u]
  have h0 : 0 ≤ u |β| p.1 * u |β| p.2 :=
    mul_nonneg (u_nonneg (abs_nonneg β) _) (u_nonneg (abs_nonneg β) _)
  calc u |β| p.1 * u |β| p.2 * |g ((p.1 : ℤ) - p.2)| ≤ u |β| p.1 * u |β| p.2 * M :=
        mul_le_mul_of_nonneg_left (hg _) h0
    _ = M * (u |β| p.1 * u |β| p.2) := by ring

/-- The `s`-th term of the left side: `β^s/s! · 2^{−s} ∑_σ g(D_σ) = ∑_{a+b=s} F(a, b)`. -/
theorem term_eq_antidiagonal (β : ℝ) (g : ℤ → ℝ) (s : ℕ) :
    β ^ s / (s ! : ℝ) * (((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, g (patternSum σ)) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s, famF β g ab := by
  rw [sum_pattern_antidiagonal, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  subst hab
  rw [famF, ← term_choose]
  ring

/-- Summing `F` along antidiagonals. -/
theorem hasSum_antidiagonal (β : ℝ) (g : ℤ → ℝ) (M : ℝ) (hg : ∀ k, |g k| ≤ M) :
    HasSum (fun s => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s, famF β g ab) (∑' p, famF β g p) := by
  have h := (summable_famF β g M hg).hasSum
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff] at h
  have h2 := h.sigma fun n => hasSum_fintype _
  convert h2 using 1
  funext n
  rw [← Finset.sum_coe_sort]
  rfl

/-- `ℕ × ℕ` split into the lines `a − b = j ≥ 0` (as `(j + m, m)`) and `b − a = j + 1` (as `(m, m + j + 1)`). -/
def diagEquiv : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun
    | .inl p => (p.1 + p.2, p.2)
    | .inr p => (p.2, p.2 + p.1 + 1)
  invFun q := if q.2 ≤ q.1 then .inl (q.1 - q.2, q.2) else .inr (q.2 - q.1 - 1, q.1)
  left_inv := by
    rintro (⟨j, m⟩ | ⟨j, m⟩)
    · simp
    · simp only [show ¬ m + j + 1 ≤ m by omega, ite_false]
      congr 1
      ext <;> simp
      omega
  right_inv := by
    rintro ⟨a, b⟩
    by_cases h : b ≤ a
    · simp only [h, ite_true]
      ext <;> simp
      omega
    · simp only [h, ite_false]
      ext <;> simp
      omega

theorem hasSum_inl (β : ℝ) (g : ℤ → ℝ) (j : ℕ) :
    HasSum (fun m => famF β g (diagEquiv (Sum.inl (j, m)))) (besselI j β * g j) := by
  convert (besselI_hasSum j β).mul_right (g j) using 1
  funext m
  simp only [diagEquiv, Equiv.coe_fn_mk, famF, u, besselTerm]
  push_cast
  rw [show ((j : ℤ) + m - m) = j by ring]
  field_simp
  ring

theorem hasSum_inr (β : ℝ) (g : ℤ → ℝ) (j : ℕ) :
    HasSum (fun m => famF β g (diagEquiv (Sum.inr (j, m))))
      (besselI (j + 1) β * g (-((j : ℤ) + 1))) := by
  convert (besselI_hasSum (j + 1) β).mul_right (g (-((j : ℤ) + 1))) using 1
  funext m
  simp only [diagEquiv, Equiv.coe_fn_mk, famF, u, besselTerm]
  push_cast
  rw [show ((m : ℤ) - (m + j + 1)) = -((j : ℤ) + 1) by ring,
    show m + j + 1 = j + 1 + m by ring]
  field_simp
  ring

/-- **The regrouping.** For a bounded `g : ℤ → ℝ`:
`∑_s β^s/s! · 2^{−s} ∑_σ g(D_σ) = ∑_j I_j(β) g(j) + ∑_j I_{j+1}(β) g(−(j+1))`, the series converging. -/
theorem regroup (β : ℝ) (g : ℤ → ℝ) (M : ℝ) (hg : ∀ k, |g k| ≤ M) :
    Summable (fun j => besselI j β * g j) ∧
      Summable (fun j : ℕ => besselI (j + 1) β * g (-((j : ℤ) + 1))) ∧
      HasSum (fun s : ℕ => β ^ s / (s ! : ℝ) * (((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, g (patternSum σ)))
        ((∑' j : ℕ, besselI j β * g j) + ∑' j : ℕ, besselI (j + 1) β * g (-((j : ℤ) + 1))) := by
  have hF := summable_famF β g M hg
  have hS : HasSum (famF β g ∘ diagEquiv) (∑' p, famF β g p) := diagEquiv.hasSum_iff.2 hF.hasSum
  have hsl : Summable (famF β g ∘ diagEquiv ∘ Sum.inl) :=
    hF.comp_injective (diagEquiv.injective.comp Sum.inl_injective)
  have hsr : Summable (famF β g ∘ diagEquiv ∘ Sum.inr) :=
    hF.comp_injective (diagEquiv.injective.comp Sum.inr_injective)
  have hl : HasSum (fun j => besselI j β * g j) (∑' p, (famF β g ∘ diagEquiv ∘ Sum.inl) p) :=
    hsl.hasSum.prod_fiberwise fun j => hasSum_inl β g j
  have hr : HasSum (fun j : ℕ => besselI (j + 1) β * g (-((j : ℤ) + 1)))
      (∑' p, (famF β g ∘ diagEquiv ∘ Sum.inr) p) :=
    hsr.hasSum.prod_fiberwise fun j => hasSum_inr β g j
  have hsum := HasSum.sum (f := famF β g ∘ diagEquiv) hsl.hasSum hsr.hasSum
  have htot : ∑' p, famF β g p =
      (∑' j : ℕ, besselI j β * g j) + ∑' j : ℕ, besselI (j + 1) β * g (-((j : ℤ) + 1)) := by
    rw [hS.unique hsum, hl.tsum_eq, hr.tsum_eq]
  refine ⟨hl.summable, hr.summable, ?_⟩
  rw [← htot]
  convert hasSum_antidiagonal β g M hg using 1
  funext s
  exact term_eq_antidiagonal β g s

/-- `(−1)^{D_σ} = (−1)^s`: every sign is odd. -/
theorem negOnePow_patternSum {s : ℕ} (σ : Fin s → Bool) :
    (((patternSum σ).negOnePow : ℤˣ) : ℤ) = (-1) ^ s := by
  have key : ∀ S : Finset (Fin s),
      (((∑ i ∈ S, signVal (σ i)).negOnePow : ℤˣ) : ℤ) = (-1) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Int.negOnePow_add, Units.val_mul, ih,
        Finset.card_insert_of_notMem ha, pow_succ, mul_comm]
      congr 1
      cases σ a <;> simp [signVal]
  simpa [patternSum] using key Finset.univ

end

end QCertBench.APPROXERF
