import QCertBench.RMWEAK.Step
import QCertBench.RMWEAK.Seq
import QCertBench.RMWEAK.Bridge
import QCertBench.RMWEAK.Angle

/-!
# RMWEAK: main theorem

`QCertBench.RMWEAK.statement : Statement`, block `rmweak`'s claims (i)–(iii) and its angle bound,
by CXS14's route (`ITEM.md`, "Proof route"):
* the states stay in `S` (`state_mem`), `Pr(0) = 1` and `c_0 = 0`;
* one step: (13) (`pop_method_step`, from `pop_step` and the population hypothesis) and (C1)–(C2)
  (`coh_method_step`, from the contraction hypothesis and `coh_step`), with
  `sin α_j = ‖P_{j−1}^⊥ ψ_j‖` and `cos α_j = |⟨ψ_{j−1}, ψ_j⟩|`;
* (i): iterating (C2) (`Seq.coh_rec`) and `∏(1 + sin² α_i) ≤ 1/(1 − ε)` (`Seq.prod_one_add_le`);
* (ii): iterating (13) gives (16) (`Seq.pop_rec`), the union bound gives `∏ cos² α_j ≥ 1 − ε`, and
  (i) with (17), Cauchy–Schwarz and the geometric series (`Seq.sum_mul_filt_le`) bound the rest;
* (iii): `traceDist_le_pop_coh` for `ρ_q`;
* the angle bound: `angle_bound`.
-/

namespace QCertBench.RMWEAK

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST Finset
open scoped InnerProductSpace ComplexOrder

noncomputable section

section Method

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} {ψ : ℕ → EuclideanSpace ℂ ι}
  {α : ℕ → ℝ} {ε ε' : ℝ} {S : Set (Matrix ι ι ℂ)} {R : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
lemma state_succ (R : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (j : ℕ) :
    state R ψ₀ (j + 1) = R (j + 1) (state R ψ₀ j) := rfl

lemma state_mem (h : Setting q ψ α ε ε' S R) : ∀ j ≤ q, state R (ψ 0) j ∈ S := by
  intro j
  induction j with
  | zero => intro _; exact h.start
  | succ j ih => intro hj; exact h.maps (j + 1) (by omega) hj _ (ih (by omega))

lemma state_density (h : Setting q ψ α ε ε' S R) {j : ℕ} (hj : j ≤ q) :
    IsDensity (state R (ψ 0) j) :=
  h.density _ (state_mem h j hj)

lemma pop_state_zero (h : Setting q ψ α ε ε' S R) : pop (ψ 0) (state R (ψ 0) 0) = 1 := by
  have hu := h.unit 0 (Nat.zero_le _)
  show (⟪ψ 0, app (ketbra (ψ 0)) (ψ 0)⟫_ℂ).re = 1
  rw [app_ketbra_self hu, inner_self_of_unit hu, Complex.one_re]

lemma coh_state_zero (h : Setting q ψ α ε ε' S R) : coh (ψ 0) (state R (ψ 0) 0) = 0 := by
  have hu := h.unit 0 (Nat.zero_le _)
  show ‖app (perp (ψ 0)) (app (ketbra (ψ 0)) (ψ 0))‖ = 0
  rw [app_ketbra_self hu, app_perp_self hu, norm_zero]

/-- `sin α_{i+1} = ‖P_{ψ_i}^⊥ ψ_{i+1}‖`. -/
lemma sin_angle (h : Setting q ψ α ε ε' S R) {i : ℕ} (hi : i < q) :
    Real.sin (α (i + 1)) = ‖app (perp (ψ i)) (ψ (i + 1))‖ := by
  obtain ⟨h0, h1, hc⟩ := h.angle (i + 1) (by omega) hi
  rw [Nat.add_sub_cancel] at hc
  exact sin_eq_norm_perp (h.unit i (by omega)) (h.unit (i + 1) hi) h0 h1 hc

lemma sin_angle_nonneg (h : Setting q ψ α ε ε' S R) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ q) :
    0 ≤ Real.sin (α j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [sin_angle h (by omega)]
  exact norm_nonneg _

/-- **CXS14 (13) for the method**: `Pr(i+1) ≥ cos² α_{i+1} Pr(i) − 2 sin α_{i+1} c_i`. -/
lemma pop_method_step (h : Setting q ψ α ε ε' S R) {i : ℕ} (hi : i < q) :
    Real.cos (α (i + 1)) ^ 2 * pop (ψ i) (state R (ψ 0) i) -
        2 * Real.sin (α (i + 1)) * coh (ψ i) (state R (ψ 0) i) ≤
      pop (ψ (i + 1)) (state R (ψ 0) (i + 1)) := by
  have hmem := state_mem h i (by omega)
  have hρ := h.density _ hmem
  have hpop : pop (ψ (i + 1)) (state R (ψ 0) (i + 1)) = pop (ψ (i + 1)) (state R (ψ 0) i) := by
    rw [state_succ, pop, pop, h.population (i + 1) (by omega) hi _ hmem]
  have hc := (h.angle (i + 1) (by omega) hi).2.2
  rw [Nat.add_sub_cancel] at hc
  rw [hpop, hc, sin_angle h hi]
  exact pop_step hρ (h.unit i (by omega)) (h.unit (i + 1) hi)

/-- **CXS14 (C1)–(C2) for the method**: `c_{i+1} ≤ ε'(sin α_{i+1} + (1 + sin² α_{i+1}) c_i)`. -/
lemma coh_method_step (h : Setting q ψ α ε ε' S R) {i : ℕ} (hi : i < q) :
    coh (ψ (i + 1)) (state R (ψ 0) (i + 1)) ≤
      ε' * (Real.sin (α (i + 1)) + (1 + Real.sin (α (i + 1)) ^ 2) * coh (ψ i) (state R (ψ 0) i)) := by
  have hmem := state_mem h i (by omega)
  have hρ := h.density _ hmem
  have hc := h.contraction (i + 1) (by omega) hi _ hmem
  have hstep := coh_step hρ (h.unit i (by omega)) (h.unit (i + 1) hi)
  rw [state_succ, sin_angle h hi]
  exact hc.trans (mul_le_mul_of_nonneg_left hstep h.factor.1)

/-- `c_j ≤ (1/(1 − ε)) filt ε' (sin ∘ α) j`, the form of (i) used in (ii). -/
lemma coh_le_filt (h : Setting q ψ α ε ε' S R) {j : ℕ} (hj : j ≤ q) :
    coh (ψ j) (state R (ψ 0) j) ≤ 1 / (1 - ε) * Seq.filt ε' (fun i => Real.sin (α i)) j := by
  have hrec := Seq.coh_rec (q := q) (e := ε') h.factor.1
    (c := fun i => coh (ψ i) (state R (ψ 0) i)) (s := fun i => Real.sin (α i))
    (coh_state_zero h) (fun i h1 h2 => sin_angle_nonneg h h1 h2)
    (fun i hi => coh_method_step h hi) j hj
  have hT0 : 0 ≤ Seq.filt ε' (fun i => Real.sin (α i)) j :=
    Seq.filt_nonneg h.factor.1 fun i h1 h2 => sin_angle_nonneg h h1 (by omega)
  have hsumj : ∑ i ∈ Icc 1 j, Real.sin (α i) ^ 2 ≤ ε :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hj) fun _ _ _ => sq_nonneg _).trans
      h.small.1
  have hε := h.small.2
  have hprod : ∏ i ∈ Icc 1 j, (1 + Real.sin (α i) ^ 2) ≤ 1 / (1 - ε) :=
    (Seq.prod_one_add_le (fun i _ => sq_nonneg (Real.sin (α i))) (by linarith)).trans
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  exact hrec.trans (mul_le_mul_of_nonneg_right hprod hT0)

/-- **(i)**, CXS14 (14) = (C3). -/
theorem coherence_bound (h : Setting q ψ α ε ε' S R) :
    ∀ j ≤ q, coh (ψ j) (state R (ψ 0) j) ≤
      1 / (1 - ε) * ∑ k ∈ Icc 1 j, ε' ^ k * Real.sin (α (j + 1 - k)) := by
  intro j hj
  have hT : Seq.filt ε' (fun i => Real.sin (α i)) j =
      ∑ k ∈ Icc 1 j, ε' ^ k * Real.sin (α (j + 1 - k)) :=
    Seq.filt_eq_sum _ _ _
  rw [← hT]
  exact coh_le_filt h hj

/-- **(ii)**, CXS14 (18). -/
theorem fidelity_bound (h : Setting q ψ α ε ε' S R) :
    1 - ε - 2 * ε * ε' / ((1 - ε) * (1 - ε')) ≤ pop (ψ q) (state R (ψ 0) q) := by
  have hε := h.small.2
  have hε' := h.factor
  have hrec := Seq.pop_rec (q := q) (P := fun i => pop (ψ i) (state R (ψ 0) i))
    (k := fun i => Real.cos (α i) ^ 2) (s := fun i => Real.sin (α i))
    (c := fun i => coh (ψ i) (state R (ψ 0) i)) (pop_state_zero h)
    (fun i _ _ => sq_nonneg _) (fun i _ _ => Real.cos_sq_le_one _)
    (fun i h1 h2 => mul_nonneg (sin_angle_nonneg h h1 h2) (norm_nonneg _))
    (fun i hi => pop_method_step h hi) q le_rfl
  have hU : 1 - ε ≤ ∏ i ∈ Icc 1 q, Real.cos (α i) ^ 2 := by
    have hu := Seq.one_sub_sum_le_prod (s := Icc 1 q) (x := fun i => Real.sin (α i) ^ 2)
      (fun _ _ => sq_nonneg _) (fun i _ => Real.sin_sq_le_one _)
    have e : ∏ i ∈ Icc 1 q, (1 - Real.sin (α i) ^ 2) = ∏ i ∈ Icc 1 q, Real.cos (α i) ^ 2 :=
      prod_congr rfl fun i _ => (Real.cos_sq' _).symm
    rw [e] at hu
    linarith [h.small.1]
  have hS : ∑ i ∈ Icc 1 q, Real.sin (α i) * coh (ψ (i - 1)) (state R (ψ 0) (i - 1)) ≤
      1 / (1 - ε) * (ε * (ε' / (1 - ε'))) := by
    calc ∑ i ∈ Icc 1 q, Real.sin (α i) * coh (ψ (i - 1)) (state R (ψ 0) (i - 1))
        ≤ ∑ i ∈ Icc 1 q, Real.sin (α i) *
            (1 / (1 - ε) * Seq.filt ε' (fun i => Real.sin (α i)) (i - 1)) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (coh_le_filt h (by have := (mem_Icc.1 hi).2; omega))
            (sin_angle_nonneg h (mem_Icc.1 hi).1 (mem_Icc.1 hi).2)
      _ = 1 / (1 - ε) * ∑ i ∈ Icc 1 q, Real.sin (α i) *
            Seq.filt ε' (fun i => Real.sin (α i)) (i - 1) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ 1 / (1 - ε) * (ε * (ε' / (1 - ε'))) :=
          mul_le_mul_of_nonneg_left (Seq.sum_mul_filt_le hε'.1 hε'.2 h.small.1)
            (div_nonneg zero_le_one (by linarith))
  have e2 : 2 * ε * ε' / ((1 - ε) * (1 - ε')) = 2 * (1 / (1 - ε) * (ε * (ε' / (1 - ε')))) := by
    have h1 : (1 - ε) ≠ 0 := by linarith
    have h2 : (1 - ε') ≠ 0 := by linarith
    field_simp
  have hrec' : ∏ i ∈ Icc 1 q, Real.cos (α i) ^ 2 -
      2 * ∑ i ∈ Icc 1 q, Real.sin (α i) * coh (ψ (i - 1)) (state R (ψ 0) (i - 1)) ≤
      pop (ψ q) (state R (ψ 0) q) := hrec
  rw [e2]
  linarith

/-- **(iii)**, the trace distance of the final state (local derivation, issue SSO-2). -/
theorem traceDistance_bound (h : Setting q ψ α ε ε' S R) :
    traceDist (state R (ψ 0) q) (ketbra (ψ q)) ≤
      (1 - pop (ψ q) (state R (ψ 0) q)) + coh (ψ q) (state R (ψ 0) q) :=
  traceDist_le_pop_coh (state_density h le_rfl) (h.unit q le_rfl)

end Method

/-- **The claim `Coherence`** (block (i); CXS14 (14), (C3)). -/
theorem coherence_claim : Coherence := fun _ _ _ _ _ _ _ _ _ _ h => coherence_bound h

/-- **The claim `Fidelity`** (block (ii); CXS14 (18)). -/
theorem fidelity_claim : Fidelity := fun _ _ _ _ _ _ _ _ _ _ h => fidelity_bound h

/-- **The claim `TraceDistance`** (block (iii); issue SSO-2). -/
theorem traceDistance_claim : TraceDistance := fun _ _ _ _ _ _ _ _ _ _ h => traceDistance_bound h

/-- **The claim `AngleBound`** (CXS14 (B1)–(B2), phase-free; issue SSO-7). -/
theorem angleBound_claim : AngleBound :=
  fun _ _ _ _ _ _ _ _ hab hunit hcont hderiv hcont' h0 h1 hc =>
    angle_bound hab hunit hcont hderiv hcont' h0 h1 hc

/-- **Item `RMWEAK`, the main theorem**: block `rmweak`'s coherence bound (i), fidelity bound
(ii), trace-distance bound (iii) and angle bound. -/
theorem statement : Statement :=
  ⟨coherence_claim, fidelity_claim, traceDistance_claim, angleBound_claim⟩

end

end QCertBench.RMWEAK
