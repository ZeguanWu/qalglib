import QCertBench.SPANALG.Witness
import QCertBench.ADVGEN.Main

/-!
# SPANALG: the inequality `≥` of Theorem 6.1, by weak duality

Proof module (`ITEM.md`, "Proof route", item 3). For each input `x` and position `j`, the vector
`u_{x,j} ∈ ℂ^I` (`uvec`) is the part on `I_{j,x_j}` of an optimal witness `|w(x)⟩` (if `f_P(x) = 1`), or
the part on `I_{j,·}` of `A†|w'(x)⟩` (if `f_P(x) = 0`): the vectors of Lemma 6.5's proof, taken from
`P` itself.

* `uvec_cost`: `∑_j s_j ‖u_{x,j}‖² ≤ wsize_s(P, x)`.
* `uvec_pair`: for `f_P(x) ≠ f_P(y)`, `∑_j [x_j ≠ y_j] ⟨u_{x,j}|u_{y,j}⟩ = 1`, from `⟨w'(y)|t⟩ = 1` and
  `|t⟩ = AΠ(x)|w(x)⟩`.
* `theorem61Lower_claim`: with a unit eigenvector `δ` of `Γ` for `±‖Γ‖` (`ADVGEN`'s `TopEigenvector`),
  `⟨δ|Γ|δ⟩ = ∑_j ∑_{x,y} (Γ ∘ Δ_j)_{xy} ⟨δ_x u_{x,j}|δ_y u_{y,j}⟩`, and `ADVGEN.norm_pairing_self_le`
  bounds each `j` by `‖Γ ∘ Δ_j‖ ∑_x |δ_x|² ‖u_{x,j}‖²`.
* `one_le_wsizeOn`: `wsize(P, 𝒟) ≥ 1` when `f_P` takes both values on `𝒟` (reading R9).
-/

namespace QCertBench.SPANALG

open Matrix Finset QCertBench.ADVGEN
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

namespace SpanProgram

variable {n : ℕ} {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (P : SpanProgram n ι I)

/-- An optimal witness for `f_P(x) = 1`, or `0`. -/
def wit1 (s : Fin n → ℝ) (x : Fin n → Fin 2) : I → ℂ :=
  if h : P.eval x = 1 then (P.exists_opt_one s h).choose else 0

/-- An optimal witness for `f_P(x) = 0`, or `0`. -/
def wit0 (s : Fin n → ℝ) (x : Fin n → Fin 2) : ι → ℂ :=
  if h : P.eval x = 0 then (P.exists_opt_zero s h).choose else 0

lemma wit1_spec (s : Fin n → ℝ) {x : Fin n → Fin 2} (h : P.eval x = 1) :
    P.IsWitness1 x (P.wit1 s x) ∧ sqNorm (P.Smat s *ᵥ P.wit1 s x) = P.wsize s x := by
  rw [wit1, dif_pos h]
  exact (P.exists_opt_one s h).choose_spec

lemma wit0_spec (s : Fin n → ℝ) {x : Fin n → Fin 2} (h : P.eval x = 0) :
    P.IsWitness0 x (P.wit0 s x) ∧ sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ P.wit0 s x)) = P.wsize s x := by
  rw [wit0, dif_pos h]
  exact (P.exists_opt_zero s h).choose_spec

/-- The vectors `u_{x,j}` of Lemma 6.5's proof. -/
def uvec (s : Fin n → ℝ) (x : Fin n → Fin 2) (j : Fin n) (i : I) : ℂ :=
  if P.eval x = 1 then (if P.label i = some (j, x j) then P.wit1 s x i else 0)
  else (if (P.label i).map Prod.fst = some j then (P.Aᴴ *ᵥ P.wit0 s x) i else 0)

lemma sqNorm_Smat_eq {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (v : I → ℂ) :
    sqNorm (P.Smat s *ᵥ v) = ∑ i, P.costW s i * ‖v i‖ ^ 2 := by
  unfold sqNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : 0 ≤ P.costW s i := by
    unfold costW
    split
    · exact le_rfl
    · exact hs _
  simp only [Smat, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc]

/-- `∑_j s_j ‖u_{x,j}‖² ≤ wsize_s(P, x)`. -/
lemma uvec_cost {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (x : Fin n → Fin 2) :
    ∑ j, s j * sqNorm (P.uvec s x j) ≤ P.wsize s x := by
  have key : ∀ v : I → ℂ, (∀ i j, P.label i = none ∨ (P.label i).map Prod.fst ≠ some j →
      P.uvec s x j i = 0) → (∀ i j, (P.label i).map Prod.fst = some j → ‖P.uvec s x j i‖ ≤ ‖v i‖) →
      ∑ j, s j * sqNorm (P.uvec s x j) ≤ ∑ i, P.costW s i * ‖v i‖ ^ 2 := by
    intro v h0 hle
    simp only [sqNorm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold costW
    cases hl : P.label i with
    | none =>
      simp only [zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
      rw [h0 i j (Or.inl hl), norm_zero]
      ring
    | some p =>
      obtain ⟨j0, b⟩ := p
      simp only
      rw [Finset.sum_eq_single j0 (fun j _ hj => by
        rw [h0 i j (Or.inr (by rw [hl]; simpa using Ne.symm hj)), norm_zero]; ring)
        (fun h => absurd (Finset.mem_univ _) h)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hle i j0 (by rw [hl]; rfl)) 2) (hs j0)
  rcases P.eval_cases x with h | h
  · have hs0 := P.wit0_spec s h
    rw [← hs0.2, P.sqNorm_Smat_eq hs]
    refine key _ (fun i j hij => ?_) (fun i j hij => ?_)
    · simp only [uvec, h, zero_ne_one, ite_false]
      rcases hij with hij | hij
      · rw [hl_none hij]; rfl
      · rw [ite_eq_right hij]
    · simp only [uvec, h, zero_ne_one, ite_false]
      rw [ite_eq_left hij]
  · have hs1 := P.wit1_spec s h
    rw [← hs1.2, P.sqNorm_Smat_eq hs]
    refine key _ (fun i j hij => ?_) (fun i j hij => ?_)
    · simp only [uvec, h, ite_true]
      rw [ite_eq_right]
      intro hl
      rcases hij with hij | hij
      · rw [hij] at hl; exact absurd hl (by simp)
      · rw [hl] at hij; exact hij rfl
    · simp only [uvec, h, ite_true]
      split_ifs
      · exact le_rfl
      · simp
where
  hl_none {i : I} (h : P.label i = none) : (P.label i).map Prod.fst = none := by rw [h]; rfl

/-- The pairing of `u_{y,·}` and `u_{x,·}` for `f_P(y) = 0`, `f_P(x) = 1`. -/
lemma uvec_pair_zero_one (s : Fin n → ℝ) {x y : Fin n → Fin 2} (hx : P.eval x = 1)
    (hy : P.eval y = 0) :
    ∑ j, (if y j ≠ x j then (1 : ℂ) else 0) * ip (P.uvec s y j) (P.uvec s x j) = 1 := by
  have hw := (P.wit1_spec s hx).1
  have hw' := (P.wit0_spec s hy).1
  -- `⟨w'|t⟩ = ⟨A†w'|Π(x)w⟩ = 1`
  have h1 : ip (P.Aᴴ *ᵥ P.wit0 s y) (P.Proj x *ᵥ P.wit1 s x) = 1 := by
    rw [← ip_mulVec, hw, ← star_ip, hw'.1, star_one]
  refine Eq.trans ?_ h1
  simp only [ip_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA0 : P.Avail y i → (P.Aᴴ *ᵥ P.wit0 s y) i = 0 := by
    intro hi
    have := congrFun hw'.2 i
    rwa [proj_apply, ite_eq_left hi] at this
  rw [proj_apply]
  cases hl : P.label i with
  | none =>
    have h0 := hA0 (by simp [Avail, availB, hl])
    simp [uvec, hx, hy, hl, h0]
  | some p =>
    obtain ⟨j0, b⟩ := p
    rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [uvec, hx, hy, hl, Ne.symm hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hb : b = x j0
    · subst hb
      have hav : P.Avail x i := by simp [Avail, availB, hl]
      rw [ite_eq_left hav]
      by_cases hyx : y j0 = x j0
      · have h0 : (P.Aᴴ *ᵥ P.wit0 s y) i = 0 := hA0 (by simp [Avail, availB, hl, hyx])
        simp [uvec, hx, hy, hl, hyx, h0]
      · simp [uvec, hx, hy, hl, hyx]
    · have hav : ¬ P.Avail x i := by
        simp only [Avail, availB, hl, decide_eq_true_eq]
        exact fun h => hb h.symm
      rw [ite_eq_right hav]
      simp [uvec, hx, hy, hl]
      intro hb2
      exact absurd hb2 hb

/-- **The pairing**: `∑_j [x_j ≠ y_j]⟨u_{x,j}|u_{y,j}⟩ = 1` whenever `f_P(x) ≠ f_P(y)`. -/
lemma uvec_pair (s : Fin n → ℝ) {x y : Fin n → Fin 2} (hxy : P.eval x ≠ P.eval y) :
    ∑ j, (if x j ≠ y j then (1 : ℂ) else 0) * ip (P.uvec s x j) (P.uvec s y j) = 1 := by
  rcases P.eval_cases x with hx | hx <;> rcases P.eval_cases y with hy | hy
  · exact absurd (hx.trans hy.symm) hxy
  · exact P.uvec_pair_zero_one s hy hx
  · have h := P.uvec_pair_zero_one s hx hy
    have h' := congrArg star h
    rw [star_sum, star_one] at h'
    refine Eq.trans ?_ h'
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_ip]
    by_cases hj : x j = y j
    · simp [hj]
    · simp [hj, Ne.symm hj]
  · exact absurd (hx.trans hy.symm) hxy

end SpanProgram

/-! ## Weak duality -/

theorem theorem61Lower_claim : Theorem61Lower := by
  intro n D f s hs ι I _ _ _ _ P hf
  refine Real.sSup_le (fun r hr => ?_) (P.wsizeOn_nonneg s D)
  obtain ⟨Γ, ⟨hadv, hne, -⟩, hmask, rfl⟩ := hr
  have hD : Nonempty D := by
    by_contra h
    exact hne (by ext x; exact absurd ⟨x⟩ h)
  obtain ⟨δ, hδ1, hδ⟩ := topEigenvector_claim D Γ hadv.1
  set W := P.wsizeOn s D
  -- `u` on `𝒟`, and the vectors `δ_x u_{x,j}`
  let u : Fin n → D → I → ℂ := fun j x => P.uvec s x.1 j
  let r : Fin n → D → EuclideanSpace ℂ I := fun j x => WithLp.toLp 2 (δ x • u j x)
  let M : Fin n → Matrix D D ℂ := fun j => Γ ⊙ diffMask D j
  have hkey : ∀ x y : D, Γ x y = ∑ j, M j x y * ip (u j x) (u j y) := by
    intro x y
    by_cases hfx : f x = f y
    · rw [hadv.2 x y hfx]
      simp [M, hadv.2 x y hfx]
    · have hp := P.uvec_pair s (x := x.1) (y := y.1) (by rw [hf, hf]; exact hfx)
      simp only [M, Matrix.hadamard_apply, diffMask, Matrix.of_apply]
      calc Γ x y = Γ x y * ∑ j, (if x.1 j ≠ y.1 j then (1 : ℂ) else 0) *
            ip (P.uvec s x.1 j) (P.uvec s y.1 j) := by rw [hp, mul_one]
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hpair : ∀ j, pairing (M j) (r j) (r j) =
      ∑ x, ∑ y, M j x y * (star (δ x) * δ y * ip (u j x) (u j y)) := by
    intro j
    simp only [pairing, r]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← ip_eq_inner, ip_smul_left, ip_smul_right]
    ring
  have hsplit : ip δ (Γ *ᵥ δ) = ∑ j, pairing (M j) (r j) (r j) := by
    simp only [hpair]
    rw [Finset.sum_comm, ip_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hkey x y, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnorm : ‖Γ‖ = ‖ip δ (Γ *ᵥ δ)‖ := by
    have hδδ : ip δ δ = 1 := by
      rw [ip_self]
      exact_mod_cast hδ1
    rcases hδ with h | h
    · rw [h, ip_smul_right, hδδ, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
    · have : Γ *ᵥ δ = -((‖Γ‖ : ℂ) • δ) := by rw [← h, neg_mulVec, neg_neg]
      rw [this, ip_neg_right, norm_neg, ip_smul_right, hδδ, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hbound : ‖Γ‖ ≤ ∑ x : D, ‖δ x‖ ^ 2 * P.wsize s x.1 := by
    rw [hnorm, hsplit]
    calc ‖∑ j, pairing (M j) (r j) (r j)‖ ≤ ∑ j, ‖pairing (M j) (r j) (r j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, s j * ∑ x : D, ‖δ x‖ ^ 2 * sqNorm (u j x) := by
          refine Finset.sum_le_sum fun j _ => (norm_pairing_self_le (M j) (r j)).trans ?_
          have hr : ∑ x, ‖r j x‖ ^ 2 = ∑ x : D, ‖δ x‖ ^ 2 * sqNorm (u j x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← sqNorm_eq_norm_sq, sqNorm_smul]
          rw [hr]
          exact mul_le_mul_of_nonneg_right (hmask j)
            (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (sqNorm_nonneg _))
      _ = ∑ x : D, ‖δ x‖ ^ 2 * ∑ j, s j * sqNorm (u j x) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ ∑ x : D, ‖δ x‖ ^ 2 * P.wsize s x.1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (P.uvec_cost hs x.1) (sq_nonneg _)
  calc ‖Γ‖ ≤ ∑ x : D, ‖δ x‖ ^ 2 * P.wsize s x.1 := hbound
    _ ≤ ∑ x : D, ‖δ x‖ ^ 2 * W :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (P.wsize_le_wsizeOn s x.2) (sq_nonneg _)
    _ = W := by rw [← Finset.sum_mul, hδ1, one_mul]

/-- **Reading R9**: `wsize(P, 𝒟) ≥ 1` when `f_P` takes both values on `𝒟`. -/
theorem one_le_wsizeOn {n : ℕ} {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (P : SpanProgram n ι I) {D : Finset (Fin n → Fin 2)} {x y : Fin n → Fin 2} (hx : x ∈ D)
    (hy : y ∈ D) (h1 : P.eval x = 1) (h0 : P.eval y = 0) : 1 ≤ P.wsizeOn 1 D := by
  have hp := P.uvec_pair_zero_one 1 h1 h0
  have hs : ∀ j : Fin n, (0 : ℝ) ≤ (1 : Fin n → ℝ) j := fun _ => zero_le_one
  have hcx := P.uvec_cost hs x
  have hcy := P.uvec_cost hs y
  simp only [Pi.one_apply, one_mul] at hcx hcy
  have hle : ∀ j, ‖(if y j ≠ x j then (1 : ℂ) else 0) * ip (P.uvec 1 y j) (P.uvec 1 x j)‖ ≤
      (sqNorm (P.uvec 1 y j) + sqNorm (P.uvec 1 x j)) / 2 := by
    intro j
    have hcs := norm_ip_sq_le (P.uvec 1 y j) (P.uvec 1 x j)
    have ha := sqNorm_nonneg (P.uvec 1 y j)
    have hb := sqNorm_nonneg (P.uvec 1 x j)
    have hip : ‖ip (P.uvec 1 y j) (P.uvec 1 x j)‖ ≤ (sqNorm (P.uvec 1 y j) +
        sqNorm (P.uvec 1 x j)) / 2 := by
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]
      nlinarith [sq_nonneg (sqNorm (P.uvec 1 y j) - sqNorm (P.uvec 1 x j))]
    refine le_trans ?_ hip
    rw [norm_mul]
    split_ifs
    · simp
    · simp
  have h1' : (1 : ℝ) ≤ ∑ j, (sqNorm (P.uvec 1 y j) + sqNorm (P.uvec 1 x j)) / 2 := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖∑ j, (if y j ≠ x j then (1 : ℂ) else 0) * ip (P.uvec 1 y j) (P.uvec 1 x j)‖ := by rw [hp]
      _ ≤ ∑ j, ‖(if y j ≠ x j then (1 : ℂ) else 0) * ip (P.uvec 1 y j) (P.uvec 1 x j)‖ :=
          norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => hle j
  have hsum : ∑ j, (sqNorm (P.uvec 1 y j) + sqNorm (P.uvec 1 x j)) / 2 ≤
      (P.wsize 1 y + P.wsize 1 x) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  have := P.wsize_le_wsizeOn 1 hx
  have := P.wsize_le_wsizeOn 1 hy
  linarith

end

end QCertBench.SPANALG
