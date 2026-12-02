import QCertBench.RMWEAK.Statement
import QCertBench.DENSITY.Basic
import QCertBench.TRACEDIST.Pure
import QCertBench.FIDELITY.Pure

/-!
# RMWEAK: matrices acting on vectors, and the projectors `|ψ⟩⟨ψ|`, `1 − |ψ⟩⟨ψ|` (route lemmas)

Elementary facts about the statement's `app`, `ketbra` and `perp` on `ℂ^ι`. On CIRCUIT's
registers, `app` is CIRCUIT's `act`, and several lemmas below are the general-index forms of
lemmas proved for `act` in CIRCUIT, LTQLSP and CASQLSP (`act_apply`, `act_ketbra`,
`inner_act_conj`).
-/

namespace QCertBench.RMWEAK

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The action `app` -/

lemma app_eq (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    app M v = WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) :=
  Matrix.toEuclideanCLM_toLp M (WithLp.ofLp v)

lemma app_apply (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (x : ι) :
    app M v x = ∑ y, M x y * v y := by
  rw [app_eq]
  rfl

lemma app_mul (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : app (A * B) v = app A (app B v) := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (A * B) v = _
  rw [map_mul]
  rfl

lemma app_one (v : EuclideanSpace ℂ ι) : app 1 v = v := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) 1 v = _
  rw [map_one]
  rfl

lemma app_sub_left (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    app (A - B) v = app A v - app B v := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (A - B) v = _
  rw [map_sub]
  rfl

lemma app_add_left (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    app (A + B) v = app A v + app B v := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (A + B) v = _
  rw [map_add]
  rfl

lemma app_smul_left (c : ℂ) (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    app (c • A) v = c • app A v := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (c • A) v = _
  rw [map_smul]
  rfl

lemma app_zero_left (v : EuclideanSpace ℂ ι) : app (0 : Matrix ι ι ℂ) v = 0 := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) 0 v = _
  rw [map_zero]
  rfl

lemma app_add (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) : app M (u + v) = app M u + app M v :=
  map_add (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) M) u v

lemma app_sub (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) : app M (u - v) = app M u - app M v :=
  map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) M) u v

lemma app_smul (M : Matrix ι ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) : app M (c • v) = c • app M v :=
  map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) M) c v

lemma app_zero (M : Matrix ι ι ℂ) : app M (0 : EuclideanSpace ℂ ι) = 0 :=
  map_zero (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) M)

/-- `⟨M†u, v⟩ = ⟨u, Mv⟩`. -/
lemma inner_app (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    ⟪app Mᴴ u, v⟫_ℂ = ⟪u, app M v⟫_ℂ := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) Mᴴ =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) M) := by
    rw [← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]
  simp only [app, h, ContinuousLinearMap.adjoint_inner_left]

/-- For Hermitian `M`: `⟨Mu, v⟩ = ⟨u, Mv⟩`. -/
lemma inner_app_herm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    ⟪app M u, v⟫_ℂ = ⟪u, app M v⟫_ℂ := by
  conv_lhs => rw [← hM.eq]
  exact inner_app M u v

/-! ## `|u⟩⟨u|` and `1 − |u⟩⟨u|` -/

/-- `|u⟩⟨u| v = ⟨u, v⟩ u`. -/
lemma app_ketbra (u v : EuclideanSpace ℂ ι) : app (ketbra u) v = ⟪u, v⟫_ℂ • u := by
  ext i
  rw [app_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ketbra_apply, RCLike.inner_apply, Complex.star_def]
  ring

/-- `(1 − |u⟩⟨u|) v = v − ⟨u, v⟩ u`. -/
lemma app_perp (u v : EuclideanSpace ℂ ι) : app (perp u) v = v - ⟪u, v⟫_ℂ • u := by
  rw [perp, app_sub_left, app_one, app_ketbra]

omit [DecidableEq ι] in
lemma ketbra_conjTranspose (u : EuclideanSpace ℂ ι) : (ketbra u)ᴴ = ketbra u :=
  (isHermitian_ketbra u).eq

lemma perp_conjTranspose (u : EuclideanSpace ℂ ι) : (perp u)ᴴ = perp u := by
  rw [perp, conjTranspose_sub, conjTranspose_one, ketbra_conjTranspose]

lemma perp_isHermitian (u : EuclideanSpace ℂ ι) : (perp u).IsHermitian :=
  perp_conjTranspose u

section Unit

variable {u : EuclideanSpace ℂ ι}

omit [DecidableEq ι] in
lemma inner_self_of_unit (hu : ‖u‖ = 1) : ⟪u, u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu]
  simp

omit [DecidableEq ι] in
lemma ketbra_mul_self_of_unit (hu : ‖u‖ = 1) : ketbra u * ketbra u = ketbra u := by
  rw [FIDELITY.ketbra_mul_ketbra, hu]
  simp

lemma app_ketbra_self (hu : ‖u‖ = 1) : app (ketbra u) u = u := by
  rw [app_ketbra, inner_self_of_unit hu, one_smul]

lemma app_perp_self (hu : ‖u‖ = 1) : app (perp u) u = 0 := by
  rw [app_perp, inner_self_of_unit hu, one_smul, sub_self]

/-- `⟨u, (1 − |u⟩⟨u|) v⟩ = 0`. -/
lemma inner_app_perp (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ ι) : ⟪u, app (perp u) v⟫_ℂ = 0 := by
  rw [app_perp, inner_sub_right, inner_smul_right, inner_self_of_unit hu, mul_one, sub_self]

/-- `⟨(1 − |u⟩⟨u|) v, u⟩ = 0`. -/
lemma inner_app_perp_left (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ ι) : ⟪app (perp u) v, u⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_app_perp hu, map_zero]

/-- `(1 − |u⟩⟨u|)² = 1 − |u⟩⟨u|` on vectors. -/
lemma app_perp_perp (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ ι) :
    app (perp u) (app (perp u) v) = app (perp u) v := by
  conv_lhs => rw [app_perp (u := u) (v := app (perp u) v), inner_app_perp hu, zero_smul, sub_zero]

/-- `v = ⟨u, v⟩ u + (1 − |u⟩⟨u|) v`. -/
lemma decomp (u v : EuclideanSpace ℂ ι) : v = ⟪u, v⟫_ℂ • u + app (perp u) v := by
  rw [app_perp]
  abel

/-- Pythagoras: `‖(1 − |u⟩⟨u|) v‖² + |⟨u, v⟩|² = ‖v‖²`. -/
lemma norm_perp_sq_add (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ ι) :
    ‖app (perp u) v‖ ^ 2 + ‖⟪u, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  have horth : ⟪app (perp u) v, ⟪u, v⟫_ℂ • u⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_app_perp_left hu, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hv : app (perp u) v + ⟪u, v⟫_ℂ • u = v := by
    rw [add_comm]
    exact (decomp u v).symm
  rw [hv, norm_smul, hu, mul_one] at h
  nlinarith [h]

lemma norm_perp_le (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ ι) : ‖app (perp u) v‖ ≤ ‖v‖ := by
  have h := norm_perp_sq_add hu v
  have h0 : 0 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := sq_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- For unit `u`, `v`: `‖(1 − |u⟩⟨u|) v‖ = √(1 − |⟨u, v⟩|²)`. -/
lemma norm_perp_of_unit (hu : ‖u‖ = 1) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    ‖app (perp u) v‖ = √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  have h := norm_perp_sq_add hu v
  rw [hv] at h
  rw [show 1 - ‖⟪u, v⟫_ℂ‖ ^ 2 = ‖app (perp u) v‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq ι] in
lemma norm_inner_le_one_of_unit (hu : ‖u‖ = 1) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  rwa [hu, hv, one_mul] at h

lemma perp_mul_self (hu : ‖u‖ = 1) : perp u * perp u = perp u := by
  rw [perp, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    ketbra_mul_self_of_unit hu, sub_self, sub_zero]

omit [Fintype ι] in
lemma ketbra_add_perp (u : EuclideanSpace ℂ ι) : ketbra u + perp u = 1 := by
  rw [perp]
  abel

end Unit

/-! ## Angles -/

/-- For `α ∈ [0, π/2]` with `cos α = |⟨u, v⟩|` and unit `u`, `v`:
`sin α = ‖(1 − |u⟩⟨u|) v‖`. -/
lemma sin_eq_norm_perp {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 2) (hc : Real.cos α = ‖⟪u, v⟫_ℂ‖) :
    Real.sin α = ‖app (perp u) v‖ := by
  rw [norm_perp_of_unit hu hv, Real.sin_eq_sqrt_one_sub_cos_sq h0 (by linarith [Real.pi_pos]), hc]

/-- The same angle seen from the other vector: `sin α = ‖(1 − |v⟩⟨v|) u‖`. -/
lemma sin_eq_norm_perp' {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 2) (hc : Real.cos α = ‖⟪u, v⟫_ℂ‖) :
    Real.sin α = ‖app (perp v) u‖ := by
  rw [norm_inner_symm] at hc
  exact sin_eq_norm_perp hv hu h0 h1 hc

end

end QCertBench.RMWEAK
