import QCertBench.ROT2.Basic

/-!
# ROT2: the rotation by `2θ` (block form)

The route approved on 2026-10-28 (`items/ROT2/ITEM.md`, "Proof route"): de Wolf
(arXiv:1907.09415v6) §7.2, Lin Lin (arXiv:2201.08309v1) Eqs. (2.19)–(2.23), Nielsen–Chuang §6.1.3.

* `rotation_step`: `Q(sin φ g + cos φ b) = sin(φ + 2θ) g + cos(φ + 2θ) b`, by direct computation
  (Lin Lin (2.19) is the case `φ = θ`).
* `rotation_pow`: the `k`-th power, by induction ("every iteration increases this angle by 2θ").

All coefficients are real, so the proof is the same over `ℂ` and `ℝ`.
-/

namespace QCertBench.ROT2

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For orthonormal `g, b` and real coefficients, `⟨s g + c b | s' g + c' b⟩ = s s' + c c'`. -/
theorem inner_comb {g b : E} (hgb : ⟪g, b⟫_𝕜 = 0) (hg1 : ‖g‖ = 1) (hb1 : ‖b‖ = 1)
    (s c s' c' : ℝ) :
    ⟪(s : 𝕜) • g + (c : 𝕜) • b, (s' : 𝕜) • g + (c' : 𝕜) • b⟫_𝕜 = ((s * s' + c * c' : ℝ) : 𝕜) := by
  have hbg : ⟪b, g⟫_𝕜 = 0 := inner_eq_zero_symm.mp hgb
  have hgg : ⟪g, g⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hg1]; simp
  have hbb : ⟪b, b⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hb1]; simp
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hgb, hbg, hgg,
    hbb, RCLike.conj_ofReal]
  push_cast
  ring

/-- **The rotation by `2θ`.** For a unit good vector `g`, a unit bad vector `b` and
`ψ = sin θ g + cos θ b`, the iterate takes the vector at angle `φ` to angle `φ + 2θ`. -/
theorem rotation_step (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] {g b : E} (θ φ : ℝ)
    (hg : g ∈ K) (hb : b ∈ Kᗮ) (hg1 : ‖g‖ = 1) (hb1 : ‖b‖ = 1) :
    iter K ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b)
        ((Real.sin φ : 𝕜) • g + (Real.cos φ : 𝕜) • b) =
      (Real.sin (φ + 2 * θ) : 𝕜) • g + (Real.cos (φ + 2 * θ) : 𝕜) • b := by
  have hgb : ⟪g, b⟫_𝕜 = 0 := (Submodule.mem_orthogonal K b).mp hb g hg
  -- `R_K` flips the good component.
  have hR : reflSub K ((Real.sin φ : 𝕜) • g + (Real.cos φ : 𝕜) • b) =
      ((-Real.sin φ : ℝ) : 𝕜) • g + (Real.cos φ : 𝕜) • b := by
    rw [map_add, map_smul, map_smul, reflSub_of_mem hg, reflSub_of_mem_orthogonal hb]
    push_cast
    module
  rw [iter_apply', hR, inner_comb hgb hg1 hb1]
  -- The two coefficients, by the angle-addition formulas.
  have h1 : Real.sin (φ + 2 * θ) = -(-Real.sin φ)
      + 2 * (Real.sin θ * -Real.sin φ + Real.cos θ * Real.cos φ) * Real.sin θ := by
    rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (2 * Real.sin φ) * Real.sin_sq_add_cos_sq θ
  have h2 : Real.cos (φ + 2 * θ) = -Real.cos φ
      + 2 * (Real.sin θ * -Real.sin φ + Real.cos θ * Real.cos φ) * Real.cos θ := by
    rw [Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    ring
  rw [h1, h2]
  push_cast
  module

/-- **The `k`-th power**: `Q^k ψ = sin((2k+1)θ) g + cos((2k+1)θ) b`. -/
theorem rotation_pow (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] {g b : E} (θ : ℝ)
    (hg : g ∈ K) (hb : b ∈ Kᗮ) (hg1 : ‖g‖ = 1) (hb1 : ‖b‖ = 1) (k : ℕ) :
    (iter K ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b) ^ k)
        ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b) =
      (Real.sin ((2 * k + 1) * θ) : 𝕜) • g + (Real.cos ((2 * k + 1) * θ) : 𝕜) • b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, rotation_step K θ _ hg hb hg1 hb1]
    have hangle : (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
      push_cast
      ring
    rw [hangle]

variable (𝕜 E) in
/-- The block form `Rotation` of the statement. -/
theorem rotation_proof : Rotation 𝕜 E := by
  intro K _ g b ψ θ hg hb hg1 hb1 hψ
  subst hψ
  exact ⟨fun φ => rotation_step K θ φ hg hb hg1 hb1, rotation_pow K θ hg hb hg1 hb1⟩

end QCertBench.ROT2
