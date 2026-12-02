import QCertBench.QUBITIZATION.Basic

/-!
# QUBITIZATION: LC16 Lemma 8 and Corollary 9

LC16's proof (p. 10): write `V = ŜÛ` (with `Ŝ ⊗ I_s`), `R = (2|G⟩⟨G| − I) ⊗ I`, `Ŵ = RV`, and
for a unit eigenvector `v` of `Ĥ` with eigenvalue `λ`, `x = |G_λ⟩ = g ⊗ v`.
* `⟨G|Ŵ|G⟩ = ⟨G|V|G⟩`, since `⟨G|R = ⟨G|` (`sig_refl_mul`).
* Sufficiency (`block_of_conditions`): `Ŵx = 2λx − Vx`, so `|G_λ^⊥⟩ = (λx − Vx)/√(1−λ²)`, Eq. (16);
  `V²x = x` from `⟨G|V²|G⟩ = I` (an inner product `1` between unit vectors); hence the four entries,
  including the two LC16 leaves to "a similar calculation" (QUB-2).
* Necessity (`sq_fixes_of_block`): `⟨x, Ŵ|G_λ^⊥⟩⟩ = (λ² − ⟨x, V²x⟩)/√(1−λ²)` (LC16's own
  computation) and `= −√(1−λ²)` give `⟨x, V²x⟩ = 1`, so `V²x = x`; for `λ = ±1`, `Vx = λx`
  directly (QUB-1). Then `⟨G|V²|G⟩ = I` on an eigenbasis of `Ĥ` (block `spectral`).
-/

namespace QCertBench.QUBITIZATION

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {a s : ℕ}

/-! ## Scalars -/

lemma rotBlock_00 (l : ℝ) : rotBlock l 0 0 = (l : ℂ) := rfl
lemma rotBlock_10 (l : ℝ) : rotBlock l 1 0 = ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) := rfl
lemma rotBlock_01 (l : ℝ) : rotBlock l 0 1 = -((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) := rfl
lemma rotBlock_11 (l : ℝ) : rotBlock l 1 1 = (l : ℂ) := rfl

lemma one_sub_sq_pos {l : ℝ} (hl : |l| < 1) : 0 < 1 - l ^ 2 := by
  have := sq_abs l
  have h0 := abs_nonneg l
  nlinarith

lemma sqrt_one_sub_sq_ne_zero {l : ℝ} (hl : |l| < 1) :
    ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.2 (one_sub_sq_pos hl)).ne'

lemma sqrt_one_sub_sq_mul_self {l : ℝ} (hl : |l| < 1) :
    ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) = 1 - (l : ℂ) * l := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_sub_sq_pos hl).le]
  push_cast
  ring

/-! ## Vectors of one block -/

lemma norm_tensor_one {g : State a} (hg : ‖g‖ = 1) {v : State s} (hv : ‖v‖ = 1) :
    ‖tensor g v‖ = 1 := by
  rw [norm_tensor, hg, hv, one_mul]

lemma act_one_apply {n : ℕ} (φ : State n) : act (1 : Op n) φ = φ := by
  rw [act_one]
  rfl

/-- The reflection fixes `g ⊗ v`. -/
lemma act_refl_tensor {g : State a} (hg : ‖g‖ = 1) (v : State s) :
    act (onAnc s (reflG g)) (tensor g v) = tensor g v := by
  have h := act_refl_act g 1 v
  rw [act_one_apply, sig_one hg, act_one_apply, two_smul, add_sub_cancel_right] at h
  exact h

/-- `⟨g ⊗ v, Rψ⟩ = ⟨g ⊗ v, ψ⟩` for the reflection `R`. -/
lemma inner_tensor_refl {g : State a} (hg : ‖g‖ = 1) (v : State s) (ψ : State (a + s)) :
    ⟪tensor g v, act (onAnc s (reflG g)) ψ⟫_ℂ = ⟪tensor g v, ψ⟫_ℂ := by
  rw [inner_tensor_mv, inner_tensor_mv, act_eq_mv, ← mv_mul, conjTranspose_ancIn_mul_refl hg]

/-- `⟨x, Vx⟩ = λ` for `x = g ⊗ v`, `⟨G|V|G⟩v = λv`. -/
lemma inner_tensor_act_eigen (g : State a) {V : Op (a + s)} {v : State s} (hv : ‖v‖ = 1)
    {l : ℝ} (hHv : act (sig g V) v = (l : ℂ) • v) :
    ⟪tensor g v, act V (tensor g v)⟫_ℂ = l := by
  rw [inner_tensor_act, hHv, inner_smul_right, inner_self_eq_one hv, mul_one]

/-- `Ŵx = 2λx − Vx` for `Ŵ = RV`. -/
lemma act_iter_tensor (g : State a) (V : Op (a + s)) {v : State s} {l : ℝ}
    (hHv : act (sig g V) v = (l : ℂ) • v) :
    act (onAnc s (reflG g) * V) (tensor g v) =
      (2 * (l : ℂ)) • tensor g v - act V (tensor g v) := by
  rw [AA.act_mul_apply, act_refl_act, hHv, tensor_smul_right, smul_smul]

/-- Eq. (16)'s form of `|G_λ^⊥⟩`: `(λx − Vx)/√(1−λ²)`. -/
lemma gPerp_eq (g : State a) (V : Op (a + s)) {v : State s} {l : ℝ}
    (hHv : act (sig g V) v = (l : ℂ) • v) :
    gPerp g (onAnc s (reflG g) * V) l v =
      ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ)⁻¹ • ((l : ℂ) • tensor g v - act V (tensor g v)) := by
  rw [gPerp, act_iter_tensor g V hHv]
  congr 1
  module

lemma inner_tensor_gPerp {g : State a} (hg : ‖g‖ = 1) (V : Op (a + s)) {v : State s}
    (hv : ‖v‖ = 1) {l : ℝ} (hHv : act (sig g V) v = (l : ℂ) • v) :
    ⟪tensor g v, gPerp g (onAnc s (reflG g) * V) l v⟫_ℂ = 0 := by
  rw [gPerp_eq g V hHv, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_self_eq_one (norm_tensor_one hg hv), inner_tensor_act_eigen g hv hHv, mul_one, sub_self,
    mul_zero]

/-! ## Sufficiency: the block under Eq. (17) -/

/-- **LC16 Lemma 8, sufficiency**, on one eigenvector `v` with `|λ| < 1`: under
`⟨G|V²|G⟩ = I`, the four entries of `Ŵ = RV` on `|G_λ⟩, |G_λ^⊥⟩` are those of Eq. (5). -/
theorem block_of_conditions {g : State a} (hg : ‖g‖ = 1) {V : Op (a + s)}
    (hV : V ∈ unitaryGroup (Qubits (a + s)) ℂ) (h2 : sig g (V * V) = 1) {l : ℝ} {v : State s}
    (hv : ‖v‖ = 1) (hHv : act (sig g V) v = (l : ℂ) • v) (hl : |l| < 1) :
    ‖gPerp g (onAnc s (reflG g) * V) l v‖ = 1 ∧
      ⟪tensor g v, gPerp g (onAnc s (reflG g) * V) l v⟫_ℂ = 0 ∧
      act (onAnc s (reflG g) * V) (tensor g v) =
        rotBlock l 0 0 • tensor g v + rotBlock l 1 0 • gPerp g (onAnc s (reflG g) * V) l v ∧
      act (onAnc s (reflG g) * V) (gPerp g (onAnc s (reflG g) * V) l v) =
        rotBlock l 0 1 • tensor g v + rotBlock l 1 1 • gPerp g (onAnc s (reflG g) * V) l v := by
  set x := tensor g v with hxdef
  set W := onAnc s (reflG g) * V with hWdef
  set c : ℂ := ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) with hcdef
  have hx : ‖x‖ = 1 := norm_tensor_one hg hv
  have hc0 : c ≠ 0 := sqrt_one_sub_sq_ne_zero hl
  have hcc : c * c = 1 - (l : ℂ) * l := sqrt_one_sub_sq_mul_self hl
  have hxVx : ⟪x, act V x⟫_ℂ = l := inner_tensor_act_eigen g hv hHv
  have hVx : ‖act V x‖ = 1 := by rw [AA.norm_act_unitary hV, hx]
  -- `V²x = x`, from `⟨G|V²|G⟩ = I`
  have hVVx : act V (act V x) = x := by
    have hVV : V * V ∈ unitaryGroup (Qubits (a + s)) ℂ := mul_mem hV hV
    have hin : ⟪x, act (V * V) x⟫_ℂ = 1 := by
      rw [hxdef, inner_tensor_act, h2, act_one_apply, inner_self_eq_one hv]
    have := eq_of_inner_eq_one hx (by rw [AA.norm_act_unitary hVV, hx]) hin
    rwa [AA.act_mul_apply] at this
  have hWx : act W x = (2 * (l : ℂ)) • x - act V x := act_iter_tensor g V hHv
  have hWVx : act W (act V x) = x := by
    rw [hWdef, AA.act_mul_apply, hVVx, act_refl_tensor hg]
  have hy : gPerp g W l v = c⁻¹ • ((l : ℂ) • x - act V x) := gPerp_eq g V hHv
  refine ⟨?_, inner_tensor_gPerp hg V hv hHv, ?_, ?_⟩
  · -- `‖λx − Vx‖² = 1 − λ²`
    have hn : ‖(l : ℂ) • x - act V x‖ ^ 2 = 1 - l ^ 2 := by
      rw [@norm_sub_sq ℂ, norm_smul, hx, hVx, inner_smul_left, hxVx, Complex.conj_ofReal,
        ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have hn' : ‖(l : ℂ) • x - act V x‖ = Real.sqrt (1 - l ^ 2) := by
      rw [← hn, Real.sqrt_sq (norm_nonneg _)]
    rw [hy, norm_smul, hn', norm_inv, hcdef, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀]
    exact (Real.sqrt_pos.2 (one_sub_sq_pos hl)).ne'
  · rw [rotBlock_00, rotBlock_10, ← hcdef, gPerp, ← hcdef, smul_smul, mul_inv_cancel₀ hc0,
      one_smul, add_sub_cancel]
  · rw [rotBlock_01, rotBlock_11, ← hcdef, hy, map_smul, map_sub, map_smul, hWx, hWVx]
    have key : -c = c⁻¹ * ((l : ℂ) * l - 1) := by
      rw [show (l : ℂ) * l - 1 = -(c * c) by rw [hcc]; ring, mul_neg, ← mul_assoc,
        inv_mul_cancel₀ hc0, one_mul]
    rw [key]
    module

/-! ## Necessity: `V²` fixes `|G_λ⟩` -/

/-- **LC16 Lemma 8, necessity**, on one eigenvector `v`: if `⟨G|V|G⟩v = λv` and, when `|λ| < 1`,
`Ŵ = RV` has the second column of Eq. (5), then `V²|G_λ⟩ = |G_λ⟩`. -/
theorem sq_fixes_of_block {g : State a} (hg : ‖g‖ = 1) {V : Op (a + s)}
    (hV : V ∈ unitaryGroup (Qubits (a + s)) ℂ) {l : ℝ} {v : State s} (hv : ‖v‖ = 1)
    (hHv : act (sig g V) v = (l : ℂ) • v)
    (hblock : |l| < 1 →
      act (onAnc s (reflG g) * V) (gPerp g (onAnc s (reflG g) * V) l v) =
        rotBlock l 0 1 • tensor g v + rotBlock l 1 1 • gPerp g (onAnc s (reflG g) * V) l v) :
    act V (act V (tensor g v)) = tensor g v := by
  set x := tensor g v with hxdef
  have hx : ‖x‖ = 1 := norm_tensor_one hg hv
  have hxVx : ⟪x, act V x⟫_ℂ = l := inner_tensor_act_eigen g hv hHv
  have hVx : ‖act V x‖ = 1 := by rw [AA.norm_act_unitary hV, hx]
  have hVVn : ‖act V (act V x)‖ = 1 := by rw [AA.norm_act_unitary hV, hVx]
  by_cases hl : |l| < 1
  · set c : ℂ := ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) with hcdef
    have hc0 : c ≠ 0 := sqrt_one_sub_sq_ne_zero hl
    have hcc : c * c = 1 - (l : ℂ) * l := sqrt_one_sub_sq_mul_self hl
    have hy := gPerp_eq g V hHv
    have hxy := inner_tensor_gPerp hg V hv hHv
    have h1 := congrArg (fun φ => ⟪x, φ⟫_ℂ) (hblock hl)
    rw [inner_add_right, inner_smul_right, inner_smul_right, hxy, inner_self_eq_one hx, mul_zero,
      add_zero, mul_one, rotBlock_01, ← hcdef] at h1
    rw [AA.act_mul_apply, inner_tensor_refl hg, hy, map_smul, inner_smul_right, map_sub, map_smul,
      inner_sub_right, inner_smul_right, hxVx] at h1
    -- `c⁻¹(λ² − ⟨x, V²x⟩) = −c`
    have ht : ⟪x, act V (act V x)⟫_ℂ = 1 := by
      have h3 : (l : ℂ) * l - ⟪x, act V (act V x)⟫_ℂ = -(c * c) := by
        have := congrArg (fun z => c * z) h1
        rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at this
        rw [this]
        ring
      rw [hcc] at h3
      linear_combination -h3
    exact eq_of_inner_eq_one hx hVVn ht
  · have hl1 : 1 ≤ |l| := not_lt.1 hl
    have hVxl : act V x = (l : ℂ) • x := eq_smul_of_inner hx hVx hxVx hl1
    have hll : (l : ℂ) * l = 1 := by
      have h := congrArg norm hVxl
      rw [hVx, norm_smul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
      have : l * l = 1 := by
        have h' : |l| * |l| = 1 := by rw [← h]; ring
        rwa [abs_mul_abs_self] at h'
      exact_mod_cast this
    rw [hVxl, map_smul, hVxl, smul_smul, hll, one_smul]

/-! ## Lemma 8 and Corollary 9 -/

/-- **LC16 Lemma 8.** -/
theorem lemma8_proof : Lemma8 := by
  intro a s H g U S hg hU hS hH _hUH
  set V := onAnc s S * U with hVdef
  have hVu : V ∈ unitaryGroup (Qubits (a + s)) ℂ := mul_mem (embed_mem_unitaryGroup _ hS) hU
  have hW : iterate g S U = onAnc s (reflG g) * V := by rw [iterate, hVdef, Matrix.mul_assoc]
  rw [hW]
  constructor
  · rintro ⟨_, hsig, hblock⟩
    have h1 : sig g V = H := by rw [← sig_refl_mul hg V]; exact hsig
    refine ⟨h1, ?_⟩
    refine op_eq_of_eigen hH fun l v hv hHv => ?_
    rw [← h1] at hHv
    rw [act_sig, AA.act_mul_apply,
      sq_fixes_of_block hg hVu hv hHv fun hl => (hblock l v hv (h1 ▸ hHv) hl).2.2.2,
      mv_ancIn_conjTranspose_tensor_self hg, act_one_apply]
  · rintro ⟨h1, h2⟩
    refine ⟨mul_mem (onAnc_reflG_mem hg) hVu, by rw [sig_refl_mul hg, h1], ?_⟩
    intro l v hv hHv hl
    rw [← h1] at hHv
    exact block_of_conditions hg hVu h2 hv hHv hl

/-- **LC16 Corollary 9**: Lemma 8 with `Ŝ = I`. -/
theorem corollary9_proof : Corollary9 := by
  intro a s H g U hg hU hUU hH hUH
  have h := (lemma8_proof a s H g U 1 hg hU (one_mem _) hH hUH).2
    ⟨by rw [onAnc_one, Matrix.one_mul, hUH], by rw [onAnc_one, Matrix.one_mul, hUU, sig_one hg]⟩
  rwa [iterate, onAnc_one, Matrix.mul_one] at h

end

end QCertBench.QUBITIZATION
