import QCertBench.QUBITIZATION.Lemma8

/-!
# QUBITIZATION: `Ŵ^N` and Chebyshev polynomials

LC16 p. 6: "Observe that `Ŵ^N` efficiently produces Chebyshev polynomials `T_N[Ĥ]`." From Eq. (6):
on each block, `Ŵ` is the rotation by `θ_λ = cos⁻¹ λ`, so `Ŵ^N` is the rotation by `Nθ_λ`, whose
top-left entry is `cos(Nθ_λ) = T_N(λ)` (block `cheb`: Mathlib's `Polynomial.Chebyshev.T_real_cos`).
For `λ = ±1`, where Eq. (6) is not defined, `Ŵ|G_λ⟩ = λ|G_λ⟩` (QUB-1, `iterate_fixed_of_abs_eq_one`)
and `T_N(±1) = (±1)^N`. Both agree with `T_N(Ĥ)` on every eigenvector of `Ĥ`, hence everywhere.
-/

namespace QCertBench.QUBITIZATION

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {a s : ℕ}

/-! ## Chebyshev polynomials (block `cheb`) -/

/-- `T_N(λ) = cos(N cos⁻¹ λ)` for `λ ∈ [−1, 1]`, from Mathlib's `T_real_cos`. -/
lemma T_eval_eq {l : ℝ} (h1 : -1 ≤ l) (h2 : l ≤ 1) (N : ℕ) :
    (Polynomial.Chebyshev.T ℂ N).eval (l : ℂ) = (Real.cos (N * Real.arccos l) : ℂ) := by
  have h := Polynomial.Chebyshev.T_real_cos (Real.arccos l) N
  rw [Real.cos_arccos h1 h2] at h
  rw [← Polynomial.Chebyshev.complex_ofReal_eval_T, h]
  push_cast
  ring_nf

/-- `p(Ĥ)|λ⟩ = p(λ)|λ⟩`: LC16's `f[Ĥ] = ∑_λ f(λ)|λ⟩⟨λ|` for a polynomial `f` is `aeval Ĥ f`. -/
lemma act_aeval_eigen {H : Op s} {v : State s} {l : ℂ} (hHv : act H v = l • v)
    (p : Polynomial ℂ) : act (Polynomial.aeval H p) v = p.eval l • v := by
  have hpow : ∀ n : ℕ, act (H ^ n) v = l ^ n • v := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, act_one_apply]
    | succ n ih => rw [pow_succ, AA.act_mul_apply, hHv, map_smul, ih, smul_smul, pow_succ, mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, act_add, _root_.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, act_smul, _root_.smul_apply, hpow, smul_smul]

/-! ## The eigenvalues `λ = ±1` (QUB-1) -/

/-- For an iterate, `|⟨G_λ|Ŵ|G_λ⟩| = |λ| ≤ 1`. -/
lemma abs_le_one_of_iterate {H : Op s} {g : State a} {W : Op (a + s)} (hg : ‖g‖ = 1)
    (hW : W ∈ unitaryGroup (Qubits (a + s)) ℂ) (hsig : sig g W = H) {l : ℝ} {v : State s}
    (hv : ‖v‖ = 1) (hHv : act H v = (l : ℂ) • v) : |l| ≤ 1 := by
  have h := norm_inner_act_le hW (norm_tensor_one hg hv)
  rw [inner_tensor_act_eigen g hv (hsig ▸ hHv), Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- **QUB-1**: for `λ = ±1` the block is one-dimensional, `Ŵ|G_λ⟩ = λ|G_λ⟩`. It needs only that
`Ŵ` is unitary and encodes `Ĥ`. -/
theorem iterate_fixed_of_abs_eq_one {H : Op s} {g : State a} {W : Op (a + s)} (hg : ‖g‖ = 1)
    (hW : W ∈ unitaryGroup (Qubits (a + s)) ℂ) (hsig : sig g W = H) {l : ℝ} {v : State s}
    (hv : ‖v‖ = 1) (hHv : act H v = (l : ℂ) • v) (hl : 1 ≤ |l|) :
    act W (tensor g v) = (l : ℂ) • tensor g v :=
  eq_smul_of_inner (norm_tensor_one hg hv)
    (by rw [AA.norm_act_unitary hW, norm_tensor_one hg hv])
    (inner_tensor_act_eigen g hv (hsig ▸ hHv)) hl

/-! ## The claim -/

lemma mv_sub {m n : Type*} [Fintype n] (B : Matrix m n ℂ) (x y : EuclideanSpace ℂ n) :
    mv B (x - y) = mv B x - mv B y := by
  simp only [mv, WithLp.ofLp_sub, mulVec_sub, WithLp.toLp_sub]

lemma mv_add {m n : Type*} [Fintype n] (B : Matrix m n ℂ) (x y : EuclideanSpace ℂ n) :
    mv B (x + y) = mv B x + mv B y := by
  simp only [mv, WithLp.ofLp_add, mulVec_add, WithLp.toLp_add]

/-- **LC16 p. 6, the Chebyshev consequence.** -/
theorem chebyshev_proof : Chebyshev := by
  intro a s H g W hg hH hW
  obtain ⟨hWu, hsig, hblock⟩ := hW
  have part1 : ∀ (l : ℝ) (v : State s), ‖v‖ = 1 → act H v = (l : ℂ) • v → |l| < 1 → ∀ N : ℕ,
      act (W ^ N) (tensor g v) =
          (Real.cos (N * Real.arccos l) : ℂ) • tensor g v +
            (Real.sin (N * Real.arccos l) : ℂ) • gPerp g W l v ∧
        act (W ^ N) (gPerp g W l v) =
          -(Real.sin (N * Real.arccos l) : ℂ) • tensor g v +
            (Real.cos (N * Real.arccos l) : ℂ) • gPerp g W l v := by
    intro l v hv hHv hl N
    obtain ⟨_, _, hc1, hc2⟩ := hblock l v hv hHv hl
    have hl1 := abs_lt.1 hl
    set θ := Real.arccos l with hθ
    set x := tensor g v
    set y := gPerp g W l v
    have hcos : (l : ℂ) = (Real.cos θ : ℂ) := by rw [hθ, Real.cos_arccos hl1.1.le hl1.2.le]
    have hsin : ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) = (Real.sin θ : ℂ) := by
      rw [hθ, Real.sin_arccos]
    rw [rotBlock_00, rotBlock_10, hcos, hsin] at hc1
    rw [rotBlock_01, rotBlock_11, hcos, hsin] at hc2
    induction N with
    | zero =>
      simp only [pow_zero, act_one_apply, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero,
        Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, neg_zero, zero_add,
        and_self]
    | succ N ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have e : ((N + 1 : ℕ) : ℝ) * θ = N * θ + θ := by push_cast; ring
      rw [pow_succ', AA.act_mul_apply, AA.act_mul_apply, ih1, ih2, e, Real.cos_add, Real.sin_add]
      simp only [map_add, map_smul, hc1, hc2]
      push_cast
      constructor <;> module
  refine ⟨part1, fun N => ?_⟩
  refine op_eq_of_eigen hH fun l v hv hHv => ?_
  have hle := abs_le_one_of_iterate hg hWu hsig hv hHv
  have hle' := abs_le.1 hle
  rw [act_aeval_eigen hHv, T_eval_eq hle'.1 hle'.2, act_sig]
  by_cases hl : |l| < 1
  · -- `⟨G| ⊗ I` kills `|G_λ^⊥⟩`
    have hperp : mv (ancIn s g)ᴴ (gPerp g W l v) = 0 := by
      rw [gPerp, mv_smul, mv_sub, mv_smul, ← act_sig, hsig, hHv,
        mv_ancIn_conjTranspose_tensor_self hg, sub_self, smul_zero]
    rw [(part1 l v hv hHv hl N).1, mv_add, mv_smul, mv_smul, hperp,
      mv_ancIn_conjTranspose_tensor_self hg, smul_zero, add_zero]
  · have hl1 : 1 ≤ |l| := not_lt.1 hl
    have hWx := iterate_fixed_of_abs_eq_one hg hWu hsig hv hHv hl1
    have hWN : ∀ n : ℕ, act (W ^ n) (tensor g v) = (l : ℂ) ^ n • tensor g v := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, one_smul, act_one_apply]
      | succ n ih => rw [pow_succ', AA.act_mul_apply, ih, map_smul, hWx, smul_smul, pow_succ]
    rw [hWN, mv_smul, mv_ancIn_conjTranspose_tensor_self hg]
    congr 1
    rcases (abs_eq zero_le_one).1 (le_antisymm hle hl1) with h | h
    · rw [h, Real.arccos_one, mul_zero, Real.cos_zero]
      simp
    · rw [h, Real.arccos_neg_one, Real.cos_nat_mul_pi]
      push_cast
      ring

end

end QCertBench.QUBITIZATION
