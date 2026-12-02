import QCertBench.QSVTGIBBS.Statement
import QCertBench.PWGIBBS.Spectral

/-!
# QSVTGIBBS: functions of a Hermitian matrix

For a Hermitian `H` with an orthonormal eigenbasis `u` (`H|a⟩ = E_a|a⟩`), every function of `H` used here
is `S(g) = ∑_a g(a) |a⟩⟨a| = V diag(g) V*`:
* `H = S(E)`, `p(H) = S(p ∘ E)` for a polynomial `p`, `e^{c(H+I)} = S(e^{c(E+1)})`;
* `S(f) S(g) = S(fg)`, `Tr S(g) = ∑_a g(a)`, `S(g)* = S(ḡ)`;
* `‖S(g)‖ ≤ max_a |g(a)|`, and `|E_a| ≤ ‖H‖`.
The eigenbasis comes from Mathlib's spectral theorem; `V` and `e^{cH} = V diag(e^{cE}) V*` are item PWGIBBS's.
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT QCertBench.PWGIBBS
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {s : ℕ}

/-- An orthonormal eigenbasis of a Hermitian matrix (Mathlib's spectral theorem). -/
lemma exists_eigen {H : Op s} (hH : H.IsHermitian) :
    ∃ (u : OrthonormalBasis (Qubits s) ℂ (State s)) (E : Qubits s → ℝ),
      ∀ a, act H (u a) = (E a : ℂ) • u a := by
  refine ⟨hH.eigenvectorBasis, hH.eigenvalues, fun a => ?_⟩
  rw [act_eq]
  ext z
  have h := congrFun (hH.mulVec_eigenvectorBasis a) z
  simp only [PiLp.smul_apply, WithLp.ofLp_toLp] at h ⊢
  rw [h]
  simp [Complex.real_smul, RCLike.real_smul_eq_coe_mul]

variable {u : OrthonormalBasis (Qubits s) ℂ (State s)}

/-- `S(g) = V diag(g) V*`. -/
def fn (u : OrthonormalBasis (Qubits s) ℂ (State s)) (g : Qubits s → ℂ) : Op s :=
  bmat u * diagonal g * star (bmat u)

lemma fn_mul (f g : Qubits s → ℂ) : fn u f * fn u g = fn u (f * g) := by
  rw [fn, fn, fn]
  rw [show bmat u * diagonal f * star (bmat u) * (bmat u * diagonal g * star (bmat u)) =
      bmat u * diagonal f * (star (bmat u) * bmat u) * diagonal g * star (bmat u) by
    simp only [Matrix.mul_assoc]]
  rw [star_bmat_mul, Matrix.mul_one, Matrix.mul_assoc (bmat u), diagonal_mul_diagonal]
  rfl

lemma fn_one : fn u 1 = 1 := by
  rw [fn, show (1 : Qubits s → ℂ) = fun _ => 1 from rfl, diagonal_one, Matrix.mul_one,
    bmat_mul_star]

lemma fn_add (f g : Qubits s → ℂ) : fn u (f + g) = fn u f + fn u g := by
  rw [fn, fn, fn, show diagonal (f + g) = diagonal f + diagonal g from (diagonal_add f g).symm,
    Matrix.mul_add, Matrix.add_mul]

lemma fn_smul (c : ℂ) (g : Qubits s → ℂ) : fn u (c • g) = c • fn u g := by
  rw [fn, fn, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma fn_conjTranspose (g : Qubits s → ℂ) : (fn u g)ᴴ = fn u (star g) := by
  rw [fn, fn, conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (star (bmat u)),
    star_star, diagonal_conjTranspose, Matrix.mul_assoc, star_eq_conjTranspose]

lemma trace_fn (g : Qubits s → ℂ) : trace (fn u g) = ∑ a, g a := by
  rw [fn, trace_mul_cycle, star_bmat_mul, Matrix.one_mul, trace_diagonal]

variable {H : Op s} {E : Qubits s → ℝ}

lemma eq_fn (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) : H = fn u fun a => (E a : ℂ) := by
  rw [fn, ← bmat_inv]
  exact H_eq_conj hE

lemma pow_eq_fn (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (k : ℕ) :
    H ^ k = fn u fun a => (E a : ℂ) ^ k := by
  induction k with
  | zero => rw [pow_zero, ← fn_one]; rfl
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rw [eq_fn hE]
    rw [fn_mul]
    congr 1

/-- `p(H) = S(p ∘ E)`. -/
lemma aeval_eq_fn (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (p : Polynomial ℂ) :
    Polynomial.aeval H p = fn u fun a => p.eval (E a : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← fn_add]
    congr 1
    funext a
    simp
  | monomial k c =>
    rw [Polynomial.aeval_monomial, pow_eq_fn hE, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, ← fn_smul]
    congr 1
    funext a
    simp [Polynomial.eval_monomial]

/-- `e^{c(H + I)} = S(e^{c(E + 1)})`. -/
lemma exp_shift_eq_fn (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (c : ℂ) :
    NormedSpace.exp (c • (H + 1)) = fn u fun a => Complex.exp (c * ((E a + 1 : ℝ) : ℂ)) := by
  have hE' : ∀ a, act (H + 1) (u a) = ((E a + 1 : ℝ) : ℂ) • u a := by
    intro a
    rw [act_add, ContinuousLinearMap.add_apply, hE, act_one]
    push_cast
    rw [add_smul, one_smul]
    rfl
  rw [exp_smul_conj hE' c]
  rfl

/-! ## Norms -/

lemma norm_bmat_le : ‖bmat u‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (bmat u)
  rw [← star_eq_conjTranspose, star_bmat_mul] at h
  have h1 : ‖(1 : Op s)‖ ≤ 1 := by
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Op s)
    rw [conjTranspose_one, Matrix.one_mul] at h2
    have := norm_nonneg (1 : Op s)
    nlinarith
  have h0 := norm_nonneg (bmat u)
  nlinarith

/-- `‖S(g)‖ ≤ G` when every `|g(a)| ≤ G`. -/
lemma norm_fn_le (g : Qubits s → ℂ) {G : ℝ} (hG : 0 ≤ G) (hg : ∀ a, ‖g a‖ ≤ G) :
    ‖fn u g‖ ≤ G := by
  have hd : ‖(diagonal g : Op s)‖ ≤ G := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hG).2 hg
  have hs : ‖star (bmat u)‖ ≤ 1 := by
    rw [star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact norm_bmat_le
  calc ‖fn u g‖ ≤ ‖bmat u * diagonal g‖ * ‖star (bmat u)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖bmat u‖ * ‖(diagonal g : Op s)‖) * ‖star (bmat u)‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * G) * 1 := by gcongr; exact norm_bmat_le
    _ = G := by ring

/-- `‖Hv‖ ≤ ‖H‖ ‖v‖`. -/
lemma norm_act_le (M : Op s) (v : State s) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.cstar_norm_def]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits s) M).le_opNorm v

/-- `|E_a| ≤ ‖H‖`. -/
lemma abs_eigen_le (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (a : Qubits s) : |E a| ≤ ‖H‖ := by
  have h := norm_act_le H (u a)
  rw [hE, norm_smul, norm_u, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end

end QCertBench.QSVTGIBBS
