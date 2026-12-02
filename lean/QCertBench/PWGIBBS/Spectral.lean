import QCertBench.PWGIBBS.Statement
import QCertBench.DENSITY.Basic
import QCertBench.DENSITY.Purify

/-!
# PWGIBBS: `e^{cH}` in the eigenbasis, `Z(β)`, `ρ(β)` and `U`

For an orthonormal eigenbasis `u` of `H` (`H|a⟩ = E_a|a⟩`), the matrix `V` with columns `u a` is
unitary and `H = V diag(E) V*`, so `e^{cH} = V diag(e^{cE}) V* = ∑_a e^{cE_a}|a⟩⟨a|`
(`exp_smul_conj`, `exp_smul_eq`; Mathlib's `Matrix.exp_conj` and `Matrix.exp_diagonal`). The claim
`Spectral` follows.
-/

namespace QCertBench.PWGIBBS

open QCertBench.CIRCUIT Matrix ComplexConjugate
open scoped InnerProductSpace

noncomputable section

variable {q : ℕ}

/-! ## Inner products on registers -/

lemma inner_eq_sum (v w : State q) : ⟪v, w⟫_ℂ = ∑ i, star (v i) * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

lemma inner_u (u : OrthonormalBasis (Qubits q) ℂ (State q)) (a b : Qubits q) :
    ⟪(u a : State q), u b⟫_ℂ = if a = b then 1 else 0 :=
  orthonormal_iff_ite.1 u.orthonormal a b

lemma norm_u (u : OrthonormalBasis (Qubits q) ℂ (State q)) (a : Qubits q) : ‖(u a : State q)‖ = 1 :=
  u.orthonormal.1 a

/-! ## The eigenbasis as a unitary matrix -/

/-- The matrix whose column `a` is the eigenvector `u a`. -/
def bmat (u : OrthonormalBasis (Qubits q) ℂ (State q)) : Op q :=
  Matrix.of fun i a => u a i

lemma star_bmat_mul (u : OrthonormalBasis (Qubits q) ℂ (State q)) : star (bmat u) * bmat u = 1 := by
  ext a b
  rw [mul_apply, one_apply, ← inner_u u a b, inner_eq_sum]
  simp [bmat, star_apply]

lemma bmat_mul_star (u : OrthonormalBasis (Qubits q) ℂ (State q)) : bmat u * star (bmat u) = 1 :=
  mem_unitaryGroup_iff.1 (mem_unitaryGroup_iff'.2 (star_bmat_mul u))

lemma bmat_inv (u : OrthonormalBasis (Qubits q) ℂ (State q)) : (bmat u)⁻¹ = star (bmat u) :=
  inv_eq_left_inv (star_bmat_mul u)

lemma bmat_mem (u : OrthonormalBasis (Qubits q) ℂ (State q)) : bmat u ∈ unitaryGroup (Qubits q) ℂ :=
  mem_unitaryGroup_iff'.2 (star_bmat_mul u)

variable {H : Op q} {u : OrthonormalBasis (Qubits q) ℂ (State q)} {E : Qubits q → ℝ}

lemma mul_bmat (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) :
    H * bmat u = bmat u * diagonal fun a => (E a : ℂ) := by
  ext i a
  have h := congrArg (fun v : State q => v i) (hE a)
  simp only [act_apply, PiLp.smul_apply, smul_eq_mul] at h
  rw [mul_diagonal, mul_apply]
  simp only [bmat, of_apply]
  rw [h, mul_comm]

lemma H_eq_conj (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) :
    H = bmat u * diagonal (fun a => (E a : ℂ)) * (bmat u)⁻¹ := by
  rw [← mul_bmat hE, mul_assoc, bmat_inv, bmat_mul_star, mul_one]

/-- `e^{cH} = V diag(e^{cE_a}) V*`. -/
lemma exp_smul_conj (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (c : ℂ) :
    NormedSpace.exp (c • H) =
      bmat u * diagonal (fun a => Complex.exp (c * E a)) * star (bmat u) := by
  have hU : IsUnit (bmat u) := ⟨⟨bmat u, star (bmat u), bmat_mul_star u, star_bmat_mul u⟩, rfl⟩
  have hH : c • H = bmat u * diagonal (c • fun a => (E a : ℂ)) * (bmat u)⁻¹ := by
    conv_lhs => rw [H_eq_conj hE]
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  have hd : NormedSpace.exp (c • fun a => (E a : ℂ)) = fun a => Complex.exp (c * E a) := by
    funext a
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    rfl
  rw [hH, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, hd, bmat_inv]

/-- `e^{cH} = ∑_a e^{cE_a} |a⟩⟨a|`. -/
lemma exp_smul_eq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (c : ℂ) :
    NormedSpace.exp (c • H) = ∑ a, Complex.exp (c * E a) • DENSITY.ketbra (u a : State q) := by
  rw [exp_smul_conj hE c]
  ext i j
  rw [mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_diagonal, star_apply, Matrix.smul_apply, DENSITY.ketbra_apply, smul_eq_mul]
  simp only [bmat, of_apply]
  ring

/-! ## `Z(β)` and `ρ(β)` -/

lemma cexp_neg (β e : ℝ) : Complex.exp (-(β : ℂ) * e) = ((Real.exp (-(β * e)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

lemma boltz_eq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    boltz H β = ∑ a, ((Real.exp (-(β * E a)) : ℝ) : ℂ) • DENSITY.ketbra (u a : State q) := by
  rw [boltz, exp_smul_eq hE]
  simp only [cexp_neg]

lemma boltz_conj (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    boltz H β =
      bmat u * diagonal (fun a => ((Real.exp (-(β * E a)) : ℝ) : ℂ)) * star (bmat u) := by
  rw [boltz, exp_smul_conj hE]
  simp only [cexp_neg]

lemma trace_ketbra_u (a : Qubits q) : trace (DENSITY.ketbra (u a : State q)) = 1 := by
  rw [DENSITY.trace_ketbra, norm_u]
  simp

lemma trace_boltz (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    trace (boltz H β) = ((∑ a, Real.exp (-(β * E a)) : ℝ) : ℂ) := by
  rw [boltz_eq hE, trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [trace_smul, trace_ketbra_u, smul_eq_mul, mul_one]

lemma partZ_eq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    partZ H β = ∑ a, Real.exp (-(β * E a)) := by
  rw [partZ, trace_boltz hE, Complex.ofReal_re]

lemma partZ_pos (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) : 0 < partZ H β := by
  rw [partZ_eq hE]
  exact Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty

lemma partZ_zero (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) : partZ H 0 = 2 ^ q := by
  rw [partZ_eq hE]
  simp [Finset.card_univ]

lemma gibbs_eq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    gibbs H β = ∑ a, ((Real.exp (-(β * E a)) / partZ H β : ℝ) : ℂ) •
      DENSITY.ketbra (u a : State q) := by
  rw [gibbs, boltz_eq hE, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

lemma isDensity_gibbs (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    DENSITY.IsDensity (gibbs H β) := by
  rw [gibbs_eq hE]
  refine DENSITY.isDensity_sum (fun a => div_nonneg (Real.exp_pos _).le (partZ_pos hE β).le) ?_
    fun a => DENSITY.isDensity_ketbra (norm_u u a)
  rw [← Finset.sum_div, ← partZ_eq hE, div_self (partZ_pos hE β).ne']

/-! ## `U = e^{−iHt}` -/

lemma diagonal_mem_unitary {d : Qubits q → ℂ} (hd : ∀ a, d a * conj (d a) = 1) :
    diagonal d ∈ unitaryGroup (Qubits q) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  conv_rhs => rw [← diagonal_one]
  congr 1
  funext a
  exact hd a

lemma evolU_conj (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (Emax : ℝ) :
    evolU H Emax = bmat u * diagonal (fun a =>
      Complex.exp (-(Complex.I * (tPW Emax : ℂ)) * E a)) * star (bmat u) := by
  rw [evolU, exp_smul_conj hE]

lemma evolU_mem (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (Emax : ℝ) :
    evolU H Emax ∈ unitaryGroup (Qubits q) ℂ := by
  rw [evolU_conj hE]
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (bmat_mem u) (diagonal_mem_unitary fun a => ?_))
    (mem_unitaryGroup_iff.2 (by rw [star_star]; exact star_bmat_mul u))
  rw [← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma act_ketbra (v w : State q) : act (DENSITY.ketbra v) w = ⟪v, w⟫_ℂ • v := by
  ext i
  rw [act_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DENSITY.ketbra_apply]
  ring

lemma act_sum_smul (c : Qubits q → ℂ) (M : Qubits q → Op q) (v : State q) :
    act (∑ b, c b • M b) v = ∑ b, c b • act (M b) v := by
  simp only [act, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply]

lemma act_sum_ketbra (c : Qubits q → ℂ) (a : Qubits q) :
    act (∑ b, c b • DENSITY.ketbra (u b : State q)) (u a) = c a • u a := by
  rw [act_sum_smul, Finset.sum_eq_single a]
  · rw [act_ketbra, inner_u, ite_eq_left rfl, one_smul]
  · intro b _ hb
    rw [act_ketbra, inner_u, ite_eq_right hb, zero_smul, smul_zero]
  · simp

lemma act_evolU (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (Emax : ℝ) (a : Qubits q) :
    act (evolU H Emax) (u a) =
      Complex.exp (-(Complex.I * ((tPW Emax * E a : ℝ) : ℂ))) • u a := by
  rw [evolU, exp_smul_eq hE, act_sum_ketbra]
  congr 1
  push_cast
  ring_nf

lemma exp_phaseOf {Emax e : ℝ} (_hEmax : Emax ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (phaseOf Emax e : ℂ)) =
      Complex.exp (-(Complex.I * ((tPW Emax * e : ℝ) : ℂ))) := by
  have h : 2 * Real.pi * Complex.I * (phaseOf Emax e : ℂ) =
      -(Complex.I * ((tPW Emax * e : ℝ) : ℂ)) + 2 * Real.pi * Complex.I := by
    simp only [phaseOf, tPW]
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma Emax_pos {Emax : ℝ} (hS : ∀ a : Qubits q, 0 < E a ∧ E a < Emax) : 0 < Emax :=
  (hS 0).1.trans (hS 0).2

lemma phaseOf_mem {Emax e : ℝ} (he : 0 < e) (he' : e < Emax) :
    0 ≤ phaseOf Emax e ∧ phaseOf Emax e < 1 := by
  have hE : 0 < Emax := he.trans he'
  unfold phaseOf
  constructor
  · rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  · have : 0 < e / (8 * Emax) := by positivity
    linarith

theorem spectral : Spectral := by
  intro q H u E Emax hS
  obtain ⟨hE, hEs⟩ := hS
  have hEmax := Emax_pos hEs
  refine ⟨fun β => boltz_eq hE β, fun β => ⟨?_, partZ_eq hE β, partZ_pos hE β⟩, partZ_zero hE,
    fun β => isDensity_gibbs hE β, evolU_mem hE Emax, fun a => ⟨act_evolU hE Emax a, ?_,
      phaseOf_mem (hEs a).1 (hEs a).2⟩⟩
  · rw [trace_boltz hE, partZ_eq hE]
  · rw [act_evolU hE Emax a, exp_phaseOf hEmax.ne']

end

end QCertBench.PWGIBBS
