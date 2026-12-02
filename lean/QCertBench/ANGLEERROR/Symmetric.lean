import QCertBench.ANGLEERROR.Legs
import QCertBench.KITAEVMBQC.Ladder
import QCertBench.QSP.Spectral

/-!
# ANGLEERROR: the symmetric case, (S103)–(S105)

`U_ε` is unitary, so for one fixed step `(U_ε† U_g U_ε)^M = U_ε† U_g^M U_ε` and
`⟨ψ|(U_ε† U_g U_ε)^M|ψ⟩ = ⟨U_εψ|U_g^M|U_εψ⟩` (`symmetric_ops`). The Trotter step `U_g` is unitary, so it
has an orthonormal eigenbasis (item QSP's block `spectral`, `exists_phaseBasis`); in it the overlap is
`∑_j |⟨u_j|U_εψ⟩|² e^{−iMϑ_j}`, and the realized step `U_ε† U_g U_ε` has the eigenbasis `U_ε†|u_j⟩` with
the same eigenphases (`eigenphases`). The protocol gives `Ũ_ε = U_ε` (`protocol`).
-/

namespace QCertBench.ANGLEERROR

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
open QCertBench.KITAEVMBQC (trotterStep)
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## Unitarity -/

lemma rxMat_mem (θ : ℝ) : rxMat θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, rxMat_mul_conjTranspose]

lemma onWire_mem {n : ℕ} (j : Fin n) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) : onWire j A ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hA
  have h1 : op1 A ∈ unitaryGroup (Qubits 1) ℂ := op1_mem_unitaryGroup hA
  unfold onWire
  exact embed_mem_unitaryGroup (wire j) h1

/-- `U_ε` is unitary. -/
lemma uEps_mem (ε : Errs) : uEps ε ∈ unitaryGroup (Qubits 2) ℂ := by
  unfold uEps
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (onWire_mem _ (rzMat_mem _))
    (onWire_mem _ (ryMat_mem _))) (onWire_mem _ (rxMat_mem _))) (onWire_mem _ (rzMat_mem _)))
    (onWire_mem _ (ryMat_mem _))) (onWire_mem _ (rxMat_mem _))

lemma uEps_mul_conjTranspose (ε : Errs) : uEps ε * (uEps ε)ᴴ = 1 := by
  have h := uEps_mem ε
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at h
  exact h

lemma uEps_conjTranspose_mul (ε : Errs) : (uEps ε)ᴴ * uEps ε = 1 := by
  have h := uEps_mem ε
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
  exact h

/-- `Ũ_ε` is unitary. -/
lemma uTilde_mem (ε : Errs) : uTilde ε ∈ unitaryGroup (Qubits 2) ℂ := by
  unfold uTilde
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (onWire_mem _ (rzMat_mem _))
    (onWire_mem _ (ryMat_mem _))) (onWire_mem _ (rxMat_mem _))) (onWire_mem _ (rzMat_mem _)))
    (onWire_mem _ (ryMat_mem _))) (onWire_mem _ (rxMat_mem _))

lemma conjTranspose_mem {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    Uᴴ ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact hU

/-- The realized error-prone step `Ũ_ε† U_g U_ε` is unitary (item KITAEVMBQC's `trotterStep_mem`). -/
lemma errStep_mem (w μ t : ℝ) (M : ℕ) (ε : Errs) :
    errStep w μ t M ε ∈ unitaryGroup (Qubits 2) ℂ :=
  mul_mem (mul_mem (conjTranspose_mem (uTilde_mem ε)) (KITAEVMBQC.trotterStep_mem 2 w μ t M))
    (uEps_mem ε)

/-! ## Telescoping and the overlap -/

lemma act_mul_apply' {n : ℕ} (A B : Op n) (v : State n) : act (A * B) v = act A (act B v) := by
  rw [act_mul]
  rfl

lemma act_one_apply'' {n : ℕ} (v : State n) : act (1 : Op n) v = v := by
  rw [act_one]
  rfl

/-- `(U† V U)^M = U† V^M U` for a unitary `U`. -/
lemma conj_pow {n : ℕ} {U : Op n} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (V : Op n) (M : ℕ) :
    (Uᴴ * V * U) ^ M = Uᴴ * V ^ M * U := by
  induction M with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU']
  | succ M ih =>
    rw [pow_succ (Uᴴ * V * U), ih, pow_succ V]
    calc Uᴴ * V ^ M * U * (Uᴴ * V * U) = Uᴴ * V ^ M * (U * Uᴴ) * V * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * (V ^ M * V) * U := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- `⟨ψ|U† W U|ψ⟩ = ⟨Uψ|W|Uψ⟩`. -/
lemma inner_conj_op {n : ℕ} (U W : Op n) (ψ : State n) :
    ⟪ψ, act (Uᴴ * W * U) ψ⟫_ℂ = ⟪act U ψ, act W (act U ψ)⟫_ℂ := by
  rw [act_mul_apply', act_mul_apply', ← star_act, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- **(S103), with the perturbed input `U_ε|ψ⟩`** (MBS-7 (i)): in the symmetric case, the realized
step is `U_ε† U_g U_ε`, its `M`-th power is `U_ε† U_g^M U_ε`, and the overlap is `⟨U_εψ|U_g^M|U_εψ⟩`. -/
theorem symmetric_ops (w μ t : ℝ) (M : ℕ) (ε : Errs) (h : uTilde ε = uEps ε) :
    errStep w μ t M ε ^ M = (uEps ε)ᴴ * trotterStep 2 w μ t M ^ M * uEps ε ∧
      ∀ ψ : State 2, ⟪ψ, act (errStep w μ t M ε ^ M) ψ⟫_ℂ =
        ⟪act (uEps ε) ψ, act (trotterStep 2 w μ t M ^ M) (act (uEps ε) ψ)⟫_ℂ := by
  have hpow : errStep w μ t M ε ^ M = (uEps ε)ᴴ * trotterStep 2 w μ t M ^ M * uEps ε := by
    rw [errStep, h, conj_pow (uEps_mul_conjTranspose ε) (uEps_conjTranspose_mul ε)]
  exact ⟨hpow, fun ψ => by rw [hpow, inner_conj_op]⟩

/-- **The symmetric protocol gives (i)**. -/
theorem protocol : Protocol := by
  rintro ε ⟨h1, h2, h3⟩
  simp only [uTilde, uEps, h1, h2, h3]

/-! ## The eigenbasis (S104)–(S105) -/

/-- **Block `spectral`** for the Trotter step: `U_g` has an orthonormal eigenbasis with eigenvalues
`e^{−iϑ_j}` (item QSP's `spectral`, with `ϑ = −θ`). -/
theorem exists_phaseBasis (w μ t : ℝ) (M : ℕ) :
    ∃ (u : OrthonormalBasis (Qubits 2) ℂ (State 2)) (ϑ : Qubits 2 → ℝ),
      IsPhaseBasis (trotterStep 2 w μ t M) u ϑ := by
  obtain ⟨u, θ, hd⟩ := QSP.spectral 2 _ (KITAEVMBQC.trotterStep_mem 2 w μ t M)
  refine ⟨u, fun l => -θ l, fun j => ?_⟩
  rw [hd, QSP.act_sum_outer]
  simp only [OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  congr 1
  push_cast
  ring

/-- An eigenvector of `V` is an eigenvector of `V^M`. -/
lemma act_pow_eigen {n : ℕ} {V : Op n} {v : State n} {c : ℂ} (h : act V v = c • v) (M : ℕ) :
    act (V ^ M) v = c ^ M • v := by
  induction M with
  | zero => rw [pow_zero, pow_zero, one_smul, act_one]; rfl
  | succ M ih => rw [pow_succ V M, act_mul_apply', h, map_smul, ih, smul_smul, ← pow_succ']

/-- **(S104) in the eigenbasis of `V`**: `⟨x|V^M|x⟩ = ∑_j |⟨u_j|x⟩|² e^{−iMϑ_j}`. -/
lemma overlap_sum {V : Op 2} {u : OrthonormalBasis (Qubits 2) ℂ (State 2)} {ϑ : Qubits 2 → ℝ}
    (hV : IsPhaseBasis V u ϑ) (M : ℕ) (x : State 2) :
    ⟪x, act (V ^ M) x⟫_ℂ =
      ∑ j, ((‖⟪u j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-((((M : ℝ) * ϑ j : ℝ) : ℂ) * Complex.I)) := by
  have hx : act (V ^ M) x =
      ∑ j, ⟪u j, x⟫_ℂ • (Complex.exp (-((ϑ j : ℂ) * Complex.I)) ^ M • u j) := by
    conv_lhs => rw [← u.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, act_pow_eigen (hV j)]
  rw [hx, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hE : Complex.exp (-((ϑ j : ℂ) * Complex.I)) ^ M =
      Complex.exp (-((((M : ℝ) * ϑ j : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm x (u j), hE]
  calc ⟪u j, x⟫_ℂ * (Complex.exp (-((((M : ℝ) * ϑ j : ℝ) : ℂ) * Complex.I)) * conj ⟪u j, x⟫_ℂ)
      = (conj ⟪u j, x⟫_ℂ * ⟪u j, x⟫_ℂ) *
          Complex.exp (-((((M : ℝ) * ϑ j : ℝ) : ℂ) * Complex.I)) := by ring
    _ = ((‖⟪u j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-((((M : ℝ) * ϑ j : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.conj_mul']
      push_cast
      ring

/-- **(S105) with `U_ε`**: `⟨u_j|Uψ⟩ = ∑_{j'} ⟨u_j|U|u_{j'}⟩ ⟨u_{j'}|ψ⟩`. -/
lemma coeff_expand (u : OrthonormalBasis (Qubits 2) ℂ (State 2)) (U : Op 2) (ψ : State 2)
    (j : Qubits 2) :
    ⟪u j, act U ψ⟫_ℂ = ∑ j', ⟪u j, act U (u j')⟫_ℂ * ⟪u j', ψ⟫_ℂ := by
  conv_lhs => rw [← u.sum_repr' ψ]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

/-- **The claim `Eigenphases`**. -/
theorem eigenphases : Eigenphases := by
  intro w μ t M
  refine ⟨exists_phaseBasis w μ t M, fun u ϑ hV ε h => ⟨⟨?_, fun j => ?_⟩, fun ψ => ⟨?_, ?_⟩⟩⟩
  · -- `U_ε†|u_j⟩` is orthonormal
    rw [orthonormal_iff_ite]
    intro i j
    rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, star_act, ← act_mul_apply',
      uEps_mul_conjTranspose, act_one_apply'']
    exact orthonormal_iff_ite.1 u.orthonormal i j
  · -- the realized step keeps the eigenphases
    rw [errStep, h, act_mul_apply', act_mul_apply', ← act_mul_apply' (uEps ε),
      uEps_mul_conjTranspose, act_one_apply'', hV j, map_smul]
  · rw [(symmetric_ops w μ t M ε h).2 ψ, overlap_sum hV]
  · exact fun j => coeff_expand u (uEps ε) ψ j

end

end QCertBench.ANGLEERROR
