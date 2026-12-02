import QCertBench.QSVTGIBBS.Spectral
import QCertBench.QSVTGIBBS.Regs

/-!
# QSVTGIBBS: the exact core (claim `Core`)

In an eigenbasis of `H`, `M = e^{−β(H+I)/2}` is `S(e^{−(β/2)(E+1)})`, a Hermitian matrix with
`M M* = M² = e^{−β(H+I)}`. With `ψ = (M ⊗ I)Φ`, `Tr_B |ψ⟩⟨ψ| = M M*/n = e^{−β(H+I)}/n` and
`‖ψ‖² = Tr(M M*)/n = 𝒵/n`. Normalized, `Tr_B = e^{−β(H+I)}/𝒵 = e^{−βH}/Tr e^{−βH}`, since
`e^{−β(H+I)} = e^{−β} e^{−βH}`.
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {s : ℕ} {H : Op s} {u : OrthonormalBasis (Qubits s) ℂ (State s)} {E : Qubits s → ℝ}

lemma gibbsMap_eq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    gibbsMap H β = fn u fun a => ((Real.exp (-(β / 2) * (E a + 1)) : ℝ) : ℂ) := by
  rw [gibbsMap, exp_shift_eq_fn hE]
  congr 1
  funext a
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

lemma shiftedBoltz_eq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    shiftedBoltz H β = fn u fun a => ((Real.exp (-β * (E a + 1)) : ℝ) : ℂ) := by
  rw [shiftedBoltz, exp_shift_eq_fn hE]
  congr 1
  funext a
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

lemma boltz_eq_fn (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    PWGIBBS.boltz H β = fn u fun a => ((Real.exp (-β * E a) : ℝ) : ℂ) := by
  have hd : (diagonal fun a => Complex.exp (-(β : ℂ) * (E a : ℂ))) =
      diagonal fun a => ((Real.exp (-β * E a) : ℝ) : ℂ) := by
    congr 1
    funext a
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [PWGIBBS.boltz, PWGIBBS.exp_smul_conj hE, hd]
  rfl

lemma gibbsMap_conjTranspose (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    (gibbsMap H β)ᴴ = gibbsMap H β := by
  rw [gibbsMap_eq hE, fn_conjTranspose]
  congr 1
  funext a
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

lemma gibbsMap_mul_self (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    gibbsMap H β * gibbsMap H β = shiftedBoltz H β := by
  rw [gibbsMap_eq hE, fn_mul, shiftedBoltz_eq hE]
  congr 1
  funext a
  rw [Pi.mul_apply, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

lemma partZ_eq_sum (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    partZ H β = ∑ a, Real.exp (-β * (E a + 1)) := by
  rw [partZ, shiftedBoltz_eq hE, trace_fn, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma partZ_pos' (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) : 0 < partZ H β := by
  rw [partZ_eq_sum hE]
  exact Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty

lemma partZPW_eq_sum (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    PWGIBBS.partZ H β = ∑ a, Real.exp (-β * E a) := by
  rw [PWGIBBS.partZ, boltz_eq_fn hE, trace_fn, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma partZ_partZPW (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    partZ H β = Real.exp (-β) * PWGIBBS.partZ H β := by
  rw [partZ_eq_sum hE, partZPW_eq_sum hE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

lemma shiftedBoltz_boltz (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    shiftedBoltz H β = ((Real.exp (-β) : ℝ) : ℂ) • PWGIBBS.boltz H β := by
  rw [shiftedBoltz_eq hE, boltz_eq_fn hE, ← fn_smul]
  congr 1
  funext a
  rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- `Tr(X X*) = ∑_{x,y} |X_{xy}|²`. -/
lemma re_trace_mul_conjTranspose (X : Op s) :
    (trace (X * Xᴴ)).re = ∑ x : Qubits s, ∑ y : Qubits s, ‖X x y‖ ^ 2 := by
  rw [trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  norm_cast

lemma ketbra_smul {N : ℕ} (c : ℂ) (ψ : State N) :
    ketbra (c • ψ) = (c * star c) • ketbra ψ := by
  ext x y
  rw [ketbra_apply, Matrix.smul_apply, ketbra_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, star_mul']
  ring

lemma trB_smul {m n : ℕ} (c : ℂ) (ρ : Op (m + n)) : trB (c • ρ) = c • trB ρ := by
  ext x x'
  simp [trB, Finset.mul_sum]

/-- **The claim `Core`.** -/
theorem core : Core := by
  intro s H hH β
  obtain ⟨u, E, hE⟩ := exists_eigen hH
  have hM : gibbsMap H β * (gibbsMap H β)ᴴ = shiftedBoltz H β := by
    rw [gibbsMap_conjTranspose hE, gibbsMap_mul_self hE]
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have hnorm : ‖ideal H β‖ ^ 2 = partZ H β / 2 ^ s := by
    rw [ideal, norm_sq_kron_bell, ← re_trace_mul_conjTranspose, hM, ← partZ, div_eq_inv_mul]
  have htr : trB (ketbra (ideal H β)) = ((((2 : ℝ) ^ s)⁻¹ : ℝ) : ℂ) • shiftedBoltz H β := by
    rw [ideal, trB_kron_bell, hM]
  refine ⟨hnorm, ?_, ?_⟩
  · rw [htr]
    push_cast
    rfl
  · have hZ := partZ_pos' hE β
    have hpw : 0 < PWGIBBS.partZ H β := by
      rw [partZPW_eq_sum hE]
      exact Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
    have hn : ‖ideal H β‖ ≠ 0 := by
      intro h0
      rw [h0] at hnorm
      have : partZ H β / 2 ^ s = 0 := by rw [← hnorm]; ring
      rw [div_eq_zero_iff] at this
      rcases this with h | h <;> linarith
    unfold DENSITY.IsPurification normalize
    rw [ketbra_smul, trB_smul, htr, smul_smul, shiftedBoltz_boltz hE, smul_smul, PWGIBBS.gibbs]
    congr 1
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [show ((‖ideal H β‖ : ℂ))⁻¹ * ((‖ideal H β‖ : ℂ))⁻¹ = (((‖ideal H β‖ ^ 2)⁻¹ : ℝ) : ℂ) by
      push_cast; ring, hnorm, partZ_partZPW hE]
    push_cast
    field_simp

end

end QCertBench.QSVTGIBBS
