import QCertBench.PHASEREFL.Factors

/-!
# PHASEREFL: the phase operators are unitary

Not part of the statement: neither source states it (reading 11 in `items/PHASEREFL/ITEM.md`). It is
here for later items (`fpaa`, `aaexact`): `S_χ(φ)` and `S₀(ϕ)` are diagonal with entries of modulus 1,
and `Q(𝒜, χ, ϕ, φ)` is a product of unitaries, up to sign, when `𝒜` is unitary.
-/

namespace QCertBench.PHASEREFL

open QCertBench.CIRCUIT Matrix
open scoped ComplexConjugate

noncomputable section

lemma diagonal_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (h : ∀ x, d x * conj (d x) = 1) : diagonal d ∈ unitaryGroup ι ℂ := by
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply, RCLike.star_def]
  exact h x

lemma expI_mul_conj (x : ℝ) : expI x * conj (expI x) = 1 := by
  rw [conj_expI, expI_mul_expI_neg]

variable {n : ℕ}

theorem phaseChi_mem (χ : Qubits n → Fin 2) (φ : ℝ) :
    phaseChi χ φ ∈ unitaryGroup (Qubits n) ℂ :=
  diagonal_mem_unitaryGroup _ fun x => by
    split_ifs
    · exact expI_mul_conj φ
    · simp

theorem phaseZero_mem (n : ℕ) (φ₀ : ℝ) : phaseZero n φ₀ ∈ unitaryGroup (Qubits n) ℂ :=
  diagonal_mem_unitaryGroup _ fun x => by
    split_ifs
    · exact expI_mul_conj φ₀
    · simp

lemma neg_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M ∈ unitaryGroup ι ℂ) : -M ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul_neg]
  exact Matrix.mem_unitaryGroup_iff.mp hM

theorem genQ_mem {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (φ₀ φ : ℝ) : genQ U χ φ₀ φ ∈ unitaryGroup (Qubits n) ℂ := by
  have hUh : Uᴴ ∈ unitaryGroup (Qubits n) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  exact neg_mem_unitaryGroup (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ hU (phaseZero_mem n φ₀)) hUh) (phaseChi_mem χ φ))

end

end QCertBench.PHASEREFL
