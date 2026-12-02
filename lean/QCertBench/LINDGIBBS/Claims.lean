import QCertBench.LINDGIBBS.QFTLink

/-!
# LINDGIBBS: the Lindbladian (3.1) and the unitarity of `U`

* `lindbladian`: (3.1) is Definition I.2's purely irreversible Lindbladian of the operators
  `√γ(ω̄) Â_f^a(ω̄)`, since `(√γ)² = γ` for `γ ≥ 0` and `√γ` is real.
* `unitary`: every instruction is unitary (`Prep_f` and `V_jump` by their contracts, the controlled
  evolutions for Hermitian `H`, `QFT_N = F_N†`, `W` for `0 ≤ γ ≤ 1`), so is any run of them.
-/

namespace QCertBench.LINDGIBBS

open Matrix

noncomputable section

/-- **(3.1) is the Lindbladian `U` block-encodes.** -/
theorem lindbladian : Lindbladian := by
  intro N J X _ _ _ t₀ f γ H A hγ ρ
  unfold lindblad31 lindblad
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  have hs : ((Real.sqrt (γ k) : ℝ) : ℂ) * ((Real.sqrt (γ k) : ℝ) : ℂ) = ((γ k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hγ k)]
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    mul_smul_comm, smul_smul, hs]
  module

section Unitary

variable {N : ℕ} [NeZero N] {B J X : Type} [Fintype B] [DecidableEq B] [Fintype J]
  [DecidableEq J] [Fintype X] [DecidableEq X]

omit [NeZero N] in
theorem sem_mem_unitaryGroup {t₀ : ℝ} (ht : t₀ ≠ 0) {H : Matrix X X ℂ} (hH : H.IsHermitian)
    {γ : Fin N → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P ∈ unitaryGroup (Fin N) ℂ) {V : Matrix ((B × J) × X) ((B × J) × X) ℂ}
    (hV : V ∈ unitaryGroup ((B × J) × X) ℂ) (g : Gate) :
    sem t₀ H γ P V g ∈ unitaryGroup (Reg N B J X) ℂ := by
  cases g with
  | prep => exact lift_mem_unitaryGroup _ hP
  | evolve plus => exact lift_mem_unitaryGroup _ (ctrlEvolve_mem_unitaryGroup N t₀ hH plus)
  | jump => exact lift_mem_unitaryGroup _ hV
  | qft => exact lift_mem_unitaryGroup _ (qftN_mem_unitaryGroup N t₀ ht)
  | filter => exact lift_mem_unitaryGroup _ (wGate_mem_unitaryGroup hγ)

omit [NeZero N] in
theorem run_mem_unitaryGroup {t₀ : ℝ} (ht : t₀ ≠ 0) {H : Matrix X X ℂ} (hH : H.IsHermitian)
    {γ : Fin N → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P ∈ unitaryGroup (Fin N) ℂ) {V : Matrix ((B × J) × X) ((B × J) × X) ℂ}
    (hV : V ∈ unitaryGroup ((B × J) × X) ℂ) :
    ∀ p : List Gate, run t₀ H γ P V p ∈ unitaryGroup (Reg N B J X) ℂ
  | [] => one_mem _
  | g :: p => mul_mem (run_mem_unitaryGroup ht hH hγ hP hV p)
      (sem_mem_unitaryGroup ht hH hγ hP hV g)

end Unitary

/-- **Lemma I.2: `U` is unitary.** -/
theorem unitary : Unitary := by
  intro N _ B J X _ _ _ _ _ _ _ _ t₀ f γ H A P V hS
  obtain ⟨ht, -, hγ, hH, ⟨hP, -⟩, hV, -⟩ := hS
  exact run_mem_unitaryGroup ht.ne' hH hγ hP hV circuit

end

end QCertBench.LINDGIBBS
