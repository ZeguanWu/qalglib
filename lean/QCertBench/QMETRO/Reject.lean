import QCertBench.QMETRO.Accept

/-!
# QMETRO: the first reject instance obeys detailed balance ((32)–(36) at `n = 0`)

* `rProj_zero`: `R⁰ = W†|0⟩⟨0|W = |v⟩⟨v|` with the real vector `v = (√(1−f), √f)`, so
  `g(l, r) = ⟨0|R⁰(r)R⁰(l)|0⟩` is symmetric in `l`, `r` (`gZero_symm`; (35) at `n = 0`).
* `dChain_conjTranspose`: `D = Π_E C†Π_l CΠ_E` is Hermitian.
* `reject_entry`: in the eigenbasis, a matrix element of `B₀` vanishes unless all four energies equal
  some `E`, and then it is `∑_a ∑_{l,r} w_a g_E(l, r)⟨ψ_i|C_a†Π_lC_a|ψ_n⟩⟨ψ_m|C_a†Π_rC_a|ψ_j⟩`.
* `rejectZeroBalance`: (25). The Gibbs factors agree because all energies are equal; swapping `l`
  and `r` with `g(l, r) = g(r, l)` gives (34) ((36) at `n = 0`).
-/

namespace QCertBench.QMETRO

open Matrix QCertBench.QDETBAL

noncomputable section

variable {X ι κ : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- `R⁰ = W†|0⟩⟨0|W = [[a², ab], [ab, b²]]` with `a = √(1−f)`, `b = √f`. -/
lemma rProj_zero (f : ℝ) :
    rProj f 0 = !![((Real.sqrt (1 - f) : ℝ) : ℂ) * ((Real.sqrt (1 - f) : ℝ) : ℂ),
        ((Real.sqrt (1 - f) : ℝ) : ℂ) * ((Real.sqrt f : ℝ) : ℂ);
      ((Real.sqrt (1 - f) : ℝ) : ℂ) * ((Real.sqrt f : ℝ) : ℂ),
        ((Real.sqrt f : ℝ) : ℂ) * ((Real.sqrt f : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rProj, wGate, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.single_apply, Complex.conj_ofReal]
  all_goals ring

/-- `g_E(l, r) = g_E(r, l)` ((35) at `n = 0`). -/
lemma gZero_symm (β e l r : ℝ) : gZero β e l r = gZero β e r l := by
  simp only [gZero, rProj_zero, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  ring

omit [DecidableEq ι] in
/-- `D = Π_E (C†Π_l C) Π_E`. -/
lemma dChain_eq (ψ : ι → EuclideanSpace ℂ X) (E : ι → ℝ) (e l : ℝ) (C : Matrix X X ℂ) :
    dChain ψ E e l C =
      energyProj ψ E e * (Cᴴ * energyProj ψ E l * C) * energyProj ψ E e := by
  simp only [dChain, Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- `D = Π_E C†Π_l CΠ_E` is Hermitian. -/
lemma dChain_conjTranspose (ψ : ι → EuclideanSpace ℂ X) (E : ι → ℝ) (e l : ℝ)
    (C : Matrix X X ℂ) : (dChain ψ E e l C)ᴴ = dChain ψ E e l C := by
  simp only [dChain, conjTranspose_mul, energyProj_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- The product of the two energy indicators of `B₀`. -/
lemma pick_one (E : ι → ℝ) (i j n m : ι) (e : ℝ) (c x y : ℂ) :
    c * ((if E i = e ∧ E n = e then x else 0) * (if E m = e ∧ E j = e then y else 0)) =
      if e = E i then (if E i = E n ∧ E n = E m ∧ E m = E j then c * (x * y) else 0) else 0 := by
  by_cases h1 : e = E i
  · subst h1
    by_cases h : E i = E n ∧ E n = E m ∧ E m = E j
    · rw [ite_eq_left rfl, ite_eq_left h, ite_eq_left ⟨rfl, h.1.symm⟩, ite_eq_left ⟨by rw [← h.2.1, ← h.1],
        by rw [← h.2.2, ← h.2.1, ← h.1]⟩]
    · rw [ite_eq_left rfl, ite_eq_right h]
      by_cases h2 : E i = E i ∧ E n = E i
      · by_cases h3 : E m = E i ∧ E j = E i
        · exact absurd ⟨h2.2.symm, by rw [h2.2, h3.1], by rw [h3.1, h3.2]⟩ h
        · rw [ite_eq_right h3, mul_zero, mul_zero]
      · rw [ite_eq_right h2, zero_mul, mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h : E i = e ∧ E n = e => h1 h.1.symm), zero_mul, mul_zero]

/-- The matrix elements of the first reject instance in the eigenbasis. -/
lemma reject_entry (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ) (β : ℝ)
    (C : κ → Matrix X X ℂ) (w : κ → ℝ) (i j n m : ι) :
    braket (ψ i) (rejectZeroMap β ψ E C w (outer (ψ n) (ψ m))) (ψ j) =
      if E i = E n ∧ E n = E m ∧ E m = E j then
        ∑ a, ∑ l ∈ energies E, ∑ r ∈ energies E, ((w a : ℂ) * gZero β (E i) l r) *
          (braket (ψ i) ((C a)ᴴ * energyProj ψ E l * C a) (ψ n) *
            braket (ψ m) ((C a)ᴴ * energyProj ψ E r * C a) (ψ j))
      else 0 := by
  unfold rejectZeroMap
  simp_rw [braket_sum_apply, braket_smul_apply, braket_sandwich_outer, dChain_conjTranspose,
    dChain_eq, braket_proj_proj, pick_one]
  by_cases h : E i = E n ∧ E n = E m ∧ E m = E j
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single_of_mem (E i) (mem_energies E i) (fun e _ he =>
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => by simp [he])]
    simp [h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ =>
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => ?_
    simp [h]

theorem rejectZeroBalance : RejectZeroBalance := by
  intro X ι κ _ _ _ _ ψ E β C w inv _
  classical
  intro i j n m
  rw [reject_entry, reject_entry]
  by_cases h : E i = E n ∧ E n = E m ∧ E m = E j
  · have h' : E m = E j ∧ E j = E i ∧ E i = E n :=
      ⟨h.2.2, by rw [← h.2.2, ← h.2.1, ← h.1], h.1⟩
    rw [ite_eq_left h, ite_eq_left h']
    have hn : gibbsWeight β E n = gibbsWeight β E i := gibbsWeight_congr β E h.1.symm
    have hm : gibbsWeight β E m = gibbsWeight β E i :=
      gibbsWeight_congr β E (by rw [← h.2.1, ← h.1])
    have hj : gibbsWeight β E j = gibbsWeight β E i :=
      gibbsWeight_congr β E (by rw [← h.2.2, ← h.2.1, ← h.1])
    rw [hn, hm, hj, Real.sqrt_mul_self (gibbsWeight_nonneg β E i),
      show E m = E i by rw [← h.2.1, ← h.1]]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    rw [gZero_symm β (E i) r l]
    ring
  · have h' : ¬ (E m = E j ∧ E j = E i ∧ E i = E n) := fun hh =>
      h ⟨hh.2.2, hh.2.2.symm.trans (hh.2.1.symm.trans hh.1.symm), hh.1⟩
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

end

end QCertBench.QMETRO
