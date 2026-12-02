import QCertBench.QMETRO.Basis
import QCertBench.QMETRO.Scalars

/-!
# QMETRO: the accept instance obeys detailed balance ((27)–(31))

* `accept_entry` (29): in the eigenbasis,
  `⟨ψ_i|A[|ψ_n⟩⟨ψ_m|]|ψ_j⟩ = δ_{E_n,E_m}δ_{E_i,E_j} ∑_a w_a f(E_n → E_i)⟨ψ_i|C_a|ψ_n⟩⟨ψ_m|C_a†|ψ_j⟩`.
* `acceptBalance`: (25) with the Gibbs weights. The weights match by the Metropolis identity, and the
  sums by reindexing `a ↦ a*` with `C_{a*} = C_a†`, `w_{a*} = w_a` ((30)–(31)).
-/

namespace QCertBench.QMETRO

open Matrix QCertBench.QDETBAL

noncomputable section

variable {X ι κ : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
lemma mem_energies (E : ι → ℝ) (i : ι) : E i ∈ energies E :=
  Finset.mem_image_of_mem E (Finset.mem_univ i)

omit [Fintype ι] [DecidableEq ι] in
/-- The product of the two energy indicators picks `e₁ = E_n`, `e₂ = E_i`. -/
lemma pick_two (E : ι → ℝ) (i j n m : ι) (e₁ e₂ : ℝ) (c x y : ℂ) :
    c * ((if E i = e₂ ∧ E n = e₁ then x else 0) * (if E m = e₁ ∧ E j = e₂ then y else 0)) =
      if e₁ = E n then (if e₂ = E i then
        (if E n = E m ∧ E i = E j then c * (x * y) else 0) else 0) else 0 := by
  by_cases h1 : e₁ = E n
  · by_cases h2 : e₂ = E i
    · subst h1 h2
      by_cases h3 : E n = E m ∧ E i = E j
      · simp [h3.1, h3.2]
      · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h3]
        by_cases h4 : E m = E n ∧ E j = E i
        · exact absurd ⟨h4.1.symm, h4.2.symm⟩ h3
        · simp [h4]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h : E i = e₂ ∧ E n = e₁ => h2 h.1.symm), zero_mul,
        mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h : E i = e₂ ∧ E n = e₁ => h1 h.2.symm), zero_mul, mul_zero]

/-- **(29)**: the matrix elements of the accept instance in the eigenbasis. -/
lemma accept_entry (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ) (β : ℝ)
    (C : κ → Matrix X X ℂ) (w : κ → ℝ) (i j n m : ι) :
    braket (ψ i) (acceptMap β ψ E C w (outer (ψ n) (ψ m))) (ψ j) =
      if E n = E m ∧ E i = E j then
        ∑ a, ((w a * accProb β (E n) (E i) : ℝ) : ℂ) *
          (braket (ψ i) (C a) (ψ n) * braket (ψ m) (C a)ᴴ (ψ j))
      else 0 := by
  unfold acceptMap
  simp_rw [braket_sum_apply, braket_smul_apply, braket_sandwich_outer, braket_proj_proj, pick_two]
  by_cases h : E n = E m ∧ E i = E j
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single_of_mem (E n) (mem_energies E n) (fun e _ he => by simp [he]),
      Finset.sum_eq_single_of_mem (E i) (mem_energies E i) (fun e _ he => by simp [he])]
    simp [h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e₁ _ =>
      Finset.sum_eq_zero fun e₂ _ => ?_
    simp [h]

omit [DecidableEq ι] in
/-- `(E_n = E_m) → p_n = p_m`. -/
lemma gibbsWeight_congr (β : ℝ) (E : ι → ℝ) {n m : ι} (h : E n = E m) :
    gibbsWeight β E n = gibbsWeight β E m := by
  simp [gibbsWeight, h]

omit [DecidableEq ι] in
lemma gibbsWeight_nonneg (β : ℝ) (E : ι → ℝ) (i : ι) : 0 ≤ gibbsWeight β E i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

omit [DecidableEq ι] in
/-- The Metropolis identity with the Gibbs weights: `p_n f(E_n → E_i) = p_i f(E_i → E_n)`. -/
lemma gibbs_metropolis (β : ℝ) (E : ι → ℝ) (n i : ι) :
    gibbsWeight β E n * accProb β (E n) (E i) = gibbsWeight β E i * accProb β (E i) (E n) := by
  unfold gibbsWeight
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, metropolisIdentity β (E n) (E i)]

theorem acceptBalance : AcceptBalance := by
  intro X ι κ _ _ _ _ ψ E β C w inv hmoves
  classical
  obtain ⟨-, -, -, hinv, hC, hw⟩ := hmoves
  intro i j n m
  rw [accept_entry, accept_entry]
  by_cases h : E n = E m ∧ E i = E j
  · have h' : E j = E i ∧ E m = E n := ⟨h.2.symm, h.1.symm⟩
    rw [ite_eq_left h, ite_eq_left h', h'.1, h'.2, ← gibbsWeight_congr β E h.1, ← gibbsWeight_congr β E h.2,
      Real.sqrt_mul_self (gibbsWeight_nonneg β E n), Real.sqrt_mul_self (gibbsWeight_nonneg β E i)]
    -- reindex the right sum by `a ↦ a*`
    have hre : ∑ a, ((w a * accProb β (E i) (E n) : ℝ) : ℂ) *
        (braket (ψ m) (C a) (ψ j) * braket (ψ i) (C a)ᴴ (ψ n)) =
        ∑ a, ((w a * accProb β (E i) (E n) : ℝ) : ℂ) *
          (braket (ψ i) (C a) (ψ n) * braket (ψ m) (C a)ᴴ (ψ j)) := by
      refine Fintype.sum_equiv (Function.Involutive.toPerm inv (show Function.Involutive inv from hinv)) _ _ (fun a => ?_)
      simp only [Function.Involutive.coe_toPerm, hC, hw, conjTranspose_conjTranspose]
      ring
    rw [hre]
    simp_rw [Complex.ofReal_mul]
    have hsum : ∀ c : ℝ, ∑ a, ((w a : ℂ) * (c : ℂ)) *
        (braket (ψ i) (C a) (ψ n) * braket (ψ m) (C a)ᴴ (ψ j)) =
        (c : ℂ) * ∑ a, (w a : ℂ) * (braket (ψ i) (C a) (ψ n) * braket (ψ m) (C a)ᴴ (ψ j)) := by
      intro c
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsum, hsum, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      gibbs_metropolis]
  · have h' : ¬ (E j = E i ∧ E m = E n) := fun hh => h ⟨hh.2.symm, hh.1.symm⟩
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

end

end QCertBench.QMETRO
