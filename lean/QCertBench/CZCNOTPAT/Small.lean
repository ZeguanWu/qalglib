import QCertBench.CZCNOTPAT.Tot
import QCertBench.CZCNOTPAT.Valid
import QCertBench.JGADGET.Identities

/-!
# CZCNOTPAT: `∧𝒵` and CNOT (proof)

The two patterns that are not one-qubit chains, by their branch maps in coordinates
(`branchMat_eq`): `∧𝒵` has one branch, `∧Z` itself (DKP07: "The case of `∧Z` is obvious"); CNOT's
four branches are `(−1)^{s_2 s_3} (1/2) ∧X`, by summing over the bit of qubit 3 (the bit of qubit 2 is
the input's).
-/

namespace QCertBench.CZCNOTPAT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM
  QCertBench.OPENGRAPH QCertBench.JGADGET

noncomputable section

/-- `r = 1/√2`. -/
local notation "r" => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma r_sq : r ^ 2 = 1 / 2 := sqrt_two_inv_sq

lemma star_r : star r = r := star_sqrt_two_inv

lemma pair_iff (z : ℕ → Fin 2) (x : VQubits {a // a ∈ ({1, 2} : Finset ℕ)}) :
    (fun a : {a // a ∈ ({1, 2} : Finset ℕ)} => z a.1) = x ↔
      z 1 = x ⟨1, by decide⟩ ∧ z 2 = x ⟨2, by decide⟩ := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext a
    obtain ⟨a, ha⟩ := a
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact h1
    · obtain rfl := Finset.mem_singleton.1 ha
      exact h2

lemma single_iff (i : ℕ) (z : ℕ → Fin 2) (x : VQubits {a // a ∈ ({i} : Finset ℕ)}) :
    (fun a : {a // a ∈ ({i} : Finset ℕ)} => z a.1) = x ↔
      z i = x ⟨i, Finset.mem_singleton_self i⟩ := by
  constructor
  · rintro rfl
    rfl
  · intro h
    funext a
    obtain ⟨a, ha⟩ := a
    obtain rfl := Finset.mem_singleton.1 ha
    exact h

/-! ## `∧𝒵` -/

theorem branchMat_cz (s : Outcomes czPattern) : branchMat czPattern s = ((1 : ℂ) * 1) • czMat := by
  ext y x
  rw [branchMat_eq _ czPattern_valid, one_mul, one_smul]
  have hprep : czPattern.implicitPrep = ∅ := by decide
  have hy : (fun a : {a // a ∈ ({1, 2} : Finset ℕ)} => ext y a.1) = y := by
    funext a
    exact ext_of_mem y a.2
  simp only [hprep, Finset.card_empty, pow_zero, one_mul, trun, tstep, tot_vket, hy, czMat,
    diagonal_apply]
  rw [ext_of_mem y (by decide), ext_of_mem y (by decide)]
  by_cases h : y = x
  · subst h
    simp
  · simp [h]

theorem cz : CZ := by
  refine ⟨czPattern_valid, fun ρ => realize_of_branches (P := czPattern) czMat 1 (fun _ => 1) (fun _ => by simp)
    ?_ branchMat_cz ρ⟩
  rw [card_outcomes]
  simp

/-! ## CNOT -/

/-- The phase of a branch of the CNOT pattern: `(−1)^{s_2 s_3}`. -/
def cnotPhase (s : Outcomes cnotPattern) : ℂ :=
  (-1 : ℂ) ^ ((outcomeMap cnotPattern s 2 : ℕ) * (outcomeMap cnotPattern s 3 : ℕ))

lemma norm_cnotPhase (s : Outcomes cnotPattern) : ‖cnotPhase s‖ = 1 := by
  simp [cnotPhase]

theorem branchMat_cnot (s : Outcomes cnotPattern) :
    branchMat cnotPattern s = (cnotPhase s * (2 * r ^ 4)) • cnotMat := by
  ext y x
  rw [branchMat_eq _ cnotPattern_valid]
  have hprep : cnotPattern.implicitPrep.card = 2 := by decide
  rw [hprep]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    trun, tstep, tot_vket, pair_iff, Function.update_apply,
    Signal.eval_out, Signal.eval_zero, planeAngle_zero_zero, star_ketPlane_XY, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, cnotMat, of_apply, cnotPhase]
  simp only [ext, Finset.mem_insert, Finset.mem_singleton]
  norm_num
  generalize outcomeMap cnotPattern s 2 = b2
  generalize outcomeMap cnotPattern s 3 = b3
  generalize y ⟨1, _⟩ = y1
  generalize y ⟨4, _⟩ = y4
  generalize x ⟨1, _⟩ = x1
  generalize x ⟨2, _⟩ = x2
  fin_cases b2 <;> fin_cases b3 <;> fin_cases y1 <;> fin_cases y4 <;> fin_cases x1 <;>
    fin_cases x2 <;> simp <;> ring

theorem cnot : CNOT := by
  refine ⟨cnotPattern_valid, fun ρ => realize_of_branches (P := cnotPattern) cnotMat (2 * r ^ 4) cnotPhase
    norm_cnotPhase ?_ branchMat_cnot ρ⟩
  rw [card_outcomes, star_mul', star_pow, star_r]
  have : (cnotPattern.V \ cnotPattern.O).card = 2 := by decide
  rw [this, show (2 : ℂ) * r ^ 4 * (star (2 : ℂ) * r ^ 4) = 4 * (r ^ 2) ^ 4 by
    rw [show star (2 : ℂ) = 2 from by simp]; ring, r_sq]
  norm_num

end

end QCertBench.CZCNOTPAT
