import QCertBench.JGADGET.Gadget
import QCertBench.JGADGET.Identities

/-!
# JGADGET: the branch maps and the realized maps of `𝔍(α)` and `𝓗`

Proof module.

* `runCmds_jPattern`, `runCmds_hPattern`: both patterns run `N_j E_ij M_i^β X_j^{s_i}` (item
  `PATTERN`'s implicit preparation of `j` for `𝔍(α)`; the written `N_j` for `𝓗`), with `β = -α` and
  `β = 0`.
* `branchMat_jPattern`, `branchMat_hPattern`: by `gadget_apply`, every branch map is `(1/√2) J(α)`,
  resp. `(1/√2) H`.
* `realize_of_branchMat`: a pattern with one measured qubit whose branch maps are all `(1/√2) L`
  realizes `ρ ↦ LρL†` (the two branches each contribute `½ LρL†`).
* `liftMat_mul`: `liftMat` turns products of `2 × 2` matrices into products between registers.
-/

namespace QCertBench.JGADGET

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH
  QCertBench.PATTERNSEM QCertBench.CPTP

noncomputable section

variable {Q : Type*} [DecidableEq Q] {i j : Q} (h : i ≠ j)

include h in
lemma pair_sdiff_left : ({i, j} : Finset Q) \ {i} = {j} := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, ha⟩
    · exact absurd rfl ha
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, h.symm⟩

include h in
lemma pair_sdiff_right : ({i, j} : Finset Q) \ {j} = {i} := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, ha⟩
    · rfl
    · exact absurd rfl ha
  · rintro rfl
    exact ⟨Or.inl rfl, h⟩

lemma implicitPrep_jPattern (α : ℝ) : (jPattern i j h α).implicitPrep = {j} := by
  have hp : preparedIn (jPattern i j h α).cmds = ∅ := by
    rw [preparedIn, show List.filterMap Cmd.prepOf (jPattern i j h α).cmds = [] from rfl,
      List.toFinset_nil]
  rw [Pattern.implicitPrep, hp, Finset.sdiff_empty]
  exact pair_sdiff_left h

lemma implicitPrep_hPattern : (hPattern i j h).implicitPrep = ∅ := by
  have hp : preparedIn (hPattern i j h).cmds = {j} := by
    rw [preparedIn, show List.filterMap Cmd.prepOf (hPattern i j h).cmds = [j] from rfl,
      List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
  rw [Pattern.implicitPrep, hp]
  show ({i, j} \ {i}) \ {j} = (∅ : Finset Q)
  rw [pair_sdiff_left h, Finset.sdiff_self]

/-- `𝔍(α)` runs `N_j E_ij M_i^{-α} X_j^{s_i}` (with `N_j` from the implicit preparation). -/
lemma runCmds_jPattern (α : ℝ) : runCmds (jPattern i j h α) = gadgetCmds h (-α) := by
  rw [runCmds, startCmds, implicitPrep_jPattern h α, Finset.toList_singleton]
  rfl

/-- `𝓗` runs `N_j E_ij M_i^0 X_j^{s_i}`. -/
lemma runCmds_hPattern : runCmds (hPattern i j h) = gadgetCmds h 0 := by
  rw [runCmds, startCmds, implicitPrep_hPattern h, Finset.toList_empty]
  rfl

/-- **The branch maps of `𝔍(α)`**: `(1/√2) J(α)`. -/
theorem branchMat_jPattern (α : ℝ) (s : Outcomes (jPattern i j h α)) :
    branchMat (jPattern i j h α) s = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • liftMat i j (jMat α) := by
  ext y x
  rw [branchMat, linMat, Matrix.of_apply, branchMap_apply_eq (runCmds_jPattern h α), gadget_apply h]
  rw [Matrix.smul_apply, liftMat, Matrix.of_apply, jMat, Matrix.smul_apply]
  generalize x ⟨i, _⟩ = x1
  generalize y ⟨j, _⟩ = y2
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := sqrt_two_inv_sq
  generalize ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = r at hr2 ⊢
  fin_cases x1 <;> fin_cases y2 <;> simp <;> ring_nf <;> (try rw [hr2])

/-- **The branch maps of `𝓗`**: `(1/√2) H`. -/
theorem branchMat_hPattern (s : Outcomes (hPattern i j h)) :
    branchMat (hPattern i j h) s = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • liftMat i j hadamardMat := by
  ext y x
  rw [branchMat, linMat, Matrix.of_apply, branchMap_apply_eq (runCmds_hPattern h), gadget_apply h]
  rw [Matrix.smul_apply, liftMat, Matrix.of_apply, hadamardMat]
  generalize x ⟨i, _⟩ = x1
  generalize y ⟨j, _⟩ = y2
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := sqrt_two_inv_sq
  generalize ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = r at hr2 ⊢
  fin_cases x1 <;> fin_cases y2 <;> simp <;> ring_nf <;> (try rw [hr2])

/-- Both patterns have one measured qubit, `i`. -/
lemma card_measured_jPattern (α : ℝ) :
    ((jPattern i j h α).V \ (jPattern i j h α).O).card = 1 := by
  show (({i, j} : Finset Q) \ {j}).card = 1
  rw [pair_sdiff_right h, Finset.card_singleton]

lemma card_measured_hPattern : ((hPattern i j h).V \ (hPattern i j h).O).card = 1 := by
  show (({i, j} : Finset Q) \ {j}).card = 1
  rw [pair_sdiff_right h, Finset.card_singleton]

/-- **All branch maps equal: strong determinism** (exact). -/
lemma stronglyDeterministic_of_branchMat {P : Pattern Q}
    (M : Matrix (VQubits {a // a ∈ P.O}) (VQubits {a // a ∈ P.I}) ℂ)
    (hB : ∀ s, branchMat P s = M) : StronglyDeterministic P :=
  fun s s' => linMat_injective ((hB s).trans (hB s').symm)

/-- **One measured qubit and both branch maps `(1/√2) L`: the pattern realizes `ρ ↦ LρL†`.** -/
lemma realize_of_branchMat {P : Pattern Q} (hcard : (P.V \ P.O).card = 1)
    (L : Matrix (VQubits {a // a ∈ P.O}) (VQubits {a // a ∈ P.I}) ℂ)
    (hB : ∀ s, branchMat P s = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • L)
    (ρ : Matrix (VQubits {a // a ∈ P.I}) (VQubits {a // a ∈ P.I}) ℂ) :
    realize P ρ = L * ρ * Lᴴ := by
  change ∑ s, branchMat P s * ρ * (branchMat P s)ᴴ = L * ρ * Lᴴ
  simp only [hB, Finset.sum_const, Finset.card_univ, card_outcomes, hcard, pow_one]
  have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [Complex.star_def, star_sqrt_two_inv, sqrt_two_inv_mul_self]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- `liftMat` of a product: `liftMat i j A * liftMat i i B = liftMat i j (A B)`. -/
lemma liftMat_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    liftMat i j A * liftMat i i B = liftMat i j (A * B) := by
  ext y x
  rw [Matrix.mul_apply, sum_labels_single (T := ({i} : Finset Q)) (i := i) (by simp) (by simp)]
  simp [liftMat, Matrix.mul_apply]

end

end QCertBench.JGADGET
