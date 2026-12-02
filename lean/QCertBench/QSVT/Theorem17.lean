import QCertBench.QSVT.Blocks

/-!
# QSVT: Theorem 17

GSLW Theorem 17, (32). On every `ψ_i`, `U_Φ` acts through a block as the matrix of (14), and Corollary 8's
`P` is its top-left entry. The projector on the left removes the other entry, and `Π` on the right
expands in the `ψ_i`. The blocks `H^R_i` are QSP at `x = 0` here (derivation D1): the print's `P(0) = 0`
for odd `n` and `P(0) = e^{−iφ₀}` for even `n` are not needed separately.
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace
open QCertBench.QSPREAL

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {U Pi Pit : E →L[ℂ] E} {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}

/-- `P` at a singular value is the top-left entry of the product (14). -/
theorem rp_at_sv (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {n : ℕ}
    {Φ : Fin n → ℝ} {P : Polynomial ℂ} (hA : Achieves Φ P) (i : ℕ) :
    rp (List.ofFn Φ) (ς i) 0 0 = polyFun P (ς i) := by
  rw [← reflProd_eq_rp]
  exact hA _ ⟨by linarith [h.nonneg i], sv_le_one hU hP hPt h i⟩

/-- `Π̃U_Φψ_i` for odd `n`. -/
theorem pit_Uphi_ψ (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {n : ℕ}
    {Φ : Fin n → ℝ} {P : Polynomial ℂ} (hA : Achieves Φ P) (hn : Odd n) {i : ℕ} (hi : i < d) :
    Pit (Uphi U Pi Pit Φ (ψ i)) = polyFun P (ς i) • (if i < dt then ψt i else 0) := by
  obtain ⟨b, bt', B⟩ := exists_block hU hP hPt h hi
  have hne : ¬ Even (List.ofFn Φ).length := by
    simpa using Nat.not_even_iff_odd.mpr hn
  obtain ⟨h1, -⟩ := (block_alt hP hPt B _).2 hne
  rw [Uphi_eq_alt, h1, map_add, map_smul, map_smul, B.Pit_at, B.Pit_bt,
    rp_at_sv hU hP hPt h hA, smul_zero, add_zero]

/-- `ΠU_Φψ_i` for even `n`. -/
theorem pi_Uphi_ψ (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {n : ℕ}
    {Φ : Fin n → ℝ} {P : Polynomial ℂ} (hA : Achieves Φ P) (hn : Even n) {i : ℕ} (hi : i < d) :
    Pi (Uphi U Pi Pit Φ (ψ i)) = polyFun P (ς i) • ψ i := by
  obtain ⟨b, bt', B⟩ := exists_block hU hP hPt h hi
  have hev : Even (List.ofFn Φ).length := by simpa using hn
  obtain ⟨h1, -⟩ := (block_alt hP hPt B _).1 hev
  rw [Uphi_eq_alt, h1, map_add, map_smul, map_smul, B.Pi_a, B.Pi_b,
    rp_at_sv hU hP hPt h hA, smul_zero, add_zero]

theorem svOdd_apply (f : ℝ → ℂ) (x : E) :
    svOdd f d dt ς ψ ψt x = ∑ i ∈ Finset.range (min d dt), f (ς i) • ⟪ψ i, x⟫_ℂ • ψt i := by
  rw [svOdd, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [InnerProductSpace.rankOne_apply]

theorem svEven_apply (f : ℝ → ℂ) (x : E) :
    svEven f d ς ψ x = ∑ i ∈ Finset.range d, f (ς i) • ⟪ψ i, x⟫_ℂ • ψ i := by
  rw [svEven, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [InnerProductSpace.rankOne_apply]

/-- **GSLW Theorem 17, odd `n`.** -/
theorem theorem17_odd (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {n : ℕ}
    {Φ : Fin n → ℝ} {P : Polynomial ℂ} (hA : Achieves Φ P) (hn : Odd n) :
    svOdd (polyFun P) d dt ς ψ ψt = Pit * Uphi U Pi Pit Φ * Pi := by
  ext x
  rw [svOdd_apply]
  show _ = Pit (Uphi U Pi Pit Φ (Pi x))
  rw [h.pi_apply hP x, map_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range d, Pit (Uphi U Pi Pit Φ (⟪ψ i, x⟫_ℂ • ψ i)) =
      polyFun P (ς i) • ⟪ψ i, x⟫_ℂ • (if i < dt then ψt i else 0) := by
    intro i hi
    rw [map_smul, map_smul, pit_Uphi_ψ hU hP hPt h hA hn (Finset.mem_range.mp hi), smul_comm]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _))
  · intro i hi
    obtain ⟨hd, hm⟩ := Finset.mem_sdiff.mp hi
    have hnot : ¬ i < dt := fun hlt =>
      hm (Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hd) hlt))
    simp [hnot]
  · intro i hi
    have hlt : i < dt := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)
    simp [hlt]

/-- **GSLW Theorem 17, even `n`.** -/
theorem theorem17_even (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {n : ℕ}
    {Φ : Fin n → ℝ} {P : Polynomial ℂ} (hA : Achieves Φ P) (hn : Even n) :
    svEven (polyFun P) d ς ψ = Pi * Uphi U Pi Pit Φ * Pi := by
  ext x
  rw [svEven_apply]
  show _ = Pi (Uphi U Pi Pit Φ (Pi x))
  rw [h.pi_apply hP x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, map_smul, pi_Uphi_ψ hU hP hPt h hA hn (Finset.mem_range.mp hi), smul_comm]

/-- **GSLW Theorem 17, (32).** -/
theorem theorem17 : Theorem17 E := fun _ _ _ hU hP hPt _ _ _ hA _ _ _ _ _ h =>
  ⟨theorem17_odd hU hP hPt h hA, theorem17_even hU hP hPt h hA⟩

end

end QCertBench.QSVT
