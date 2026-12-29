import QAlgLib.GKWPACK.Exp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# GKWPACK: the phase discretization and the selection (proof of Fact 4.15, p. 27)

The proof of Fact 4.16 ends "The remaining proof is the same as Fact 4.15", whose proof (GKW24
p. 27) reads: "By discretizing the rotation angle of the global phase, each `D̃_j` can be
`(√2ε)`-close to `O(1/ε)` other `D̃_k`'s in normalized Hilbert-Schmidt distance even with the
presence of a global phase. This, combined with Fact 4.14, implies that we can find
`N = Θ(εM) = (1/ε)^{Θ(2^n)}` diagonal unitaries `D_1, …, D_N` from `D̃_1, …, D̃_M` such that the
pairwise trace distance between their Choi states is at least `ε`." It starts from unitaries that
are pairwise `(10ε)`-far (`ITEM.md`, R4).

* `hsNorm_grid`: rounding `θ ∈ [0, 2π)` down to the grid `2πm/L` changes `‖U − e^{iθ}V‖_HS` by less
  than `2π/L`.
* `card_close_le`: if the unitaries are pairwise `(10ε)`-far, each Choi state is within trace
  distance `ε` of at most `L ≥ 2/ε` of them, itself included: Fact 4.14 gives an angle with
  `‖U_j − e^{iθ}U_k‖_HS < √2ε`, and two unitaries rounded to the same grid phase would be less than
  `2(√2 + π)ε < 10ε` apart.
* `exists_indep`: the selection. A symmetric relation in which each element is related to at most
  `L` elements has an independent subset with at least a `1/(L + 1)` fraction of the elements
  (take an element, drop the elements related to it, repeat).
-/

namespace QAlgLib.GKWPACK

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open scoped InnerProductSpace

noncomputable section

/-- **The selection.** A symmetric relation in which each element of `T` is related to at most `L`
elements of `T` has an independent subset `S ⊆ T` with `|T| ≤ (L + 1)|S|`. -/
theorem exists_indep {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (hsymm : ∀ a b, r a b → r b a) (L : ℕ) :
    ∀ T : Finset α, (∀ a ∈ T, (T.filter (r a)).card ≤ L) →
      ∃ S ⊆ T, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ r a b) ∧ T.card ≤ (L + 1) * S.card := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hdeg
    rcases T.eq_empty_or_nonempty with hT | ⟨a, ha⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp [hT]⟩
    · have hT'T : (T.erase a).filter (fun b => ¬ r a b) ⊆ T :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have haT' : a ∉ (T.erase a).filter (fun b => ¬ r a b) := by simp
      have hsub : (T.erase a).filter (fun b => ¬ r a b) ⊂ T :=
        Finset.ssubset_iff_subset_ne.2 ⟨hT'T, fun h => haT' (by rw [h]; exact ha)⟩
      obtain ⟨S', hS'T', hind, hcard⟩ := ih _ hsub fun b hb =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hT'T)).trans (hdeg b (hT'T hb))
      have haS' : a ∉ S' := fun h => haT' (hS'T' h)
      refine ⟨insert a S', Finset.insert_subset ha (hS'T'.trans hT'T), ?_, ?_⟩
      · intro b hb c hc hbc
        rw [Finset.mem_insert] at hb hc
        rcases hb with rfl | hb <;> rcases hc with rfl | hc
        · exact absurd rfl hbc
        · exact (Finset.mem_filter.1 (hS'T' hc)).2
        · exact fun hr => (Finset.mem_filter.1 (hS'T' hb)).2 (hsymm _ _ hr)
        · exact hind b hb c hc hbc
      · have h1 : ((T.erase a).filter (r a)).card +
            ((T.erase a).filter (fun b => ¬ r a b)).card = (T.erase a).card :=
          Finset.card_filter_add_card_filter_not _
        have h2 : ((T.erase a).filter (r a)).card ≤ L :=
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
            (hdeg a ha)
        have h3 := Finset.card_erase_add_one ha
        rw [Finset.card_insert_of_notMem haS', mul_add, mul_one]
        omega

lemma hsNorm_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : hsNorm (-A) = hsNorm A := by
  rw [← neg_one_smul ℂ A, hsNorm_smul, norm_neg, norm_one, one_mul]

lemma hsNorm_sub_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  rw [sub_eq_add_neg, ← hsNorm_neg B]
  exact hsNorm_add_le _ _

/-- `‖V − W‖_HS ≤ ‖U − cV‖_HS + ‖U − cW‖_HS` for a phase `c`. -/
lemma hsNorm_sub_le_of_phase {ι : Type*} [Fintype ι] (U V W : Matrix ι ι ℂ) {c : ℂ}
    (hc : ‖c‖ = 1) : hsNorm (V - W) ≤ hsNorm (U - c • V) + hsNorm (U - c • W) := by
  have e : c • (V - W) = (U - c • W) - (U - c • V) := by rw [smul_sub]; abel
  calc hsNorm (V - W) = hsNorm (c • (V - W)) := by rw [hsNorm_smul, hc, one_mul]
    _ = hsNorm ((U - c • W) - (U - c • V)) := by rw [e]
    _ ≤ hsNorm (U - c • W) + hsNorm (U - c • V) := hsNorm_sub_le _ _
    _ = hsNorm (U - c • V) + hsNorm (U - c • W) := add_comm _ _

lemma norm_exp_sub_exp_le (s t : ℝ) :
    ‖Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)‖ ≤ |s - t| := by
  have e : (s : ℂ) * Complex.I = t * Complex.I + Complex.I * ((s - t : ℝ) : ℂ) := by
    push_cast
    ring
  have h : Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I) =
      Complex.exp (t * Complex.I) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, ← e]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The grid index `⌊θL/(2π)⌋` of an angle `θ`. -/
def gridIndex (L : ℕ) (θ : ℝ) : ℕ := ⌊θ * L / (2 * Real.pi)⌋₊

/-- The grid phase `e^{2πim/L}`. -/
def gridPhase (L m : ℕ) : ℂ := Complex.exp ((2 * Real.pi * m / L : ℝ) * Complex.I)

lemma norm_gridPhase (L m : ℕ) : ‖gridPhase L m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

variable {n : ℕ}

/-- **The phase discretization**: rounding `θ ∈ [0, 2π)` down to the grid `2πm/L`, `m < L`, changes
`‖U − e^{iθ}V‖_HS` by less than `2π/L`. -/
lemma hsNorm_grid {U V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) {L : ℕ} (hL : 0 < L) :
    gridIndex L θ < L ∧
      hsNorm (U - gridPhase L (gridIndex L θ) • V) <
        hsNorm (U - Complex.exp (θ * Complex.I) • V) + 2 * Real.pi / L := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h0 : 0 ≤ θ * L / (2 * Real.pi) := div_nonneg (mul_nonneg hθ.1 hL'.le) hpi.le
  have hm1 : (gridIndex L θ : ℝ) ≤ θ * L / (2 * Real.pi) := Nat.floor_le h0
  have hm2 : θ * L / (2 * Real.pi) < gridIndex L θ + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hpi] at hm1
  rw [div_lt_iff₀ hpi] at hm2
  refine ⟨(Nat.floor_lt h0).2 ?_, ?_⟩
  · rw [div_lt_iff₀ hpi]
    have := mul_lt_mul_of_pos_right hθ.2 hL'
    linarith
  · have hφ1 : 2 * Real.pi * (gridIndex L θ : ℝ) / L ≤ θ := by
      rw [div_le_iff₀ hL']
      linarith
    have hφ2 : θ - 2 * Real.pi * (gridIndex L θ : ℝ) / L < 2 * Real.pi / L := by
      have h1 : θ < 2 * Real.pi * ((gridIndex L θ : ℝ) + 1) / L := by
        rw [lt_div_iff₀ hL']
        linarith
      have h2 : 2 * Real.pi * ((gridIndex L θ : ℝ) + 1) / L =
          2 * Real.pi * (gridIndex L θ : ℝ) / L + 2 * Real.pi / L := by ring
      linarith
    have hexp : ‖Complex.exp (θ * Complex.I) - gridPhase L (gridIndex L θ)‖ < 2 * Real.pi / L := by
      refine (norm_exp_sub_exp_le θ (2 * Real.pi * (gridIndex L θ : ℝ) / L)).trans_lt ?_
      rw [abs_of_nonneg (sub_nonneg.2 hφ1)]
      exact hφ2
    have hsplit : U - gridPhase L (gridIndex L θ) • V = (U - Complex.exp (θ * Complex.I) • V) +
        (Complex.exp (θ * Complex.I) - gridPhase L (gridIndex L θ)) • V := by
      rw [sub_smul]
      abel
    rw [hsplit]
    calc hsNorm ((U - Complex.exp (θ * Complex.I) • V) +
          (Complex.exp (θ * Complex.I) - gridPhase L (gridIndex L θ)) • V)
        ≤ hsNorm (U - Complex.exp (θ * Complex.I) • V) +
          hsNorm ((Complex.exp (θ * Complex.I) - gridPhase L (gridIndex L θ)) • V) :=
          hsNorm_add_le _ _
      _ = hsNorm (U - Complex.exp (θ * Complex.I) • V) +
          ‖Complex.exp (θ * Complex.I) - gridPhase L (gridIndex L θ)‖ := by
          rw [hsNorm_smul, hsNorm_of_mem_unitaryGroup hV, mul_one]
      _ < hsNorm (U - Complex.exp (θ * Complex.I) • V) + 2 * Real.pi / L := by linarith

/-- The trace distance between Choi states of unitaries is symmetric (by (66)). -/
lemma traceDist_choi_comm {U V : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) :
    traceDist (ketbra (choiState U)) (ketbra (choiState V)) =
      traceDist (ketbra (choiState V)) (ketbra (choiState U)) := by
  rw [(eq_66_68 (Qubits (n + n)) _ _ (norm_choiState hU) (norm_choiState hV)).1,
    (eq_66_68 (Qubits (n + n)) _ _ (norm_choiState hV) (norm_choiState hU)).1, norm_inner_symm]

/-- **The counting step** of the proof of Fact 4.15: if the unitaries `U_1, …, U_M` are pairwise
`(10ε)`-far in normalized Hilbert–Schmidt distance and `L ≥ 2/ε`, each Choi state is within trace
distance `ε` of at most `L` of the Choi states, itself included. -/
lemma card_close_le {M : ℕ} (U : Fin M → Op n) (hU : ∀ j, U j ∈ unitaryGroup (Qubits n) ℂ)
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ j k, j ≠ k → 10 * ε ≤ hsNorm (U j - U k))
    {L : ℕ} (hL : 2 / ε ≤ L) (j : Fin M) :
    (Finset.univ.filter fun k =>
      traceDist (ketbra (choiState (U j))) (ketbra (choiState (U k))) < ε).card ≤ L := by
  have hL' : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hLpos : 0 < L := by exact_mod_cast hL'
  have hex : ∀ k, traceDist (ketbra (choiState (U j))) (ketbra (choiState (U k))) < ε →
      ∃ θ, θ ∈ Set.Ico 0 (2 * Real.pi) ∧
        hsNorm (U j - Complex.exp (θ * Complex.I) • U k) < √2 * ε := by
    intro k hk
    obtain ⟨m, hleast, hle⟩ := fact_4_14 n (U j) (U k) (hU j) (hU k)
    obtain ⟨θ, hθ, hθm⟩ := hleast.1
    refine ⟨θ, hθ, ?_⟩
    have hm : m = hsNorm (U j - Complex.exp (θ * Complex.I) • U k) := hθm.symm
    have h2 : (0 : ℝ) < √2 := by positivity
    have h3 : 1 / √2 * m < ε := lt_of_le_of_lt hle hk
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ h2] at h3
    rw [← hm]
    linarith
  choose! θ hθ hθlt using hex
  have hgrid : ∀ k, traceDist (ketbra (choiState (U j))) (ketbra (choiState (U k))) < ε →
      gridIndex L (θ k) < L ∧
        hsNorm (U j - gridPhase L (gridIndex L (θ k)) • U k) < √2 * ε + 2 * Real.pi / L := by
    intro k hk
    obtain ⟨h1, h2⟩ := hsNorm_grid (U := U j) (hU k) (hθ k hk) hLpos
    exact ⟨h1, by linarith [hθlt k hk]⟩
  have hpi : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this
    linarith
  have hs2 : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hLb : 2 * Real.pi / L ≤ Real.pi * ε := by
    have h2L : 2 ≤ L * ε := by rwa [div_le_iff₀ hε] at hL
    rw [div_le_iff₀ hL']
    have := mul_le_mul_of_nonneg_left h2L Real.pi_pos.le
    linarith
  have e1 : √2 * ε < 3 / 2 * ε := mul_lt_mul_of_pos_right hs2 hε
  have e2 : Real.pi * ε < 63 / 20 * ε := mul_lt_mul_of_pos_right hpi hε
  calc (Finset.univ.filter fun k =>
        traceDist (ketbra (choiState (U j))) (ketbra (choiState (U k))) < ε).card
      ≤ (Finset.range L).card := by
        refine Finset.card_le_card_of_injOn (fun k => gridIndex L (θ k)) ?_ ?_
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_filter] at hk
          exact Finset.mem_coe.2 (Finset.mem_range.2 (hgrid k hk.2).1)
        · intro k hk k' hk' hkk'
          rw [Finset.mem_coe, Finset.mem_filter] at hk hk'
          have hkk'' : gridIndex L (θ k) = gridIndex L (θ k') := hkk'
          by_contra hne
          have h1 := (hgrid k hk.2).2
          have h2 := (hgrid k' hk'.2).2
          rw [hkk''] at h1
          have htri := hsNorm_sub_le_of_phase (U j) (U k) (U k')
            (norm_gridPhase L (gridIndex L (θ k')))
          have hsep' := hsep k k' hne
          linarith
    _ = L := Finset.card_range L

end

end QAlgLib.GKWPACK
