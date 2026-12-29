import QAlgLib.FLAGGED.UnitaryCovering
import QAlgLib.GKWPACK.Exp

/-!
# GKWPACK2: many unitaries pairwise far apart, from the flagged covering bound

The step that replaces the printed packing in the proof of Fact 4.16 (GKW24 p. 28), by the owner's
decision of 2026-12-14 (`items/GKWPACK2/ITEM.md`, R4):

1. **Packing from covering** (`exists_sep_finset`), the step behind Zhao et al.'s Lemma 7
   (arXiv:2310.19882v2, Appendix A.2, "`ℳ(K, d, ε) ≥ 𝒩(K, d, ε)`", cited there to Vershynin's
   book, Section 4.2): a finite set of unitaries smaller than the covering bound is not a net, so
   some unitary is farther than the radius from all of them, and it can be added. By induction, every
   `m` up to the bound `(c₁/r)^{d²}` of the flagged result is reached.
2. **Radii** (`frob_le_sqrt_mul_iff`): Frobenius distance `√d · r` is normalized Hilbert–Schmidt
   distance `r` (GKW24 p. 27 calls the latter "normalized Hilbert–Schmidt (aka Frobenius)
   distance").
3. **Relabelling** (`submatrix_mem_unitaryGroup`, `hsNorm_submatrix`): the basis `Fin (2^n)` of the
   flagged result is relabelled as item CIRCUIT's `Qubits n`; unitarity and the normalized
   Hilbert–Schmidt norm are kept.

`exists_sep_qubits` puts the three together. It takes the flagged result as an explicit hypothesis;
nothing here is assumed beyond it.
-/

namespace QAlgLib.GKWPACK2

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY
open scoped Matrix.Norms.Frobenius

noncomputable section

/-- The Frobenius radius `√d · r` is the normalized Hilbert–Schmidt radius `r`, with `d` the
number of basis labels. -/
theorem frob_le_sqrt_mul_iff {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) (r : ℝ) :
    ‖A‖ ≤ √(Fintype.card ι : ℝ) * r ↔ GKWPACK.hsNorm A ≤ r := by
  have hd : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  rw [GKWPACK.hsNorm_eq_frob, div_le_iff₀ hd, mul_comm]

/-- **Packing from covering** (greedy). If every finite Frobenius `(√d · r)`-net of `U(d)` has at
least `(c₁/r)^{d²}` elements, then for every `m ≤ (c₁/r)^{d²}` there are `m` unitaries pairwise at
normalized Hilbert–Schmidt distance more than `r`. -/
theorem exists_sep_finset {c₁ : ℝ}
    (hcov : ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
      ∀ S : Finset (Matrix (Fin d) (Fin d) ℂ), (∀ V ∈ S, V ∈ unitaryGroup (Fin d) ℂ) →
        (∀ U ∈ unitaryGroup (Fin d) ℂ, ∃ V ∈ S, ‖U - V‖ ≤ √(d : ℝ) * ε) →
          (c₁ / ε) ^ (d ^ 2) ≤ (S.card : ℝ))
    {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (m : ℕ)
    (hm : (m : ℝ) ≤ (c₁ / r) ^ (d ^ 2)) :
    ∃ T : Finset (Matrix (Fin d) (Fin d) ℂ), T.card = m ∧
      (∀ V ∈ T, V ∈ unitaryGroup (Fin d) ℂ) ∧
      ∀ V ∈ T, ∀ W ∈ T, V ≠ W → r < GKWPACK.hsNorm (V - W) := by
  induction m with
  | zero => exact ⟨∅, Finset.card_empty, by simp, by simp⟩
  | succ m ih =>
    have hm' : (m : ℝ) ≤ (c₁ / r) ^ (d ^ 2) := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      linarith
    obtain ⟨T, hTc, hTu, hTs⟩ := ih hm'
    -- `T` has `m` elements, fewer than the covering bound, so it is not a net
    have hnot : ¬ ∀ U ∈ unitaryGroup (Fin d) ℂ, ∃ V ∈ T, ‖U - V‖ ≤ √(d : ℝ) * r := by
      intro hnet
      have h := hcov d hd r hr hr2 T hTu hnet
      rw [hTc] at h
      push_cast at hm
      linarith
    push Not at hnot
    obtain ⟨U, hU, hfar⟩ := hnot
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hfar' : ∀ V ∈ T, r < GKWPACK.hsNorm (U - V) := by
      intro V hV
      by_contra hle
      have h := (frob_le_sqrt_mul_iff (U - V) r).2 (not_lt.1 hle)
      rw [Fintype.card_fin] at h
      exact absurd h (not_le.2 (hfar V hV))
    have hUT : U ∉ T := by
      intro hUT
      have h := hfar U hUT
      rw [sub_self, norm_zero] at h
      have : 0 < √(d : ℝ) * r :=
        mul_pos (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))) hr
      linarith
    refine ⟨insert U T, by rw [Finset.card_insert_of_notMem hUT, hTc], ?_, ?_⟩
    · intro V hV
      rcases Finset.mem_insert.1 hV with hVU | hVT
      · rw [hVU]
        exact hU
      · exact hTu V hVT
    · intro V hV W hW hVW
      rcases Finset.mem_insert.1 hV with hVU | hVT <;>
        rcases Finset.mem_insert.1 hW with hWU | hWT
      · exact absurd (hVU.trans hWU.symm) hVW
      · rw [hVU]
        exact hfar' W hWT
      · rw [hWU, GKWPACK.hsNorm_sub_comm]
        exact hfar' V hVT
      · exact hTs V hVT W hWT hVW

/-- The same, as a family indexed by `Fin m`. -/
theorem exists_sep_fin {c₁ : ℝ}
    (hcov : ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
      ∀ S : Finset (Matrix (Fin d) (Fin d) ℂ), (∀ V ∈ S, V ∈ unitaryGroup (Fin d) ℂ) →
        (∀ U ∈ unitaryGroup (Fin d) ℂ, ∃ V ∈ S, ‖U - V‖ ≤ √(d : ℝ) * ε) →
          (c₁ / ε) ^ (d ^ 2) ≤ (S.card : ℝ))
    {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (m : ℕ)
    (hm : (m : ℝ) ≤ (c₁ / r) ^ (d ^ 2)) :
    ∃ V : Fin m → Matrix (Fin d) (Fin d) ℂ, (∀ j, V j ∈ unitaryGroup (Fin d) ℂ) ∧
      ∀ j k, j ≠ k → r < GKWPACK.hsNorm (V j - V k) := by
  obtain ⟨T, hTc, hTu, hTs⟩ := exists_sep_finset hcov hd hr hr2 m hm
  let e : T ≃ Fin m := Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hTc)
  exact ⟨fun j => (e.symm j : Matrix (Fin d) (Fin d) ℂ), fun j => hTu _ (e.symm j).2,
    fun j k hjk => hTs _ (e.symm j).2 _ (e.symm k).2 fun h => hjk (e.symm.injective (Subtype.ext h))⟩

/-- A unitary with its basis relabelled is unitary. -/
theorem submatrix_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) {V : Matrix κ κ ℂ} (hV : V ∈ unitaryGroup κ ℂ) :
    V.submatrix e e ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff] at hV ⊢
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose,
    hV, submatrix_one_equiv]

/-- Relabelling the basis keeps the normalized Hilbert–Schmidt norm. -/
theorem hsNorm_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix κ κ ℂ) :
    GKWPACK.hsNorm (A.submatrix e e) = GKWPACK.hsNorm A := by
  have h : ∑ i : ι, ∑ j : ι, ‖A (e i) (e j)‖ ^ 2 = ∑ i : κ, ∑ j : κ, ‖A i j‖ ^ 2 :=
    Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl
  rw [GKWPACK.hsNorm_eq, GKWPACK.hsNorm_eq, Fintype.card_congr e]
  simp only [submatrix_apply]
  rw [h]

/-- **Many `n`-qubit unitaries pairwise far apart**, from the flagged covering bound: there is
`c₁ > 0` such that for every `n`, every `r ∈ (0, 2]` and every `m ≤ (c₁/r)^{4^n}` there are `m`
`n`-qubit unitaries pairwise at normalized Hilbert–Schmidt distance more than `r`. -/
theorem exists_sep_qubits (hcov : FLAGGED.UnitaryCoveringLowerBound) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ 2 → ∀ m : ℕ,
      (m : ℝ) ≤ (c₁ / r) ^ (4 ^ n) →
        ∃ W : Fin m → Op n, (∀ j, W j ∈ unitaryGroup (Qubits n) ℂ) ∧
          ∀ j k, j ≠ k → r < GKWPACK.hsNorm (W j - W k) := by
  obtain ⟨c₁, hc₁, hcov⟩ := hcov
  refine ⟨c₁, hc₁, fun n r hr hr2 m hm => ?_⟩
  have hdd : (2 ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  obtain ⟨V, hVu, hVs⟩ := exists_sep_fin hcov Nat.one_le_two_pow hr hr2 m (by rw [hdd]; exact hm)
  let e : Qubits n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (card_qubits n)
  refine ⟨fun j => (V j).submatrix e e, fun j => submatrix_mem_unitaryGroup e (hVu j),
    fun j k hjk => ?_⟩
  have hsub : (V j).submatrix e e - (V k).submatrix e e = (V j - V k).submatrix e e := rfl
  show r < GKWPACK.hsNorm ((V j).submatrix e e - (V k).submatrix e e)
  rw [hsub, hsNorm_submatrix]
  exact hVs j k hjk

end

end QAlgLib.GKWPACK2
