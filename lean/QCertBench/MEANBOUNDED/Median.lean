import QCertBench.MEANBOUNDED.Defs

/-!
# MEANBOUNDED: the lower median is a median

`medOf_isMedian`: `medOf x` is a median of `x` in the sense of item MEDIAN (`IsMedian`): at least half of
the values are at most it and at least half are at least it.
-/

namespace QCertBench.MEANBOUNDED

noncomputable section

theorem medOf_isMedian {R : ℕ} (x : Fin R → ℝ) : MEDIAN.IsMedian x (medOf x) := by
  classical
  set S := (Finset.univ.image x).filter
    fun v => R ≤ 2 * (Finset.univ.filter fun i => x i ≤ v).card with hS
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hne : S.Nonempty := by
    have hu : (Finset.univ : Finset (Fin R)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hR⟩⟩
    set vmax := (Finset.univ.image x).max' (hu.image x) with hvmax
    refine ⟨vmax, Finset.mem_filter.2 ⟨Finset.max'_mem _ _, ?_⟩⟩
    have : (Finset.univ.filter fun i => x i ≤ vmax) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
    rw [this, Finset.card_univ, Fintype.card_fin]
    omega
  have hmed : medOf x = S.min' hne := by
    unfold medOf
    rw [dite_eq_left hne]
  rw [hmed]
  set m := S.min' hne with hm
  have hmS : m ∈ S := Finset.min'_mem _ _
  have h1 : R ≤ 2 * (Finset.univ.filter fun i => x i ≤ m).card := (Finset.mem_filter.1 hmS).2
  refine ⟨h1, ?_⟩
  set L := Finset.univ.filter fun i => x i < m with hL
  have hsplit : (Finset.univ.filter fun i => m ≤ x i).card + L.card = R := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R)))
      (fun i => m ≤ x i)
    rw [hL]
    simpa only [not_le, Finset.card_univ, Fintype.card_fin] using this
  have hL2 : 2 * L.card ≤ R := by
    rcases L.eq_empty_or_nonempty with he | hLne
    · rw [he, Finset.card_empty]
      omega
    · set v' := (L.image x).max' (hLne.image x) with hv'
      have hv'lt : v' < m := by
        obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 (Finset.max'_mem (L.image x) (hLne.image x))
        rw [hv', ← hix]
        exact (Finset.mem_filter.1 hi).2
      have hv'notS : v' ∉ S := fun h => absurd (Finset.min'_le S v' h) (not_le.2 hv'lt)
      have hv'img : v' ∈ Finset.univ.image x := by
        obtain ⟨i, _, hix⟩ := Finset.mem_image.1 (Finset.max'_mem (L.image x) (hLne.image x))
        rw [hv', ← hix]
        exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have hlt : ¬ R ≤ 2 * (Finset.univ.filter fun i => x i ≤ v').card := by
        intro h
        exact hv'notS (Finset.mem_filter.2 ⟨hv'img, h⟩)
      have hsub : L ⊆ Finset.univ.filter fun i => x i ≤ v' := by
        intro i hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i,
          Finset.le_max' _ _ (Finset.mem_image_of_mem x hi)⟩
      have := Finset.card_le_card hsub
      omega
  omega

end

end QCertBench.MEANBOUNDED
