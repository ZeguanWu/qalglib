import QCertBench.ODESOLVE.Statement

/-!
# ODESOLVE: the sparsity of `C_{m,k,p}(M)` (BCOW17 p. 16)

Every block of Eq. (6) is `0`, `I`, `−I` or `−M/j`, at `⟨l|·|l'⟩` with `l' ≤ l ≤ l' + k + 1` (`cBlock_ne_zero`).
So the nonzero entries of row `(l, a)` lie in `k + 2` block columns, each with at most `s + 1` entries (`a' = a` or
`M_{aa'} ≠ 0`), and likewise for columns: at most `(k+2)(s+1) ≤ 6ks` (`C = 6`).
-/

namespace QCertBench.ODESOLVE

open Matrix QCertBench.ODETAYLORLS Finset

noncomputable section

variable {N : ℕ}

/-- A nonzero entry `(a, a')` of the block `⟨l|C_{m,k,p}(M)|l'⟩` has `l' ≤ l ≤ l' + k + 1`, and `a' = a` or
`M_{aa'} ≠ 0`. -/
lemma cBlock_ne_zero {m k p : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {l l' : ℕ} {a a' : Fin N}
    (h : cBlock m k p M l l' a a' ≠ 0) : (l' ≤ l ∧ l ≤ l' + k + 1) ∧ (a' = a ∨ M a a' ≠ 0) := by
  by_contra hc
  apply h
  have hrel : (l' ≤ l ∧ l ≤ l' + k + 1) → a ≠ a' ∧ M a a' = 0 := fun hl => by
    by_contra h2
    rcases not_and_or.mp h2 with h3 | h3
    · exact hc ⟨hl, Or.inl (not_not.mp h3).symm⟩
    · exact hc ⟨hl, Or.inr h3⟩
  have hI : ∀ (c : Prop) [Decidable c], (c → l' ≤ l ∧ l ≤ l' + k + 1) →
      (if c then (1 : Matrix (Fin N) (Fin N) ℂ) else 0) a a' = 0 := by
    intro c _ hcl
    split_ifs with hc'
    · exact Matrix.one_apply_ne (hrel (hcl hc')).1
    · rfl
  have hM : ∀ (c : Prop) [Decidable c] (z : ℂ), (c → l' ≤ l ∧ l ≤ l' + k + 1) →
      (if c then z • M else 0) a a' = 0 := by
    intro c _ z hcl
    split_ifs with hc'
    · rw [Matrix.smul_apply, (hrel (hcl hc')).2, smul_zero]
    · rfl
  simp only [cBlock, Matrix.sub_apply, Matrix.sum_apply]
  rw [hI (l = l') (fun e => by omega), Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero]
  · simp
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact hI _ fun e => by omega
  · intro i _
    refine Finset.sum_eq_zero fun j hj => hI _ fun e => ?_
    rw [Finset.mem_range] at hj
    have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
    omega
  · intro i _
    refine Finset.sum_eq_zero fun j hj => hM _ _ fun e => ?_
    rw [Finset.mem_Icc] at hj
    omega

lemma card_band_le {D : ℕ} (lo hi : ℕ) (hlh : hi ≤ lo + k + 1) :
    (univ.filter fun l : Fin D => lo ≤ (l : ℕ) ∧ (l : ℕ) ≤ hi).card ≤ k + 2 := by
  calc _ = ((univ.filter fun l : Fin D => lo ≤ (l : ℕ) ∧ (l : ℕ) ≤ hi).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Icc lo hi).card := by
        refine card_le_card fun z hz => ?_
        rw [mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        rw [mem_filter] at hy
        rw [mem_Icc]
        exact hy.2
    _ = hi + 1 - lo := Nat.card_Icc _ _
    _ ≤ k + 2 := by omega

lemma card_insert_filter_le {s : ℕ} (a : Fin N) (P : Fin N → Prop) [DecidablePred P]
    (h : (univ.filter P).card ≤ s) : (insert a (univ.filter P)).card ≤ s + 1 :=
  (card_insert_le _ _).trans (by omega)

lemma six_mul {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) : (k + 2) * (s + 1) ≤ 6 * k * s := by
  have h1 : k ≤ k * s := Nat.le_mul_of_pos_right _ hs
  have h2 : s ≤ k * s := Nat.le_mul_of_pos_left _ hk
  have h3 : 1 ≤ k * s := Nat.mul_pos hk hs
  nlinarith

/-- **The sparsity of `C_{m,k,p}(M)`** (p. 16): at most `6ks` nonzero entries in any row and column. -/
theorem sparsity : Sparsity := by
  refine ⟨6, fun N m k p s M hk hs hrow hcol => ⟨fun x => ?_, fun y => ?_⟩⟩
  · have hsub : (univ.filter fun y => cMat m k p M x y ≠ 0) ⊆
        (univ.filter fun l' : Fin (dim m k p) => x.1 - (k + 1) ≤ (l' : ℕ) ∧ (l' : ℕ) ≤ x.1) ×ˢ
          insert x.2 (univ.filter fun a' => M x.2 a' ≠ 0) := by
      intro y hy
      rw [mem_filter] at hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := cBlock_ne_zero (m := m) (k := k) (p := p) (M := M) hy.2
      rw [mem_product, mem_filter, mem_insert, mem_filter]
      exact ⟨⟨mem_univ _, by omega, h1⟩, h3.imp id fun h => ⟨mem_univ _, h⟩⟩
    calc _ ≤ _ := card_le_card hsub
      _ = _ := card_product _ _
      _ ≤ (k + 2) * (s + 1) :=
          Nat.mul_le_mul (card_band_le _ _ (by omega)) (card_insert_filter_le _ _ (hrow x.2))
      _ ≤ 6 * k * s := six_mul hk hs
  · have hsub : (univ.filter fun x => cMat m k p M x y ≠ 0) ⊆
        (univ.filter fun l : Fin (dim m k p) => (y.1 : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ y.1 + k + 1) ×ˢ
          insert y.2 (univ.filter fun a => M a y.2 ≠ 0) := by
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := cBlock_ne_zero (m := m) (k := k) (p := p) (M := M) hx.2
      rw [mem_product, mem_filter, mem_insert, mem_filter]
      exact ⟨⟨mem_univ _, h1, h2⟩, h3.imp Eq.symm fun h => ⟨mem_univ _, h⟩⟩
    calc _ ≤ _ := card_le_card hsub
      _ = _ := card_product _ _
      _ ≤ (k + 2) * (s + 1) :=
          Nat.mul_le_mul (card_band_le _ _ le_rfl) (card_insert_filter_le _ _ (hcol y.2))
      _ ≤ 6 * k * s := six_mul hk hs

end

end QCertBench.ODESOLVE
