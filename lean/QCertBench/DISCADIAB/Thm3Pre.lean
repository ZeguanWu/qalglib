import QCertBench.DISCADIAB.Thm15
import QCertBench.DISCADIAB.Scalar3

/-!
# DISCADIAB: from Theorem 3's hypotheses to Theorem 15's (CAS22 §III.F)

`Hyp3` gives `Hyp15` with `Δ_k(n) := Δ(n)` (Definition 2: one pair of arcs for steps `n, …, n + 2`
also serves fewer steps), and the facts on `ĉ_k`, `Δ̌` that App. D3 uses.
-/

namespace QCertBench.DISCADIAB

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The neighbours of `n` inside `[0, L]`. -/
theorem nbr_finite (n L : ℕ) : {j : ℕ | n ≤ j + 1 ∧ j ≤ n + 1 ∧ j ≤ L}.Finite :=
  (Set.finite_Iic (n + 1)).subset fun j hj => hj.2.1

theorem le_hatc {T k : ℕ} {c : ℕ → ℝ} {n j : ℕ} (h1 : n ≤ j + 1) (h2 : j ≤ n + 1)
    (h3 : j + k ≤ T) : c j ≤ hatc T k c n := by
  have hf : {j : ℕ | n ≤ j + 1 ∧ j ≤ n + 1 ∧ j + k ≤ T}.Finite :=
    (Set.finite_Iic (n + 1)).subset fun j hj => hj.2.1
  exact le_csSup (hf.image c).bddAbove ⟨j, ⟨h1, h2, h3⟩, rfl⟩

theorem checkΔ_le {T : ℕ} {Δ : ℕ → ℝ} {n j : ℕ} (h1 : n ≤ j + 1) (h2 : j ≤ n + 1) (h3 : j ≤ T) :
    checkΔ T Δ n ≤ Δ j :=
  csInf_le ((nbr_finite n T).image Δ).bddBelow ⟨j, ⟨h1, h2, h3⟩, rfl⟩

theorem checkΔ_pos {T : ℕ} {Δ : ℕ → ℝ} {n : ℕ} (hn : n ≤ T) (hΔ : ∀ j ≤ T, 0 < Δ j) :
    0 < checkΔ T Δ n := by
  have hne : (Δ '' {j : ℕ | n ≤ j + 1 ∧ j ≤ n + 1 ∧ j ≤ T}).Nonempty :=
    ⟨Δ n, n, ⟨by omega, by omega, hn⟩, rfl⟩
  obtain ⟨j, hj, hj'⟩ := hne.csInf_mem ((nbr_finite n T).image Δ)
  unfold checkΔ
  rw [← hj']
  exact hΔ j hj.2.2

section Hyp

variable {T : ℕ} {W : ℕ → Matrix ι ι ℂ} {σP : ℕ → Set ℂ} {c₁ c₂ : ℕ → ℝ} {Δ : ℕ → ℝ}
  (H : Hyp3 T W σP c₁ c₂ Δ)
include H

theorem Hyp3.Δ_pos {n : ℕ} (hn : n ≤ T) : 0 < Δ n := (H.gap n hn).1

theorem Hyp3.Δ_le_pi {n : ℕ} (hn : n ≤ T) : Δ n ≤ Real.pi := by
  obtain ⟨_, θ₁, θ₂, hs⟩ := H.gap n hn
  have := (hs 0 (Nat.zero_le _)).delta_le
  linarith

theorem Hyp3.checkΔ_pos {n : ℕ} (hn : n ≤ T) : 0 < checkΔ T Δ n :=
  QCertBench.DISCADIAB.checkΔ_pos hn fun j hj => H.Δ_pos hj

/-- `Hyp3` gives `Hyp15` with every multistep gap equal to `Δ(n)`. -/
theorem Hyp3.toHyp15 : Hyp15 T W σP c₁ c₂ (fun _ n => Δ n) where
  T_pos := H.T_pos
  unitary := H.unitary
  diff₁ := H.diff₁
  diff₂ := H.diff₂
  gap k hk n hn := by
    obtain ⟨hpos, θ₁, θ₂, hs⟩ := H.gap n (by omega)
    exact ⟨hpos, θ₁, θ₂, fun l hl => hs l (le_min (hl.trans hk) (by omega))⟩
  large n hn := by
    have h1 := le_hatc (c := c₁) (k := 1) (T := T) (n := n) (j := n) (by omega) (by omega) hn
    have h2 := checkΔ_le (Δ := Δ) (T := T) (n := n) (j := n) (by omega) (by omega) (by omega)
    have h3 := H.large n (by omega)
    have hT : (0 : ℝ) < T := by exact_mod_cast H.T_pos
    have hΔ := H.Δ_pos (n := n) (by omega)
    have : (T : ℝ) * checkΔ T Δ n ≤ T * Δ n := mul_le_mul_of_nonneg_left h2 hT.le
    have : 0 < (T : ℝ) * Δ n := by positivity
    linarith

theorem Hyp3.c₁_le {n j : ℕ} (h1 : n ≤ j + 1) (h2 : j ≤ n + 1) (h3 : j + 1 ≤ T) :
    c₁ j ≤ hatc T 1 c₁ n := le_hatc h1 h2 h3

theorem Hyp3.c₂_le {n j : ℕ} (h1 : n ≤ j + 1) (h2 : j ≤ n + 1) (h3 : j + 2 ≤ T) :
    c₂ j ≤ hatc T 2 c₂ n := le_hatc h1 h2 h3

/-- `z(j) = 2c₁(j)/(TΔ(j)) ≤ 2ĉ₁(n)/(TΔ̌(n)) ≤ 1/2` for a neighbour `j` of `n` with `j + 1 ≤ T`. -/
theorem Hyp3.zArg_le {n j : ℕ} (hn : n ≤ T) (h1 : n ≤ j + 1) (h2 : j ≤ n + 1) (h3 : j + 1 ≤ T) :
    zArg T c₁ (fun _ n => Δ n) j ≤ 2 * hatc T 1 c₁ n / (T * checkΔ T Δ n) ∧
      2 * hatc T 1 c₁ n / (T * checkΔ T Δ n) ≤ 1 / 2 := by
  have hT : (0 : ℝ) < T := by exact_mod_cast H.T_pos
  have hc0 := H.toHyp15.c₁_nonneg h3
  have hcl := H.c₁_le h1 h2 h3
  have hΔ := H.Δ_pos (n := j) (by omega)
  have hck := H.checkΔ_pos hn
  have hle := checkΔ_le (Δ := Δ) h1 h2 (by omega : j ≤ T)
  have hL := H.large n hn
  constructor
  · unfold zArg
    exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by gcongr)
  · rw [div_le_iff₀ (by positivity)]
    linarith

end Hyp

end QCertBench.DISCADIAB
