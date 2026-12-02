import QCertBench.DLOG.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
# DLOG: counting the good pairs

Shor (p. 22): "for every `c` there is exactly one `d` such that (6.10) holds", and at least `q/12`
values of `c` satisfy (6.11); neither count is spelled out. The local derivations here:

* **One `d` per `c`** (`exists_unique_d`). `T = d + R` with `R = rqc'/(p−1)` (`tVal_eq`), so the
  `d < q` with `|{T}_q| ≤ 1/2` are those with `d ≡ −round(R) (mod q)`; there are two only if
  `R ∈ 1/2 + ℤ`, i.e. `2rqc' = o(p − 1)` with `o` odd, which would make `2^{m+1}` divide `p − 1 < q`
  (`no_half`).
* **At least `q/12` values of `c`** (`count_c`), by pigeonhole: the residues `c(p−1) mod q`,
  `c < q`, fall into twelve arcs of length `q/12`, one arc holds at least `q/12` of them, and
  `c ↦ (c − c₁) mod q` (for one `c₁` in that arc) maps them injectively to values of `c` with
  `|{c(p−1)}_q| < q/12`.
* **At least `q/12` good pairs** (`count_pairs`): each such `c` with its `d`.
-/

namespace QCertBench.DLOG

open Finset

noncomputable section

open scoped Classical

/-- `rqc'/(p−1) + z` is never `±1/2`. -/
lemma no_half {p g x r m k : ℕ} (h : Setting p g x r m k) (C z : ℤ) :
    |(r : ℝ) * ((2 ^ m : ℕ) : ℝ) * C / ((p : ℝ) - 1) + z| ≠ 1 / 2 := by
  intro habs
  have hpos := setting_pm1_pos h
  have hp3 := setting_three h
  have hpq := h.2.2.2.2.1
  obtain ⟨o, ho, heq⟩ : ∃ o : ℤ, IsCoprime 2 o ∧ (2 * r * 2 ^ m * C : ℤ) = o * ((p : ℤ) - 1) := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 habs with h1 | h1
    · refine ⟨1 - 2 * z, ⟨z, 1, by ring⟩, ?_⟩
      have e1 := eq_sub_of_add_eq h1
      rw [div_eq_iff hpos.ne'] at e1
      have e2 : ((2 * r * 2 ^ m * C : ℤ) : ℝ) = (((1 - 2 * z) * ((p : ℤ) - 1) : ℤ) : ℝ) := by
        push_cast at e1 ⊢
        linear_combination 2 * e1
      exact_mod_cast e2
    · refine ⟨-1 - 2 * z, ⟨-z, -1, by ring⟩, ?_⟩
      have e1 := eq_sub_of_add_eq h1
      rw [div_eq_iff hpos.ne'] at e1
      have e2 : ((2 * r * 2 ^ m * C : ℤ) : ℝ) = (((-1 - 2 * z) * ((p : ℤ) - 1) : ℤ) : ℝ) := by
        push_cast at e1 ⊢
        linear_combination 2 * e1
      exact_mod_cast e2
  have hdvd : (2 : ℤ) ^ (m + 1) ∣ o * ((p : ℤ) - 1) := ⟨r * C, by rw [← heq]; ring⟩
  have hdvd2 := (ho.pow_left (m := m + 1)).dvd_of_dvd_mul_left hdvd
  have hle := Int.le_of_dvd (by omega) hdvd2
  have hlt : (p : ℤ) < 2 ^ m := by exact_mod_cast hpq
  have e : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have : (0 : ℤ) < 2 ^ m := by positivity
  linarith

/-- **One `d` per `c`**: exactly one `d < q` satisfies (6.10). -/
theorem exists_unique_d {p g x r m k : ℕ} (h : Setting p g x r m k) (c : ℕ) :
    ∃! d, d < 2 ^ m ∧ |braceq (2 ^ m) (tVal p (2 ^ m) r c d)| ≤ 1 / 2 := by
  have hpos := setting_pm1_pos h
  have hp3 := setting_three h
  have hQ0 : (0 : ℤ) < 2 ^ m := by positivity
  have hcast : ((2 ^ m : ℕ) : ℤ) = 2 ^ m := by push_cast; ring
  have hqgt : (1 : ℝ) < 2 ^ m := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have : (p : ℝ) < 2 ^ m := by exact_mod_cast h.2.2.2.2.1
    linarith
  set C := cPrime p (2 ^ m) c
  set R : ℝ := (r : ℝ) * ((2 ^ m : ℕ) : ℝ) * C / ((p : ℝ) - 1) with hR
  have hT : ∀ d : ℕ, tVal p (2 ^ m) r c d = d + R := fun d => tVal_eq p (2 ^ m) r c d hpos.ne'
  -- the condition, as distance to a multiple of `q`
  have hcond : ∀ d : ℕ, |braceq (2 ^ m) (tVal p (2 ^ m) r c d)| ≤ 1 / 2 ↔
      ∃ n : ℤ, |(d : ℝ) + R - 2 ^ m * n| ≤ 1 / 2 := by
    intro d
    rw [abs_braceq_le_half_iff _ _ hqgt, hT]
  -- strictness
  have hstrict : ∀ (d : ℕ) (n : ℤ), |(d : ℝ) + R - 2 ^ m * n| ≤ 1 / 2 →
      |(d : ℝ) + R - 2 ^ m * n| < 1 / 2 := by
    intro d n hle
    refine lt_of_le_of_ne hle ?_
    have := no_half h C ((d : ℤ) - 2 ^ m * n)
    rw [← hR] at this
    intro heq
    apply this
    rw [← heq]
    congr 1
    push_cast
    ring
  -- existence
  set w := round R
  set d0 := ((-w) % (2 ^ m : ℤ)).toNat with hd0
  have hd0z : (d0 : ℤ) = (-w) % (2 ^ m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQ0.ne')
  have hd0lt : d0 < 2 ^ m := by
    have := Int.emod_lt_of_pos (-w) hQ0
    omega
  refine ⟨d0, ⟨hd0lt, ?_⟩, ?_⟩
  · rw [hcond]
    refine ⟨-((-w) / (2 ^ m : ℤ)), ?_⟩
    have e := Int.emod_add_mul_ediv (-w) (2 ^ m)
    have e' : (d0 : ℝ) = -(w : ℝ) - 2 ^ m * (((-w) / (2 ^ m : ℤ) : ℤ) : ℝ) := by
      have : (d0 : ℤ) = -w - 2 ^ m * ((-w) / (2 ^ m : ℤ)) := by omega
      exact_mod_cast this
    rw [e']
    push_cast
    have := abs_sub_round R
    calc _ = |R - w| := by congr 1; ring
      _ ≤ 1 / 2 := this
  · rintro d' ⟨hd'lt, hd'⟩
    rw [hcond] at hd'
    obtain ⟨n1, hn1⟩ := hd'
    have hd0c : |braceq (2 ^ m) (tVal p (2 ^ m) r c d0)| ≤ 1 / 2 := by
      rw [hcond]
      refine ⟨-((-w) / (2 ^ m : ℤ)), ?_⟩
      have e' : (d0 : ℝ) = -(w : ℝ) - 2 ^ m * (((-w) / (2 ^ m : ℤ) : ℤ) : ℝ) := by
        have := Int.emod_add_mul_ediv (-w) (2 ^ m)
        have : (d0 : ℤ) = -w - 2 ^ m * ((-w) / (2 ^ m : ℤ)) := by omega
        exact_mod_cast this
      rw [e']
      push_cast
      calc _ = |R - w| := by congr 1; ring
        _ ≤ 1 / 2 := abs_sub_round R
    rw [hcond] at hd0c
    obtain ⟨n2, hn2⟩ := hd0c
    have s1 := hstrict d' n1 hn1
    have s2 := hstrict d0 n2 hn2
    -- the integer `d' − d0 − q(n1 − n2)` has absolute value below one
    have hint : |((d' : ℤ) - d0 - 2 ^ m * (n1 - n2))| < 1 := by
      have : |(((d' : ℤ) - d0 - 2 ^ m * (n1 - n2) : ℤ) : ℝ)| < 1 := by
        have e : (((d' : ℤ) - d0 - 2 ^ m * (n1 - n2) : ℤ) : ℝ) =
            ((d' : ℝ) + R - 2 ^ m * n1) - ((d0 : ℝ) + R - 2 ^ m * n2) := by
          push_cast
          ring
        rw [e]
        calc _ ≤ |(d' : ℝ) + R - 2 ^ m * n1| + |(d0 : ℝ) + R - 2 ^ m * n2| := abs_sub _ _
          _ < 1 := by linarith
      exact_mod_cast this
    rw [Int.abs_lt_one_iff] at hint
    have hdvd : (2 ^ m : ℤ) ∣ (d' : ℤ) - d0 := ⟨n1 - n2, by linarith⟩
    have habs : |(d' : ℤ) - d0| < 2 ^ m := by
      rw [abs_lt]
      constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd habs
    omega

/-- **At least `q/12` values of `c` satisfy (6.11)**, by pigeonhole on twelve arcs. -/
theorem count_c {p g x r m k : ℕ} (h : Setting p g x r m k) :
    (2 : ℝ) ^ m / 12 ≤ ((range (2 ^ m)).filter fun c : ℕ =>
        |braceq (2 ^ m) ((c : ℝ) * ((p : ℝ) - 1))| ≤ (2 : ℝ) ^ m / 12).card := by
  have hp3 := setting_three h
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 2 ^ m := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hQc : (2 : ℝ) ^ m = (Q : ℝ) := by rw [hQ]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = p - 1 := ⟨_, rfl⟩
  have hpm1 : (p : ℝ) - 1 = P := by rw [hP, setting_pm1 h]
  rw [← hQ, hQc, hpm1]
  -- residues and arcs
  have harc : ∀ c ∈ range Q, (c * P % Q) * 12 / Q ∈ range 12 := by
    intro c _
    rw [Finset.mem_range]
    have := Nat.mod_lt (c * P) hQ0
    exact Nat.div_lt_of_lt_mul (by nlinarith)
  have hcard : (range 12).card • ((Q : ℝ) / 12) ≤ ((range Q).card : ℝ) := by
    rw [Finset.card_range, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith
  obtain ⟨k0, -, hk0⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to harc ⟨0, by simp⟩ hcard
  set F := (range Q).filter fun c => (c * P % Q) * 12 / Q = k0 with hF
  have hFne : F.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hk0
    exact_mod_cast this
  obtain ⟨c1, hc1⟩ := hFne
  have hc1' := Finset.mem_filter.1 hc1
  have hc1lt := Finset.mem_range.1 hc1'.1
  -- the arc bounds: `12 · (cP mod q) = q k0 + ρ` with `0 ≤ ρ < q`
  have harcb : ∀ c ∈ F, (Q : ℝ) * k0 ≤ 12 * ((c * P % Q : ℕ) : ℝ) ∧
      12 * ((c * P % Q : ℕ) : ℝ) < (Q : ℝ) * k0 + Q := by
    intro c hc
    have hc' := (Finset.mem_filter.1 hc).2
    have e := Nat.div_add_mod ((c * P % Q) * 12) Q
    have hm := Nat.mod_lt ((c * P % Q) * 12) hQ0
    rw [hc'] at e
    have e' : (Q : ℝ) * k0 + (((c * P % Q) * 12 % Q : ℕ) : ℝ) = ((c * P % Q : ℕ) : ℝ) * 12 := by
      exact_mod_cast e
    have hm' : (((c * P % Q) * 12 % Q : ℕ) : ℝ) < Q := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ (((c * P % Q) * 12 % Q : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  -- the injection `c ↦ (c − c₁) mod q`
  have hmaps : Set.MapsTo (fun c => (c + Q - c1) % Q) F ((range Q).filter fun c : ℕ =>
      |braceq (Q : ℝ) ((c : ℝ) * (P : ℝ))| ≤ (Q : ℝ) / 12) := by
    intro c hc
    have hclt := Finset.mem_range.1 (Finset.mem_filter.1 hc).1
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hQ0, ?_⟩
    have hb1 := harcb c hc
    have hb2 := harcb c1 hc1
    obtain ⟨u, hu⟩ : ∃ u, u = (c + Q - c1) % Q := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = c * P % Q := ⟨_, rfl⟩
    obtain ⟨v1, hv1⟩ : ∃ v1, v1 = c1 * P % Q := ⟨_, rfl⟩
    have hdvd : (Q : ℤ) ∣ (u : ℤ) * (P : ℤ) - ((v : ℤ) - (v1 : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hu, hv, hv1, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod,
        Nat.cast_sub (by omega)]
      push_cast
      rw [ZMod.natCast_self]
      ring
    obtain ⟨n, hn⟩ := hdvd
    have hn' : (u : ℝ) * P = ((v : ℝ) - v1) + (Q : ℝ) * n := by
      have h2 := congrArg (fun z : ℤ => (z : ℝ)) hn
      push_cast at h2
      linarith
    rw [← hv] at hb1
    rw [← hv1] at hb2
    rw [← hu, hn', braceq_add_int _ hQr.ne', braceq_of_mem _ _ hQr (by linarith) (by linarith),
      abs_le]
    constructor <;> linarith
  have hinj : Set.InjOn (fun c => (c + Q - c1) % Q) F := by
    intro a ha b hb hab
    simp only at hab
    have ha' := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hb' := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
    rw [show a + Q - c1 = a + (Q - c1) by omega, show b + Q - c1 = b + (Q - c1) by omega] at hab
    have hmod := Nat.ModEq.add_right_cancel' (Q - c1) hab
    unfold Nat.ModEq at hmod
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  calc (Q : ℝ) / 12 ≤ F.card := hk0
    _ ≤ _ := by exact_mod_cast hle

/-- **At least `q/12` good pairs `(c, d)`.** -/
theorem count_pairs {p g x r m k : ℕ} (h : Setting p g x r m k) :
    (2 : ℝ) ^ m / 12 ≤ ((range (2 ^ m) ×ˢ range (2 ^ m)).filter
      fun cd : ℕ × ℕ => IsGood p (2 ^ m) r cd.1 cd.2).card := by
  refine (count_c h).trans ?_
  have hle : ((range (2 ^ m)).filter fun c : ℕ =>
      |braceq (2 ^ m) ((c : ℝ) * ((p : ℝ) - 1))| ≤ (2 : ℝ) ^ m / 12).card ≤
      ((range (2 ^ m) ×ˢ range (2 ^ m)).filter
        fun cd : ℕ × ℕ => IsGood p (2 ^ m) r cd.1 cd.2).card := by
    apply Finset.card_le_card_of_injOn
      (fun c => (c, Classical.choose (exists_unique_d h c).exists))
    · intro c hc
      have hc' := Finset.mem_filter.1 hc
      have hspec := Classical.choose_spec (exists_unique_d h c).exists
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hc'.1, Finset.mem_range.2 hspec.1⟩, ?_⟩
      simp only [IsGood]
      push_cast
      exact ⟨hspec.2, hc'.2⟩
    · intro a _ b _ hab
      exact (Prod.ext_iff.1 hab).1
  exact_mod_cast hle

theorem count_thm : Count := fun _ _ _ _ _ _ h =>
  ⟨fun c _ => exists_unique_d h c, count_c h, count_pairs h⟩

end

end QCertBench.DLOG
