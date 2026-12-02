import QCertBench.ORDERFIND.Prob

/-!
# ORDERFIND: the order, (5.11)–(5.13), uniqueness, continued fractions and the candidate

* `checked`: `1 ≤ r < n` (`r ∣ φ(n) < n`), `x^r ≡ 1`, and `x^{r'} ≡ 1 ⇒ r ∣ r'`.
* `closeness`: (5.11) ⟺ (5.12) (a residue of absolute value `< q/2` is `{·}_q`), and (5.12) ⇒ (5.13).
* `unique`: two distinct fractions with denominators `< n` differ by at least `1/(den·den') > 1/n² ≥ 1/q`.
* `convergent`: Legendre's theorem (Mathlib's `Real.exists_rat_eq_convergent`), since
  `1/2q ≤ 1/2n² < 1/2den²`.
* `candidate`: `d/r` with `gcd(d, r) = 1` has denominator `r < n` and is the unique such fraction.
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

/-! ## The order -/

theorem ord_facts (n x b : ℕ) (hn : 2 ≤ n) (hxb : x * b ≡ 1 [MOD n]) :
    0 < ord n x ∧ ord n x < n ∧ x ^ ord n x ≡ 1 [MOD n] ∧
      ∀ r' : ℕ, x ^ r' ≡ 1 [MOD n] → ord n x ∣ r' := by
  have : NeZero n := ⟨by omega⟩
  have hx : Nat.Coprime x n := Nat.coprime_of_mul_modEq_one b hxb
  have hu : ((ZMod.unitOfCoprime x hx : (ZMod n)ˣ) : ZMod n) = x := ZMod.coe_unitOfCoprime x hx
  have hord : ord n x = orderOf (ZMod.unitOfCoprime x hx) := by rw [ord, ← hu, orderOf_units]
  have hpow : ∀ r' : ℕ, x ^ r' ≡ 1 [MOD n] ↔ (x : ZMod n) ^ r' = 1 := by
    intro r'
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hord]; exact orderOf_pos _
  · rw [hord]
    have h1 := orderOf_dvd_card (G := (ZMod n)ˣ) (x := ZMod.unitOfCoprime x hx)
    rw [ZMod.card_units_eq_totient] at h1
    exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) h1)
      (Nat.totient_lt n (by omega))
  · rw [hpow, ord]; exact pow_orderOf_eq_one _
  · intro r' h
    rw [hpow] at h
    exact orderOf_dvd_of_pow_eq_one h

/-- **The claim `Checked`.** -/
theorem checked_claim : Checked := by
  intro ℓ L N x b hS
  exact ord_facts (toNat N) x b hS.1 hS.2.1

/-! ## (5.11)–(5.13) -/

theorem symRes_bounds (q : ℕ) (hq : 0 < q) (v : ℤ) :
    -(q : ℤ) < 2 * symRes q v ∧ 2 * symRes q v ≤ q := by
  have h0 := Int.emod_nonneg v (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos v (by exact_mod_cast hq : (0 : ℤ) < q)
  unfold symRes
  split_ifs with h <;> constructor <;> omega

/-- **The claim `Closeness`.** -/
theorem closeness : Closeness := by
  intro q r hr hrq c
  have hq : 0 < q := by omega
  refine ⟨⟨fun h => ?_, fun ⟨d, hd⟩ => ?_⟩, fun d hd => ?_⟩
  · -- `{rc}_q = rc − dq` for `d = ⌊rc/q⌋` or `⌊rc/q⌋ + 1`
    set v : ℤ := ((r * c : ℕ) : ℤ)
    have hdef := Int.emod_def v q
    unfold symRes at h
    split_ifs at h with h'
    · exact ⟨v / q, by rw [show v - v / q * q = v % q by rw [hdef]; ring]; exact h⟩
    · exact ⟨v / q + 1, by
        rw [show v - (v / q + 1) * q = v % q - q by rw [hdef]; ring]; exact h⟩
  · -- a residue of absolute value below `q/2` is `{·}_q`
    set v : ℤ := ((r * c : ℕ) : ℤ)
    have hb := symRes_bounds q hq v
    have hm : symRes q v ≡ v - d * q [ZMOD q] := by
      refine (symRes_modEq q v).trans ?_
      rw [Int.ModEq, Int.sub_emod, Int.mul_emod_left, sub_zero, Int.emod_emod_of_dvd _ dvd_rfl]
    have hdvd : (q : ℤ) ∣ symRes q v - (v - d * q) := (Int.ModEq.dvd hm.symm)
    have habs : |symRes q v - (v - d * q)| < q := by
      rw [abs_lt]; constructor <;> cases abs_cases (v - d * q) <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    rw [show symRes q v = v - d * q by linarith]
    exact hd
  · -- (5.13)
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hrr : (0 : ℝ) < r := by exact_mod_cast hr
    have hd' : |((r * c : ℕ) : ℝ) - (d : ℝ) * q| * 2 ≤ r := by exact_mod_cast hd
    rw [show (c : ℝ) / q - d / r = (((r * c : ℕ) : ℝ) - d * q) / (r * q) by
      push_cast; field_simp, abs_div, abs_of_pos (mul_pos hrr hqr), div_le_div_iff₀
        (mul_pos hrr hqr) (by positivity)]
    nlinarith [abs_nonneg (((r * c : ℕ) : ℝ) - (d : ℝ) * q)]

/-! ## Uniqueness, continued fractions -/

/-- Two distinct fractions differ by at least `1/(den·den')`. -/
theorem abs_sub_ge (p p' : ℚ) (h : p ≠ p') :
    1 / ((p.den : ℝ) * p'.den) ≤ |(p : ℝ) - p'| := by
  have hd : (0 : ℝ) < p.den := by exact_mod_cast p.pos
  have hd' : (0 : ℝ) < p'.den := by exact_mod_cast p'.pos
  have hz : ((p - p') * (p.den * p'.den) : ℚ) = (p.num * p'.den - p'.num * p.den : ℤ) := by
    rw [sub_mul]
    nth_rewrite 1 [← Rat.num_div_den p]
    nth_rewrite 2 [← Rat.num_div_den p']
    push_cast
    field_simp
  have hne : (p.num * p'.den - p'.num * p.den : ℤ) ≠ 0 := by
    intro h0
    apply h
    have : ((p - p') * (p.den * p'.den) : ℚ) = 0 := by rw [hz, h0]; simp
    have hpos : ((p.den : ℚ) * p'.den) ≠ 0 := by positivity
    have := (mul_eq_zero.1 this).resolve_right hpos
    linarith
  have h1 : (1 : ℝ) ≤ |((p.num * p'.den - p'.num * p.den : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hz' : ((p : ℝ) - p') * (p.den * p'.den) = ((p.num * p'.den - p'.num * p.den : ℤ) : ℝ) := by
    exact_mod_cast hz
  have hpq : (p : ℝ) - p' =
      ((p.num * p'.den - p'.num * p.den : ℤ) : ℝ) / ((p.den : ℝ) * p'.den) := by
    rw [eq_div_iff (by positivity)]; exact hz'
  rw [hpq, abs_div, abs_of_pos (mul_pos hd hd')]
  exact div_le_div_of_nonneg_right h1 (mul_pos hd hd').le

/-- **The claim `Unique`.** -/
theorem unique : Unique := by
  intro n q hq c p p' hp hp' h1 h2
  by_contra hne
  have hn : 1 ≤ n := by have := p.pos; omega
  have hqpos : (0 : ℝ) < q := by
    have : 0 < q := lt_of_lt_of_le (by positivity) hq
    exact_mod_cast this
  have hge := abs_sub_ge p p' hne
  have hle : |(p : ℝ) - p'| ≤ 1 / q := by
    calc |(p : ℝ) - p'| ≤ |(c : ℝ) / q - p| + |(c : ℝ) / q - p'| := by
          rw [show (p : ℝ) - p' = ((c : ℝ) / q - p') - ((c : ℝ) / q - p) by ring]
          exact (abs_sub _ _).trans (by rw [add_comm])
      _ ≤ 1 / (2 * q) + 1 / (2 * q) := add_le_add h1 h2
      _ = 1 / q := by field_simp; ring
  have hden : ((p.den : ℝ) * p'.den) < q := by
    have : p.den * p'.den < n ^ 2 := by
      calc p.den * p'.den < n * n := Nat.mul_lt_mul'' hp hp'
        _ = n ^ 2 := by ring
    exact_mod_cast lt_of_lt_of_le this hq
  have hdpos : (0 : ℝ) < (p.den : ℝ) * p'.den := by
    have := p.pos; have := p'.pos; positivity
  have : 1 / (q : ℝ) < 1 / ((p.den : ℝ) * p'.den) := one_div_lt_one_div_of_lt hdpos hden
  linarith

/-- **The claim `Convergent`** (Legendre's theorem). -/
theorem convergent : Convergent := by
  intro n q hq c p hp h
  apply Real.exists_rat_eq_convergent
  have hpd : (0 : ℝ) < p.den := by exact_mod_cast p.pos
  have hlt : (p.den : ℝ) ^ 2 < q := by
    have : p.den ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hp (by norm_num)
    exact_mod_cast lt_of_lt_of_le this hq
  calc |(c : ℝ) / q - p| ≤ 1 / (2 * q) := h
    _ < 1 / (2 * (p.den : ℝ) ^ 2) := by
      apply one_div_lt_one_div_of_lt (by positivity); linarith

/-! ## The candidate -/

theorem den_div_of_coprime (d r : ℕ) (hr : 0 < r) (hd : Nat.Coprime d r) :
    ((d : ℚ) / r).den = r := by
  have h := Rat.den_div_eq_of_coprime (a := (d : ℤ)) (b := (r : ℤ)) (by exact_mod_cast hr)
    (by simpa using hd)
  have h2 : ((d : ℤ) : ℚ) / ((r : ℤ) : ℚ) = (d : ℚ) / r := by push_cast; rfl
  rw [h2] at h
  exact_mod_cast h

/-- **The claim `Candidate`.** -/
theorem candidate : Candidate := by
  intro ℓ L N x b hS c d hcd hcop
  obtain ⟨hN, hxb, hq1, hq2⟩ := hS
  obtain ⟨hr, hrn, -, -⟩ := ord_facts (toNat N) x b hN hxb
  set r := ord (toNat N) x
  set n := toNat N
  have hrq : r < 2 ^ L := by nlinarith
  have hclose := (closeness (2 ^ L) r hr hrq c).2 d (by exact_mod_cast hcd)
  have hden : ((d : ℚ) / r).den = r := den_div_of_coprime d r hr hcop
  have hex : ∃ p : ℚ, p.den < n ∧ |(c : ℝ) / (2 ^ L : ℕ) - p| ≤ 1 / (2 * (2 ^ L : ℕ)) :=
    ⟨(d : ℚ) / r, by rw [hden]; exact hrn, by push_cast at hclose ⊢; exact hclose⟩
  rw [cand, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq := unique n (2 ^ L) hq1 c _ ((d : ℚ) / r) hspec.1 (by rw [hden]; exact hrn) hspec.2
    (by push_cast at hclose ⊢; exact hclose)
  rw [heq, hden]

end

end QCertBench.ORDERFIND
