import QCertBench.JORDANGRAD.Registers

/-!
# JORDANGRAD: the readout tail

GAW17 Lemma 20's proof and AGGW22 Lemma 8's proof quote from Nielsen–Chuang (5.34) the tail
`Pr[|k - g| > κ/N] ≤ 1/(2(κ-1))`, which is a bound on the circle `ℝ/ℤ`, while `|k - g|` is a distance
on the line (issue JG-2). This file gives what the two proofs use, for every `n`:
* the tail on the circle is QPE's (CEMM App. C, `QPE.tail`), with the fractional phases apart
  (`tail_subset`);
* `‖g‖_∞ ≤ 1/3` keeps a wrapped outcome at circular distance at least `1/6 + 1/(2N)`
  (`safe_of_large`), so for `6k < N + 3` the line event is inside the circle event;
* the remaining cases are by hand: `k = 4` at `N = 16` has at most one wrapped point inside the
  circle window (`sum_four_sixteen`), and `N = 8` has at most four outcomes in the event
  (`sum_three_eight`); for `N ≤ 4` the event is empty.
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.QFT QCertBench.QPE Matrix

noncomputable section

variable {n : ℕ}

/-! ## The tail on the circle -/

/-- `QPE.tail` for a scalar `U` on no qubits: the amplitudes alone. -/
lemma tail_circle {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) (hφ : ∀ a : ℕ, φ ≠ a / 2 ^ n) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ y ∈ Finset.univ.filter
        (fun y : Qubits n => (k : ℝ) / 2 ^ n < circDist ((toNat y : ℝ) / 2 ^ n - φ)),
      ‖amp n φ (toNat y)‖ ^ 2 < (1 : ℝ) / (2 * k - 1) := by
  set e : ℂ := Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) with he
  have hee : e * star e = 1 := by
    rw [he, star_exp_two_pi, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let U : Op 0 := e • 1
  have hU : U ∈ unitaryGroup (Qubits 0) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one]
    show (e • (1 : Op 0)) * (star e • (1 : Op 0)) = 1
    rw [smul_mul_smul_comm, hee, one_smul, mul_one]
  let ψ : State 0 := ket 0
  have hψ : act U ψ = e • ψ := by
    show act (e • (1 : Op 0)) ψ = e • ψ
    rw [act_smul, act_one]
    rfl
  have hS : Setup n 0 U (fun j => controlled (U ^ 2 ^ (j : ℕ))) ψ φ :=
    ⟨hU, fun _ => rfl, hψ, h0, h1⟩
  have hψ1 : ‖ψ‖ = 1 := norm_ket _
  have h := (tail n 0 U _ ψ φ hS hφ).2 hψ1 k hk
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun y _ => ?_) h
  rw [outcomeProb_eq hS, hψ1, one_pow, mul_one]

lemma circDist_zero : circDist 0 = 0 := by
  simp [circDist]

/-- The tail on the circle over any set of outcomes on the circle farther than `k/2^n`. A fractional
phase has one outcome with nonzero amplitude, and that one is at distance `0`. -/
lemma tail_subset {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) {k : ℕ} (hk : 1 ≤ k) (S : Finset (Qubits n))
    (hS : ∀ b ∈ S, (k : ℝ) / 2 ^ n < circDist ((toNat b : ℝ) / 2 ^ n - φ)) :
    ∑ b ∈ S, ‖amp n φ (toNat b)‖ ^ 2 ≤ (1 : ℝ) / (2 * k - 1) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hfrac : ∃ a : ℕ, φ = a / 2 ^ n
  · obtain ⟨a, ha⟩ := hfrac
    have haN : a < 2 ^ n := by
      have : (a : ℝ) / 2 ^ n < 1 := ha ▸ h1
      rw [div_lt_one h2] at this
      exact_mod_cast this
    have hzero : ∀ b ∈ S, ‖amp n φ (toNat b)‖ ^ 2 = 0 := by
      intro b hb
      have hne : toNat b ≠ a := by
        intro he
        have := hS b hb
        rw [ha, he, sub_self, circDist_zero] at this
        have hp : (0 : ℝ) < (k : ℝ) / 2 ^ n := by positivity
        linarith
      rw [amp_eq_geo, ha, ← sub_div, geo_exact n haN (toNat_lt b), if_neg hne]
      simp
    rw [Finset.sum_eq_zero hzero]
    have : (0 : ℝ) < 2 * k - 1 := by linarith
    positivity
  · push Not at hfrac
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _)
      (tail_circle h0 h1 hfrac hk).le
    intro b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hS b hb⟩

/-- The distance on the circle is at least `min(|r|, 1 - |r|)`. -/
lemma le_circDist {r c : ℝ} (h1 : c ≤ |r|) (h2 : c ≤ 1 - |r|) : c ≤ circDist r := by
  rw [circDist]
  rcases eq_or_ne (round r) 0 with hz | hz
  · rw [hz, Int.cast_zero, sub_zero]
    exact h1
  · have hz1 : (1 : ℝ) ≤ |(round r : ℝ)| := by
      have : 1 ≤ |round r| := Int.one_le_abs hz
      exact_mod_cast this
    have htri : |(round r : ℝ)| ≤ |r - round r| + |r| := by
      have := abs_sub_le (round r : ℝ) r 0
      simp only [sub_zero] at this
      rwa [abs_sub_comm (round r : ℝ) r] at this
    linarith

/-! ## One amplitude -/

/-- CEMM (C3) with the shift by an integer `z`. -/
lemma amp_sq_le {φ : ℝ} {l : ℕ} (z : ℤ) {c : ℝ} (hc : 0 < c)
    (h1 : c ≤ |φ - (l : ℝ) / 2 ^ n - z|) (h2 : |φ - (l : ℝ) / 2 ^ n - z| ≤ 1 / 2) :
    ‖amp n φ l‖ ^ 2 ≤ 1 / (4 * (2 ^ n) ^ 2 * c ^ 2) := by
  set v := φ - (l : ℝ) / 2 ^ n - z with hv
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, abs_zero] at h1
    linarith
  have hamp : amp n φ l = geo n v := by
    rw [amp_eq_geo, ← geo_add_int n v z]
    congr 1
    rw [hv]
    ring
  rw [hamp]
  have hle := norm_geo_le (m := n) hv0 h2
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hb : 1 / ((2 : ℝ) ^ (n + 1) * |v|) ≤ 1 / (2 ^ (n + 1) * c) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))
  calc ‖geo n v‖ ^ 2 ≤ (1 / ((2 : ℝ) ^ (n + 1) * c)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hle.trans hb) 2
    _ = 1 / (4 * (2 ^ n) ^ 2 * c ^ 2) := by
        rw [pow_succ]
        field_simp
        ring

/-- `|sin πv| ≥ 1/2` for `1/6 ≤ |v| ≤ 1/2`. -/
lemma half_le_abs_sin {v : ℝ} (h1 : 1 / 6 ≤ |v|) (h2 : |v| ≤ 1 / 2) :
    1 / 2 ≤ |Real.sin (Real.pi * v)| := by
  have hπ := Real.pi_pos
  have hs : |Real.sin (Real.pi * v)| = Real.sin (Real.pi * |v|) := by
    have h3 : |Real.sin (Real.pi * v)| = |Real.sin (Real.pi * |v|)| := by
      rcases le_or_gt 0 v with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.sin_neg, abs_neg]
    rw [h3, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith))]
  rw [hs, ← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)

/-- For a wrapped point: `|α|² ≤ 4/N²` when `1/6 ≤ |φ - l/N - z| ≤ 1/2`. -/
lemma amp_sq_le_of_sin {φ : ℝ} {l : ℕ} (z : ℤ) (h1 : 1 / 6 ≤ |φ - (l : ℝ) / 2 ^ n - z|)
    (h2 : |φ - (l : ℝ) / 2 ^ n - z| ≤ 1 / 2) :
    ‖amp n φ l‖ ^ 2 ≤ 4 / (2 ^ n) ^ 2 := by
  set v := φ - (l : ℝ) / 2 ^ n - z with hv
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, abs_zero] at h1
    linarith
  have hamp : amp n φ l = geo n v := by
    rw [amp_eq_geo, ← geo_add_int n v z]
    congr 1
    rw [hv]
    ring
  rw [hamp]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hnum : ‖ex (2 ^ n * v) - 1‖ ≤ 2 := by
    calc ‖ex (2 ^ n * v) - 1‖ ≤ ‖ex (2 ^ n * v)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_ex, norm_one]; norm_num
  have hsin := half_le_abs_sin h1 h2
  have hle : ‖geo n v‖ ≤ 2 / 2 ^ n := by
    rw [norm_geo_of_ne (ex_ne_one hv0 h2), norm_ex_sub_one v]
    rw [div_le_div_iff₀ (by positivity) h2n]
    nlinarith [norm_nonneg (ex (2 ^ n * v) - 1)]
  calc ‖geo n v‖ ^ 2 ≤ (2 / 2 ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 4 / (2 ^ n) ^ 2 := by rw [div_pow]; norm_num

/-! ## The line and the circle -/

lemma gridPt_sub (b : Qubits n) (γ : ℝ) :
    gridPt b - γ = (toNat b : ℝ) / 2 ^ n - (γ + gridOffset n) := by
  rw [gridPt_eq]
  ring

lemma abs_gridPt_sub_le (b : Qubits n) {γ : ℝ} (hγ : |γ| ≤ 1 / 3) :
    |gridPt b - γ| ≤ gridOffset n + 1 / 3 :=
  (abs_sub _ _).trans (add_le_add (abs_gridPt_le b) hγ)

/-- For `6k < N + 3`, a line distance above `k/N` is a circle distance above `k/N`: a wrapped outcome
is at least `1/6 + 1/(2N)` from the phase on the circle. -/
lemma safe_of_large {k : ℕ} (hk : 6 * k < 2 ^ n + 3) (b : Qubits n) {γ : ℝ} (hγ : |γ| ≤ 1 / 3)
    (hb : (k : ℝ) / 2 ^ n < |gridPt b - γ|) :
    (k : ℝ) / 2 ^ n < circDist ((toNat b : ℝ) / 2 ^ n - (γ + gridOffset n)) := by
  rw [← gridPt_sub]
  have hr := abs_gridPt_sub_le b hγ
  have hoff := gridOffset_lt n
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hlt : (6 : ℝ) * k < 2 ^ n + 3 := by exact_mod_cast hk
  have hgap : (k : ℝ) / 2 ^ n < 1 - gridOffset n - 1 / 3 := by
    have e : 1 - gridOffset n - 1 / 3 = 1 / 6 + 1 / (2 * 2 ^ n) := by
      rw [gridOffset, pow_succ]
      field_simp
      ring
    rw [e, div_lt_iff₀ h2]
    field_simp
    linarith
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hb (lt_sub_iff_add_lt.2 (by linarith :
    (k : ℝ) / 2 ^ n + |gridPt b - γ| < 1)))
  exact hc1.trans_le (le_circDist (hc2.le.trans (min_le_left _ _))
    (hc2.le.trans (min_le_right _ _)))

/-- The phase is in `[0, 1)` once `n ≥ 3`. -/
lemma phase_bounds (hn : 3 ≤ n) {γ : ℝ} (hγ : |γ| ≤ 1 / 3) :
    5 / 48 ≤ γ + gridOffset n ∧ γ + gridOffset n < 5 / 6 := by
  have hs : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 hγ
  rw [gridOffset]
  constructor <;> linarith

/-! ## `N = 16`, `k = 4`: at most one wrapped point inside the window -/

lemma sum_four_sixteen {γ : ℝ} (hγ : |γ| ≤ 1 / 3) :
    ∑ b ∈ Finset.univ.filter (fun b : Qubits 4 => 4 / 2 ^ 4 < |gridPt b - γ|),
      ‖amp 4 (γ + gridOffset 4) (toNat b)‖ ^ 2 ≤ 1 / 6 := by
  set φ := γ + gridOffset 4 with hφ
  obtain ⟨hφ0, hφ1⟩ := phase_bounds (n := 4) (by norm_num) hγ
  rw [← hφ] at hφ0 hφ1
  have hoff : gridOffset 4 = 15 / 32 := by norm_num [gridOffset]
  obtain ⟨hγ1, hγ2⟩ := abs_le.1 hγ
  have hφl : 13 / 96 ≤ φ := by rw [hφ, hoff]; linarith
  have hφu : φ ≤ 77 / 96 := by rw [hφ, hoff]; linarith
  set E := Finset.univ.filter (fun b : Qubits 4 => 4 / 2 ^ 4 < |gridPt b - γ|) with hE
  have hr : ∀ b : Qubits 4, gridPt b - γ = (toNat b : ℝ) / 2 ^ 4 - φ := fun b => gridPt_sub b γ
  rw [← Finset.sum_filter_add_sum_filter_not E fun b => 3 / 4 ≤ |gridPt b - γ|]
  -- the points inside the window
  have hin : ∑ b ∈ E.filter (fun b => ¬ 3 / 4 ≤ |gridPt b - γ|),
      ‖amp 4 φ (toNat b)‖ ^ 2 ≤ (1 : ℝ) / (2 * ((4 : ℕ) : ℝ) - 1) := by
    refine tail_subset (by linarith) (by linarith) (by norm_num) _ fun b hb => ?_
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    have hb3 := (Finset.mem_filter.1 hb1).2
    rw [← hr]
    push Not at hb2
    have hb3' : ((4 : ℕ) : ℝ) / 2 ^ 4 < |gridPt b - γ| := by exact_mod_cast hb3
    obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hb3' (by norm_num; linarith :
      ((4 : ℕ) : ℝ) / 2 ^ 4 < 1 - |gridPt b - γ|))
    exact hc1.trans_le (le_circDist (hc2.le.trans (min_le_left _ _))
      (hc2.le.trans (min_le_right _ _)))
  -- the wrapped points: at most one, on one side
  have hrange : ∀ b : Qubits 4, 3 / 4 ≤ |(toNat b : ℝ) / 2 ^ 4 - φ| →
      (toNat b = 0 ∧ 3 / 4 ≤ φ) ∨ (toNat b = 15 ∧ φ ≤ 3 / 16) := by
    intro b hb
    have hlt : ((toNat b : ℕ) : ℝ) < 16 := by exact_mod_cast toNat_lt b
    have hl0 : (0 : ℝ) ≤ toNat b := Nat.cast_nonneg _
    rcases le_abs.1 hb with h | h
    · right
      norm_num at h
      have h15 : (14 : ℝ) < toNat b := by linarith
      have h15' : 14 < toNat b := by exact_mod_cast h15
      have h16 : toNat b < 16 := by exact_mod_cast hlt
      have : toNat b = 15 := by omega
      refine ⟨this, ?_⟩
      rw [this] at h
      norm_num at h
      linarith
    · left
      norm_num at h
      have h1 : (toNat b : ℝ) < 1 := by linarith
      have h1' : toNat b < 1 := by exact_mod_cast h1
      have : toNat b = 0 := by omega
      refine ⟨this, ?_⟩
      rw [this] at h
      norm_num at h
      linarith
  have hout : ∑ b ∈ E.filter (fun b => 3 / 4 ≤ |gridPt b - γ|),
      ‖amp 4 φ (toNat b)‖ ^ 2 ≤ 1 / 64 := by
    have hcard : (E.filter (fun b => 3 / 4 ≤ |gridPt b - γ|)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro b hb b' hb'
      have h1 := hrange b (by rw [← hr]; exact (Finset.mem_filter.1 hb).2)
      have h2 := hrange b' (by rw [← hr]; exact (Finset.mem_filter.1 hb').2)
      apply toNat_injective
      rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
      · rw [h1, h2]
      · linarith
      · linarith
      · rw [h1, h2]
    have hpt : ∀ b ∈ E.filter (fun b => 3 / 4 ≤ |gridPt b - γ|),
        ‖amp 4 φ (toNat b)‖ ^ 2 ≤ 1 / 64 := by
      intro b hb
      have hb' := (Finset.mem_filter.1 hb).2
      rw [hr] at hb'
      have hle : |(toNat b : ℝ) / 2 ^ 4 - φ| ≤ 77 / 96 := by
        have := abs_gridPt_sub_le b hγ
        rw [hr, hoff] at this
        linarith
      have hz : ∃ z : ℤ, 1 / 6 ≤ |φ - ((toNat b : ℕ) : ℝ) / 2 ^ 4 - z| ∧
          |φ - ((toNat b : ℕ) : ℝ) / 2 ^ 4 - z| ≤ 1 / 2 := by
        rcases le_abs.1 hb' with h | h
        · refine ⟨-1, ?_⟩
          have e : φ - ((toNat b : ℕ) : ℝ) / 2 ^ 4 - ((-1 : ℤ) : ℝ) =
              1 - ((toNat b : ℝ) / 2 ^ 4 - φ) := by
            push_cast
            ring
          rw [e, abs_of_nonneg (by linarith [le_abs_self ((toNat b : ℝ) / 2 ^ 4 - φ)])]
          have := le_abs_self ((toNat b : ℝ) / 2 ^ 4 - φ)
          constructor <;> linarith
        · refine ⟨1, ?_⟩
          have e : φ - ((toNat b : ℕ) : ℝ) / 2 ^ 4 - ((1 : ℤ) : ℝ) =
              -(1 - (-((toNat b : ℝ) / 2 ^ 4 - φ))) := by
            push_cast
            ring
          have hn := neg_abs_le ((toNat b : ℝ) / 2 ^ 4 - φ)
          rw [e, abs_neg, abs_of_nonneg (by linarith)]
          constructor <;> linarith
      obtain ⟨z, hz1, hz2⟩ := hz
      have := amp_sq_le_of_sin z hz1 hz2
      norm_num at this ⊢
      linarith
    calc _ ≤ ∑ _b ∈ E.filter (fun b => 3 / 4 ≤ |gridPt b - γ|), (1 : ℝ) / 64 :=
          Finset.sum_le_sum hpt
      _ = ((E.filter (fun b => 3 / 4 ≤ |gridPt b - γ|)).card : ℝ) * (1 / 64) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / 64) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact_mod_cast hcard
      _ = 1 / 64 := by norm_num
  norm_num at hin hout ⊢
  linarith

/-! ## `N = 8`: at most four outcomes in the event -/

lemma sum_three_eight {φ : ℝ} (hφ0 : 5 / 48 ≤ φ) (hφ1 : φ ≤ 37 / 48) :
    ∑ y : Qubits 3, (if 3 / 2 ^ 3 < |(toNat y : ℝ) / 2 ^ 3 - φ| then ‖amp 3 φ (toNat y)‖ ^ 2 else 0) ≤
      1 / 6 := by
  set G : ℕ → ℝ := fun t =>
    if 3 / 2 ^ 3 < |(t : ℝ) / 2 ^ 3 - φ| then ‖amp 3 φ t‖ ^ 2 else 0 with hG
  have hzero : ∀ t : ℕ, |(t : ℝ) / 2 ^ 3 - φ| ≤ 3 / 8 → G t = 0 := by
    intro t ht
    simp only [hG]
    rw [if_neg]
    rw [not_lt]
    norm_num at ht ⊢
    exact ht
  have hbd : ∀ (t : ℕ) (c : ℝ), 0 < c → c ≤ 3 / 8 → |(t : ℝ) / 2 ^ 3 - φ| ≤ 1 - c →
      G t ≤ 1 / (4 * ((2 : ℝ) ^ 3) ^ 2 * c ^ 2) := by
    intro t c hc0 hc1 ht
    simp only [hG]
    split_ifs with h
    · have h' : 3 / 8 < |(t : ℝ) / 2 ^ 3 - φ| := by norm_num at h ⊢; exact h
      rcases le_or_gt |(t : ℝ) / 2 ^ 3 - φ| (1 / 2) with hhalf | hhalf
      · refine amp_sq_le 0 hc0 ?_ ?_
        · rw [Int.cast_zero, sub_zero, abs_sub_comm]
          linarith
        · rw [Int.cast_zero, sub_zero, abs_sub_comm]
          exact hhalf
      · rcases le_abs.1 hhalf.le with hs | hs
        · refine amp_sq_le (-1) hc0 ?_ ?_ <;>
            · have e : φ - (t : ℝ) / 2 ^ 3 - ((-1 : ℤ) : ℝ) = 1 - ((t : ℝ) / 2 ^ 3 - φ) := by
                push_cast
                ring
              have hu := (le_abs_self ((t : ℝ) / 2 ^ 3 - φ)).trans ht
              rw [e, abs_of_nonneg (by linarith)]
              linarith
        · refine amp_sq_le 1 hc0 ?_ ?_ <;>
            · have e : φ - (t : ℝ) / 2 ^ 3 - ((1 : ℤ) : ℝ) = -(1 - (φ - (t : ℝ) / 2 ^ 3)) := by
                push_cast
                ring
              have hu := (neg_abs_le ((t : ℝ) / 2 ^ 3 - φ))
              have hu' := ht
              rw [e, abs_neg, abs_of_nonneg (by linarith)]
              linarith
    · positivity
  have hsum : ∑ y : Qubits 3,
      (if 3 / 2 ^ 3 < |(toNat y : ℝ) / 2 ^ 3 - φ| then ‖amp 3 φ (toNat y)‖ ^ 2 else 0) =
      G 0 + G 1 + G 2 + G 3 + G 4 + G 5 + G 6 + G 7 := by
    have := sum_qubits_toNat (m := 3) G
    rw [show (2 : ℕ) ^ 3 = 8 from rfl] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    exact this
  rw [hsum]
  have habs : ∀ {t c : ℝ}, -c ≤ t - φ → t - φ ≤ c → |t - φ| ≤ c := fun h1 h2 => abs_le.2 ⟨h1, h2⟩
  rcases le_or_gt (1 / 2) φ with hA | hA
  · -- `φ ≥ 1/2`: the outcomes `0, 1, 2, 3`
    have h0 := hbd 0 (11 / 48) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
    have h1 := hbd 1 (17 / 48) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
    have h2 := hbd 2 (3 / 8) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
    have h3 := hbd 3 (3 / 8) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
    have h4 := hzero 4 (habs (by norm_num; linarith) (by norm_num; linarith))
    have h5 := hzero 5 (habs (by norm_num; linarith) (by norm_num; linarith))
    have h6 := hzero 6 (habs (by norm_num; linarith) (by norm_num; linarith))
    have h7 := hzero 7 (habs (by norm_num; linarith) (by norm_num; linarith))
    norm_num at h0 h1 h2 h3
    rw [h4, h5, h6, h7]
    norm_num
    linarith
  · rcases le_or_gt φ (3 / 8) with hB | hB
    · -- `φ ≤ 3/8`: the outcomes `4, 5, 6, 7`
      have h0 := hzero 0 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h1 := hzero 1 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h2 := hzero 2 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h3 := hzero 3 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h4 := hbd 4 (3 / 8) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
      have h5 := hbd 5 (3 / 8) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
      have h6 := hbd 6 (17 / 48) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
      have h7 := hbd 7 (11 / 48) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
      norm_num at h4 h5 h6 h7
      rw [h0, h1, h2, h3]
      norm_num
      linarith
    · -- `3/8 < φ < 1/2`: the outcomes `0` and `7`
      have h0 := hbd 0 (3 / 8) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
      have h1 := hzero 1 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h2 := hzero 2 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h3 := hzero 3 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h4 := hzero 4 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h5 := hzero 5 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h6 := hzero 6 (habs (by norm_num; linarith) (by norm_num; linarith))
      have h7 := hbd 7 (3 / 8) (by norm_num) (by norm_num) (habs (by norm_num; linarith) (by norm_num; linarith))
      norm_num at h0 h7
      rw [h1, h2, h3, h4, h5, h6]
      norm_num
      linarith

/-! ## The tail on the line, for every `n` -/

/-- **The ideal readout on one register**: for `|γ| ≤ 1/3` and every `n`, the outcomes with
`|x(b) - γ| > 4/N` have probability at most `1/6`, and those with `|x(b) - γ| > 3/N` at most `1/4`. -/
theorem readout_tail (n : ℕ) {γ : ℝ} (hγ : |γ| ≤ 1 / 3) :
    ∑ b ∈ Finset.univ.filter (fun b : Qubits n => 4 / 2 ^ n < |gridPt b - γ|),
        ‖amp n (γ + gridOffset n) (toNat b)‖ ^ 2 ≤ 1 / 6 ∧
    ∑ b ∈ Finset.univ.filter (fun b : Qubits n => 3 / 2 ^ n < |gridPt b - γ|),
        ‖amp n (γ + gridOffset n) (toNat b)‖ ^ 2 ≤ 1 / 4 := by
  have hmono : (∑ b ∈ Finset.univ.filter (fun b : Qubits n => 4 / 2 ^ n < |gridPt b - γ|),
      ‖amp n (γ + gridOffset n) (toNat b)‖ ^ 2) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Qubits n => 3 / 2 ^ n < |gridPt b - γ|),
        ‖amp n (γ + gridOffset n) (toNat b)‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => sq_nonneg _
    have h := (Finset.mem_filter.1 hb).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt ?_ h⟩
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rcases lt_or_ge n 3 with hn | hn
  · -- `N ≤ 4`: the events are empty
    have hempty : ∀ b : Qubits n, ¬ 3 / 2 ^ n < |gridPt b - γ| := by
      intro b
      rw [not_lt]
      refine (abs_gridPt_sub_le b hγ).trans ?_
      interval_cases n <;> norm_num [gridOffset]
    have h0 : ∑ b ∈ Finset.univ.filter (fun b : Qubits n => 3 / 2 ^ n < |gridPt b - γ|),
        ‖amp n (γ + gridOffset n) (toNat b)‖ ^ 2 = 0 := by
      rw [Finset.filter_false_of_mem fun b _ => hempty b, Finset.sum_empty]
    rw [h0] at hmono ⊢
    constructor <;> linarith
  · obtain ⟨hφ0, hφ1⟩ := phase_bounds hn hγ
    rcases Nat.lt_or_ge n 5 with hn5 | hn5
    · have hn34 : n = 3 ∨ n = 4 := by omega
      rcases hn34 with rfl | rfl
      · -- `N = 8`
        have hsum := sum_three_eight hφ0 (by
          have : gridOffset 3 = 7 / 16 := by norm_num [gridOffset]
          obtain ⟨_, h2⟩ := abs_le.1 hγ
          rw [this]
          linarith)
        have heq : ∑ b ∈ Finset.univ.filter (fun b : Qubits 3 => 3 / 2 ^ 3 < |gridPt b - γ|),
            ‖amp 3 (γ + gridOffset 3) (toNat b)‖ ^ 2 ≤ 1 / 6 := by
          rw [Finset.sum_filter]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) hsum
          rw [gridPt_sub]
        constructor
        · linarith
        · linarith
      · -- `N = 16`
        refine ⟨sum_four_sixteen hγ, ?_⟩
        have h := tail_subset (n := 4) (φ := γ + gridOffset 4) (by linarith) (by linarith)
          (k := 3) (by norm_num)
          (Finset.univ.filter fun b : Qubits 4 => 3 / 2 ^ 4 < |gridPt b - γ|) (fun b hb => ?_)
        · norm_num at h ⊢
          linarith
        · have h' := (Finset.mem_filter.1 hb).2
          exact safe_of_large (k := 3) (by norm_num) b hγ (by exact_mod_cast h')
    · -- `N ≥ 32`
      have hN : 32 ≤ 2 ^ n := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn5
      have key : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
          ∑ b ∈ Finset.univ.filter (fun b : Qubits n => (k : ℝ) / 2 ^ n < |gridPt b - γ|),
            ‖amp n (γ + gridOffset n) (toNat b)‖ ^ 2 ≤ (1 : ℝ) / (2 * k - 1) := by
        intro k hk1 hk4
        refine tail_subset (by linarith) (by linarith) hk1 _ fun b hb => ?_
        exact safe_of_large (by omega) b hγ (Finset.mem_filter.1 hb).2
      have h4 := key 4 (by norm_num) le_rfl
      have h3 := key 3 (by norm_num) (by norm_num)
      norm_num at h4 h3 ⊢
      constructor <;> linarith

end

end QCertBench.JORDANGRAD
