import QCertBench.PWGIBBS.Spectral

/-!
# PWGIBBS: Eq. (2), `F_k`, the cooling schedule and the relative error `O(ε)`

All four are statements about `Z(β) = ∑_a e^{−βE_a}` (`partZ_eq`).
* `eq2`: telescoping.
* `fkExpect`: `Z(β')/Z(β) = ∑_a (e^{−βE_a}/Z(β)) e^{−(β'−β)E_a}`, and the trace form through
  `e^{−βH} = V diag V*`.
* `schedule`: `e^{−ΔE_a} ≥ e^{−Δ E_max} ≥ 1/2` for `0 ≤ Δ ≤ ln 2/E_max`.
* `relErr` with `C = 16`: with `x_k = F̂_k/F_k − 1`, `|x_k| ≤ 2ε/ℓ`, so
  `|∏(1 + x_k) − 1| ≤ ∏(1 + |x_k|) − 1 ≤ e^{2ε} − 1 ≤ 2ε e^{2ε} ≤ 2e²ε < 16ε` for `ε ≤ 1`.
-/

namespace QCertBench.PWGIBBS

open QCertBench.CIRCUIT Matrix

noncomputable section

variable {q : ℕ} {H : Op q} {u : OrthonormalBasis (Qubits q) ℂ (State q)} {E : Qubits q → ℝ}

theorem eq2 : Eq2 := by
  intro q H u E Emax hS b hb0 k
  have hE := hS.1
  induction k with
  | zero => rw [Finset.prod_range_zero, mul_one, hb0, partZ_zero hE]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    field_simp [(partZ_pos hE (b k)).ne']

lemma ratio_eq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (b b' : ℝ) :
    partZ H b' / partZ H b =
      ∑ a, Real.exp (-(b * E a)) / partZ H b * Real.exp (-((b' - b) * E a)) := by
  rw [partZ_eq hE b', Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

lemma trace_conj_diag (u : OrthonormalBasis (Qubits q) ℂ (State q)) (d : Qubits q → ℂ) :
    trace (bmat u * diagonal d * star (bmat u)) = ∑ a, d a := by
  rw [trace_mul_comm, ← mul_assoc, star_bmat_mul, one_mul, trace_diagonal]

theorem fkExpect : FkExpect := by
  intro q H u E Emax hS b b'
  have hE := hS.1
  refine ⟨ratio_eq hE b b', ?_⟩
  have hprod : gibbs H b * boltz H (b' - b) = bmat u * diagonal (fun a =>
      ((Real.exp (-(b * E a)) / partZ H b * Real.exp (-((b' - b) * E a)) : ℝ) : ℂ)) *
        star (bmat u) := by
    rw [gibbs, boltz_conj hE, boltz_conj hE, Matrix.smul_mul]
    have h1 : bmat u * diagonal (fun a => ((Real.exp (-(b * E a)) : ℝ) : ℂ)) * star (bmat u) *
        (bmat u * diagonal (fun a => ((Real.exp (-((b' - b) * E a)) : ℝ) : ℂ)) * star (bmat u)) =
        bmat u * (diagonal (fun a => ((Real.exp (-(b * E a)) : ℝ) : ℂ)) *
          diagonal (fun a => ((Real.exp (-((b' - b) * E a)) : ℝ) : ℂ))) * star (bmat u) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (bmat u)) (bmat u), star_bmat_mul, Matrix.one_mul]
    have hd : (fun a => ((Real.exp (-(b * E a)) / partZ H b * Real.exp (-((b' - b) * E a)) : ℝ) :
        ℂ)) = ((partZ H b : ℂ))⁻¹ • fun a => ((Real.exp (-(b * E a)) : ℝ) : ℂ) *
          ((Real.exp (-((b' - b) * E a)) : ℝ) : ℂ) := by
      funext a
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [h1, diagonal_mul_diagonal, hd, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hprod, trace_conj_diag, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact ratio_eq hE b b'

lemma half_le_ratio (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) {Emax : ℝ}
    (hEs : ∀ a, 0 < E a ∧ E a < Emax) (b Δ : ℝ) (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ Real.log 2 / Emax) :
    1 / 2 ≤ partZ H (b + Δ) / partZ H b := by
  have hEmax : 0 < Emax := Emax_pos hEs
  have hZ := partZ_pos hE b
  rw [le_div_iff₀ hZ, partZ_eq hE, partZ_eq hE, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hle : Δ * E a ≤ Real.log 2 := by
    calc Δ * E a ≤ Δ * Emax := mul_le_mul_of_nonneg_left (hEs a).2.le hΔ
      _ ≤ Real.log 2 / Emax * Emax := mul_le_mul_of_nonneg_right hΔ' hEmax.le
      _ = Real.log 2 := div_mul_cancel₀ _ hEmax.ne'
  have hhalf : 1 / 2 ≤ Real.exp (-(Δ * E a)) := by
    calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      _ ≤ Real.exp (-(Δ * E a)) := Real.exp_le_exp.2 (neg_le_neg hle)
  have hsplit : Real.exp (-((b + Δ) * E a)) = Real.exp (-(b * E a)) * Real.exp (-(Δ * E a)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit]
  have := Real.exp_pos (-(b * E a))
  nlinarith

theorem schedule : Schedule := by
  intro q H u E Emax hS
  obtain ⟨hE, hEs⟩ := hS
  have hEmax : 0 < Emax := Emax_pos hEs
  refine ⟨fun b Δ hΔ hΔ' => half_le_ratio hE hEs b Δ hΔ hΔ', ?_⟩
  intro β hβ Δ ℓ sch
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hΔpos : 0 < Δ := div_pos hlog hEmax
  have hkΔ : ∀ k : ℕ, k < ℓ → (k : ℝ) * Δ < β := by
    intro k hk
    have h1 : (k : ℝ) < Emax * β / Real.log 2 := Nat.lt_ceil.1 hk
    calc (k : ℝ) * Δ < Emax * β / Real.log 2 * Δ := mul_lt_mul_of_pos_right h1 hΔpos
      _ = β := by simp only [Δ]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sch, Nat.cast_zero, zero_mul]
    exact min_eq_left hβ.le
  · have h1 : Emax * β / Real.log 2 ≤ ℓ := Nat.le_ceil _
    have h2 : β ≤ (ℓ : ℝ) * Δ := by
      calc β = Emax * β / Real.log 2 * Δ := by simp only [Δ]; field_simp
        _ ≤ (ℓ : ℝ) * Δ := mul_le_mul_of_nonneg_right h1 hΔpos.le
    exact min_eq_right h2
  · intro k hk
    have hk' := hkΔ k hk
    simp only [sch, min_eq_left hk'.le]
    refine lt_min ?_ hk'
    push_cast
    linarith
  · intro k hk
    have hk' := hkΔ k hk
    have hsk : sch k = k * Δ := min_eq_left hk'.le
    have hd0 : 0 ≤ sch (k + 1) - sch k := by
      rw [hsk]
      simp only [sch]
      refine sub_nonneg.2 (le_min ?_ hk'.le)
      push_cast
      linarith
    have hd1 : sch (k + 1) - sch k ≤ Real.log 2 / Emax := by
      rw [hsk]
      simp only [sch]
      have : min (((k + 1 : ℕ) : ℝ) * Δ) β ≤ ((k + 1 : ℕ) : ℝ) * Δ := min_le_left _ _
      push_cast at this ⊢
      show _ ≤ Δ
      linarith
    have h := half_le_ratio hE hEs (sch k) _ hd0 hd1
    rwa [add_sub_cancel] at h

/-! ## The relative error -/

lemma prod_err (F G δ : ℕ → ℝ) (hF : ∀ k, 0 < F k)
    (hG : ∀ k, |G k - F k| ≤ δ k * F k) (n : ℕ) :
    |∏ k ∈ Finset.range n, G k - ∏ k ∈ Finset.range n, F k| ≤
      (∏ k ∈ Finset.range n, (1 + δ k) - 1) * ∏ k ∈ Finset.range n, F k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    set P := ∏ k ∈ Finset.range n, F k
    set Q := ∏ k ∈ Finset.range n, (1 + δ k)
    set R := ∏ k ∈ Finset.range n, G k
    have hP : 0 ≤ P := Finset.prod_nonneg fun k _ => (hF k).le
    have hGn : |G n| ≤ (1 + δ n) * F n := by
      have h1 := hG n
      have h2 : |G n| ≤ |G n - F n| + |F n| := by
        have := abs_add_le (G n - F n) (F n)
        rwa [sub_add_cancel] at this
      rw [abs_of_pos (hF n)] at h2
      linarith
    have hsplit : R * G n - P * F n = (R - P) * G n + P * (G n - F n) := by ring
    rw [hsplit]
    calc |(R - P) * G n + P * (G n - F n)|
        ≤ |R - P| * |G n| + P * |G n - F n| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hP]
      _ ≤ ((Q - 1) * P) * ((1 + δ n) * F n) + P * (δ n * F n) := by
          have hQ1 : 0 ≤ (Q - 1) * P := (abs_nonneg _).trans ih
          have t1 : |R - P| * |G n| ≤ ((Q - 1) * P) * ((1 + δ n) * F n) :=
            mul_le_mul ih hGn (abs_nonneg _) hQ1
          have t2 : P * |G n - F n| ≤ P * (δ n * F n) := mul_le_mul_of_nonneg_left (hG n) hP
          linarith
      _ = (Q * (1 + δ n) - 1) * (P * F n) := by ring

lemma exp_sub_one_le (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have he := Real.exp_pos y
  have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

theorem relErr : RelErr := by
  refine ⟨16, ?_⟩
  intro q H u E Emax hS ℓ b Fhat ε hℓ hε hε1 hb0 hhalf hest
  have hE := hS.1
  set F : ℕ → ℝ := fun k => partZ H (b (k + 1)) / partZ H (b k) with hFdef
  have hFpos : ∀ k, 0 < F k := fun k => div_pos (partZ_pos hE _) (partZ_pos hE _)
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  -- extend the estimates by the exact values beyond `ℓ`
  set G : ℕ → ℝ := fun k => if k < ℓ then Fhat k else F k with hGdef
  have hδ : ∀ k, |G k - F k| ≤ (2 * ε / ℓ) * F k := by
    intro k
    simp only [hGdef]
    split_ifs with hk
    · have h1 := hest k hk
      have h2 := hhalf k hk
      calc |Fhat k - F k| ≤ ε / ℓ := h1
        _ = (2 * ε / ℓ) * (1 / 2) := by ring
        _ ≤ (2 * ε / ℓ) * F k := mul_le_mul_of_nonneg_left h2 (by positivity)
    · rw [sub_self, abs_zero]
      exact mul_nonneg (by positivity) (hFpos k).le
  have hmain := prod_err F G (fun _ => 2 * ε / ℓ) hFpos hδ ℓ
  have hGprod : ∏ k ∈ Finset.range ℓ, G k = ∏ k ∈ Finset.range ℓ, Fhat k :=
    Finset.prod_congr rfl fun k hk => by simp [hGdef, Finset.mem_range.1 hk]
  have hZ : partZ H (b ℓ) = 2 ^ q * ∏ k ∈ Finset.range ℓ, F k := eq2 q H u E Emax hS b hb0 ℓ
  have hPpos : 0 < ∏ k ∈ Finset.range ℓ, F k := Finset.prod_pos fun k _ => hFpos k
  -- `(1 + 2ε/ℓ)^ℓ − 1 ≤ e^{2ε} − 1 ≤ 16ε`
  have hpow : ∏ k ∈ Finset.range ℓ, (1 + 2 * ε / ℓ) ≤ Real.exp (2 * ε) := by
    rw [Finset.prod_const, Finset.card_range]
    calc (1 + 2 * ε / ℓ) ^ ℓ ≤ Real.exp (2 * ε / ℓ) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * ε / ℓ)]) ℓ
      _ = Real.exp (2 * ε) := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have hexp : Real.exp (2 * ε) - 1 ≤ 16 * ε := by
    have h1 := exp_sub_one_le (2 * ε)
    have h2 : Real.exp (2 * ε) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
    have h3 := exp_two_lt_eight
    nlinarith
  rw [hGprod] at hmain
  rw [hZ, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q)]
  calc 2 ^ q * |∏ k ∈ Finset.range ℓ, Fhat k - ∏ k ∈ Finset.range ℓ, F k|
      ≤ 2 ^ q * ((∏ k ∈ Finset.range ℓ, (1 + 2 * ε / ℓ) - 1) * ∏ k ∈ Finset.range ℓ, F k) := by
        gcongr
    _ ≤ 2 ^ q * ((16 * ε) * ∏ k ∈ Finset.range ℓ, F k) := by
        gcongr
        linarith
    _ = 16 * ε * (2 ^ q * ∏ k ∈ Finset.range ℓ, F k) := by ring

end

end QCertBench.PWGIBBS
