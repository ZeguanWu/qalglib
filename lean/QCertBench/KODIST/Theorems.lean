import QCertBench.KODIST.Bridge

/-!
# KODIST: Theorems 3.19 and 1.3

* `abs_estAngle_le`: the angle `θ'` of an outcome `x` and an eigenphase `θ ∈ (−π, π]` satisfy
  `||θ'| − |θ|| ≤ 2π · circDist(x/2^m − φ)`, with `φ = phaseOf θ`.
* `two_pi_div_pow_precBits_le`: `2π/2^n ≤ κε/6` for `n = ⌈log₂(12π/(κε))⌉`.
* `distinguish`: for `s_κ² ≤ 1/16²`, the program answers "small" with probability at least `2/3`
  when `|μ_κ| ≤ κε/2`, and "large" when `|μ_κ| ≥ κε`. Each eigencomponent in the window of
  Theorem 3.18 (weight at least `7/9`) puts weight at least `8/9` on outcomes within `1/2^n` of its
  phase (item QPE's `Amplified`), and all of those outcomes give the right answer:
  `(5/4 + 1/6) κε < 1.42 κε ≤ (8/5 − 1/6) κε`. So the right answer has probability at least
  `(7/9)(8/9) = 56/81 ≥ 2/3`.
* `theorem319` (`κ = 1`) and `theorem13` (`κ = 1/16`, Remark 3.20).
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {a g b c : ℕ}

/-! ## The estimate's angle -/

lemma abs_sub_abs_le_sub_int {r t : ℝ} (hr : |r| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) (k : ℤ) :
    |(|r| - |t|)| ≤ |r - t - k| := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, sub_zero]
    exact abs_abs_sub_abs_le_abs_sub r t
  · have hk' : (1 : ℝ) ≤ k ∨ (k : ℝ) ≤ -1 := by
      rcases lt_or_gt_of_ne hk with h | h
      · right
        exact_mod_cast (show k ≤ -1 by omega)
      · left
        exact_mod_cast (show 1 ≤ k by omega)
    have hA1 := le_abs_self (r - t - k)
    have hA2 := neg_abs_le (r - t - k)
    have h1 := le_abs_self r
    have h2 := neg_abs_le r
    have h3 := le_abs_self t
    have h4 := neg_abs_le t
    rw [abs_le]
    rcases hk' with h | h <;> constructor <;> linarith

lemma circDist_add_intCast (t : ℝ) (k : ℤ) : QPE.circDist (t + k) = QPE.circDist t := by
  unfold QPE.circDist
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

lemma estAngle_spec {m : ℕ} (x : Qubits m) :
    ∃ (r : ℝ) (k : ℤ), estAngle x = 2 * Real.pi * r ∧ (toNat x : ℝ) / 2 ^ m = r + k ∧
      |r| ≤ 1 / 2 := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hr0 : 0 ≤ (toNat x : ℝ) / 2 ^ m := by positivity
  have hr1 : (toNat x : ℝ) / 2 ^ m < 1 := by
    rw [div_lt_one h2]
    exact_mod_cast toNat_lt x
  have he : estAngle x = 2 * Real.pi * (if (toNat x : ℝ) / 2 ^ m ≤ 1 / 2 then
      (toNat x : ℝ) / 2 ^ m else (toNat x : ℝ) / 2 ^ m - 1) := rfl
  split_ifs at he with h
  · exact ⟨_, 0, he, by simp, by rw [abs_of_nonneg hr0]; exact h⟩
  · refine ⟨_, 1, he, by push_cast; ring, ?_⟩
    rw [abs_le]
    constructor <;> linarith

lemma phaseOf_spec {θ : ℝ} (hθ : -Real.pi < θ ∧ θ ≤ Real.pi) :
    ∃ k : ℤ, phaseOf θ = θ / (2 * Real.pi) + k ∧ |θ / (2 * Real.pi)| ≤ 1 / 2 := by
  have hπ := Real.pi_pos
  have habs : |θ / (2 * Real.pi)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_iff₀ (by positivity)]
    have : |θ| ≤ Real.pi := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
    linarith
  unfold phaseOf
  split_ifs
  · exact ⟨0, by simp, habs⟩
  · exact ⟨1, by push_cast; ring, habs⟩

/-- `||θ'| − |θ|| ≤ 2π · circDist(x/2^m − φ)`. -/
lemma abs_estAngle_le {m : ℕ} (x : Qubits m) {θ : ℝ} (hθ : -Real.pi < θ ∧ θ ≤ Real.pi) :
    |(|estAngle x| - |θ|)| ≤
      2 * Real.pi * QPE.circDist ((toNat x : ℝ) / 2 ^ m - phaseOf θ) := by
  obtain ⟨r, k, he, hr, hr'⟩ := estAngle_spec x
  obtain ⟨k₂, hp, hφ⟩ := phaseOf_spec hθ
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcd : QPE.circDist ((toNat x : ℝ) / 2 ^ m - phaseOf θ) =
      QPE.circDist (r - θ / (2 * Real.pi)) := by
    rw [hr, hp, show r + k - (θ / (2 * Real.pi) + k₂) =
      (r - θ / (2 * Real.pi)) + ((k - k₂ : ℤ) : ℝ) by push_cast; ring, circDist_add_intCast]
  have hθabs : |θ| = 2 * Real.pi * |θ / (2 * Real.pi)| := by
    rw [abs_div, abs_of_pos h2π]
    field_simp
  have key := abs_sub_abs_le_sub_int hr' hφ (_root_.round (r - θ / (2 * Real.pi)))
  rw [hcd, he, abs_mul, abs_of_pos h2π, hθabs, ← mul_sub, abs_mul, abs_of_pos h2π]
  exact mul_le_mul_of_nonneg_left key h2π.le

/-- `2π/2^n ≤ κε/6` for `n = ⌈log₂(12π/(κε))⌉`. -/
lemma two_pi_div_pow_precBits_le {κ ε : ℝ} (hκε : 0 < κ * ε) :
    2 * Real.pi * (1 / 2 ^ precBits κ ε) ≤ κ * ε / 6 := by
  have hπ := Real.pi_pos
  have hx : 0 < 12 * Real.pi / (κ * ε) := by positivity
  have h : 12 * Real.pi / (κ * ε) ≤ 2 ^ precBits κ ε := by
    have h1 := Nat.le_ceil (Real.logb 2 (12 * Real.pi / (κ * ε)))
    rw [Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast] at h1
    exact h1
  have h2 : (0 : ℝ) < 2 ^ precBits κ ε := by positivity
  rw [div_le_iff₀ hκε] at h
  rw [mul_one_div, div_le_div_iff₀ h2 (by norm_num)]
  nlinarith

/-! ## The distinguisher -/

/-- **KO Theorem 3.19 for the program with parameter `κ`.** -/
theorem distinguish (dec : Qubits b → ℝ) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) {P : Op (a + g)}
    {Y : Op (a + (b + c))} {p : Qubits a → ℝ} {code : Qubits a → Qubits b}
    (hP : IsSynthesizer a g P p) (hY : IsValueOracle a b c Y code)
    (hs : secondMoment p (fun ℓ => κ * value dec code ℓ) ≤ (1 / 16) ^ 2) :
    (|mean p (fun ℓ => κ * value dec code ℓ)| ≤ κ * ε / 2 →
      2 / 3 ≤ probSmall a g b c dec κ ε P Y) ∧
    (κ * ε ≤ |mean p (fun ℓ => κ * value dec code ℓ)| →
      2 / 3 ≤ probLarge a g b c dec κ ε P Y) := by
  obtain ⟨garb, hsyn⟩ := hP
  have hPu := hsyn.1
  have hU := koU_mem_unitaryGroup hPu (fun ℓ => κ * value dec code ℓ)
  obtain ⟨S, u, θ, heig, hθ, horth, hsum⟩ := exists_eigenDecomp hU (zvec p garb 1)
  have hconc := concentration a g P p garb (fun ℓ => κ * value dec code ℓ) hsyn hs S u θ heig
    hθ horth hsum
  rw [zvec_one P p garb hsyn] at hsum
  have hprob := prob_koProgram dec κ ε hPu hY S u θ heig hθ horth hsum
  have hκε : 0 < κ * ε := mul_pos hκ hε
  have hprec := two_pi_div_pow_precBits_le hκε
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = mean p (fun ℓ => κ * value dec code ℓ) := ⟨_, rfl⟩
  rw [← hμ] at hconc ⊢
  -- the estimate is near `|θ_i|` on the good outcomes
  have hnear : ∀ i ∈ S, ∀ x : Qubits (estBits κ ε),
      QPE.circDist ((toNat x : ℝ) / 2 ^ estBits κ ε - phaseOf (θ i)) ≤ 1 / 2 ^ precBits κ ε →
      |(|estAngle x| - |θ i|)| ≤ κ * ε / 6 := by
    intro i hi x hx
    refine le_trans (abs_estAngle_le x (hθ i hi)) (le_trans ?_ hprec)
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  -- if the good outcomes of every component in the window give the answer `F`, then `F` has
  -- probability at least `2/3`
  have key : ∀ (Q : Qubits (estBits κ ε) → Prop) (inst : DecidablePred Q),
      (∀ i ∈ S, (4 / 5 * (2 * |μ|) ≤ |θ i| ∧ |θ i| ≤ 5 / 4 * (2 * |μ|)) →
        ∀ x : Qubits (estBits κ ε),
          QPE.circDist ((toNat x : ℝ) / 2 ^ estBits κ ε - phaseOf (θ i)) ≤
            1 / 2 ^ precBits κ ε → Q x) →
      2 / 3 ≤ ∑ x ∈ @Finset.filter _ Q inst Finset.univ, prob (measProj (Fin.castAddEmb ((a + g) + (b + c))))
        ((koProgram a g b c dec κ ε).run (boxes a g b c P Y) (ket 0)) x := by
    intro Q inst hF
    rw [Finset.sum_congr rfl fun x _ => hprob x, Finset.sum_comm]
    have hcomp : ∀ i ∈ S.filter (fun i => 4 / 5 * (2 * |μ|) ≤ |θ i| ∧
        |θ i| ≤ 5 / 4 * (2 * |μ|)),
        8 / 9 * ‖u i‖ ^ 2 ≤ ∑ x ∈ @Finset.filter _ Q inst Finset.univ,
          ‖QPE.amp (estBits κ ε) (phaseOf (θ i)) (toNat x)‖ ^ 2 * ‖u i‖ ^ 2 := by
      intro i hi
      have hiS := (Finset.mem_filter.1 hi).1
      have hw := (Finset.mem_filter.1 hi).2
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hm := amp_mass κ ε (phaseOf_mem (hθ i hiS)).1 (phaseOf_mem (hθ i hiS)).2
      refine le_trans (by linarith) (le_trans hm ?_)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => sq_nonneg _)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hF i hiS hw x (Finset.mem_filter.1 hx).2⟩
    calc (2 : ℝ) / 3 ≤ 8 / 9 * ∑ i ∈ S.filter (fun i => 4 / 5 * (2 * |μ|) ≤ |θ i| ∧
          |θ i| ≤ 5 / 4 * (2 * |μ|)), ‖u i‖ ^ 2 := by linarith
      _ = ∑ i ∈ S.filter (fun i => 4 / 5 * (2 * |μ|) ≤ |θ i| ∧
          |θ i| ≤ 5 / 4 * (2 * |μ|)), 8 / 9 * ‖u i‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ S.filter (fun i => 4 / 5 * (2 * |μ|) ≤ |θ i| ∧
          |θ i| ≤ 5 / 4 * (2 * |μ|)), ∑ x ∈ @Finset.filter _ Q inst Finset.univ,
            ‖QPE.amp (estBits κ ε) (phaseOf (θ i)) (toNat x)‖ ^ 2 * ‖u i‖ ^ 2 :=
          Finset.sum_le_sum hcomp
      _ ≤ ∑ i ∈ S, ∑ x ∈ @Finset.filter _ Q inst Finset.univ,
            ‖QPE.amp (estBits κ ε) (phaseOf (θ i)) (toNat x)‖ ^ 2 * ‖u i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
            Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · -- case (i): `|θ'| ≤ (5/4 + 1/6) κε < 1.42 κε`
    intro hsmall
    unfold probSmall
    apply key
    intro i hi hw x hx
    have h1 := (abs_le.1 (hnear i hi x hx)).2
    unfold decideLarge
    intro hl
    nlinarith [hw.2, abs_nonneg μ]
  · -- case (ii): `|θ'| ≥ (8/5 − 1/6) κε ≥ 1.42 κε`
    intro hlarge
    unfold probLarge
    apply key
    intro i hi hw x hx
    have h1 := (abs_le.1 (hnear i hi x hx)).1
    unfold decideLarge
    nlinarith [hw.1, abs_nonneg μ]

/-! ## Theorems 3.19 and 1.3 -/

lemma secondMoment_smul (p y : Qubits a → ℝ) (κ : ℝ) :
    secondMoment p (fun ℓ => κ * y ℓ) = κ ^ 2 * secondMoment p y := by
  unfold secondMoment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by ring

lemma mean_smul (p y : Qubits a → ℝ) (κ : ℝ) :
    mean p (fun ℓ => κ * y ℓ) = κ * mean p y := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- **KO Theorem 3.19.** -/
theorem theorem319 : Theorem319 := by
  intro a g b c dec ε P Y p code hε hP hY hs
  have h1 : (fun ℓ => (1 : ℝ) * value dec code ℓ) = value dec code := by
    funext ℓ
    exact one_mul _
  have hd := distinguish dec (κ := 1) (ε := ε) one_pos hε hP hY (by rw [h1]; exact hs)
  rw [h1, one_mul] at hd
  exact hd

/-- **KO Theorem 1.3** (with Remark 3.20's rescaling `κ = 1/16`). -/
theorem theorem13 : Theorem13 := by
  intro a g b c dec ε P Y p code hε hP hY hs
  have hs' : secondMoment p (fun ℓ => 1 / 16 * value dec code ℓ) ≤ (1 / 16) ^ 2 := by
    rw [secondMoment_smul]
    nlinarith
  have hd := distinguish dec (κ := 1 / 16) (ε := ε) (by norm_num) hε hP hY hs'
  rw [mean_smul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at hd
  exact ⟨fun h => hd.1 (by linarith), fun h _ => hd.2 (by linarith)⟩

end

end QCertBench.KODIST
