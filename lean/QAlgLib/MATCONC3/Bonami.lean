import QAlgLib.MATCONC3.SignMGF

/-!
# MATCONC3: Bonami's Lemma, and a real chaos of degree two is nonnegative with probability `1/324`

`OT12`: O'Donnell, *Analysis of Boolean Functions*, lecture notes by L.-Y. Tan (Barbados, 2012),
arXiv:1205.0314v1, Theorem 43 (the Bonami Lemma) with its proof by induction on the number of variables. `dPMS95`: de la Peña and
Montgomery-Smith, arXiv:math/9309211, Proposition 1, proof (as used in `dPMS94`, arXiv:math/9309210,
Lemma 2). Reading choice R10 of item MATCONC2: the moment bound that `dPMS95` cites
(Kwapień–Szulga, hypercontractivity of chaos) is taken from Bonami's Lemma at degree 2.

Expectations over independent uniform signs are sums over all patterns `e : ι → Bool`, with the sign
`pm (e i) = ±1` (item MATCONC); `N = 2^n` is the number of patterns.

* **Derivative and expectation in one sign** (`derAt`, `avgAt`): `OT12`'s `D_k F` and `E_k F`, with
  `F = x_k D_k F + E_k F`, neither depending on the sign `k`.
* **Degree** (`DegLe d F`): all derivatives of order `d + 1` vanish. For a function given as a
  polynomial in the signs of degree at most `d` this holds (`degLe_pm`, `degLe_pm_mul_pm`, `DegLe.add`,
  `DegLe.sum`); it is the only property of degree that `OT12`'s proof uses.
* **Bonami's Lemma** (`bonami`): `E F⁴ ≤ 9^d (E F²)²`, written `N ∑ F⁴ ≤ 9^d (∑ F²)²`.
* **`dPMS95` for real chaos of degree 2** (`card_le_card_nonneg`): if `ξ` has degree at most 2 and mean
  zero, then `P(ξ ≥ 0) ≥ (E|ξ|)²/(4 Eξ²) ≥ 1/(4·81)`, by Paley–Zygmund and Hölder
  (`Eξ² ≤ (E|ξ|)^{2/3} (Eξ⁴)^{1/3}`, here as two Cauchy–Schwarz steps).
-/

namespace QAlgLib.MATCONC3

open QAlgLib.MATCONC

noncomputable section

section Signs

variable {ι : Type*} [DecidableEq ι]

lemma pm_sq (b : Bool) : pm b ^ 2 = 1 := by
  cases b <;> simp [pm]

lemma flipAt_flipAt (k : ι) (e : ι → Bool) : flipAt k (flipAt k e) = e :=
  involutive_flipAt k e

lemma flipAt_comm (k k' : ι) (e : ι → Bool) :
    flipAt k (flipAt k' e) = flipAt k' (flipAt k e) := by
  by_cases h : k = k'
  · rw [h]
  · funext j
    by_cases hj : j = k
    · rw [hj]
      simp only [flipAt, Function.update_self, Function.update_of_ne h]
    · by_cases hj' : j = k'
      · rw [hj']
        simp only [flipAt, Function.update_self, Function.update_of_ne (Ne.symm h)]
      · simp only [flipAt, Function.update_of_ne hj, Function.update_of_ne hj']

/-- `OT12`'s `E_k F`: the average of `F` over the sign `k`. -/
def avgAt (k : ι) (F : (ι → Bool) → ℝ) (e : ι → Bool) : ℝ := (F e + F (flipAt k e)) / 2

/-- `OT12`'s `D_k F`: the derivative of `F` in the sign `k`. -/
def derAt (k : ι) (F : (ι → Bool) → ℝ) (e : ι → Bool) : ℝ :=
  (F e - F (flipAt k e)) / 2 * pm (e k)

/-- `F = x_k D_k F + E_k F` (`OT12`, proof of Theorem 43). -/
lemma decomp (k : ι) (F : (ι → Bool) → ℝ) (e : ι → Bool) :
    F e = pm (e k) * derAt k F e + avgAt k F e := by
  simp only [derAt, avgAt]
  linear_combination (-(F e - F (flipAt k e)) / 2) * pm_sq (e k)

lemma derAt_flipAt_self (k : ι) (F : (ι → Bool) → ℝ) (e : ι → Bool) :
    derAt k F (flipAt k e) = derAt k F e := by
  simp only [derAt, flipAt_flipAt, pm_flipAt_self]
  ring

lemma avgAt_flipAt_self (k : ι) (F : (ι → Bool) → ℝ) (e : ι → Bool) :
    avgAt k F (flipAt k e) = avgAt k F e := by
  simp only [avgAt, flipAt_flipAt]
  ring

lemma flipAt_decomp (k : ι) (F : (ι → Bool) → ℝ) (e : ι → Bool) :
    F (flipAt k e) = -pm (e k) * derAt k F e + avgAt k F e := by
  have h := decomp k F (flipAt k e)
  rw [derAt_flipAt_self, avgAt_flipAt_self, pm_flipAt_self] at h
  exact h

lemma derAt_flipAt_of {k k' : ι} (h : k' ≠ k) (F : (ι → Bool) → ℝ)
    (hF : ∀ e, F (flipAt k' e) = F e) (e : ι → Bool) :
    derAt k F (flipAt k' e) = derAt k F e := by
  simp only [derAt]
  rw [flipAt_comm k k' e, hF, hF, flipAt_ne (Ne.symm h)]

lemma avgAt_flipAt_of {k k' : ι} (F : (ι → Bool) → ℝ) (hF : ∀ e, F (flipAt k' e) = F e)
    (e : ι → Bool) : avgAt k F (flipAt k' e) = avgAt k F e := by
  simp only [avgAt]
  rw [flipAt_comm k k' e, hF, hF]

lemma derAt_avgAt {k k' : ι} (h : k' ≠ k) (F : (ι → Bool) → ℝ) :
    derAt k' (avgAt k F) = avgAt k (derAt k' F) := by
  funext e
  simp only [derAt, avgAt, flipAt_ne h]
  rw [flipAt_comm k k' e]
  ring

lemma derAt_avgAt_self (k : ι) (F : (ι → Bool) → ℝ) : derAt k (avgAt k F) = 0 := by
  funext e
  simp only [derAt, avgAt, flipAt_flipAt, Pi.zero_apply]
  ring

lemma derAt_add (k : ι) (F G : (ι → Bool) → ℝ) : derAt k (F + G) = derAt k F + derAt k G := by
  funext e
  simp only [derAt, Pi.add_apply]
  ring

lemma derAt_smul (k : ι) (c : ℝ) (F : (ι → Bool) → ℝ) : derAt k (c • F) = c • derAt k F := by
  funext e
  simp only [derAt, Pi.smul_apply, smul_eq_mul]
  ring

lemma derAt_zero (k : ι) : derAt k (0 : (ι → Bool) → ℝ) = 0 := by
  funext e
  simp [derAt]

lemma avgAt_zero (k : ι) : avgAt k (0 : (ι → Bool) → ℝ) = 0 := by
  funext e
  simp [avgAt]

/-- `F` has degree at most `d` in the signs: every derivative of order `d + 1` vanishes. -/
def DegLe : ℕ → ((ι → Bool) → ℝ) → Prop
  | 0, F => ∀ k, derAt k F = 0
  | d + 1, F => ∀ k, DegLe d (derAt k F)

lemma degLe_zero_iff {F : (ι → Bool) → ℝ} : DegLe 0 F ↔ ∀ k, derAt k F = 0 := Iff.rfl

lemma degLe_succ_iff {d : ℕ} {F : (ι → Bool) → ℝ} :
    DegLe (d + 1) F ↔ ∀ k, DegLe d (derAt k F) := Iff.rfl

lemma degLe_zero_fun : ∀ d : ℕ, DegLe d (0 : (ι → Bool) → ℝ)
  | 0 => degLe_zero_iff.2 fun k => derAt_zero k
  | d + 1 => degLe_succ_iff.2 fun k => by rw [derAt_zero]; exact degLe_zero_fun d

theorem DegLe.add : ∀ {d : ℕ} {F G : (ι → Bool) → ℝ}, DegLe d F → DegLe d G → DegLe d (F + G)
  | 0, _, _, hF, hG => degLe_zero_iff.2 fun k => by
      rw [derAt_add, degLe_zero_iff.1 hF k, degLe_zero_iff.1 hG k, add_zero]
  | _ + 1, _, _, hF, hG => degLe_succ_iff.2 fun k => by
      rw [derAt_add]
      exact DegLe.add (degLe_succ_iff.1 hF k) (degLe_succ_iff.1 hG k)

theorem DegLe.smul (c : ℝ) : ∀ {d : ℕ} {F : (ι → Bool) → ℝ}, DegLe d F → DegLe d (c • F)
  | 0, _, hF => degLe_zero_iff.2 fun k => by rw [derAt_smul, degLe_zero_iff.1 hF k, smul_zero]
  | _ + 1, _, hF => degLe_succ_iff.2 fun k => by
      rw [derAt_smul]
      exact DegLe.smul c (degLe_succ_iff.1 hF k)

theorem DegLe.const_mul (c : ℝ) {d : ℕ} {F : (ι → Bool) → ℝ} (hF : DegLe d F) :
    DegLe d fun e => c * F e := by
  have h : (fun e => c * F e) = c • F := by
    funext e
    simp
  rw [h]
  exact hF.smul c

theorem DegLe.mono : ∀ {d : ℕ} {F : (ι → Bool) → ℝ}, DegLe d F → DegLe (d + 1) F
  | 0, _, hF => degLe_succ_iff.2 fun k => by rw [degLe_zero_iff.1 hF k]; exact degLe_zero_fun 0
  | _ + 1, _, hF => degLe_succ_iff.2 fun k => DegLe.mono (degLe_succ_iff.1 hF k)

theorem DegLe.avg (k : ι) : ∀ {d : ℕ} {F : (ι → Bool) → ℝ}, DegLe d F → DegLe d (avgAt k F)
  | 0, F, hF => degLe_zero_iff.2 fun k' => by
      by_cases h : k' = k
      · rw [h]
        exact derAt_avgAt_self k F
      · rw [derAt_avgAt h, degLe_zero_iff.1 hF k', avgAt_zero]
  | d + 1, F, hF => degLe_succ_iff.2 fun k' => by
      by_cases h : k' = k
      · rw [h, derAt_avgAt_self]
        exact degLe_zero_fun d
      · rw [derAt_avgAt h]
        exact DegLe.avg k (degLe_succ_iff.1 hF k')

lemma degLe_const (a : ℝ) : DegLe 0 fun _ : ι → Bool => a :=
  degLe_zero_iff.2 fun k => by
    funext e
    simp [derAt]

lemma derAt_pm_self (k : ι) : derAt k (fun e => pm (e k)) = fun _ => 1 := by
  funext e
  simp only [derAt, pm_flipAt_self]
  linear_combination pm_sq (e k)

lemma derAt_pm_ne {k i : ι} (h : i ≠ k) : derAt k (fun e => pm (e i)) = 0 := by
  funext e
  simp only [derAt, flipAt_ne h, sub_self, zero_div, zero_mul, Pi.zero_apply]

/-- A sign has degree 1. -/
lemma degLe_pm (i : ι) : DegLe 1 fun e : ι → Bool => pm (e i) :=
  degLe_succ_iff.2 fun k => by
    by_cases h : i = k
    · rw [h, derAt_pm_self]
      exact degLe_const 1
    · rw [derAt_pm_ne h]
      exact degLe_zero_fun 0

lemma derAt_pm_mul_pm_left {i j : ι} (hij : j ≠ i) :
    derAt i (fun e => pm (e i) * pm (e j)) = fun e => pm (e j) := by
  funext e
  simp only [derAt, pm_flipAt_self, flipAt_ne hij]
  linear_combination pm (e j) * pm_sq (e i)

lemma derAt_pm_mul_pm_right {i j : ι} (hij : i ≠ j) :
    derAt j (fun e => pm (e i) * pm (e j)) = fun e => pm (e i) := by
  funext e
  simp only [derAt, pm_flipAt_self, flipAt_ne hij]
  linear_combination pm (e i) * pm_sq (e j)

lemma derAt_pm_mul_pm_ne {i j k : ι} (hi : i ≠ k) (hj : j ≠ k) :
    derAt k (fun e => pm (e i) * pm (e j)) = 0 := by
  funext e
  simp only [derAt, flipAt_ne hi, flipAt_ne hj, sub_self, zero_div, zero_mul, Pi.zero_apply]

/-- A product of two different signs has degree 2. -/
lemma degLe_pm_mul_pm {i j : ι} (hij : i ≠ j) : DegLe 2 fun e : ι → Bool => pm (e i) * pm (e j) :=
  degLe_succ_iff.2 fun k => by
    by_cases hi : i = k
    · rw [← hi, derAt_pm_mul_pm_left (Ne.symm hij)]
      exact degLe_pm j
    · by_cases hj : j = k
      · rw [← hj, derAt_pm_mul_pm_right hij]
        exact degLe_pm i
      · rw [derAt_pm_mul_pm_ne hi hj]
        exact degLe_zero_fun 1

theorem DegLe.sum {κ : Type*} {d : ℕ} (s : Finset κ) (F : κ → (ι → Bool) → ℝ)
    (h : ∀ q ∈ s, DegLe d (F q)) : DegLe d fun e => ∑ q ∈ s, F q e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun e : ι → Bool => ∑ q ∈ (∅ : Finset κ), F q e) = 0 := by
      funext e
      simp
    rw [h0]
    exact degLe_zero_fun d
  | insert a s ha ih =>
    have h1 : (fun e => ∑ q ∈ insert a s, F q e) = F a + fun e => ∑ q ∈ s, F q e := by
      funext e
      simp [Finset.sum_insert ha]
    rw [h1]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

end Signs

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E F⁴ = E (D_k F)⁴ + 6 E (D_k F)²(E_k F)² + E (E_k F)⁴` (`OT12`, proof of Theorem 43). -/
lemma sum_pow_four_eq (k : ι) (F : (ι → Bool) → ℝ) :
    ∑ e, F e ^ 4 = ∑ e, (derAt k F e ^ 4 + 6 * (derAt k F e ^ 2 * avgAt k F e ^ 2) +
      avgAt k F e ^ 4) := by
  have h2 : 2 * ∑ e, F e ^ 4 = ∑ e, (F e ^ 4 + F (flipAt k e) ^ 4) :=
    two_mul_sum_eq k fun e => F e ^ 4
  have key : ∀ e, F e ^ 4 + F (flipAt k e) ^ 4 = 2 * (derAt k F e ^ 4 +
      6 * (derAt k F e ^ 2 * avgAt k F e ^ 2) + avgAt k F e ^ 4) := by
    intro e
    rw [flipAt_decomp k F e, decomp k F e]
    linear_combination (2 * derAt k F e ^ 4 * (pm (e k) ^ 2 + 1) +
      12 * derAt k F e ^ 2 * avgAt k F e ^ 2) * pm_sq (e k)
  rw [Finset.sum_congr rfl fun e _ => key e, ← Finset.mul_sum] at h2
  linarith

/-- `E F² = E (D_k F)² + E (E_k F)²`. -/
lemma sum_sq_eq (k : ι) (F : (ι → Bool) → ℝ) :
    ∑ e, F e ^ 2 = ∑ e, (derAt k F e ^ 2 + avgAt k F e ^ 2) := by
  have h2 : 2 * ∑ e, F e ^ 2 = ∑ e, (F e ^ 2 + F (flipAt k e) ^ 2) :=
    two_mul_sum_eq k fun e => F e ^ 2
  have key : ∀ e, F e ^ 2 + F (flipAt k e) ^ 2 = 2 * (derAt k F e ^ 2 + avgAt k F e ^ 2) := by
    intro e
    rw [flipAt_decomp k F e, decomp k F e]
    linear_combination 2 * derAt k F e ^ 2 * pm_sq (e k)
  rw [Finset.sum_congr rfl fun e _ => key e, ← Finset.mul_sum] at h2
  linarith

/-- A function that does not depend on any sign is constant. -/
lemma eq_const_of_flipInv (F : (ι → Bool) → ℝ) (hF : ∀ k e, F (flipAt k e) = F e)
    (e : ι → Bool) : F e = F fun _ => true := by
  suffices key : ∀ U : Finset ι, ∀ e : ι → Bool, (∀ k ∉ U, e k = true) →
      F e = F fun _ => true from
    key Finset.univ e fun k hk => absurd (Finset.mem_univ k) hk
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro e he
    congr 1
    funext k
    exact he k (Finset.notMem_empty k)
  | insert k U hk ih =>
    intro e he
    by_cases hek : e k = true
    · apply ih
      intro k' hk'
      by_cases h : k' = k
      · rw [h]
        exact hek
      · exact he k' (by simp [h, hk'])
    · rw [← hF k e]
      apply ih
      intro k' hk'
      by_cases h : k' = k
      · rw [h]
        simp [flipAt, hek]
      · rw [flipAt_ne h]
        exact he k' (by simp [h, hk'])

/-- The arithmetic of the induction step of Bonami's Lemma: with `m = 9^d`, from
`N A ≤ m a²`, `N B ≤ 9 m b²` and `X² ≤ A B` (Cauchy–Schwarz), `N (A + 6X + B) ≤ 9 m (a + b)²`. -/
lemma bonami_step {N a b A B X : ℝ} (d : ℕ) (hN : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : 0 ≤ X) (hB0 : 0 ≤ B) (hA : N * A ≤ 9 ^ d * a ^ 2) (hB : N * B ≤ 9 ^ (d + 1) * b ^ 2)
    (hcs : X ^ 2 ≤ A * B) : N * (A + 6 * X + B) ≤ 9 ^ (d + 1) * (a + b) ^ 2 := by
  have hm0 : (0 : ℝ) ≤ 9 ^ d := by positivity
  have h9 : (9 : ℝ) ^ (d + 1) = 9 * 9 ^ d := by rw [pow_succ]; ring
  rw [h9] at hB ⊢
  have h1 : (N * X) ^ 2 ≤ (3 * 9 ^ d * a * b) ^ 2 := by
    calc (N * X) ^ 2 = N ^ 2 * X ^ 2 := by ring
      _ ≤ N ^ 2 * (A * B) := mul_le_mul_of_nonneg_left hcs (sq_nonneg N)
      _ = (N * A) * (N * B) := by ring
      _ ≤ (9 ^ d * a ^ 2) * (9 * 9 ^ d * b ^ 2) :=
          mul_le_mul hA hB (mul_nonneg hN hB0) (mul_nonneg hm0 (sq_nonneg a))
      _ = (3 * 9 ^ d * a * b) ^ 2 := by ring
  have h2 : N * X ≤ 3 * 9 ^ d * a * b :=
    (sq_le_sq₀ (mul_nonneg hN hX)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0) ha) hb)).1 h1
  have h3 : 0 ≤ (9 : ℝ) ^ d * a ^ 2 := by positivity
  calc N * (A + 6 * X + B) = N * A + 6 * (N * X) + N * B := by ring
    _ ≤ 9 ^ d * a ^ 2 + 6 * (3 * 9 ^ d * a * b) + 9 * 9 ^ d * b ^ 2 + 8 * (9 ^ d * a ^ 2) := by
        linarith
    _ = 9 * 9 ^ d * (a + b) ^ 2 := by ring

/-- **Bonami's Lemma** (`OT12`, Theorem 43): if `F` has degree at most `d`, then
`E F⁴ ≤ 9^d (E F²)²`; with `N = 2^n` sign patterns, `N ∑ F⁴ ≤ 9^d (∑ F²)²`. -/
theorem bonami (d : ℕ) (F : (ι → Bool) → ℝ) (hF : DegLe d F) :
    (Fintype.card (ι → Bool) : ℝ) * ∑ e, F e ^ 4 ≤ 9 ^ d * (∑ e, F e ^ 2) ^ 2 := by
  suffices key : ∀ T : Finset ι, ∀ (d : ℕ) (F : (ι → Bool) → ℝ), DegLe d F →
      (∀ k ∉ T, ∀ e, F (flipAt k e) = F e) →
      (Fintype.card (ι → Bool) : ℝ) * ∑ e, F e ^ 4 ≤ 9 ^ d * (∑ e, F e ^ 2) ^ 2 from
    key Finset.univ d F hF fun k hk => absurd (Finset.mem_univ k) hk
  have hN : (0 : ℝ) ≤ Fintype.card (ι → Bool) := Nat.cast_nonneg _
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro d F _ hinv
    have hc := eq_const_of_flipInv F fun k e => hinv k (Finset.notMem_empty k) e
    have h4 : ∑ e, F e ^ 4 = ∑ _e : ι → Bool, (F fun _ => true) ^ 4 :=
      Finset.sum_congr rfl fun e _ => by rw [hc e]
    have h2 : ∑ e, F e ^ 2 = ∑ _e : ι → Bool, (F fun _ => true) ^ 2 :=
      Finset.sum_congr rfl fun e _ => by rw [hc e]
    rw [h4, h2, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have h9 : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
    have h1 : (Fintype.card (ι → Bool) : ℝ) * (Fintype.card (ι → Bool) * (F fun _ => true) ^ 4) =
        (Fintype.card (ι → Bool) * (F fun _ => true) ^ 2) ^ 2 := by ring
    rw [h1]
    exact le_mul_of_one_le_left (sq_nonneg _) h9
  | insert k T hk ih =>
    intro d F hdeg hinv
    have hD : ∀ k' ∉ T, ∀ e, derAt k F (flipAt k' e) = derAt k F e := by
      intro k' hk' e
      by_cases h : k' = k
      · rw [h, derAt_flipAt_self]
      · exact derAt_flipAt_of h F (hinv k' (by simp [h, hk'])) e
    have hA : ∀ k' ∉ T, ∀ e, avgAt k F (flipAt k' e) = avgAt k F e := by
      intro k' hk' e
      by_cases h : k' = k
      · rw [h, avgAt_flipAt_self]
      · exact avgAt_flipAt_of F (hinv k' (by simp [h, hk'])) e
    rw [sum_pow_four_eq k F, sum_sq_eq k F]
    cases d with
    | zero =>
      have h0 : ∀ e, derAt k F e = 0 := fun e => congrFun (degLe_zero_iff.1 hdeg k) e
      have hE := ih 0 (avgAt k F) (hdeg.avg k) hA
      have e1 : ∀ e, derAt k F e ^ 4 + 6 * (derAt k F e ^ 2 * avgAt k F e ^ 2) +
          avgAt k F e ^ 4 = avgAt k F e ^ 4 := fun e => by rw [h0]; ring
      have e2 : ∀ e, derAt k F e ^ 2 + avgAt k F e ^ 2 = avgAt k F e ^ 2 :=
        fun e => by rw [h0]; ring
      simp only [e1, e2]
      exact hE
    | succ d =>
      have i1 := ih d (derAt k F) (degLe_succ_iff.1 hdeg k) hD
      have i2 := ih (d + 1) (avgAt k F) (hdeg.avg k) hA
      have hcs : (∑ e, derAt k F e ^ 2 * avgAt k F e ^ 2) ^ 2 ≤
          (∑ e, derAt k F e ^ 4) * ∑ e, avgAt k F e ^ 4 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e => derAt k F e ^ 2)
          (fun e => avgAt k F e ^ 2)
        have e1 : ∀ e, (derAt k F e ^ 2) ^ 2 = derAt k F e ^ 4 := fun e => by ring
        have e2 : ∀ e, (avgAt k F e ^ 2) ^ 2 = avgAt k F e ^ 4 := fun e => by ring
        simp only [e1, e2] at h
        exact h
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      exact bonami_step d hN (Finset.sum_nonneg fun e _ => sq_nonneg _)
        (Finset.sum_nonneg fun e _ => sq_nonneg _)
        (Finset.sum_nonneg fun e _ => by positivity)
        (Finset.sum_nonneg fun e _ => by positivity) i1 i2 hcs

/-- The arithmetic of `dPMS95`'s Proposition 1 at degree 2: from Paley–Zygmund
`(b/2)² ≤ p a`, Hölder `a² ≤ b c`, `c² ≤ a q`, and Bonami `N q ≤ 81 a²`, `N ≤ 324 p`. Here
`a = ∑ ξ²`, `b = ∑ |ξ|`, `c = ∑ |ξ|³`, `q = ∑ ξ⁴`, `p = #{ξ ≥ 0}`. -/
lemma pz_arith {N p a b c q : ℝ} (hN : 0 ≤ N) (ha : 0 < a)
    (hB : N * q ≤ 81 * a ^ 2) (hpz : (b / 2) ^ 2 ≤ p * a) (hh1 : a ^ 2 ≤ b * c)
    (hh2 : c ^ 2 ≤ a * q) : N ≤ 324 * p := by
  have h4 : a ^ 4 ≤ b ^ 2 * (a * q) := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ ≤ (b * c) ^ 2 := pow_le_pow_left₀ (by positivity) hh1 2
      _ = b ^ 2 * c ^ 2 := by ring
      _ ≤ b ^ 2 * (a * q) := mul_le_mul_of_nonneg_left hh2 (sq_nonneg b)
  have h3 : a ^ 3 ≤ b ^ 2 * q := by
    have h : a * a ^ 3 ≤ a * (b ^ 2 * q) := by
      calc a * a ^ 3 = a ^ 4 := by ring
        _ ≤ b ^ 2 * (a * q) := h4
        _ = a * (b ^ 2 * q) := by ring
    exact le_of_mul_le_mul_left h ha
  have h5 : N * a ≤ 81 * b ^ 2 := by
    have h : a ^ 2 * (N * a) ≤ a ^ 2 * (81 * b ^ 2) := by
      calc a ^ 2 * (N * a) = N * a ^ 3 := by ring
        _ ≤ N * (b ^ 2 * q) := mul_le_mul_of_nonneg_left h3 hN
        _ = b ^ 2 * (N * q) := by ring
        _ ≤ b ^ 2 * (81 * a ^ 2) := mul_le_mul_of_nonneg_left hB (sq_nonneg b)
        _ = a ^ 2 * (81 * b ^ 2) := by ring
    exact le_of_mul_le_mul_left h (pow_pos ha 2)
  have h6 : b ^ 2 ≤ 4 * (p * a) := by
    have h : b ^ 2 = 4 * (b / 2) ^ 2 := by ring
    rw [h]
    linarith
  have h7 : a * N ≤ a * (324 * p) := by
    have h : N * a ≤ 324 * (p * a) := by linarith
    calc a * N = N * a := mul_comm a N
      _ ≤ 324 * (p * a) := h
      _ = a * (324 * p) := by ring
  exact le_of_mul_le_mul_left h7 ha

/-- **`dPMS95`, Proposition 1, for real chaos of degree 2**: if `ξ` has degree at most 2 in the
signs and mean zero, then `P(ξ ≥ 0) ≥ 1/324`, i.e. `N ≤ 324 #{e : ξ(e) ≥ 0}`. -/
theorem card_le_card_nonneg (ξ : (ι → Bool) → ℝ) (hdeg : DegLe 2 ξ) (hsum : ∑ e, ξ e = 0) :
    (Fintype.card (ι → Bool) : ℝ) ≤
      324 * ((Finset.univ.filter fun e => 0 ≤ ξ e).card : ℝ) := by
  have hN : (0 : ℝ) ≤ Fintype.card (ι → Bool) := Nat.cast_nonneg _
  have hB : (Fintype.card (ι → Bool) : ℝ) * ∑ e, ξ e ^ 4 ≤ 81 * (∑ e, ξ e ^ 2) ^ 2 := by
    have h := bonami 2 ξ hdeg
    have h81 : (9 : ℝ) ^ 2 = 81 := by norm_num
    rw [h81] at h
    exact h
  -- the positive part has sum `E|ξ|/2`, since `E ξ = 0`
  have hpos : ∑ e ∈ Finset.univ.filter (fun e => 0 ≤ ξ e), ξ e = (∑ e, |ξ e|) / 2 := by
    have h1 : ∑ e ∈ Finset.univ.filter (fun e => 0 ≤ ξ e), ξ e = ∑ e, (ξ e + |ξ e|) / 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · rw [abs_of_nonneg h]
        ring
      · rw [abs_of_neg (not_le.1 h)]
        ring
    rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hsum, zero_add]
  -- Paley–Zygmund: `(E ξ⁺)² ≤ P(ξ ≥ 0) E ξ²`
  have hpz : ((∑ e, |ξ e|) / 2) ^ 2 ≤
      ((Finset.univ.filter fun e => 0 ≤ ξ e).card : ℝ) * ∑ e, ξ e ^ 2 := by
    rw [← hpos]
    calc (∑ e ∈ Finset.univ.filter (fun e => 0 ≤ ξ e), ξ e) ^ 2
        ≤ ((Finset.univ.filter fun e => 0 ≤ ξ e).card : ℝ) *
            ∑ e ∈ Finset.univ.filter (fun e => 0 ≤ ξ e), ξ e ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ((Finset.univ.filter fun e => 0 ≤ ξ e).card : ℝ) * ∑ e, ξ e ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun e _ _ => sq_nonneg _
  -- Hölder, as two Cauchy–Schwarz steps
  have hh1 : (∑ e, ξ e ^ 2) ^ 2 ≤ (∑ e, |ξ e|) * ∑ e, |ξ e| ^ 3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e => Real.sqrt |ξ e|)
      (fun e => |ξ e| * Real.sqrt |ξ e|)
    have e1 : ∀ e, Real.sqrt |ξ e| * (|ξ e| * Real.sqrt |ξ e|) = ξ e ^ 2 := by
      intro e
      have hs := Real.mul_self_sqrt (abs_nonneg (ξ e))
      calc Real.sqrt |ξ e| * (|ξ e| * Real.sqrt |ξ e|)
          = |ξ e| * (Real.sqrt |ξ e| * Real.sqrt |ξ e|) := by ring
        _ = |ξ e| ^ 2 := by rw [hs]; ring
        _ = ξ e ^ 2 := sq_abs _
    have e2 : ∀ e, Real.sqrt |ξ e| ^ 2 = |ξ e| := fun e => Real.sq_sqrt (abs_nonneg _)
    have e3 : ∀ e, (|ξ e| * Real.sqrt |ξ e|) ^ 2 = |ξ e| ^ 3 := by
      intro e
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    simp only [e1, e2, e3] at h
    exact h
  have hh2 : (∑ e, |ξ e| ^ 3) ^ 2 ≤ (∑ e, ξ e ^ 2) * ∑ e, ξ e ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e => |ξ e|) (fun e => ξ e ^ 2)
    have e1 : ∀ e, |ξ e| * ξ e ^ 2 = |ξ e| ^ 3 := by
      intro e
      rw [← sq_abs (ξ e)]
      ring
    have e2 : ∀ e, |ξ e| ^ 2 = ξ e ^ 2 := fun e => sq_abs _
    have e3 : ∀ e, (ξ e ^ 2) ^ 2 = ξ e ^ 4 := fun e => by ring
    simp only [e1, e2, e3] at h
    exact h
  rcases (Finset.sum_nonneg fun e _ => sq_nonneg (ξ e) :
      (0 : ℝ) ≤ ∑ e, ξ e ^ 2).eq_or_lt with ha | ha
  · -- `ξ = 0`: every pattern counts
    have hz : ∀ e, ξ e = 0 := by
      intro e
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg (ξ e)).1 ha.symm e
        (Finset.mem_univ e)
      exact (pow_eq_zero_iff two_ne_zero).1 h
    have hs : (Finset.univ.filter fun e => 0 ≤ ξ e) = Finset.univ :=
      Finset.filter_true_of_mem fun e _ => le_of_eq (hz e).symm
    rw [hs, Finset.card_univ]
    linarith
  · exact pz_arith hN ha hB hpz hh1 hh2

end Sums

end

end QAlgLib.MATCONC3
