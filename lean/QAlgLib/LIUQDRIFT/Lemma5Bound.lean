import QAlgLib.LIUQDRIFT.FlatOff

/-!
# LIUQDRIFT, part 2: the block bound (12) of Lemma 5

`Liu26` (arXiv:2610.18589v1), Lemma 5, Eq. (12), and its proof in App. B1, p. 15. With
`P H Pᵀ = F diag(K) F + F S_τ A S_τ F` (`FlatSplit`), every block of the first term has norm at most
`max_y |K_yy|` (bounded by Fact 1, `FlatDiag`), and the `(I, J)` block of the second is
`R_I S_τ A S_τ C_J` (bounded, for each fixed `σ`, by Facts 3 and 2, `FlatOff`). The failure
probabilities are added by the union bound and conditioning on `σ` (`SignPatterns`).

**The constants** (local steps, recorded in `ITEM.md`). The tail parameter is
`Λ = log(K₀ N³ · N/δ)` with `K₀ = 4C + 2` (`C` the constant of Fact 3), so that
`e^{−Λ} = δ/(K₀N⁴)` and the total failure probability `2N e^{−Λ} + D² C (2b + N(1 + b)) e^{−Λ}` is at
most `δ` (`fail_le`). Since `L = log(N/δ) ≥ log 2` and `log N ≤ L`, `Λ ≤ c₀ L` with
`c₀ = log K₀/log 2 + 4`, and both thresholds are at most a constant times `‖H‖ L/√D` (`thr_le`):
`C_A = 1/log 2 + c₀/c + C √(4c₀² + 8c₀/log 2)`, with `c` the constant of Fact 1.
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory ProbabilityTheory Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator
open QAlgLib.MATCONC (IsRademacherFamily pm)

noncomputable section

/-! ## The constants -/

/-- `K₀ = 4C + 2`, with `C` the constant of Fact 3. -/
def kZero : ℝ := 4 * cDec + 2

lemma kZero_eq : kZero = 4 * cDec + 2 := rfl

lemma kZero_ge : 2 ≤ kZero := by
  rw [kZero_eq]
  linarith [cDec_pos]

/-- `c₀ = log K₀/log 2 + 4`: `Λ ≤ c₀ log(N/δ)`. -/
def cZero : ℝ := Real.log kZero / Real.log 2 + 4

lemma cZero_pos : 0 < cZero := by
  have h1 : 0 ≤ Real.log kZero := Real.log_nonneg (by linarith [kZero_ge])
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := div_nonneg h1 h2.le
  unfold cZero
  linarith

/-- The constant `C_A` of (12). -/
def cA : ℝ := (1 / Real.log 2 + cZero / cHW) + cDec * √(4 * cZero ^ 2 + 8 * cZero / Real.log 2)

lemma cA_pos : 0 < cA := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < 1 / Real.log 2 := by positivity
  have h4 : 0 ≤ cZero / cHW := div_nonneg cZero_pos.le cHW_pos.le
  have h5 : 0 ≤ cDec * √(4 * cZero ^ 2 + 8 * cZero / Real.log 2) :=
    mul_nonneg cDec_pos.le (Real.sqrt_nonneg _)
  unfold cA
  linarith

/-! ## The numbers -/

variable {r m : ℕ}

/-- `Λ = log(K₀N³ · N/δ) > 0`. -/
lemma lam_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    0 < Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ)) := by
  apply Real.log_pos
  have hk := kZero_ge
  have hN1 : (1 : ℝ) ≤ 2 ^ (r + m) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (2 ^ (r + m)) ^ 3 := one_le_pow₀ hN1
  have hq : 2 ≤ (2 : ℝ) ^ (r + m) / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have h4 : (4 : ℝ) ≤ kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ) := by
    calc (4 : ℝ) = 2 * 1 * 2 := by norm_num
      _ ≤ kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ) := by gcongr
  linarith

/-- **The thresholds** (local step): with `Λ = log(K₀N³ · N/δ)`, the diagonal threshold `h u/√N` and
the off-diagonal threshold `C √(2 v₂ Λ)` add up to at most `C_A h log(N/δ)/√D`. -/
lemma thr_le {h δ : ℝ} (h0 : 0 < h) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    h * (1 + Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ)) / cHW) /
          √((2 : ℝ) ^ (r + m)) +
        cDec * √(2 * max (2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) *
            Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ)))
          (2 ^ m / 2 ^ (r + m) * (2 * h) ^ 2) *
            Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ))) ≤
      cA * h / Real.sqrt (2 ^ r) * Real.log (2 ^ (r + m) / δ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk := kZero_ge
  have hk0 : 0 < kZero := by linarith
  have hcH := cHW_pos
  have hc0 := cZero_pos
  have hN1 : (1 : ℝ) ≤ 2 ^ (r + m) := one_le_pow₀ (by norm_num)
  have hb1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hD0 : (0 : ℝ) < 2 ^ r := by positivity
  have hNDb : (2 : ℝ) ^ (r + m) = 2 ^ r * 2 ^ m := pow_add 2 r m
  have hDN : (2 : ℝ) ^ r ≤ 2 ^ (r + m) := by
    rw [hNDb]
    exact le_mul_of_one_le_right hD0.le hb1
  have hab : (2 : ℝ) ^ m / 2 ^ (r + m) = 1 / 2 ^ r := by
    rw [hNDb]
    field_simp
  have hL2 : Real.log 2 ≤ Real.log (2 ^ (r + m) / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ0]
    linarith
  have hLN : Real.log (2 ^ (r + m)) ≤ Real.log (2 ^ (r + m) / δ) := by
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlN : 0 ≤ Real.log ((2 : ℝ) ^ (r + m)) := Real.log_nonneg hN1
  have hlK : 0 ≤ Real.log kZero := Real.log_nonneg (by linarith)
  have hΛeq : Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ)) =
      Real.log kZero + 3 * Real.log (2 ^ (r + m)) + Real.log (2 ^ (r + m) / δ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  rw [hab]
  generalize Real.log (2 ^ (r + m) / δ) = L at hL2 hLN hΛeq ⊢
  generalize Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ)) = Λ at hΛeq ⊢
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hL2
  have hlK2 : Real.log kZero ≤ Real.log kZero / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL2 hlK
  have hΛle : Λ ≤ cZero * L := by
    have e : cZero * L = Real.log kZero / Real.log 2 * L + 4 * L := by
      unfold cZero
      ring
    rw [e, hΛeq]
    linarith
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛeq]
    linarith
  -- the diagonal threshold
  have hsD : 0 < √((2 : ℝ) ^ r) := Real.sqrt_pos.2 hD0
  have hsDN : √((2 : ℝ) ^ r) ≤ √((2 : ℝ) ^ (r + m)) := Real.sqrt_le_sqrt hDN
  have hu0 : 0 ≤ 1 + Λ / cHW := by
    have := div_nonneg hΛ0 hcH.le
    linarith
  have hu : 1 + Λ / cHW ≤ (1 / Real.log 2 + cZero / cHW) * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hl2).2 hL2
    have h2 : Λ / cHW ≤ cZero * L / cHW := div_le_div_of_nonneg_right hΛle hcH.le
    have h3 : (1 / Real.log 2 + cZero / cHW) * L = L / Real.log 2 + cZero * L / cHW := by ring
    linarith
  have htd : h * (1 + Λ / cHW) / √((2 : ℝ) ^ (r + m)) ≤
      (1 / Real.log 2 + cZero / cHW) * h / √((2 : ℝ) ^ r) * L := by
    calc h * (1 + Λ / cHW) / √((2 : ℝ) ^ (r + m)) ≤ h * (1 + Λ / cHW) / √((2 : ℝ) ^ r) :=
          div_le_div_of_nonneg_left (mul_nonneg h0.le hu0) hsD hsDN
      _ ≤ h * ((1 / Real.log 2 + cZero / cHW) * L) / √((2 : ℝ) ^ r) := by gcongr
      _ = (1 / Real.log 2 + cZero / cHW) * h / √((2 : ℝ) ^ r) * L := by ring
  -- the off-diagonal threshold
  have hK0 : 0 ≤ 4 * cZero ^ 2 + 8 * cZero / Real.log 2 := by positivity
  have hmax : 2 * max (2 * (1 / 2 ^ r * h ^ 2) * Λ) (1 / 2 ^ r * (2 * h) ^ 2) * Λ ≤
      (4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h ^ 2 / 2 ^ r * L ^ 2 := by
    have hm : max (2 * (1 / (2 : ℝ) ^ r * h ^ 2) * Λ) (1 / 2 ^ r * (2 * h) ^ 2) ≤
        2 * (1 / 2 ^ r * h ^ 2) * Λ + 1 / 2 ^ r * (2 * h) ^ 2 :=
      max_le_add_of_nonneg (by positivity) (by positivity)
    have hΛL : Λ ≤ cZero / Real.log 2 * L ^ 2 := by
      calc Λ ≤ cZero * L := hΛle
        _ ≤ cZero * L * (L / Real.log 2) :=
            le_mul_of_one_le_right (by positivity) ((one_le_div hl2).2 hL2)
        _ = cZero / Real.log 2 * L ^ 2 := by ring
    calc 2 * max (2 * (1 / 2 ^ r * h ^ 2) * Λ) (1 / 2 ^ r * (2 * h) ^ 2) * Λ
        ≤ 2 * (2 * (1 / 2 ^ r * h ^ 2) * Λ + 1 / 2 ^ r * (2 * h) ^ 2) * Λ := by gcongr
      _ = 1 / 2 ^ r * h ^ 2 * (4 * Λ ^ 2 + 8 * Λ) := by ring
      _ ≤ 1 / 2 ^ r * h ^ 2 * (4 * (cZero * L) ^ 2 + 8 * (cZero / Real.log 2 * L ^ 2)) := by
          gcongr
      _ = (4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h ^ 2 / 2 ^ r * L ^ 2 := by ring
  have hto : cDec * √(2 * max (2 * (1 / 2 ^ r * h ^ 2) * Λ) (1 / 2 ^ r * (2 * h) ^ 2) * Λ) ≤
      cDec * √(4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h / √((2 : ℝ) ^ r) * L := by
    have hy : 0 ≤ √(4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h / √((2 : ℝ) ^ r) * L := by
      positivity
    have hsq : √(2 * max (2 * (1 / 2 ^ r * h ^ 2) * Λ) (1 / 2 ^ r * (2 * h) ^ 2) * Λ) ≤
        √(4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h / √((2 : ℝ) ^ r) * L := by
      rw [Real.sqrt_le_left hy]
      have e : (√(4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h / √((2 : ℝ) ^ r) * L) ^ 2 =
          (4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h ^ 2 / 2 ^ r * L ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hK0, Real.sq_sqrt hD0.le]
      rw [e]
      exact hmax
    calc cDec * √(2 * max (2 * (1 / 2 ^ r * h ^ 2) * Λ) (1 / 2 ^ r * (2 * h) ^ 2) * Λ)
        ≤ cDec * (√(4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h / √((2 : ℝ) ^ r) * L) :=
          mul_le_mul_of_nonneg_left hsq cDec_pos.le
      _ = cDec * √(4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h / √((2 : ℝ) ^ r) * L := by ring
  have hcA : cA * h / √((2 : ℝ) ^ r) * L =
      (1 / Real.log 2 + cZero / cHW) * h / √((2 : ℝ) ^ r) * L +
        cDec * √(4 * cZero ^ 2 + 8 * cZero / Real.log 2) * h / √((2 : ℝ) ^ r) * L := by
    unfold cA
    ring
  rw [hcA]
  exact add_le_add htd hto

/-- **The failure probability** (local step): with `e^{−Λ} = δ/(K₀N⁴)`,
`D²·C(2b + N(1 + b))e^{−Λ} + 2N e^{−Λ} ≤ δ`. -/
lemma fail_le {δ : ℝ} (hδ0 : 0 < δ) :
    2 ^ r * (2 ^ r * (cDec * ((2 ^ m + 2 ^ m) *
          Real.exp (-Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ))) +
        2 ^ (r + m) * ((1 + 2 ^ m) *
          Real.exp (-Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ))))))) +
      2 ^ (r + m) * (2 * Real.exp (-Real.log (kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ)))) ≤
      δ := by
  have hk := kZero_ge
  have hk0 : 0 < kZero := by linarith
  have hc := cDec_pos
  have hN1 : (1 : ℝ) ≤ 2 ^ (r + m) := one_le_pow₀ (by norm_num)
  have hb1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hD1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hNDb : (2 : ℝ) ^ (r + m) = 2 ^ r * 2 ^ m := pow_add 2 r m
  have hDN : (2 : ℝ) ^ r ≤ 2 ^ (r + m) := by
    rw [hNDb]
    exact le_mul_of_one_le_right (by positivity) hb1
  have hbN : (2 : ℝ) ^ m ≤ 2 ^ (r + m) := by
    rw [hNDb]
    exact le_mul_of_one_le_left (by positivity) hD1
  have hpos : 0 < kZero * (2 ^ (r + m)) ^ 3 * (2 ^ (r + m) / δ) := by positivity
  rw [Real.exp_neg, Real.exp_log hpos]
  generalize (2 : ℝ) ^ (r + m) = N at hN1 hDN hbN hpos ⊢
  generalize (2 : ℝ) ^ r = D at hD1 hDN ⊢
  generalize (2 : ℝ) ^ m = b at hb1 hbN ⊢
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < D := by linarith
  have hb0 : 0 < b := by linarith
  have hE0 : 0 ≤ (kZero * N ^ 3 * (N / δ))⁻¹ := by positivity
  have hEval : kZero * N ^ 4 * (kZero * N ^ 3 * (N / δ))⁻¹ = δ := by
    field_simp
  generalize (kZero * N ^ 3 * (N / δ))⁻¹ = E at hE0 hEval ⊢
  have h1 : (b + b) * E + N * ((1 + b) * E) ≤ 4 * N ^ 2 * E := by
    have hNb : N * b ≤ N * N := mul_le_mul_of_nonneg_left hbN hN0.le
    have hNN : N * 1 ≤ N * N := mul_le_mul_of_nonneg_left hN1 hN0.le
    have hs : b + b + N * (1 + b) ≤ 4 * N ^ 2 := by nlinarith
    calc (b + b) * E + N * ((1 + b) * E) = (b + b + N * (1 + b)) * E := by ring
      _ ≤ 4 * N ^ 2 * E := mul_le_mul_of_nonneg_right hs hE0
  have h2 : D * (D * (cDec * ((b + b) * E + N * ((1 + b) * E)))) ≤
      N * (N * (cDec * (4 * N ^ 2 * E))) := by
    calc D * (D * (cDec * ((b + b) * E + N * ((1 + b) * E))))
        ≤ N * (N * (cDec * ((b + b) * E + N * ((1 + b) * E)))) := by gcongr
      _ ≤ N * (N * (cDec * (4 * N ^ 2 * E))) := by gcongr
  have h3 : N * (2 * E) ≤ N ^ 4 * (2 * E) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 (by norm_num)) (by positivity)
  calc D * (D * (cDec * ((b + b) * E + N * ((1 + b) * E)))) + N * (2 * E)
      ≤ N * (N * (cDec * (4 * N ^ 2 * E))) + N ^ 4 * (2 * E) := add_le_add h2 h3
    _ = (4 * cDec + 2) * N ^ 4 * E := by ring
    _ = kZero * N ^ 4 * E := by rw [kZero_eq]
    _ = δ := hEval

/-! ## The probability bound -/

lemma isSignVector_pm {n : ℕ} (p : Qubits n → Bool) : IsSignVector fun y => pm (p y) := by
  intro y
  show pm (p y) = 1 ∨ pm (p y) = -1
  cases p y <;> simp [pm]

lemma blk_zero (I J : Qubits r) : blk (0 : Op (r + m)) I J = 0 := by
  ext y y'
  rfl

/-- **The deterministic step**: for sign vectors `s, t`, if `max_y |K_yy| ≤ t_d` and every block
`R_I S_t A S_t C_J` has norm at most `t_o`, then every block of `P H Pᵀ` has norm at most
`t_d + t_o`. -/
lemma blk_le_of_good (H : Op (r + m)) (s t : Qubits (r + m) → ℝ) (ht : IsSignVector t)
    {tDiag tOff : ℝ} (htd0 : 0 ≤ tDiag) (hd : ∀ y, ‖kMat s H y y‖ ≤ tDiag)
    (ho : ∀ I J : Qubits r,
      ‖rowsF (m := m) I * signLayer t * offK s H * signLayer t * colsF (m := m) J‖ ≤ tOff)
    (I J : Qubits r) :
    ‖blk (flatP s t * H * (flatP s t)ᵀ) I J‖ ≤ tDiag + tOff := by
  rw [flatP_conj_split s ht H, blk_add, blk_off_eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_blk_walsh_diag_le _ htd0 hd I J) (ho I J))

/-- The contrapositive of `blk_le_of_good`, in the form `prob_mono_signs` uses. -/
lemma exists_off_of_not_good (H : Op (r + m)) (s t : Qubits (r + m) → ℝ) (ht : IsSignVector t)
    {tDiag tOff T : ℝ} (htd0 : 0 ≤ tDiag) (hd : ∀ y, ‖kMat s H y y‖ ≤ tDiag)
    (hT : tDiag + tOff ≤ T)
    (hbad : ¬∀ I J : Qubits r, ‖blk (flatP s t * H * (flatP s t)ᵀ) I J‖ ≤ T) :
    ∃ I J : Qubits r,
      tOff < ‖rowsF (m := m) I * signLayer t * offK s H * signLayer t * colsF (m := m) J‖ := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  exact hbad fun I J => (blk_le_of_good H s t ht htd0 hd hno I J).trans hT

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The failure probability of (12)** (`Liu26` App. B1): the diagonal part fails with probability
at most `2N e^{−Λ}` (Fact 1); for each fixed `σ` with the diagonal part good, each of the `D²`
off-diagonal blocks fails with probability at most `C (2b + N(1 + b)) e^{−Λ}` (Facts 3 and 2). -/
lemma prob_bad_le {H : Op (r + m)} (hH : H.IsHermitian) (htr : H.trace = 0) {h : ℝ}
    (hh : ‖H‖ ≤ h) (h0 : 0 < h) {Λ : ℝ} (hΛ : 0 < Λ) {T : ℝ}
    (hT : h * (1 + Λ / cHW) / √((2 : ℝ) ^ (r + m)) +
      cDec * √(2 * max (2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ) (2 ^ m / 2 ^ (r + m) * (2 * h) ^ 2) *
        Λ) ≤ T)
    {σ τ : Qubits (r + m) → Ω → ℝ} (hστ : IsRademacherFamily μ (Sum.elim σ τ)) :
    μ.real {ω | ¬∀ I J : Qubits r, ‖blk (flatP (fun x => σ x ω) (fun x => τ x ω) * H *
        (flatP (fun x => σ x ω) (fun x => τ x ω))ᵀ) I J‖ ≤ T} ≤
      2 ^ r * (2 ^ r * (cDec * ((2 ^ m + 2 ^ m) * Real.exp (-Λ) +
        2 ^ (r + m) * ((1 + 2 ^ m) * Real.exp (-Λ))))) + 2 ^ (r + m) * (2 * Real.exp (-Λ)) := by
  have hσ := rademacher_inl hστ
  have hτ := rademacher_inr hστ
  have hc := cDec_pos
  have hcH := cHW_pos
  have htd0 : 0 ≤ h * (1 + Λ / cHW) / √((2 : ℝ) ^ (r + m)) := by
    have := div_nonneg hΛ.le hcH.le
    exact div_nonneg (mul_nonneg h0.le (by linarith)) (Real.sqrt_nonneg _)
  have hS : ∀ p : Qubits (r + m) → Bool, ∀ x, |pm (p x)| ≤ 1 := fun p x => by
    cases p x <;> simp [pm]
  refine (prob_le_of_forall hστ
    (fun s t => ¬∀ I J : Qubits r, ‖blk (flatP s t * H * (flatP s t)ᵀ) I J‖ ≤ T)
    (fun s => ∀ y, ‖kMat s H y y‖ ≤ h * (1 + Λ / cHW) / √((2 : ℝ) ^ (r + m)))
    (ε := 2 ^ r * (2 ^ r * (cDec * ((2 ^ m + 2 ^ m) * Real.exp (-Λ) +
        2 ^ (r + m) * ((1 + 2 ^ m) * Real.exp (-Λ)))))) (by positivity) ?_).trans
    (add_le_add le_rfl (prob_diag_le hσ hH htr hh h0 hΛ.le))
  intro p hp
  have hA : ‖offK (fun y => pm (p y)) H‖ ≤ 2 * h :=
    (norm_offK_le (hS p) H).trans (by linarith)
  have hrow : ∀ z, ∑ z', ‖offK (fun y => pm (p y)) H z z'‖ ^ 2 ≤ h ^ 2 := fun z =>
    (sum_norm_sq_offK_row_le (hS p) H z).trans (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  refine (prob_mono_signs hτ
    (Q₁ := fun t => ¬∀ I J : Qubits r,
      ‖blk (flatP (fun y => pm (p y)) t * H * (flatP (fun y => pm (p y)) t)ᵀ) I J‖ ≤ T)
    (Q₂ := fun t => ∃ I J : Qubits r, cDec * √(2 * max (2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ)
        (2 ^ m / 2 ^ (r + m) * (2 * h) ^ 2) * Λ) <
      ‖rowsF (m := m) I * signLayer t * offK (fun y => pm (p y)) H * signLayer t *
        colsF (m := m) J‖)
    (fun q hq => exists_off_of_not_good H _ _ (isSignVector_pm q) htd0 hp hT hq)).trans ?_
  refine (measureReal_mono (s₂ := ⋃ I : Qubits r, ⋃ J : Qubits r, {ω | cDec * √(2 * max
      (2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ) (2 ^ m / 2 ^ (r + m) * (2 * h) ^ 2) * Λ) <
      ‖rowsF (m := m) I * signLayer (fun x => τ x ω) * offK (fun y => pm (p y)) H *
        signLayer (fun x => τ x ω) * colsF (m := m) J‖}) ?_ (measure_ne_top μ _)).trans ?_
  · intro ω hω
    obtain ⟨I, J, hIJ⟩ := hω
    exact Set.mem_iUnion.2 ⟨I, Set.mem_iUnion.2 ⟨J, hIJ⟩⟩
  · refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun I _ => measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
      prob_off_block_le hστ (offK (fun y => pm (p y)) H) (offK_diag _ H) h0 hA hrow hΛ I J).trans
      ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, DENSITY.card_qubits, nsmul_eq_mul,
      nsmul_eq_mul]
    norm_num

/-! ## Eq. (12) -/

/-- **Lemma 5, Eq. (12)** (`Liu26` p. 7, proof in App. B1 p. 15): with
`C_A = 1/log 2 + c₀/c + C √(4c₀² + 8c₀/log 2)`, for every Hermitian `H` with `tr H = 0` and every
`δ ∈ (0, 1/2)`, with probability at least `1 − δ` every block of `P H Pᵀ` has norm at most
`(C_A ‖H‖/√D) log(N/δ)`. -/
theorem lemma5BlockBound : Lemma5BlockBound := by
  refine ⟨cA, cA_pos, ?_⟩
  intro r m H hH htr δ hδ0 hδ1 Ω _ μ _ σ τ hστ
  have hbad : μ.real {ω | ¬∀ I J : Qubits r, ‖blk (flatP (fun x => σ x ω) (fun x => τ x ω) * H *
      (flatP (fun x => σ x ω) (fun x => τ x ω))ᵀ) I J‖ ≤
        cA * ‖H‖ / Real.sqrt (2 ^ r) * Real.log (2 ^ (r + m) / δ)} ≤ δ := by
    by_cases hH0 : ‖H‖ = 0
    · have hH' : H = 0 := norm_eq_zero.1 hH0
      have hempty : {ω | ¬∀ I J : Qubits r, ‖blk (flatP (fun x => σ x ω) (fun x => τ x ω) * H *
          (flatP (fun x => σ x ω) (fun x => τ x ω))ᵀ) I J‖ ≤
            cA * ‖H‖ / Real.sqrt (2 ^ r) * Real.log (2 ^ (r + m) / δ)} = ∅ := by
        ext ω
        simp [hH', blk_zero]
      rw [hempty, measureReal_empty]
      exact hδ0.le
    · have h0 : 0 < ‖H‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hH0)
      exact (prob_bad_le hH htr le_rfl h0 (lam_pos hδ0 hδ1) (thr_le h0 hδ0 hδ1) hστ).trans
        (fail_le hδ0)
  have hcomp := prob_eq_one_sub hστ (fun v => ∀ I J : Qubits r,
    ‖blk (flatP (fun x => v (Sum.inl x)) (fun x => v (Sum.inr x)) * H *
      (flatP (fun x => v (Sum.inl x)) (fun x => v (Sum.inr x)))ᵀ) I J‖ ≤
        cA * ‖H‖ / Real.sqrt (2 ^ r) * Real.log (2 ^ (r + m) / δ))
  simp only [Sum.elim_inl, Sum.elim_inr] at hcomp
  rw [hcomp]
  linarith

end

end QAlgLib.LIUQDRIFT
