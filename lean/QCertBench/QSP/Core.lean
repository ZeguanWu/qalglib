import QCertBench.QSP.Achievable

/-!
# QSP: Theorem 1 "if" and the error budget of Theorem 2

* `polyA`, `polyC`: Low–Chuang's remark after Theorem 1, the rewriting of the Fourier series (3), (4)
  by Chebyshev polynomials, at `x = cos(θ/2)`: `∑ a_k T_{2k}(x) = A(θ)` and
  `-s ∑ (-c_k) U_{2k-1}(x) = C(θ)`.
* `theorem1_if`: Low–Chuang Theorem 1, "if" (rule 4; `ITEM.md`, D1).
* `numeric`: the estimates of Eqs. (9)–(11), with Theorem 1's condition (1) by Cauchy–Schwarz (QSP-2)
  (`ITEM.md`, D2).
* `core`: the single-qubit content of Theorem 2. It assumes only `e^{ih(0)} = 1`, which is all the
  proof uses of `IsTargetPhase`, so `qubsim` can use it for `h(θ) = -τ sin θ` (QSP-8).
-/

namespace QCertBench.QSP

open Polynomial Polynomial.Chebyshev QCertBench.QSPCHAR

noncomputable section

/-! ## Fourier series as polynomials in `cos(θ/2)` -/

/-- `∑_{k=0}^{N/2} a_k T_{2k}`. -/
def polyA (N : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (N / 2 + 1), C (a k) * T ℝ (2 * (k : ℤ))

/-- `-∑_{k=0}^{N/2} c_k U_{2k-1}`; `U_{-1} = 0`. -/
def polyC (N : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  -∑ k ∈ Finset.range (N / 2 + 1), C (c k) * U ℝ (2 * (k : ℤ) - 1)

lemma polyA_eval (N : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    (polyA N a).eval (Real.cos (θ / 2)) = fourierA N a θ := by
  simp only [polyA, fourierA, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [T_real_cos]
  congr 2
  push_cast
  ring

lemma polyC_eval (N : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    -(Real.sin (θ / 2) * (polyC N c).eval (Real.cos (θ / 2))) = fourierC N c θ := by
  simp only [polyC, fourierC, eval_neg, eval_finsetSum, eval_mul, eval_C]
  rw [mul_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := U_real_cos (θ / 2) (2 * (k : ℤ) - 1)
  have e : (((2 * (k : ℤ) - 1 : ℤ) : ℝ) + 1) * (θ / 2) = k * θ := by
    push_cast
    ring
  rw [e] at h
  rw [← h]
  ring

/-! ## Degrees and parities -/

lemma C_two : (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat Polynomial.C 2

lemma sh_T (n : ℕ) : Sh (n : ℤ) (T ℝ (n : ℤ)) ∧ Sh ((n : ℤ) + 1) (T ℝ ((n : ℤ) + 1)) := by
  induction n with
  | zero =>
    refine ⟨by simpa using sh_one, ?_⟩
    simpa using sh_X
  | succ n ih =>
    refine ⟨by exact_mod_cast ih.2, ?_⟩
    have e : T ℝ (((n + 1 : ℕ) : ℤ) + 1) = C 2 * (X * T ℝ ((n : ℤ) + 1)) - T ℝ (n : ℤ) := by
      have := T_add_two ℝ (n : ℤ)
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; ring, this, C_two]
      ring
    rw [e]
    have h1 := (ih.2.X_mul).C_mul (2 : ℝ)
    have h2 := ih.1.add_two
    exact (h1.congr (by push_cast; ring)).sub (h2.congr (by push_cast; ring))

lemma sh_U (n : ℕ) : Sh (n : ℤ) (U ℝ (n : ℤ)) ∧ Sh ((n : ℤ) + 1) (U ℝ ((n : ℤ) + 1)) := by
  induction n with
  | zero =>
    refine ⟨by simpa using sh_one, ?_⟩
    have : U ℝ (1 : ℤ) = C 2 * X := by rw [U_one, C_two]
    simpa [this] using (sh_X (R := ℝ)).C_mul (2 : ℝ)
  | succ n ih =>
    refine ⟨by exact_mod_cast ih.2, ?_⟩
    have e : U ℝ (((n + 1 : ℕ) : ℤ) + 1) = C 2 * (X * U ℝ ((n : ℤ) + 1)) - U ℝ (n : ℤ) := by
      have := U_add_two ℝ (n : ℤ)
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; ring, this, C_two]
      ring
    rw [e]
    have h1 := (ih.2.X_mul).C_mul (2 : ℝ)
    have h2 := ih.1.add_two
    exact (h1.congr (by push_cast; ring)).sub (h2.congr (by push_cast; ring))

lemma sh_sum {d : ℤ} {s : Finset ℕ} {f : ℕ → ℝ[X]} (h : ∀ k ∈ s, Sh d (f k)) :
    Sh d (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sh.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma sh_polyA {N : ℕ} (hN : Even N) (a : ℕ → ℝ) : Sh (N : ℤ) (polyA N a) := by
  obtain ⟨m, rfl⟩ := hN
  refine sh_sum fun k hk => ?_
  have hk' : k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  have h := (sh_T (2 * k)).1.C_mul (a k)
  push_cast at h
  refine h.mono (by push_cast; omega) ?_
  exact ⟨(k : ℤ) + m, by push_cast; ring⟩

lemma sh_polyC {N : ℕ} (hN : Even N) (c : ℕ → ℝ) : Sh ((N : ℤ) - 1) (polyC N c) := by
  obtain ⟨m, rfl⟩ := hN
  refine Sh.neg (sh_sum fun k hk => ?_)
  have hk' : k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using Sh.zero _
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := (sh_U (2 * j + 1)).1.C_mul (c (j + 1))
    have e : (((2 * j + 1 : ℕ) : ℤ)) = 2 * ((j + 1 : ℕ) : ℤ) - 1 := by
      push_cast
      ring
    rw [e] at h
    refine h.mono (by push_cast; omega) ?_
    exact ⟨(j : ℤ) + 1 + m - 1, by push_cast; ring⟩

/-! ## Theorem 1, "if" -/

/-- A point of `[-1, 1]` is `cos(θ/2)` for `θ = 2 arccos x`, with `sin²(θ/2) = 1 - x²`. -/
lemma exists_angle {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ θ : ℝ, Real.cos (θ / 2) = x ∧ Real.sin (θ / 2) ^ 2 = 1 - x ^ 2 := by
  refine ⟨2 * Real.arccos x, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ (two_ne_zero)]
    exact Real.cos_arccos hx.1 hx.2
  · rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.sin_arccos,
      Real.sq_sqrt (by nlinarith [hx.1, hx.2])]

lemma fourierC_zero (N : ℕ) (c : ℕ → ℝ) : fourierC N c 0 = 0 := by
  simp [fourierC]

lemma polyA_eval_one (N : ℕ) (a : ℕ → ℝ) : (polyA N a).eval 1 = fourierA N a 0 := by
  have h := polyA_eval N a 0
  simpa using h

/-- **Low–Chuang Theorem 1, "if"** (quoted from [8] in the source; proved from Gilyén et al.
Theorems 3 and 5; `ITEM.md`, D1): for even `N`, real Fourier series `A`, `C` of degree `N/2` with
(1) `A² + C² ≤ 1` and (2) `A(0) = 1` are implemented by some `φ ∈ ℝ^N`. -/
theorem theorem1_if {N : ℕ} (hN : Even N) (a c : ℕ → ℝ)
    (h1 : ∀ θ : ℝ, fourierA N a θ ^ 2 + fourierC N c θ ^ 2 ≤ 1) (h2 : fourierA N a 0 = 1) :
    ∃ φ : Fin N → ℝ, ∀ θ : ℝ,
      plusEntry (qspSeq φ θ) = (fourierA N a θ : ℂ) + Complex.I * (fourierC N c θ : ℂ) := by
  have hvi : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (polyA N a).eval x ^ 2 + (1 - x ^ 2) * (polyC N c).eval x ^ 2 ≤ 1 := by
    intro x hx
    obtain ⟨θ, rfl, hs⟩ := exists_angle hx
    have := h1 θ
    rw [← polyA_eval, ← polyC_eval] at this
    rw [← hs]
    nlinarith
  obtain ⟨φ, hφ⟩ := achievable_poly (sh_polyA hN a) (sh_polyC hN c) hvi
    (by rw [polyA_eval_one, h2])
  refine ⟨φ, fun θ => ?_⟩
  rw [hφ θ, polyA_eval, ← polyC_eval]
  push_cast
  ring

/-! ## The estimates of Eqs. (9)–(11) -/

lemma norm_sq_add_I (x y : ℝ) : ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma cauchy_two {a b c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) : (c * a + d * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (c * b - d * a)]

lemma le_one_of_sq_le_one {x : ℝ} (h0 : 0 ≤ x) (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  nlinarith

lemma abs_le_one_of_sq_add {x y : ℝ} (h : x ^ 2 + y ≤ 1) (hy : 0 ≤ y) : |x| ≤ 1 := by
  rw [abs_le_one_iff_mul_self_le_one]
  nlinarith

/-- `1 - ((1 - ε)/(1 + ε))² ≤ 4ε`, in the form the proof uses. -/
lemma le_four_mul {ε n b : ℝ} (hε : 0 ≤ ε) (h : (1 - ε) ^ 2 ≤ ((1 + ε) * n) ^ 2) (hb0 : 0 ≤ b)
    (hb : b ≤ 1 - n ^ 2) : b ≤ 4 * ε := by
  have h1 : (1 + ε) ^ 2 * b ≤ (1 + ε) ^ 2 * (1 - n ^ 2) :=
    mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have e1 : (1 + ε) ^ 2 * (1 - n ^ 2) = (1 + ε) ^ 2 - ((1 + ε) * n) ^ 2 := by ring
  have e2 : (1 + ε) ^ 2 - (1 - ε) ^ 2 = 4 * ε := by ring
  have h2 : b ≤ (1 + ε) ^ 2 * b := le_mul_of_one_le_left hb0 (by nlinarith)
  linarith

lemma abs_mul_le_of_sq {x y t : ℝ} (hx : x ^ 2 ≤ t) (hy : y ^ 2 ≤ t) : |x * y| ≤ t := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

/-- **The error budget** of Eqs. (9)–(11), in terms of `A₁, C₁, B`, `cos δ`, `sin δ`:
`|A₂ + iC₁ - e| ≤ 8ε` and `|A₂ + iC₁|² ≥ 1 - 16ε`, where `A₂ = A₁ cos δ + B sin δ`. For `ε ≥ 1/4` the
error bound follows from condition (1) alone. -/
lemma numeric {ε A1 C1 B cd sd : ℝ} {e : ℂ} (hε : 0 ≤ ε) (he : ‖e‖ = 1)
    (happ : ‖(((1 + ε) * A1 : ℝ) : ℂ) + Complex.I * (((1 + ε) * C1 : ℝ) : ℂ) - e‖ ≤ ε)
    (hsos : A1 ^ 2 + C1 ^ 2 + B ^ 2 ≤ 1) (hcs : cd ^ 2 + sd ^ 2 = 1) (hcd : 1 - ε ≤ (1 + ε) * cd) :
    ‖((cd * A1 + sd * B : ℝ) : ℂ) + Complex.I * (C1 : ℂ) - e‖ ≤ 8 * ε ∧
      1 - 16 * ε ≤ ‖((cd * A1 + sd * B : ℝ) : ℂ) + Complex.I * (C1 : ℂ)‖ ^ 2 := by
  set f2 : ℂ := ((cd * A1 + sd * B : ℝ) : ℂ) + Complex.I * (C1 : ℂ) with hf2
  set f1 : ℂ := (A1 : ℂ) + Complex.I * (C1 : ℂ) with hf1
  -- condition (1) for `(A₂, C₁)`, by Cauchy–Schwarz (QSP-2)
  have hcs2 : (cd * A1 + sd * B) ^ 2 ≤ A1 ^ 2 + B ^ 2 := cauchy_two hcs
  have hf2sq : ‖f2‖ ^ 2 = (cd * A1 + sd * B) ^ 2 + C1 ^ 2 := norm_sq_add_I _ _
  have hf2le : ‖f2‖ ≤ 1 := le_one_of_sq_le_one (norm_nonneg _) (by linarith)
  have htri : ‖f2 - e‖ ≤ ‖f2‖ + ‖e‖ := norm_sub_le _ _
  by_cases hbig : 1 / 4 ≤ ε
  · refine ⟨by rw [he] at htri; linarith, ?_⟩
    have := sq_nonneg ‖f2‖
    linarith
  push Not at hbig
  have hf1sq : ‖f1‖ ^ 2 = A1 ^ 2 + C1 ^ 2 := norm_sq_add_I _ _
  have hf1le : ‖f1‖ ≤ 1 := le_one_of_sq_le_one (norm_nonneg _) (by linarith [sq_nonneg B])
  -- `r f₁ - e` and `f₁ - e = (r f₁ - e) - ε f₁`
  have hscale : (((1 + ε) * A1 : ℝ) : ℂ) + Complex.I * (((1 + ε) * C1 : ℝ) : ℂ) =
      ((1 + ε : ℝ) : ℂ) * f1 := by
    rw [hf1]; push_cast; ring
  rw [hscale] at happ
  have hnormr : ‖((1 + ε : ℝ) : ℂ) * f1‖ = (1 + ε) * ‖f1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  -- the lower bound `r |f₁| ≥ 1 - ε`
  have hlow : 1 - ε ≤ (1 + ε) * ‖f1‖ := by
    have h1 := norm_sub_le (((1 + ε : ℝ) : ℂ) * f1) (((1 + ε : ℝ) : ℂ) * f1 - e)
    have h2 : ((1 + ε : ℝ) : ℂ) * f1 - (((1 + ε : ℝ) : ℂ) * f1 - e) = e := by ring
    rw [h2, he, hnormr] at h1
    linarith
  have hf1e : ‖f1 - e‖ ≤ 2 * ε := by
    have h : f1 - e = (((1 + ε : ℝ) : ℂ) * f1 - e) - ((ε : ℝ) : ℂ) * f1 := by
      push_cast; ring
    rw [h]
    have h3 : ‖((ε : ℝ) : ℂ) * f1‖ = ε * ‖f1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    have h4 := norm_sub_le (((1 + ε : ℝ) : ℂ) * f1 - e) (((ε : ℝ) : ℂ) * f1)
    rw [h3] at h4
    have h5 : ε * ‖f1‖ ≤ ε := mul_le_of_le_one_right hε hf1le
    linarith
  -- `B² ≤ 4ε`, `sin²δ ≤ 4ε`, `1 - cos δ ≤ 2ε`
  have hpos1 : 0 ≤ 1 - ε := by linarith
  have h1e : (1 - ε) ^ 2 ≤ ((1 + ε) * ‖f1‖) ^ 2 := pow_le_pow_left₀ hpos1 hlow 2
  have h2e : (1 - ε) ^ 2 ≤ ((1 + ε) * cd) ^ 2 := pow_le_pow_left₀ hpos1 hcd 2
  have hB : B ^ 2 ≤ 4 * ε :=
    le_four_mul hε h1e (sq_nonneg B) (by rw [hf1sq]; linarith)
  have hsd : sd ^ 2 ≤ 4 * ε :=
    le_four_mul hε h2e (sq_nonneg sd) (by linarith)
  have hcdabs : |cd| ≤ 1 := abs_le_one_of_sq_add (by linarith : cd ^ 2 + sd ^ 2 ≤ 1) (sq_nonneg sd)
  have hcd1 : cd ≤ 1 := (le_abs_self cd).trans hcdabs
  have hcd2 : 1 - cd ≤ 2 * ε := by
    have : ε * cd ≤ ε := mul_le_of_le_one_right hε hcd1
    linarith
  have hA1 : |A1| ≤ 1 :=
    abs_le_one_of_sq_add (y := C1 ^ 2 + B ^ 2) (by linarith) (by positivity)
  -- `|A₂ - A₁| ≤ 6ε`
  have hD : |cd * A1 + sd * B - A1| ≤ 6 * ε := by
    have e1 : cd * A1 + sd * B - A1 = -(1 - cd) * A1 + sd * B := by ring
    rw [e1]
    have h5 : |-(1 - cd) * A1| ≤ 2 * ε := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - cd)]
      have : (1 - cd) * |A1| ≤ 1 - cd := mul_le_of_le_one_right (by linarith) hA1
      linarith
    have h6 : |sd * B| ≤ 4 * ε := abs_mul_le_of_sq hsd hB
    have := abs_add_le (-(1 - cd) * A1) (sd * B)
    linarith
  have hf21 : f2 - f1 = ((cd * A1 + sd * B - A1 : ℝ) : ℂ) := by
    rw [hf2, hf1]; push_cast; ring
  have hmain : ‖f2 - e‖ ≤ 8 * ε := by
    have h7 : f2 - e = (f2 - f1) + (f1 - e) := by ring
    rw [h7]
    have h8 := norm_add_le (f2 - f1) (f1 - e)
    have h9 : ‖f2 - f1‖ = |cd * A1 + sd * B - A1| := by
      rw [hf21, Complex.norm_real, Real.norm_eq_abs]
    linarith
  refine ⟨hmain, ?_⟩
  by_cases h8 : 1 - 8 * ε ≤ 0
  · have := sq_nonneg ‖f2‖
    linarith
  · push Not at h8
    have hlow2 : 1 - 8 * ε ≤ ‖f2‖ := by
      have := norm_sub_le f2 (f2 - e)
      have h9 : f2 - (f2 - e) = e := by ring
      rw [h9, he] at this
      linarith
    have h10 := pow_le_pow_left₀ h8.le hlow2 2
    have h11 : (1 - 8 * ε) ^ 2 = 1 - 16 * ε + 64 * ε ^ 2 := by ring
    linarith [sq_nonneg ε]

/-! ## The single-qubit core -/

/-- **The single-qubit content of Low–Chuang Theorem 2.** For even `N`, given `A, C, ε`, there is
`φ ∈ ℝ^N` such that for every `h` with `e^{ih(0)} = 1` and (7): `⟨+|V̂(θ)|+⟩` is within `8ε` of
`e^{ih(θ)}`, and its square modulus is at least `1 - 16ε`. -/
theorem core {N : ℕ} (hN : Even N) (a c : ℕ → ℝ) (ε : ℝ) :
    ∃ φ : Fin N → ℝ, ∀ h : ℝ → ℝ, Complex.exp (Complex.I * (h 0 : ℂ)) = 1 →
      Approximates N a c h ε →
      (∀ θ : ℝ, ‖plusEntry (qspSeq φ θ) - Complex.exp (Complex.I * (h θ : ℂ))‖ ≤ 8 * ε) ∧
      (∀ θ : ℝ, 1 - 16 * ε ≤ ‖plusEntry (qspSeq φ θ)‖ ^ 2) := by
  set r : ℝ := 1 + ε with hr
  set Pt1 : ℝ[X] := C r⁻¹ * polyA N a with hPt1
  set Qt1 : ℝ[X] := C r⁻¹ * polyC N c with hQt1
  have hSP : Sh (N : ℤ) Pt1 := (sh_polyA hN a).C_mul _
  have hSQ : Sh ((N : ℤ) - 1) Qt1 := (sh_polyC hN c).C_mul _
  have ev1 : ∀ θ, Pt1.eval (Real.cos (θ / 2)) = r⁻¹ * fourierA N a θ := fun θ => by
    simp only [hPt1, eval_mul, eval_C, polyA_eval]
  have ev2 : ∀ θ, -(Real.sin (θ / 2) * Qt1.eval (Real.cos (θ / 2))) = r⁻¹ * fourierC N c θ :=
    fun θ => by
      simp only [hQt1, eval_mul, eval_C, ← polyC_eval]
      ring
  by_cases hgood : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Pt1.eval x ^ 2 + (1 - x ^ 2) * Qt1.eval x ^ 2 ≤ 1
  swap
  · -- no `h` can satisfy (7)
    refine ⟨fun _ => 0, fun h _ happ => ?_⟩
    exfalso
    apply hgood
    intro x hx
    obtain ⟨θ, rfl, hs⟩ := exists_angle hx
    have hε : 0 ≤ ε := (norm_nonneg _).trans (happ 0)
    have hrpos : 0 < r := by rw [hr]; linarith
    have hn : ‖(fourierA N a θ : ℂ) + Complex.I * (fourierC N c θ : ℂ)‖ ≤ r := by
      have h1 := norm_add_le ((fourierA N a θ : ℂ) + Complex.I * (fourierC N c θ : ℂ) -
        Complex.exp (Complex.I * (h θ : ℂ))) (Complex.exp (Complex.I * (h θ : ℂ)))
      have h2 : ‖Complex.exp (Complex.I * (h θ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [sub_add_cancel, h2] at h1
      have := happ θ
      rw [hr]
      linarith
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [norm_sq_add_I] at hn2
    rw [← hs, ev1]
    have e2 : Real.sin (θ / 2) ^ 2 * Qt1.eval (Real.cos (θ / 2)) ^ 2 =
        (r⁻¹ * fourierC N c θ) ^ 2 := by
      rw [← ev2]; ring
    rw [e2, mul_pow, mul_pow, ← mul_add]
    have hri : (r⁻¹) ^ 2 * r ^ 2 = 1 := by
      field_simp
    nlinarith [sq_nonneg r⁻¹]
  -- the completion `B, D` (Gilyén et al. Lemma 6)
  set A' : ℝ[X] := 1 - Pt1 ^ 2 - (1 - X ^ 2) * Qt1 ^ 2 with hA'
  have hA'sh : Sh ((2 * N : ℕ) : ℤ) A' := by
    have e1 : Sh ((2 * N : ℕ) : ℤ) (1 : ℝ[X]) :=
      sh_one.mono (by positivity) ⟨N, by push_cast; ring⟩
    have e2 : Sh ((2 * N : ℕ) : ℤ) (Pt1 ^ 2) := by
      rw [sq]
      exact (hSP.mul hSP).congr (by push_cast; ring)
    have e3 : Sh ((2 * N : ℕ) : ℤ) ((1 - X ^ 2) * Qt1 ^ 2) := by
      rw [sq Qt1]
      exact (sh_one_sub_X_sq.mul (hSQ.mul hSQ)).congr (by push_cast; ring)
    exact (e1.sub e2).sub e3
  have hA'even : IsEvenPoly A' := isEvenPoly_of_sh ⟨N, by push_cast; ring⟩ hA'sh
  have hA'deg : A'.degree ≤ (2 * N : ℕ) := ((sh_iff A' (2 * N)).mp hA'sh).1
  have hA'pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ A'.eval x := fun x hx => by
    have := hgood x hx
    simp only [hA', eval_sub, eval_one, eval_pow, eval_mul, eval_X]
    linarith
  obtain ⟨B, D, hBD, hBd, -, hBp, -⟩ := lemma6 N A' hA'even hA'deg hA'pos
  have hSB : Sh (N : ℤ) B := (sh_iff B N).mpr ⟨hBd, hBp⟩
  have hid : ∀ x : ℝ, Pt1.eval x ^ 2 + B.eval x ^ 2 + (1 - x ^ 2) * Qt1.eval x ^ 2 +
      (1 - x ^ 2) * D.eval x ^ 2 = 1 := fun x => by
    have := congrArg (eval x) hBD
    simp only [hA', eval_sub, eval_one, eval_pow, eval_mul, eval_X, eval_add] at this
    linarith
  -- `cos δ = A₁(0)`, `sin δ = B(0)`, `A₂ = A₁ cos δ + B sin δ` (Eq. (10))
  set cd := Pt1.eval 1 with hcd
  set sd := B.eval 1 with hsd
  have hcs : cd ^ 2 + sd ^ 2 = 1 := by
    have := hid 1
    norm_num at this
    linarith
  set Pt2 : ℝ[X] := C cd * Pt1 + C sd * B with hPt2
  have hSP2 : Sh (N : ℤ) Pt2 := (hSP.C_mul cd).add (hSB.C_mul sd)
  have hPt2ev : ∀ x, Pt2.eval x = cd * Pt1.eval x + sd * B.eval x := fun x => by
    simp [hPt2]
  have hvi : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Pt2.eval x ^ 2 + (1 - x ^ 2) * Qt1.eval x ^ 2 ≤ 1 := by
    intro x hx
    have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 := hid x
    have h2 : 0 ≤ (1 - x ^ 2) * D.eval x ^ 2 := mul_nonneg h0 (sq_nonneg _)
    rw [hPt2ev]
    nlinarith [sq_nonneg (cd * B.eval x - sd * Pt1.eval x)]
  have hP21 : Pt2.eval 1 = 1 := by
    rw [hPt2ev]
    nlinarith
  obtain ⟨φ, hφ⟩ := achievable_poly hSP2 hSQ hvi hP21
  refine ⟨φ, fun h h0 happ => ?_⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (happ 0)
  have hrpos : 0 < r := by rw [hr]; linarith
  have hrne : r ≠ 0 := hrpos.ne'
  -- `A(0) ≥ 1 - ε`
  have hA0 : 1 - ε ≤ r * cd := by
    have e1 : r * cd = fourierA N a 0 := by
      rw [hcd, hPt1, eval_mul, eval_C, polyA_eval_one]
      field_simp
    rw [e1]
    have h1 := happ 0
    rw [h0, fourierC_zero] at h1
    have h2 : (fourierA N a 0 : ℂ) + Complex.I * ((0 : ℝ) : ℂ) - 1 = ((fourierA N a 0 - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    have := (abs_le.mp h1).1
    linarith
  have main : ∀ θ : ℝ,
      ‖plusEntry (qspSeq φ θ) - Complex.exp (Complex.I * (h θ : ℂ))‖ ≤ 8 * ε ∧
        1 - 16 * ε ≤ ‖plusEntry (qspSeq φ θ)‖ ^ 2 := by
    intro θ
    set x := Real.cos (θ / 2) with hx
    set s := Real.sin (θ / 2) with hs
    have hsx : s ^ 2 = 1 - x ^ 2 := by
      have := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hs, hx]
      linarith
    have he : ‖Complex.exp (Complex.I * (h θ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    set C1 : ℝ := -(s * Qt1.eval x) with hC1
    have hC1sq : C1 ^ 2 = (1 - x ^ 2) * Qt1.eval x ^ 2 := by
      rw [hC1, ← hsx]; ring
    have hsos : Pt1.eval x ^ 2 + C1 ^ 2 + B.eval x ^ 2 ≤ 1 := by
      have h1 := hid x
      have h2 : 0 ≤ (1 - x ^ 2) * D.eval x ^ 2 := mul_nonneg (by rw [← hsx]; positivity) (sq_nonneg _)
      rw [hC1sq]
      linarith
    have happ' : ‖(((1 + ε) * Pt1.eval x : ℝ) : ℂ) + Complex.I * (((1 + ε) * C1 : ℝ) : ℂ) -
        Complex.exp (Complex.I * (h θ : ℂ))‖ ≤ ε := by
      have e1 : (1 + ε) * Pt1.eval x = fourierA N a θ := by
        have e0 : Pt1.eval x = r⁻¹ * fourierA N a θ := ev1 θ
        rw [← hr, e0]; field_simp
      have e2 : (1 + ε) * C1 = fourierC N c θ := by
        have e0 : C1 = r⁻¹ * fourierC N c θ := ev2 θ
        rw [← hr, e0]; field_simp
      rw [e1, e2]
      exact happ θ
    have hval : plusEntry (qspSeq φ θ) =
        ((cd * Pt1.eval x + sd * B.eval x : ℝ) : ℂ) + Complex.I * (C1 : ℂ) := by
      rw [hφ θ, ← hx, ← hs, hPt2ev, hC1]
      push_cast
      ring
    rw [hval]
    exact numeric hε he happ' hsos hcs hA0
  exact ⟨fun θ => (main θ).1, fun θ => (main θ).2⟩

end

end QCertBench.QSP
