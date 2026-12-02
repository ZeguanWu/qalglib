import QCertBench.GQSP.Column

/-!
# GQSP: Theorem 3, "⟸" (every admissible pair comes from some angles)

MW23 (arXiv:2308.01501v2) Theorem 3, the reverse direction, by induction on `d` as in the source,
with its coefficient step and its choice of `θ_d, φ_d` replaced by local derivations (`ITEM.md`
R13):
* `eq_zero_of_circle`: a polynomial vanishing on `𝕋` is zero (it vanishes at `N` distinct roots of
  unity, `N` above its degree). This replaces MW23's (24).
* `coeff_orth`: if `|P|² + |Q|² = 1` on `𝕋` and `deg P, deg Q ≤ n`, `n ≥ 1`, then
  `a_0 a_n* + b_0 b_n* = 0`, from `P P̃ + Q Q̃ − xⁿ = 0` with `P̃(z) = zⁿ P(z)*` on `𝕋` (`mirror`).
* `exists_reduce_angles`: `θ, φ` with `e^{−iφ} cos θ a_0 + sin θ b_0 = 0` and
  `e^{−iφ} sin θ a_n − cos θ b_n = 0`, from a unit vector parallel to `(a_n, b_n)` or, if that is
  zero, orthogonal to `(a_0, b_0)`.
* `reduce`: (15)–(16), `P̂ = (e^{−iφ}cP + sQ)/x`, `Q̂ = e^{−iφ}sP − cQ`, of degree `≤ d − 1`, with
  `|P̂|² + |Q̂|² = 1` on `𝕋` ((17)–(19)) and (10)–(11) giving back `(P, Q)`.
* `base_angles`: the base case, `(p, q) = (e^{i(λ+φ)} cos θ, e^{iλ} sin θ)` (the first column of
  (8); MW23 print `e^{iφ} sin θ` for the second entry, GQSP-1).
-/

namespace QCertBench.GQSP

open Matrix Polynomial QCertBench.CIRCUIT

noncomputable section

local notation "conj" => starRingEnd ℂ

/-! ## A polynomial vanishing on the unit circle is zero -/

theorem eq_zero_of_circle (F : ℂ[X]) (h : ∀ z : ℂ, ‖z‖ = 1 → F.eval z = 0) : F = 0 := by
  have hN : F.natDegree + 1 ≠ 0 := Nat.succ_ne_zero _
  have hζ := Complex.isPrimitiveRoot_exp (F.natDegree + 1) hN
  apply F.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun i : Fin (F.natDegree + 1) =>
      Complex.exp (2 * ↑Real.pi * Complex.I / ↑(F.natDegree + 1)) ^ (i : ℕ))
  · intro i j hij
    exact Fin.ext (hζ.pow_inj i.2 j.2 hij)
  · intro i
    apply h
    rw [norm_pow, hζ.norm'_eq_one hN, one_pow]
  · simp

/-! ## The coefficient identity -/

lemma conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have h : z * conj z = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz]
    simp
  exact eq_inv_of_mul_eq_one_right h

lemma ne_zero_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h
  rw [h, norm_zero] at hz
  exact zero_ne_one hz

/-- `P̃(x) = ∑_{i ≤ n} a_i* x^{n−i}`. -/
def mirror (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (conj (P.coeff i)) * X ^ (n - i)

lemma eval_mirror {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    (mirror n P).eval z = z ^ n * conj (P.eval z) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP) z, map_sum, Finset.mul_sum, mirror,
    eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, conj_eq_inv hz,
    pow_sub₀ z (ne_zero_of_norm_one hz) hi', inv_pow]
  ring

lemma mirror_coeff_zero (n : ℕ) (P : ℂ[X]) : (mirror n P).coeff 0 = conj (P.coeff n) := by
  rw [mirror, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    have : (0 : ℕ) ≠ n - i := by
      have := Finset.mem_range.mp hi
      omega
    simp [this]
  · intro h
    exact absurd (Finset.self_mem_range_succ n) h

lemma mul_conj_eq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, ← Complex.sq_norm]

/-- **The coefficient identity** (MW23 (26) with `i = n`): `a_0 a_n* + b_0 b_n* = 0`. -/
theorem coeff_orth {n : ℕ} (hn : 1 ≤ n) {P Q : ℂ[X]} (hP : P.natDegree ≤ n)
    (hQ : Q.natDegree ≤ n) (h : OnCircle P Q) :
    P.coeff 0 * conj (P.coeff n) + Q.coeff 0 * conj (Q.coeff n) = 0 := by
  have hF : P * mirror n P + Q * mirror n Q - X ^ n = 0 := by
    apply eq_zero_of_circle
    intro z hz
    rw [eval_sub, eval_add, eval_mul, eval_mul, eval_mirror hP hz, eval_mirror hQ hz, eval_pow,
      eval_X]
    have h' : ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) + ((‖Q.eval z‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast h z hz
    linear_combination z ^ n * mul_conj_eq (P.eval z) + z ^ n * mul_conj_eq (Q.eval z) +
      z ^ n * h'
  have h0 := congrArg (fun F => F.coeff 0) hF
  simp only [coeff_sub, coeff_add, mul_coeff_zero, mirror_coeff_zero, coeff_X_pow,
    coeff_zero] at h0
  have hn0 : (0 : ℕ) ≠ n := by omega
  simpa [hn0] using h0

/-! ## The angles of one step -/

lemma exp_neg_mul_exp (φ : ℝ) :
    Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

lemma conj_exp (φ : ℝ) :
    conj (Complex.exp ((φ : ℂ) * Complex.I)) = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- A nonzero `(x, y)` is `t (e^{iφ} cos θ, sin θ)` with `t ≠ 0`. -/
lemma polar_pair {x y : ℂ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ (θ φ : ℝ) (t : ℂ), t ≠ 0 ∧
      x = t * (Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos θ : ℂ)) ∧ y = t * (Real.sin θ : ℂ) := by
  set N := Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2)
  have hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rcases hxy with h | h
    · have := norm_pos_iff.mpr h
      positivity
    · have := norm_pos_iff.mpr h
      positivity
  have hN : 0 < N := Real.sqrt_pos.mpr hpos
  have hN2 : N ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := Real.sq_sqrt hpos.le
  set c := ‖x‖ / N
  set s := ‖y‖ / N
  have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) hN.le
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) hN.le
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hN2, div_self (by positivity)]
  have hc1 : c ≤ 1 := by nlinarith
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) hc1
  have hsin : Real.sin (Real.arccos c) = s := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs0]
  refine ⟨Real.arccos c, x.arg - y.arg, (N : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I), ?_, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hN.ne') (Complex.exp_ne_zero _)
  · rw [hcos]
    have e : Complex.exp ((y.arg : ℂ) * Complex.I) *
        Complex.exp (((x.arg - y.arg : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((x.arg : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    have hx := Complex.norm_mul_exp_arg_mul_I x
    have hNc : (N : ℂ) * (c : ℂ) = (‖x‖ : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      show N * (‖x‖ / N) = ‖x‖
      field_simp
    calc x = (‖x‖ : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I) := hx.symm
      _ = (N : ℂ) * (c : ℂ) * (Complex.exp ((y.arg : ℂ) * Complex.I) *
            Complex.exp (((x.arg - y.arg : ℝ) : ℂ) * Complex.I)) := by rw [hNc, e]
      _ = _ := by ring
  · rw [hsin]
    have hy := Complex.norm_mul_exp_arg_mul_I y
    have hNs : (N : ℂ) * (s : ℂ) = (‖y‖ : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      show N * (‖y‖ / N) = ‖y‖
      field_simp
    calc y = (‖y‖ : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I) := hy.symm
      _ = _ := by rw [← hNs]; ring

/-- Angles from a vector `(x, y) ≠ 0` with `y a_n = x b_n` and `x* a_0 + y* b_0 = 0`. -/
lemma angles_of_pair {a0 b0 an bn x y : ℂ} (hxy : x ≠ 0 ∨ y ≠ 0) (h1 : conj x * a0 + conj y * b0 = 0)
    (h2 : y * an - x * bn = 0) :
    ∃ θ φ : ℝ,
      Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.cos θ : ℂ) * a0 + (Real.sin θ : ℂ) * b0 = 0 ∧
      Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.sin θ : ℂ) * an -
        (Real.cos θ : ℂ) * bn = 0 := by
  obtain ⟨θ, φ, t, ht, hx, hy⟩ := polar_pair hxy
  refine ⟨θ, φ, ?_, ?_⟩
  · have hcx : conj x = conj t * (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.cos θ : ℂ)) := by
      rw [hx, map_mul, map_mul, conj_exp, Complex.conj_ofReal]
    have hcy : conj y = conj t * (Real.sin θ : ℂ) := by
      rw [hy, map_mul, Complex.conj_ofReal]
    rw [hcx, hcy] at h1
    have : conj t * (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.cos θ : ℂ) * a0 +
        (Real.sin θ : ℂ) * b0) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd ((map_eq_zero _).mp h) ht
    · exact h
  · rw [hx, hy] at h2
    have h3 : t * ((Real.sin θ : ℂ) * an -
        Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos θ : ℂ) * bn) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h ht
    · linear_combination Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * h +
        (Real.cos θ : ℂ) * bn * exp_neg_mul_exp φ

/-- **The choice of `θ_d, φ_d`** (replacing MW23 (28) and its case analysis): if
`a_0 a_n* + b_0 b_n* = 0`, some `θ, φ` make the constant coefficient of `e^{−iφ}cP + sQ` and the
`xⁿ` coefficient of `e^{−iφ}sP − cQ` vanish. -/
theorem exists_reduce_angles {a0 b0 an bn : ℂ} (h : a0 * conj an + b0 * conj bn = 0) :
    ∃ θ φ : ℝ,
      Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.cos θ : ℂ) * a0 + (Real.sin θ : ℂ) * b0 = 0 ∧
      Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.sin θ : ℂ) * an -
        (Real.cos θ : ℂ) * bn = 0 := by
  by_cases hn : an ≠ 0 ∨ bn ≠ 0
  · exact angles_of_pair hn (by linear_combination h) (by ring)
  · push_neg at hn
    obtain ⟨ha, hb⟩ := hn
    by_cases h0 : a0 ≠ 0 ∨ b0 ≠ 0
    · refine angles_of_pair (x := -conj b0) (y := conj a0) ?_ ?_ ?_
      · rcases h0 with h0 | h0
        · exact Or.inr ((_root_.map_ne_zero _).mpr h0)
        · exact Or.inl (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr h0))
      · simp only [map_neg, Complex.conj_conj]
        ring
      · rw [ha, hb]
        ring
    · push_neg at h0
      refine ⟨0, 0, ?_, ?_⟩ <;> simp [h0.1, h0.2, ha, hb]

/-! ## One step of the reverse induction (MW23 (13)–(19)) -/

lemma rotR_zero_entries (θ φ : ℝ) :
    rotR θ φ 0 0 0 = Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos θ : ℂ) ∧
    rotR θ φ 0 0 1 = Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin θ : ℂ) ∧
    rotR θ φ 0 1 0 = (Real.sin θ : ℂ) ∧ rotR θ φ 0 1 1 = -(Real.cos θ : ℂ) := by
  simp [rotR]

/-- **The step**: a pair of degree `≤ d + 1` with `|P|² + |Q|² = 1` on `𝕋` is
`R(θ, φ, 0)A` applied to a pair of degree `≤ d` with the same property. -/
theorem reduce {d : ℕ} {P Q : ℂ[X]} (hP : P.natDegree ≤ d + 1) (hQ : Q.natDegree ≤ d + 1)
    (h : OnCircle P Q) :
    ∃ (θ φ : ℝ) (P' Q' : ℂ[X]), P'.natDegree ≤ d ∧ Q'.natDegree ≤ d ∧ OnCircle P' Q' ∧
      stepPoly (rotR θ φ 0) (P', Q') = (P, Q) := by
  obtain ⟨θ, φ, h1, h2⟩ := exists_reduce_angles (coeff_orth (n := d + 1) (by omega) hP hQ h)
  set E := Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) with hE
  set e := Complex.exp ((φ : ℂ) * Complex.I) with he
  set c : ℂ := (Real.cos θ : ℂ) with hc
  set s : ℂ := (Real.sin θ : ℂ) with hs
  have hEe : E * e = 1 := exp_neg_mul_exp φ
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc, hs, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  set S := C (E * c) * P + C s * Q with hSdef
  set Q' := C (E * s) * P - C c * Q with hQ'def
  have hS0 : S.coeff 0 = 0 := by
    rw [hSdef, coeff_add, coeff_C_mul, coeff_C_mul]
    linear_combination h1
  have hSX : X * S.divX = S := by
    have := divX_mul_X_add S
    rw [hS0, C_0, add_zero] at this
    rw [mul_comm, this]
  have hSdeg : S.natDegree ≤ d + 1 :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hP) ((natDegree_C_mul_le _ _).trans hQ))
  have hQ'deg : Q'.natDegree ≤ d + 1 :=
    (natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hP) ((natDegree_C_mul_le _ _).trans hQ))
  refine ⟨θ, φ, S.divX, Q', ?_, ?_, ?_, ?_⟩
  · rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  · have := natDegree_le_pred hQ'deg (by
      rw [hQ'def, coeff_sub, coeff_C_mul, coeff_C_mul]
      linear_combination h2)
    simpa using this
  · intro z hz
    have hev : z * S.divX.eval z = S.eval z := by
      conv_rhs => rw [← hSX]
      rw [eval_mul, eval_X]
    have hn : ‖S.divX.eval z‖ = ‖S.eval z‖ := by
      rw [← hev, norm_mul, hz, one_mul]
    have hS : S.eval z = c * (E * P.eval z) + s * Q.eval z := by
      rw [hSdef]
      simp only [eval_add, eval_mul, eval_C]
      ring
    have hQ' : Q'.eval z = s * (E * P.eval z) - c * Q.eval z := by
      rw [hQ'def]
      simp only [eval_sub, eval_mul, eval_C]
      ring
    have hEP : ‖E * P.eval z‖ = ‖P.eval z‖ := norm_exp_mul _ _
    rw [hn, hS, hQ', hc, hs, norm_sq_rot (Real.cos_sq_add_sin_sq θ), hEP]
    exact h z hz
  · obtain ⟨r00, r01, r10, r11⟩ := rotR_zero_entries θ φ
    simp only [stepPoly, r00, r01, r10, r11, hSX]
    rw [← he, ← hc, ← hs]
    ext n
    · simp only [hSdef, hQ'def, coeff_add, coeff_sub, coeff_C_mul]
      linear_combination ((c ^ 2 + s ^ 2) * P.coeff n) * hEe + P.coeff n * hcs
    · simp only [hSdef, hQ'def, coeff_add, coeff_sub, coeff_C_mul]
      linear_combination Q.coeff n * hcs

/-! ## The base case and the induction -/

/-- **The base case** (`d = 0`): `|p|² + |q|² = 1` gives `θ, φ, λ` with
`(p, q) = (e^{i(λ+φ)} cos θ, e^{iλ} sin θ)`, the first column of `R(θ, φ, λ)`. -/
theorem base_angles {p q : ℂ} (h : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1) :
    ∃ θ φ lam : ℝ, rotR θ φ lam 0 0 = p ∧ rotR θ φ lam 1 0 = q := by
  have hp1 : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p, norm_nonneg q]
  have hcos : Real.cos (Real.arccos ‖p‖) = ‖p‖ :=
    Real.cos_arccos (by linarith [norm_nonneg p]) hp1
  have hsin : Real.sin (Real.arccos ‖p‖) = ‖q‖ := by
    rw [Real.sin_arccos, show 1 - ‖p‖ ^ 2 = ‖q‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg q)]
  refine ⟨Real.arccos ‖p‖, p.arg - q.arg, q.arg, ?_, ?_⟩
  · simp only [rotR, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one, hcos]
    rw [show q.arg + (p.arg - q.arg) = p.arg by ring, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I p
  · simp only [rotR, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, hsin]
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I q

/-- **Theorem 3, "⟸", on polynomials**: every pair with conditions 1 and 2 is the pair of some
angles. -/
theorem exists_gqspPoly :
    ∀ (d : ℕ) (P Q : ℂ[X]), P.natDegree ≤ d → Q.natDegree ≤ d → OnCircle P Q →
      ∃ (θ φ : Fin (d + 1) → ℝ) (lam : ℝ), gqspPoly d θ φ lam = (P, Q)
  | 0, P, Q, hP, hQ, h => by
    have hPC := eq_C_of_natDegree_le_zero hP
    have hQC := eq_C_of_natDegree_le_zero hQ
    have h1 := h 1 (by simp)
    rw [hPC, hQC, eval_C, eval_C] at h1
    obtain ⟨θ, φ, lam, h0, h0'⟩ := base_angles h1
    refine ⟨fun _ => θ, fun _ => φ, lam, ?_⟩
    simp only [gqspPoly, h0, h0']
    rw [← hPC, ← hQC]
  | d + 1, P, Q, hP, hQ, h => by
    obtain ⟨θ, φ, P', Q', hP', hQ', h', hstep⟩ := reduce hP hQ h
    obtain ⟨θs, φs, lam, hrec⟩ := exists_gqspPoly d P' Q' hP' hQ' h'
    refine ⟨Fin.snoc (α := fun _ => ℝ) θs θ, Fin.snoc (α := fun _ => ℝ) φs φ, lam, ?_⟩
    simp only [gqspPoly, Fin.init_snoc, Fin.snoc_last, hrec, hstep]

end

end QCertBench.GQSP
