import QCertBench.EIGFILTER.Program
import QCertBench.EIGFILTER.Filter
import QCertBench.BLOCKENC.Main
import QCertBench.QSPREAL.Cor10

/-!
# EIGFILTER: Theorem 3

LT20 §3, p. 8 (`ITEM.md`, D3 and D4), with `K = 1000`:
* **`Δ ≤ 2α`.** `Δ̃' = min(Δ/(2α), 1/√12)` ("we can always set `Δ̃ = 1/√12`") and
  `ℓ = ⌈log(2/ε)/(√2Δ̃')⌉ ≥ 1`. `R_ℓ(·; Δ̃')` is even of degree `2ℓ` with `|R_ℓ| ≤ 1` on `[−1, 1]` (`Shape`,
  Lemma 2 (iii)), so QSPREAL's Corollary 10 gives `Φ ∈ ℝ^{2ℓ}`. The circuit `filterCirc` (Figure A1 inside
  Theorem 1′) has block `avgBlock = R_ℓ(σH̃) = R_ℓ(H̃)` (QEVT's `branch` at `ε = 0`, `R_ℓ` even), and the
  filter bound gives `‖R_ℓ(H̃) − P_λ‖ ≤ 2e^{−√2ℓΔ̃'} ≤ ε`. It has `2ℓ` queries and `14ℓ + 2` instructions,
  and `ℓ ≤ 36(α/Δ) log(1/ε)` for `ε ≤ 1/2`.
* **`Δ > 2α`.** Then `H = λI`, `P_λ = I`, and the empty circuit is an exact encoding (issue EIGFILTER-3).
-/

namespace QCertBench.EIGFILTER

open Matrix Polynomial Set QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.CAUCHY QCertBench.RIESZ
  QCertBench.ADIABATIC
open QCertBench.QSPCHAR (IsEvenPoly HasParity)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- An even polynomial does not see the sign of its argument. -/
theorem aeval_neg_of_even {A : Type*} [Ring A] [Algebra ℝ A] {p : ℝ[X]} (hp : IsEvenPoly p) (M : A) :
    aeval (-M) p = aeval M p := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with he | ho
  · rw [he.neg_pow]
  · rw [hp i ho, zero_smul, zero_smul]

theorem aeval_sgn_smul {s : ℕ} (lam : ℝ) {p : ℝ[X]} (hp : IsEvenPoly p) (M : Op s) :
    aeval (((sgn lam : ℝ) : ℂ) • M) p = aeval M p := by
  unfold sgn
  split_ifs
  · rw [show (((-1 : ℝ) : ℝ) : ℂ) • M = -M by push_cast; exact neg_one_smul ℂ M]
    exact aeval_neg_of_even hp M
  · simp

theorem shifted_isHermitian {s : ℕ} {H : Op s} (hH : H.IsHermitian) (α lam : ℝ) :
    (((sgn lam : ℝ) : ℂ) • shifted H α lam).IsHermitian := by
  simp only [shifted, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, hH.eq, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal]

theorem norm_shifted_le {s : ℕ} {H : Op s} {α lam : ℝ} (hα : 0 < α) (hHα : ‖H‖ ≤ α) :
    ‖((sgn lam : ℝ) : ℂ) • shifted H α lam‖ ≤ 1 := by
  have hpos : 0 < α + |lam| := by positivity
  have hsg : ‖((sgn lam : ℝ) : ℂ)‖ = 1 := by
    unfold sgn
    split_ifs <;> simp
  rw [norm_smul, hsg, one_mul, shifted, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one]
  calc ‖H - (lam : ℂ) • (1 : Op s)‖ ≤ ‖H‖ + ‖(lam : ℂ) • (1 : Op s)‖ := norm_sub_le _ _
    _ = ‖H‖ + |lam| := by rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ α + |lam| := by linarith

/-- The norm bound of an exact encoding (`BLOCKENC`'s `NormBound` at `ε = 0`). -/
theorem norm_le_of_exact {m s : ℕ} {α : ℝ} {H : Op s} {U : Op (m + s)} (hBE : IsBlockEncoding α m 0 H U) :
    ‖H‖ ≤ α := by
  have := BLOCKENC.normBound s m α 0 H U hBE
  linarith

/-! ### The numbers -/

theorem sqrt12_gt : (2 : ℝ) < √12 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem sqrt12_le : √(12 : ℝ) ≤ 9 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem sqrt2_lt : √(2 : ℝ) < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem one_le_sqrt2 : (1 : ℝ) ≤ √2 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- **LT20 Theorem 3.** -/
theorem theorem3 : Theorem3 := by
  refine ⟨1000, ?_⟩
  intro m s α lam Δ ε hα hΔ hε hε2
  have hlog1 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).2 (by linarith))
  have hX : 0 < α / Δ * Real.log (1 / ε) := mul_pos (div_pos hα hΔ) hlog1
  have hK0 : (0 : ℝ) ≤ 1000 * (α / Δ) * Real.log (1 / ε) := by nlinarith
  by_cases hbig : 2 * α < Δ
  · -- `Δ > 2α`: the empty circuit
    have hq : queries ([] : Circuit (Sym m s) (1 + (1 + m) + s)) = 0 := rfl
    have hz : Circuit.size ([] : Circuit (Sym m s) (1 + (1 + m) + s)) = 0 := rfl
    refine ⟨[], by rw [hq, Nat.cast_zero]; exact hK0, by rw [hz, Nat.cast_zero]; exact hK0, ?_⟩
    intro H U hH hBE hlam hgap
    have hHα := norm_le_of_exact hBE
    have hall : ∀ j, hH.eigenvalues j = lam := fun j => by
      by_contra hne
      have h1 := hgap _ (eigenvalue_mem_realSpectrum hH j) hne
      have h2 := abs_le_norm_of_mem hH (eigenvalue_mem_realSpectrum hH j)
      have h3 := abs_le_norm_of_mem hH hlam
      have h4 : |hH.eigenvalues j - lam| ≤ |hH.eigenvalues j| + |lam| := abs_sub _ _
      linarith
    have hP : eigProj H lam = 1 := by
      rw [eigProj, bandProjection_eq hH, ← hermFun_one hH]
      exact hermFun_congr hH fun j => by rw [hall j, ind_ofReal_of_mem (show lam ∈ Icc lam lam from ⟨le_rfl, le_rfl⟩)]
    refine ⟨one_mem _, one_pos, hε.le, ?_⟩
    rw [Circuit.eval_nil, block_one, hP, Complex.ofReal_one, one_smul, sub_self, norm_zero]
    exact hε.le
  -- `Δ ≤ 2α`
  replace hbig := not_lt.1 hbig
  set Δ' := min (Δ / (2 * α)) (1 / √12) with hΔ'def
  have h12pos : (0 : ℝ) < 1 / √12 := by positivity
  have hΔ'0 : 0 < Δ' := lt_min (by positivity) h12pos
  have hΔ'12 : Δ' ≤ 1 / √12 := min_le_right _ _
  have hΔ'Δ : Δ' ≤ Δ / (2 * α) := min_le_left _ _
  have hΔ'half : Δ' < 1 / 2 := by
    refine lt_of_le_of_lt hΔ'12 ?_
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [sqrt12_gt]
  have hΔ'1 : Δ' < 1 := by linarith
  have hΔ'low : Δ / (9 * α) ≤ Δ' := by
    refine le_min ?_ ?_
    · exact div_le_div_of_nonneg_left hΔ.le (by positivity) (by linarith)
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sqrt12_le]
  set L := Real.log (2 / ε) / (√2 * Δ') with hLdef
  set ℓ := ⌈L⌉₊ with hℓdef
  have hsd : 0 < √2 * Δ' := mul_pos (by positivity) hΔ'0
  have hsd1 : √2 * Δ' ≤ 1 := by nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
  have hlog2 : 1 ≤ Real.log (2 / ε) := by
    have h4 : Real.log 4 ≤ Real.log (2 / ε) := Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ hε]; linarith)
    have h22 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hL1 : 1 ≤ L := by
    rw [hLdef, le_div_iff₀ hsd]
    nlinarith
  have hLℓ : L ≤ ℓ := Nat.le_ceil L
  have hℓL : (ℓ : ℝ) ≤ 2 * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith
  have hℓ1 : 1 ≤ ℓ := by exact_mod_cast (show (1 : ℝ) ≤ ℓ by linarith)
  -- `ℓ ≤ 36 (α/Δ) log(1/ε)`
  have hlog21 : Real.log (2 / ε) ≤ 2 * Real.log (1 / ε) := by
    have e : Real.log (2 / ε) = Real.log 2 + Real.log (1 / ε) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      ring_nf
    have h2 : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ hε]; linarith)
    linarith
  have hinv : 1 / (√2 * Δ') ≤ 9 * α / Δ := by
    calc 1 / (√2 * Δ') ≤ 1 / Δ' := one_div_le_one_div_of_le hΔ'0 (by nlinarith [one_le_sqrt2])
      _ ≤ 1 / (Δ / (9 * α)) := one_div_le_one_div_of_le (by positivity) hΔ'low
      _ = 9 * α / Δ := by rw [one_div_div]
  have hLX : L ≤ 18 * (α / Δ * Real.log (1 / ε)) := by
    have hL' : L = Real.log (2 / ε) * (1 / (√2 * Δ')) := by rw [hLdef, mul_one_div]
    rw [hL']
    calc Real.log (2 / ε) * (1 / (√2 * Δ')) ≤ (2 * Real.log (1 / ε)) * (9 * α / Δ) :=
          mul_le_mul hlog21 hinv (by positivity) (by positivity)
      _ = 18 * (α / Δ * Real.log (1 / ε)) := by ring
  have hℓX : (ℓ : ℝ) ≤ 36 * (α / Δ * Real.log (1 / ε)) := by linarith
  -- the polynomial and its phases
  have hsh := shape ℓ Δ' hΔ'0 hΔ'1
  have hdeg : (Rpoly ℓ Δ').degree ≤ ((2 * ℓ : ℕ) : WithBot ℕ) := degree_le_of_natDegree_le hsh.1.le
  have hpar : HasParity (Rpoly ℓ Δ') ((2 * ℓ : ℕ) : ℤ) := Or.inl ⟨⟨ℓ, by push_cast; ring⟩, hsh.2⟩
  have hb : ∀ x ∈ Icc (-1 : ℝ) 1, |(Rpoly ℓ Δ').eval x| ≤ 1 := fun x hx =>
    lemma2iii ℓ Δ' hΔ'0 hΔ'1 x (abs_le.2 hx)
  obtain ⟨Qc, hre, -, Φ, hAch⟩ := QSPREAL.corollary10_of_le (2 * ℓ) (by omega) (Rpoly ℓ Δ') hdeg hpar hb
  refine ⟨filterCirc (thetaA α lam) (phiA lam) Φ, ?_, ?_, ?_⟩
  · rw [queries_filterCirc]
    push_cast
    nlinarith
  · rw [size_filterCirc]
    push_cast
    nlinarith
  intro H U hH hBE hlam hgap
  have hHα := norm_le_of_exact hBE
  have hEnc := encV_isBlockEncoding (lam := lam) hα hBE
  have hbr := QEVT.branch hEnc (shifted_isHermitian hH α lam) (norm_shifted_le hα hHα) hre hAch hpar
  have h0 : ‖QEVT.avgBlock (act (encV U (thetaA α lam) (phiA lam))) Φ -
      aeval ((((1 : ℝ) : ℂ))⁻¹ • (((sgn lam : ℝ) : ℂ) • shifted H α lam)) (Rpoly ℓ Δ')‖ ≤ 0 := by
    simpa using hbr
  have hblock : block (Circuit.eval (Sym.mat U) (filterCirc (thetaA α lam) (phiA lam) Φ)) =
      aeval (shifted H α lam) (Rpoly ℓ Δ') := by
    rw [block_filterCirc hBE.1, sub_eq_zero.1 (norm_le_zero_iff.1 h0), Complex.ofReal_one, inv_one,
      one_smul, aeval_sgn_smul lam hsh.2]
  refine ⟨filterCirc_mem_unitaryGroup hBE.1 _ _ _, one_pos, hε.le, ?_⟩
  rw [Complex.ofReal_one, one_smul, hblock, norm_sub_rev]
  have hfb := filterBound (Qubits s) H α lam Δ Δ' ℓ hH hα hHα hlam hgap hΔ'0 hΔ'Δ hΔ'12
  refine hfb.trans ?_
  have hkey : Real.log (2 / ε) ≤ √2 * ℓ * Δ' := by
    have e : √2 * L * Δ' = Real.log (2 / ε) := by
      rw [hLdef]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hLℓ hsd.le]
  calc 2 * Real.exp (-(√2 * ℓ * Δ')) ≤ 2 * Real.exp (-Real.log (2 / ε)) := by
        gcongr
    _ = ε := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

end

end QCertBench.EIGFILTER
