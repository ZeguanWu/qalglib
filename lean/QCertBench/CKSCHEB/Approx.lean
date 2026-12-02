import QCertBench.CKSCHEB.Eq73
import QCertBench.QLSFROMAPPROX.Main
import QCertBench.APPROXINV.Lemmas
import QCertBench.EIGFILTER.Filter

/-!
# CKSCHEB: the approximation, on functions and on operators

* `funOf_chebTerm`: `T_j(A) = (−1)^j 𝒯_{2j+1}(A/d)`, the operator function of `x ↦ (−1)^j 𝒯_{2j+1}(x/d)` (item
  EIGFILTER's `aeval_hermFun`, with `A/d` as a function of `A`).
- `isBlockOf_walkBlocks`: the SELECT unitary `(−1)^j U_T† W^{2j+1} U_T` has the block `T_j(A)` ((73) with the sign).
* `sum_chebTerm`: `Σ_j α_jT_j(x) = (1/d) g(x/d)` with `g` the truncation (88) at `⌊j₀⌋`, the terms `j ≥ b` being `0`.
* `combo_close`: on `D_κ` this is `ε/4`-close to `1/x`: with `y = x/d ∈ D_{κd}`,
  `|1/x − g(y)/d| = |1/y − g(y)|/d ≤ (|f(y) − 1/y| + |f(y) − g(y)|)/d ≤ 2(ε/8)` by Lemmas 17 and 19 (item APPROXINV),
  `b ≥ (κd)² log(κd/(ε/8))` (R6).
-/

namespace QCertBench.CKSCHEB

open QCertBench.CIRCUIT QCertBench.LCUNONUNIT QCertBench.QLSFROMAPPROX Matrix Polynomial

noncomputable section

/-- `A/d = (u ↦ u/d)(A)`. -/
lemma hamH_eq_hermFun {s d : ℕ} {A : Op s} (hA : A.IsHermitian) :
    WALKCHEB.hamH d A = CAUCHY.hermFun hA (fun u => (d : ℂ)⁻¹ * u) := by
  have h := CAUCHY.hermFun_mul hA (fun _ => (d : ℂ)⁻¹) (fun u => u)
  rw [CAUCHY.hermFun_const, CAUCHY.hermFun_id, smul_mul_assoc, one_mul] at h
  rw [WALKCHEB.hamH, h]

/-- **`T_j(A) = (−1)^j 𝒯_{2j+1}(A/d)`.** -/
lemma funOf_chebTerm {s d : ℕ} {A : Op s} (hA : A.IsHermitian) (j : ℕ) :
    funOf hA (chebTerm d j) =
      ((-1 : ℂ) ^ j) • aeval (WALKCHEB.hamH d A) (Chebyshev.T ℂ ((2 * j + 1 : ℕ) : ℤ)) := by
  have hT : Chebyshev.T ℂ ((2 * j + 1 : ℕ) : ℤ) = (Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)).map (algebraMap ℝ ℂ) :=
    (Chebyshev.map_T _ _).symm
  rw [hT, aeval_map_algebraMap, hamH_eq_hermFun hA, EIGFILTER.aeval_hermFun]
  have hc := CAUCHY.hermFun_mul hA (fun _ => (-1 : ℂ) ^ j)
    (fun u => aeval ((d : ℂ)⁻¹ * u) (Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ)))
  rw [CAUCHY.hermFun_const, smul_mul_assoc, one_mul] at hc
  rw [hc, funOf]
  refine CAUCHY.hermFun_congr hA fun i => ?_
  set l := hA.eigenvalues i
  have hidx : ((2 * j + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 1 := by push_cast; ring
  have hx : (d : ℂ)⁻¹ * (l : ℂ) = algebraMap ℝ ℂ (l / d) := by
    simp [div_eq_inv_mul]
  show chebTerm d j ((l : ℂ).re) =
    (-1 : ℂ) ^ j * aeval ((d : ℂ)⁻¹ * (l : ℂ)) (Chebyshev.T ℝ ((2 * j + 1 : ℕ) : ℤ))
  rw [hx, aeval_algebraMap_apply, hidx, Complex.ofReal_re]
  simp [chebTerm, aeval_def]

/-- **The SELECT unitaries have the blocks `T_j(A)`**: (73) with the sign `(−1)^j`. -/
theorem isBlockOf_walkBlocks {s t : ℕ} (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) {d : ℕ} {A : Op s}
    (hA : A.IsHermitian) {ν : Qubits s → Fin d → Qubits s} {r : Qubits s → Qubits s → ℂ}
    (h : WALKCHEB.IsInput d A ν r) {UT : Op (t + s)} (hUT : UT ∈ unitaryGroup (Qubits (t + s)) ℂ)
    (hTI : IsTImpl e (WALKCHEB.isoT d A ν r) UT) (κ ε : ℝ) (j : Fin (numTerms κ d ε)) :
    IsBlockOf (walkBlocks e UT d A ν r κ ε j) (funOf hA (chebTerm d j)) := by
  obtain ⟨-, hblk⟩ := eq73 s t e d A ν r h UT hUT hTI (2 * j + 1) (Nat.succ_pos _)
  rw [funOf_chebTerm hA j]
  intro φ
  obtain ⟨Φ, hΦ, hΦ0⟩ := hblk φ
  refine ⟨((-1 : ℂ) ^ (j : ℕ)) • Φ, ?_, ?_⟩
  · change act (((-1 : ℂ) ^ (j : ℕ)) • walkBlock e UT d A ν r (2 * j + 1)) _ = _
    rw [act_smul, _root_.smul_apply, hΦ, smul_add, act_smul, _root_.smul_apply, tensor_smul_right]
  · rw [map_smul, hΦ0, smul_zero]

/-- `D_K ⊆ [−1, 1]` for `K > 0`. -/
lemma domainD_subset {K : ℝ} (hK : 0 < K) : APPROXINV.domainD K ⊆ Set.Icc (-1) 1 := by
  have h1 : 0 < 1 / K := by positivity
  rintro x (⟨h2, h3⟩ | ⟨h2, h3⟩)
  · exact ⟨h2, by linarith⟩
  · exact ⟨by linarith, h3⟩

/-- **`Σ_j α_jT_j(x) = (1/d) g(x/d)`**, `g` the truncation at `⌊j₀⌋`. -/
lemma sum_chebTerm (κ ε : ℝ) (d : ℕ) (x : ℝ) :
    ∑ j : Fin (numTerms κ d ε), (coeffs κ d ε j : ℂ) * chebTerm d j x =
      (((APPROXINV.chebSum (bPar κ d ε) (jPar κ d ε + 1)).eval (x / d) / d : ℝ) : ℂ) := by
  set b := bPar κ d ε
  set f : ℕ → ℝ := fun j => 4 * APPROXINV.coeffCKS b j / d *
    ((-1) ^ j * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval (x / d)) with hf
  have h1 : ∑ j : Fin (numTerms κ d ε), (coeffs κ d ε j : ℂ) * chebTerm d j x =
      ((∑ j : Fin (numTerms κ d ε), f j : ℝ) : ℂ) := by
    push_cast [chebTerm, coeffs, hf]
    rfl
  rw [h1, Fin.sum_univ_eq_sum_range f]
  congr 1
  have hsub : Finset.range (numTerms κ d ε) ⊆ Finset.range (jPar κ d ε + 1) :=
    Finset.range_subset_range.2 (min_le_left _ _)
  rw [Finset.sum_subset hsub fun j hj hj' => ?_]
  · rw [APPROXINV.eval_chebSum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
    ring
  · have hbj : b ≤ j := by
      simp only [Finset.mem_range, numTerms, not_lt] at hj hj'
      exact (min_le_iff.1 hj').resolve_left (by omega)
    rw [hf]
    simp [APPROXINV.coeffCKS_eq_zero hbj]

/-- `b ≥ (κd)² log(κd/(ε/8))`. -/
lemma bPar_ge {κ ε : ℝ} {d : ℕ} (hκ : 1 ≤ κ) (hd : 0 < d) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    (κ * d) ^ 2 * Real.log (κ * d / (ε / 8)) ≤ bPar κ d ε := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkd : 1 ≤ κ * d := by nlinarith
  have hr : 1 ≤ κ * d / (ε / 8) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog0 : 0 ≤ Real.log (κ * d / (ε / 8)) := Real.log_nonneg hr
  have hlog : Real.log (κ * d / (ε / 8)) ≤ Real.log (2 * κ * d / (ε / 8)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hsq : (κ * d) ^ 2 ≤ (2 * κ * d) ^ 2 := by nlinarith
  calc (κ * d) ^ 2 * Real.log (κ * d / (ε / 8)) ≤ (2 * κ * d) ^ 2 * Real.log (2 * κ * d / (ε / 8)) :=
        mul_le_mul hsq hlog hlog0 (by positivity)
    _ ≤ bPar κ d ε := Nat.le_ceil _

/-- **The combination is `ε/4`-close to `1/x` on `D_κ`.** -/
theorem combo_close {κ ε : ℝ} {d : ℕ} (hκ : 1 ≤ κ) (hd : 0 < d) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∀ x ∈ APPROXINV.domainD κ,
      ‖((1 / x : ℝ) : ℂ) - ∑ j, (coeffs κ d ε j : ℂ) * chebTerm d j x‖ ≤ ε / 4 := by
  intro x hx
  rw [sum_chebTerm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk0 : 0 < κ := by linarith
  set b := bPar κ d ε
  set g := APPROXINV.chebSum b (jPar κ d ε + 1)
  have hx0 : x ≠ 0 := by
    rcases hx with ⟨_, h3⟩ | ⟨h2, _⟩
    · have : 0 < 1 / κ := by positivity
      linarith
    · have : 0 < 1 / κ := by positivity
      linarith
  have hy : x / d ∈ APPROXINV.domainD (κ * d) := by
    have hkd : 1 / (κ * d) = 1 / κ / d := by rw [div_div]
    rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · left
      constructor
      · rw [le_div_iff₀ hdpos]
        nlinarith
      · rw [hkd, neg_div', div_le_div_iff_of_pos_right hdpos]
        exact h3
    · right
      constructor
      · rw [hkd]
        exact div_le_div_of_nonneg_right h2 hdpos.le
      · rw [div_le_iff₀ hdpos]
        nlinarith
  have hy1 : x / d ∈ Set.Icc (-1 : ℝ) 1 := domainD_subset (by positivity) hy
  have h17 := APPROXINV.lemma17 κ d (ε / 8) hk0 hdpos (by positivity) b
    (bPar_ge hκ hd hε hε2) (x / d) hy
  have h19 := (APPROXINV.lemma19.1 b (ε / 8) (by positivity)).2 (x / d) hy1
  have key : 1 / x - g.eval (x / d) / d = (1 / (x / d) - g.eval (x / d)) / d := by
    field_simp
  have h19' : |APPROXINV.fCKS b (x / d) - g.eval (x / d)| ≤ ε / 8 := h19
  rw [key, abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
  have htri : |1 / (x / d) - g.eval (x / d)| ≤
      |APPROXINV.fCKS b (x / d) - 1 / (x / d)| + |APPROXINV.fCKS b (x / d) - g.eval (x / d)| := by
    rw [abs_sub_comm (APPROXINV.fCKS b (x / d))]
    exact abs_sub_le _ _ _
  nlinarith [mul_nonneg hε.le (sub_nonneg.2 hd1)]

end

end QCertBench.CKSCHEB
