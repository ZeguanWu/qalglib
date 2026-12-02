import QCertBench.QLSFROMAPPROX.OpFun
import QCertBench.QLSFROMAPPROX.Prop9
import QCertBench.LCUNONUNIT.Main
import QCertBench.AAUNK.Sanity
import QCertBench.AA.Iterate

/-!
# QLSFROMAPPROX: Corollary 10

CKS's proof, p. 10:
* `approx_facts`: `‖v‖ ≤ ‖f(A)v‖` (from `|f| ≥ 1` on the spectrum) and `‖(f(A) − M)v‖ ≤ ε‖v‖` for
  `M = ∑_i α_iT_i(A) = (∑_i α_iT_i)(A)` (from the closeness on the spectrum);
* Proposition 9's core (`close_core`) with `u = f(A)|b⟩`, `w = M|b⟩`, `r = ‖b‖ = 1`: `‖M|b⟩‖ ≥ 1/2` (so
  `M|b⟩ ≠ 0`, Lemma 7's hypothesis) and the `4ε` closeness;
* Lemma 7 (item LCUNONUNIT's `statement`) for `M`; its bounds `qsearchConst c · α/‖M|b⟩‖` become
  `2 qsearchConst c · α/‖f(A)|b⟩‖` by `‖f(A)|b⟩‖ ≤ ‖M|b⟩‖ + ε ≤ 2‖M|b⟩‖` (`ratio_le`);
* the worst-case sentence (R7) by Markov's inequality: the calls of `P_B` and `U` are QSearch's cost and those of
  `V` twice it (item LCUNONUNIT's `totalUses_PB`, `_U`, `_V`), the expected cost is at most `2 qsearchConst c · α`, so
  the cost exceeds `40 qsearchConst c · α` with probability at most `1/20` (`markov_cost`), and the output is good
  almost surely.
-/

namespace QCertBench.QLSFROMAPPROX

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT Matrix MeasureTheory
open scoped ENNReal

universe v

noncomputable section

/-- **The approximation on the spectrum, transferred to operators.** -/
lemma approx_facts {K s : ℕ} {α : Fin K → ℝ} {Tf : Fin K → ℝ → ℂ} {f : ℝ → ℝ} {Dom : Set ℝ} {ε : ℝ}
    {A : Op s} (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ Dom) (hf1 : ∀ x ∈ Dom, 1 ≤ |f x|)
    (hclose : ∀ x ∈ Dom, ‖(f x : ℂ) - ∑ i, (α i : ℂ) * Tf i x‖ ≤ ε) (hε0 : 0 ≤ ε) :
    (∀ v : State s, ‖v‖ ≤ ‖act (funOf hA fun x => (f x : ℂ)) v‖) ∧
    ∀ v : State s,
      ‖act (funOf hA fun x => (f x : ℂ)) v - act (lcu α fun i => funOf hA (Tf i)) v‖ ≤ ε * ‖v‖ := by
  have hmem : ∀ j, hA.eigenvalues j ∈ Dom := fun j => hspec (eigenvalue_mem_spectrum hA j)
  refine ⟨fun v => norm_le_norm_funOf_apply hA _ (fun j => ?_) v, fun v => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf1 _ (hmem j)
  · have hM : lcu α (fun i => funOf hA (Tf i)) = funOf hA fun x => ∑ i, (α i : ℂ) * Tf i x :=
      lcu_funOf hA α Tf
    have hsub : act (funOf hA fun x => (f x : ℂ)) v - act (lcu α fun i => funOf hA (Tf i)) v =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (funOf hA fun x => (f x : ℂ) - ∑ i, (α i : ℂ) * Tf i x) v := by
      rw [hM, funOf_sub, map_sub, _root_.sub_apply]
      rfl
    rw [hsub]
    exact norm_funOf_apply_le hA _ hε0 (fun j => hclose _ (hmem j)) v

/-- `Q·a/x ≤ 2Q·a/y` when `y ≤ 2x`. -/
lemma ratio_le {Q a x y : ℝ} (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ 2 * x) :
    Q * (a / x) ≤ 2 * Q * (a / y) := by
  have h1 : 1 / x ≤ 2 / y := by
    rw [div_le_div_iff₀ hx hy]
    linarith
  calc Q * (a / x) = Q * a * (1 / x) := by ring
    _ ≤ Q * a * (2 / y) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hQ ha)
    _ = 2 * Q * (a / y) := by ring

/-- **Markov's inequality** for QSearch's cost: if its expectation is at most `2q`, `q > 0`, the cost is at most
`40q` with probability at least `19/20`, so at least `9/10`. -/
lemma markov_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) {q : ℝ} (hq : 0 < q) (hE : ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal (2 * q)) :
    ENNReal.ofReal (9 / 10) ≤ P {ω | X ω ≤ ENNReal.ofReal (40 * q)} := by
  have h40 : 0 < 40 * q := by positivity
  have hm : P {ω | ENNReal.ofReal (40 * q) ≤ X ω} ≤ ENNReal.ofReal (1 / 20) := by
    refine (meas_ge_le_lintegral_div hX (ENNReal.ofReal_pos.2 h40).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hE _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos h40]
    congr 1
    field_simp
    norm_num
  have hcompl : {ω | X ω ≤ ENNReal.ofReal (40 * q)}ᶜ ⊆ {ω | ENNReal.ofReal (40 * q) ≤ X ω} := by
    intro ω hω
    have hω' : ¬ X ω ≤ ENNReal.ofReal (40 * q) := hω
    show ENNReal.ofReal (40 * q) ≤ X ω
    exact (lt_of_not_ge hω').le
  have h1 : (1 : ℝ≥0∞) ≤ P {ω | X ω ≤ ENNReal.ofReal (40 * q)} + ENNReal.ofReal (1 / 20) := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ({ω | X ω ≤ ENNReal.ofReal (40 * q)} ∪ {ω | X ω ≤ ENNReal.ofReal (40 * q)}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ P {ω | X ω ≤ ENNReal.ofReal (40 * q)} + P {ω | X ω ≤ ENNReal.ofReal (40 * q)}ᶜ :=
          measure_union_le _ _
      _ ≤ P {ω | X ω ≤ ENNReal.ofReal (40 * q)} + ENNReal.ofReal (1 / 20) :=
          add_le_add le_rfl ((measure_mono hcompl).trans hm)
  have h2 : ENNReal.ofReal (9 / 10) + ENNReal.ofReal (1 / 20) ≤ 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (h2.trans h1)

/-- **CKS Corollary 10.** -/
theorem cor10 : Cor10.{v} := by
  intro c hc1 hc2 K m t s α Tf f Dom ε A hA Us hsize hKm hα hspec hf1 hε0 hε hclose hUs hblock PB U V b
    hPB hU hV hVk hsel hb
  have hbn : ‖b‖ = 1 := by
    rw [← hb]
    exact AA.norm_act_ket_zero hPB
  obtain ⟨hlow, hdiff⟩ := approx_facts (α := α) (Tf := Tf) hA hspec hf1 hclose hε0.le
  have hF1 : 1 ≤ ‖act (funOf hA fun x => (f x : ℂ)) b‖ := hbn ▸ hlow b
  have hFM : ‖act (funOf hA fun x => (f x : ℂ)) b - act (lcu α fun i => funOf hA (Tf i)) b‖ ≤ ε * 1 :=
    hbn ▸ hdiff b
  obtain ⟨hM2, hclose4⟩ := close_core _ _ one_pos hF1 hFM hε
  have hMpos : 0 < ‖act (lcu α fun i => funOf hA (Tf i)) b‖ := by linarith
  have hMb : act (lcu α fun i => funOf hA (Tf i)) b ≠ 0 := norm_pos_iff.1 hMpos
  have hF2 : ‖act (funOf hA fun x => (f x : ℂ)) b‖ ≤ 2 * ‖act (lcu α fun i => funOf hA (Tf i)) b‖ := by
    have := norm_sub_norm_le (act (funOf hA fun x => (f x : ℂ)) b) (act (lcu α fun i => funOf hA (Tf i)) b)
    linarith
  have hQ : 0 < AAUNK.qsearchConst c := AAUNK.Sanity.qsearchConst_pos hc1 hc2
  have hK : 0 < K := Nat.pos_of_ne_zero fun hK0 => by
    subst hK0
    exact hMb (by simp [lcu, act])
  have hαpos : 0 < normOne α :=
    lt_of_lt_of_le (abs_pos.2 (hα ⟨0, hK⟩).ne')
      (Finset.single_le_sum (f := fun i => |α i|) (fun i _ => abs_nonneg (α i)) (Finset.mem_univ _))
  have hα0 : 0 ≤ normOne α := hαpos.le
  obtain ⟨hprog, -, -, hruns⟩ :=
    (LCUNONUNIT.statement.{v}).2.2.2 c hc1 hc2 K m t s α (fun i => funOf hA (Tf i)) Us hsize hKm hα hUs
      hblock PB U V b hPB hU hV hVk hsel hb hMb
  refine ⟨hMb, hF1, by rw [norm_sub_rev]; exact hclose4, hprog, ?_⟩
  intro Ω _ P _ rounds hrun
  obtain ⟨hae, hPBe, hUe, hVe⟩ := hruns Ω P rounds hrun
  have hPB2 : ∫⁻ ω, totalUses rounds Box.PB ω ∂P ≤
      ENNReal.ofReal (2 * AAUNK.qsearchConst c * (normOne α / ‖act (funOf hA fun x => (f x : ℂ)) b‖)) :=
    hPBe.trans (ENNReal.ofReal_le_ofReal (ratio_le hQ.le hα0 hMpos (by linarith) hF2))
  refine ⟨hae, hPB2, hUe.trans (ENNReal.ofReal_le_ofReal (ratio_le hQ.le hα0 hMpos (by linarith) hF2)),
    hVe.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · refine (ratio_le (by positivity) hα0 hMpos (by linarith) hF2).trans (le_of_eq ?_)
    ring
  -- the worst-case sentence
  set X := AAUNK.cost (flagsZero m t s) rounds with hXdef
  have hPBX : ∀ ω, totalUses rounds Box.PB ω = X ω := totalUses_PB rounds
  have hUX : ∀ ω, totalUses rounds Box.U ω = X ω := totalUses_U rounds
  have hVX : ∀ ω, totalUses rounds Box.V ω = 2 * X ω := totalUses_V rounds
  have hEX : ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal (2 * (AAUNK.qsearchConst c * normOne α)) := by
    have h := hPB2
    simp only [hPBX] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have : normOne α / ‖act (funOf hA fun x => (f x : ℂ)) b‖ ≤ normOne α := div_le_self hα0 hF1
    nlinarith
  have hmk := markov_cost (AAUNK.measurable_cost hrun).aemeasurable (by positivity) hEX
  have hB : ENNReal.ofReal (40 * (AAUNK.qsearchConst c * normOne α)) ≤
      ENNReal.ofReal (80 * AAUNK.qsearchConst c * normOne α) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have hB2 : 2 * ENNReal.ofReal (40 * (AAUNK.qsearchConst c * normOne α)) =
      ENNReal.ofReal (80 * AAUNK.qsearchConst c * normOne α) := by
    rw [show 80 * AAUNK.qsearchConst c * normOne α = 2 * (40 * (AAUNK.qsearchConst c * normOne α)) by ring,
      ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
  have hnull := ae_iff.1 hae
  refine hmk.trans (le_of_eq_of_le (measure_inter_conull hnull).symm (measure_mono ?_))
  rintro ω ⟨hω, hgood⟩
  simp only [Set.mem_ofPred_eq] at hω hgood ⊢
  refine ⟨?_, ?_, ?_, hgood⟩
  · rw [hPBX]
    exact hω.trans hB
  · rw [hUX]
    exact hω.trans hB
  · rw [hVX, ← hB2]
    gcongr

end

end QCertBench.QLSFROMAPPROX
