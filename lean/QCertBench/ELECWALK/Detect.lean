import QCertBench.ELECWALK.Program
import QCertBench.ELECWALK.Sites

/-!
# ELECWALK: the two cases and Step 2

* `accept_pos`: the positive case. A flow gives a 1-eigenvector `φ` of the walk, whose overlap with the
  collapsed state bounds the probability of the estimate `0^m`.
* `accept_neg`: the negative case. The effective spectral gap lemma bounds the overlap with small phases,
  and QPE's amplitude bounds the rest.
* `run_check`, `notMarked_run`, `prob_flag_one`: what Step 2 does to `ς`.

`detect_param` keeps `s` and `m` free, for item `backtrack`.
-/

namespace QCertBench.ELECWALK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE QCertBench.JORDANROT QCertBench.EFFGAP
open QCertBench.MARKOV Matrix

universe u

noncomputable section

variable {V : Type u} [Fintype V] {w : V → V → ℝ} {σ : V → ℝ} {partA : Finset V} {s : ℝ}
  {M : Finset V} {q : ℕ} {enc : Site w σ partA ↪ Qubits q} {U : Op q}

/-! ## The reflections on the vectors of the proof -/

lemma projOff_eq_self {T : Set V} {x : WalkSpace w σ partA}
    (h : ∀ u ∈ T, ⟪starState w σ partA s u, x⟫_ℂ = 0) : projOff w σ partA s T x = x := by
  rw [projOff, Submodule.starProjection_eq_self_iff, Submodule.mem_orthogonal]
  intro k hk
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨u, hu, rfl⟩ := hk
    exact h u hu
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

lemma projOff_eq_zero {T : Set V} {x : WalkSpace w σ partA}
    (h : x ∈ Submodule.span ℂ (starState w σ partA s '' T)) : projOff w σ partA s T x = 0 := by
  rw [projOff, Submodule.starProjection_apply_eq_zero_iff]
  exact Submodule.le_orthogonal_orthogonal _ h

lemma refl_eq_self {P : WalkSpace w σ partA →L[ℂ] WalkSpace w σ partA} {x : WalkSpace w σ partA}
    (h : P x = x) : refl P x = x := by
  have h1 : refl P x = (2 : ℂ) • P x - x := rfl
  rw [h1, h, two_smul, add_sub_cancel_right]

/-- `φ` is fixed by the walk. -/
lemma walkStep_flowVec (hw : IsNetwork w partA) (hσ : IsInitial σ partA) (hs : 0 < s)
    {p : V → V → ℝ} (hp : IsFlow w σ M p) :
    walkStep w σ partA s M (flowVec w σ partA s M p) = flowVec w σ partA s M p := by
  have hA : projA w σ partA s M (flowVec w σ partA s M p) = flowVec w σ partA s M p :=
    projOff_eq_self fun u hu => flowVec_perp hw hσ hs hp hu.2
  have hB : projB w σ partA s M (flowVec w σ partA s M p) = flowVec w σ partA s M p :=
    projOff_eq_self fun u hu => flowVec_perp hw hσ hs hp hu.2
  simp only [walkStep, reflProd, ContinuousLinearMap.mul_apply]
  rw [refl_eq_self hA, refl_eq_self hB]

lemma theta_zero {n : ℕ} {b : OrthonormalBasis (Fin n) ℂ (WalkSpace w σ partA)} {θ : Fin n → ℝ}
    (hb : IsPhaseEigenbasis (walkStep w σ partA s M) b θ) {v : WalkSpace w σ partA}
    (hv : walkStep w σ partA s M v = v) (i : Fin n) (h : ⟪b i, v⟫_ℂ ≠ 0) : θ i = 0 := by
  have h1 : walkStep w σ partA s M v = (1 : ℂ) • v := by rw [hv, one_smul]
  have h2 := eigen_eq_of_inner_ne_zero (walkStep_inner w σ partA s M) (hb i).2 h1 h
  have h3 : Complex.exp ((θ i : ℂ) * Complex.I) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
    rw [h2]
    simp
  have h4 := abs_le_of_exp_eq (hb i).1 h3
  simpa using h4

/-! ## The positive case -/

/-- **The positive case**: with `t` the unmarked mass and `p` a flow, the joint probability of "not
marked" and of the estimate `0^m` is at least `s t² / (s t + E)`. -/
theorem accept_pos (m : ℕ) (hw : IsNetwork w partA) (hσ : IsInitial σ partA) (hs : 0 < s)
    {p : V → V → ℝ} (hp : IsFlow w σ M p) (hU : IsWalkBox w σ partA s M enc U) :
    s * unmarkedMass σ M ^ 2 ≤
      prob (measProj (Fin.castAddEmb q)) ((phaseProgram m q).run (fun _ => U)
          (tensor (ket 0) (encode enc (unmarkedVec w σ partA M)))) 0 *
        (s * unmarkedMass σ M + energy w p) := by
  obtain ⟨b, θ, hb⟩ := exists_phaseEigenbasis (walkStep w σ partA s M) (walkStep_inner w σ partA s M)
  rw [accept_formula m hU hb]
  set v := flowVec w σ partA s M p with hv
  set χ := unmarkedVec w σ partA M with hχ
  have hfix : walkStep w σ partA s M v = v := walkStep_flowVec hw hσ hs hp
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ : Finset (Fin _))
    (r := fun i => ‖⟪v, b i⟫_ℂ‖ * ‖⟪b i, χ⟫_ℂ‖) (f := fun i => ‖⟪b i, v⟫_ℂ‖ ^ 2)
    (g := fun i => ‖⟪b i, χ⟫_ℂ‖ ^ 2 * ‖amp m (phaseOf (θ i)) 0‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun _ _ => by positivity) (fun i _ => by
      rw [norm_inner_symm v (b i)]
      by_cases h : ⟪b i, v⟫_ℂ = 0
      · simp [h]
      · rw [theta_zero hb hfix i h, amp_zero]
        ring)
  rw [b.sum_sq_norm_inner_right v, norm_sq_flowVec hs hw hσ hp] at hcs
  have hin : ‖⟪v, χ⟫_ℂ‖ ≤ ∑ i, ‖⟪v, b i⟫_ℂ‖ * ‖⟪b i, χ⟫_ℂ‖ := by
    rw [← b.sum_inner_mul_inner v χ]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => norm_mul _ _
  have hval : ‖⟪v, χ⟫_ℂ‖ ^ 2 = s * unmarkedMass σ M ^ 2 := by
    rw [hv, hχ, inner_flowVec_unmarked hs hσ, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt hs.le]
  rw [← hval, mul_comm (∑ i, _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hin 2).trans hcs

/-! ## The negative case -/

lemma norm_amp_large {m : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hlarge : 2 * Real.pi / 2 ^ m < |θ|) : ‖amp m (phaseOf θ) 0‖ ^ 2 ≤ 1 / 4 := by
  have hpi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  set v := θ / (2 * Real.pi) with hv
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have habs : |v| = |θ| / (2 * Real.pi) := by rw [hv, abs_div, abs_of_pos h2pi]
  have hv1 : 1 / 2 ^ m < |v| := by
    rw [habs, lt_div_iff₀ h2pi]
    calc 1 / 2 ^ m * (2 * Real.pi) = 2 * Real.pi / 2 ^ m := by ring
      _ < |θ| := hlarge
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, abs_zero] at hv1
    exact absurd hv1 (not_lt.2 (by positivity))
  have hv2 : |v| ≤ 1 / 2 := by
    rw [habs, div_le_iff₀ h2pi]
    have : |θ| ≤ Real.pi := abs_le.2 ⟨hθ.1.le, hθ.2⟩
    linarith
  have hgeo : ‖amp m (phaseOf θ) 0‖ = ‖geo m v‖ := by
    have h0 : phaseOf θ - ((0 : ℕ) : ℝ) / 2 ^ m = phaseOf θ := by simp
    rw [amp_eq_geo, h0]
    unfold phaseOf
    split_ifs
    · rfl
    · have := geo_add_int m v 1
      simp only [Int.cast_one] at this
      rw [this]
  have hle : ‖geo m v‖ ≤ 1 / 2 := by
    refine (norm_geo_le hv0 hv2).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]
    have : 1 < 2 ^ m * |v| := by
      rwa [div_lt_iff₀ hp, mul_comm] at hv1
    nlinarith
  rw [hgeo]
  calc ‖geo m v‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 1 / 4 := by norm_num

/-- `‖ς‖ = 1`. -/
lemma norm_sq_init (hσ : IsInitial σ partA) : ‖initState w σ partA‖ ^ 2 = 1 := by
  rw [← unmarked_empty, norm_sq_unmarked hσ, unmarkedMass, ← hσ.sum_one]
  simp

/-- **The negative case**: for `M = ∅`, the probability of the estimate `0^m` on `ς` is at most
`(π/2^m)² (1 + sW) + 1/4`. -/
theorem accept_neg (m : ℕ) (hw : IsNetwork w partA) (hσ : IsInitial σ partA) (hs : 0 < s)
    (hU : IsWalkBox w σ partA s ∅ enc U) :
    prob (measProj (Fin.castAddEmb q)) ((phaseProgram m q).run (fun _ => U)
        (tensor (ket 0) (encode enc (initState w σ partA)))) 0 ≤
      (Real.pi / 2 ^ m) ^ 2 * (1 + s * totalWeight w) + 1 / 4 := by
  obtain ⟨b, θ, hb⟩ := exists_phaseEigenbasis (walkStep w σ partA s ∅) (walkStep_inner w σ partA s ∅)
  rw [accept_formula m hU hb]
  set ς := initState w σ partA with hς
  set Θ := 2 * Real.pi / 2 ^ m with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hA : IsStarProjection (projA w σ partA s ∅) := projOff_isStarProjection w σ partA s _
  have hB : IsStarProjection (projB w σ partA s ∅) := projOff_isStarProjection w σ partA s _
  have hAw : projA w σ partA s ∅ (wVec w σ partA s) = 0 := by
    refine projOff_eq_zero ?_
    rw [wVec_eq_A hw hσ hs]
    exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨u, ⟨hu, by simp⟩, rfl⟩)
  have hBw : projB w σ partA s ∅ (wVec w σ partA s) = ς := by
    have h1 : projB w σ partA s ∅ ς = ς :=
      projOff_eq_self fun u hu => init_perp_B hσ s hu.1
    have h2 : projB w σ partA s ∅ (wVec w σ partA s - ς) = 0 := by
      refine projOff_eq_zero ?_
      rw [hς, wVec_sub hw hσ s]
      exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨u, ⟨(Finset.mem_filter.1 hu).2, by simp⟩, rfl⟩)
    rw [map_sub, h1, sub_eq_zero] at h2
    exact h2
  have hgap := lmr_bound hA hB hb hΘ0 hAw
  rw [hBw] at hgap
  have hsmall : ∑ i ∈ Finset.univ.filter (fun i => |θ i| ≤ Θ), ‖⟪b i, ς⟫_ℂ‖ ^ 2 ≤
      (Real.pi / 2 ^ m) ^ 2 * (1 + s * totalWeight w) := by
    rw [← norm_sum_sq b.orthonormal, ← norm_sq_wVec hw hσ hs, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (hgap.trans (le_of_eq ?_)) 2
    rw [hΘ]
    ring
  have htotal : ∑ i, ‖⟪b i, ς⟫_ℂ‖ ^ 2 = 1 := by
    rw [b.sum_sq_norm_inner_right, hς, norm_sq_init hσ]
  have hterm : ∀ i, ‖⟪b i, ς⟫_ℂ‖ ^ 2 * ‖amp m (phaseOf (θ i)) 0‖ ^ 2 ≤
      (if |θ i| ≤ Θ then ‖⟪b i, ς⟫_ℂ‖ ^ 2 else 0) + 1 / 4 * ‖⟪b i, ς⟫_ℂ‖ ^ 2 := by
    intro i
    have hn : 0 ≤ ‖⟪b i, ς⟫_ℂ‖ ^ 2 := sq_nonneg _
    split_ifs with h
    · nlinarith [norm_amp_le_one m (phaseOf (θ i))]
    · have := norm_amp_large (hb i).1 (not_le.1 h)
      nlinarith
  calc ∑ i, ‖⟪b i, ς⟫_ℂ‖ ^ 2 * ‖amp m (phaseOf (θ i)) 0‖ ^ 2
      ≤ ∑ i, ((if |θ i| ≤ Θ then ‖⟪b i, ς⟫_ℂ‖ ^ 2 else 0) + 1 / 4 * ‖⟪b i, ς⟫_ℂ‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i ∈ Finset.univ.filter (fun i => |θ i| ≤ Θ), ‖⟪b i, ς⟫_ℂ‖ ^ 2 + 1 / 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htotal, Finset.sum_filter, mul_one]
    _ ≤ _ := by linarith

/-! ## Step 2 -/

lemma encode_ofR_inl (f : {u : V // σ u ≠ 0} → ℝ) :
    encode enc (ofR (Sum.elim f fun _ => 0)) = ∑ y, (f y : ℂ) • ket (enc (Sum.inl y)) := by
  rw [encode, Fintype.sum_sum_type]
  simp

/-- After the check box: `|0⟩|unmarked part⟩ + |1⟩|marked part⟩`. -/
theorem run_check {Chk : Op (1 + q)} (hC : IsCheckBox w σ partA M enc Chk) :
    (checkProgram q).run (fun _ => Chk) (tensor (ket ![0]) (encode enc (initState w σ partA))) =
      tensor (ket ![0]) (encode enc (unmarkedVec w σ partA M)) +
        tensor (ket ![1]) (encode enc (markedVec w σ partA M)) := by
  rw [AA.Program.run_eq, eval_checkProgram, initState_eq, unmarkedVec, markedVec, encode_ofR_inl,
    encode_ofR_inl, encode_ofR_inl]
  rw [tensor_sum_smul_right, tensor_sum_smul_right, tensor_sum_smul_right, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, hC.2 y 0]
  by_cases hy : y.1 ∈ M
  · simp [hy]
  · simp [hy]

/-- Step 3's branch: the flag `0` part is the unmarked part. -/
theorem notMarked_run (a b : State q) :
    notMarked (tensor (ket ![0]) a + tensor (ket ![1]) b) = a := by
  ext x
  show (tensor (ket ![0]) a + tensor (ket ![1]) b) (Fin.append ![0] x) = a x
  rw [PiLp.add_apply, tensor_apply_append, tensor_apply_append, ket_apply, ket_apply]
  simp

/-- The probability of the flag `1`. -/
theorem prob_flag_one (a b : State q) :
    prob (measProj (Fin.castAddEmb q)) (tensor (ket ![0]) a + tensor (ket ![1]) b) ![1] = ‖b‖ ^ 2 := by
  rw [prob, map_add, measProj_tensor, measProj_tensor, ket_apply, ket_apply]
  simp [tensor_zero_left, norm_tensor, norm_ket]

/-! ## The general form -/

/-- **`Bel13` Algorithm 1 with `s` and `m` free**, for later items (`backtrack`). With `t` the unmarked
mass, `μ = 1 - t` the probability of Step 3, and `A` the joint probability of "not marked" and of the
estimate `0^m`: a flow of energy `E` gives `s t² ≤ A (s t + E)`, and for `M = ∅`, `μ = 0` and
`A ≤ (π/2^m)² (1 + sW) + 1/4`. -/
theorem detect_param (m : ℕ) (hw : IsNetwork w partA) (hσ : IsInitial σ partA) (hs : 0 < s)
    {Chk : Op (1 + q)} (hU : IsWalkBox w σ partA s M enc U) (hC : IsCheckBox w σ partA M enc Chk) :
    let ξ := (checkProgram q).run (fun _ => Chk) (tensor (ket ![0]) (encode enc (initState w σ partA)))
    let A := prob (measProj (Fin.castAddEmb q))
      ((phaseProgram m q).run (fun _ => U) (tensor (ket 0) (notMarked ξ))) 0
    prob (measProj (Fin.castAddEmb q)) ξ ![1] = markedMass σ M ∧
    (∀ p, IsFlow w σ M p → s * unmarkedMass σ M ^ 2 ≤ A * (s * unmarkedMass σ M + energy w p)) ∧
    (M = ∅ → A ≤ (Real.pi / 2 ^ m) ^ 2 * (1 + s * totalWeight w) + 1 / 4) := by
  intro ξ A
  have hξ : ξ = _ := run_check hC
  have hn : notMarked ξ = encode enc (unmarkedVec w σ partA M) := by
    rw [hξ, notMarked_run]
  refine ⟨?_, fun p hp => ?_, fun hM => ?_⟩
  · rw [hξ, prob_flag_one, norm_encode, norm_sq_marked hσ]
  · show s * unmarkedMass σ M ^ 2 ≤ prob _ _ _ * _
    rw [hn]
    exact accept_pos m hw hσ hs hp hU
  · subst hM
    show prob _ _ _ ≤ _
    rw [hn, unmarked_empty]
    exact accept_neg m hw hσ hs hU

end

end QCertBench.ELECWALK
