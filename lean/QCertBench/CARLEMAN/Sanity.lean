import QCertBench.CARLEMAN.Statement

/-!
# CARLEMAN: sanity checks (not part of the proof)

* The definitions mean (5.1): `F₂u^{⊗2} = R(u₁², u₂²)` and `F₁u = −u`.
* The hypotheses can hold: `R = √2` is allowed, and the range `0 < ε < 1 − 3/√10` is not empty
  (`ε = 1/100` is in it).
* The conclusion is not trivial: for every `ε` in the range the initial overlap `1 − ε` is larger than
  `3/√10`, so the final overlap bound is not met at `T = 0`.
-/

namespace QCertBench.CARLEMAN.Sanity

open QCertBench.CARLEMANLIN QCertBench.CARLEMAN

/-- `F₂u^{⊗2} = R(u₁², u₂²)`. -/
theorem F2r_sq (R : ℝ) (u : Vec 2) (i : Fin 2) :
    F2r R (CARLEMANLIN.sq u) i = R * u i ^ 2 := by
  simp [F2r, CARLEMANLIN.sq, pow_two]

/-- `F₁u = −u`. -/
theorem F1neg_apply (u : Vec 2) : F1neg u = -u := by
  simp [F1neg]

/-- `R = √2` is allowed. -/
theorem sqrt_two_allowed : Real.sqrt 2 ≤ Real.sqrt 2 :=
  le_rfl

/-- `3/√10 < 1`, so the range of `ε` is not empty. -/
theorem three_div_sqrt_ten_lt_one : 3 / Real.sqrt 10 < 1 := by
  have h10 : (3 : ℝ) < Real.sqrt 10 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_one (by positivity)]
  exact h10

/-- `ε = 1/100` is in the range `0 < ε < 1 − 3/√10`. -/
theorem eps_in_range : (0 : ℝ) < 1 / 100 ∧ (1 : ℝ) / 100 < 1 - 3 / Real.sqrt 10 := by
  refine ⟨by norm_num, ?_⟩
  have h : (3.16 : ℝ) < Real.sqrt 10 := by
    rw [show (3.16 : ℝ) = Real.sqrt (3.16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h' : 3 / Real.sqrt 10 < 3 / 3.16 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h
  linarith

/-- **The bound is not met at the start**: for `ε` in the range, the initial overlap `1 − ε` exceeds
`3/√10`. -/
theorem initial_overlap_gt (ε : ℝ) (hε : ε < 1 - 3 / Real.sqrt 10) : 3 / Real.sqrt 10 < 1 - ε := by
  linarith

end QCertBench.CARLEMAN.Sanity
