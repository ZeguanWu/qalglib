import QCertBench.QSVT.Main
import QCertBench.QSPREAL.Sanity
import QCertBench.CIRCUIT.Gates

/-!
# QSVT: sanity checks

This file is not part of the frozen statement. It checks that `QCertBench.QSVT.Statement` says what the
source says and is not vacuous.

1. **The order of `U_Φ`,** on small cases (`uphi_zero`, `uphi_one`, `uphi_two`, `uphi_three`,
   `uphi_four`), and the time order of `prog` (`prog_one`, `prog_two`).
2. **The hypotheses can hold, on every space and for every `n`.** The identity with `Π = Π̃ = I` on any
   `E` has a decomposition with all values `1` (`isSVD_id`); `T_n` with Lemma 9's phases relates `P` and
   `Φ` for `n ≥ 1` (`achieves_cheb`), `1` with the empty `Φ` for `n = 0`; `T_n` meets Corollary 18's
   hypotheses (`cor18_hyps_cheb`).
3. **A singular value strictly inside `(0, 1)`, a value `0` and the one-dimensional blocks** occur
   (`isSVD_R`): on one qubit, `U = R(x)` for `x ∈ [0, 1]`, `Π = Π̃ = |0⟩⟨0|` has `A = x|0⟩⟨0|`.
4. **Lemma 19's hypotheses can hold** (`isProjOp_zero`, `isProjOp_one`, `isProjOp_proj`), also for the
   block-encoding projector `|0⟩⟨0| ⊗ I` (`isProjOp_block`).
5. **What the print gets wrong, or would get wrong read otherwise.**
   * Corollary 18 at `n = 0` is false (`corollary18_hyps_zero`, `corollary18_false_at_zero`, QSVT-4).
   * Figure 1d at `n = 1` has no `C_ΠNOT` and two `C_Π̃NOT` (`counts_one`, QSVT-2).
   * On an ancilla in `|1⟩`, Figure 1b is `e^{−iφ(2Π−I)}` (`phaseProg_on_one`, QSVT-3).
   * Definition 16's even form over all of `H_U` is not `ΠU_ΦΠ` (`even_on_whole_space`, reading 7).
-/

namespace QCertBench.QSVT.Sanity

open scoped InnerProductSpace
open scoped Kronecker
open QCertBench.CIRCUIT QCertBench.QSPREAL

noncomputable section

section Uphi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (U Pi Pit : E →L[ℂ] E)

/-! ### 1. The order of `U_Φ` -/

theorem uphi_zero (Φ : Fin 0 → ℝ) : Uphi U Pi Pit Φ = 1 := by
  simp [Uphi]

/-- `n = 1`: `U_Φ = e^{iφ₁(2Π̃−I)}U`. -/
theorem uphi_one (a : ℝ) : Uphi U Pi Pit ![a] = phaseOp Pit a * U := by
  simp [Uphi, phaseAt]

/-- `n = 2`: `U_Φ = e^{iφ₁(2Π−I)}U†e^{iφ₂(2Π̃−I)}U`. -/
theorem uphi_two (a b : ℝ) :
    Uphi U Pi Pit ![a, b] = phaseOp Pi a * star U * phaseOp Pit b * U := by
  simp [Uphi, phaseAt]

/-- `n = 3`: `U_Φ = e^{iφ₁(2Π̃−I)}U e^{iφ₂(2Π−I)}U†e^{iφ₃(2Π̃−I)}U`. -/
theorem uphi_three (a b c : ℝ) :
    Uphi U Pi Pit ![a, b, c] =
      phaseOp Pit a * U * (phaseOp Pi b * star U * phaseOp Pit c * U) := by
  have h3 : ¬ Even 3 := by decide
  simp [Uphi, phaseAt, h3]

/-- `n = 4`: `U_Φ = e^{iφ₁(2Π−I)}U†e^{iφ₂(2Π̃−I)}U e^{iφ₃(2Π−I)}U†e^{iφ₄(2Π̃−I)}U`. -/
theorem uphi_four (a b c e : ℝ) :
    Uphi U Pi Pit ![a, b, c, e] =
      (phaseOp Pi a * star U * phaseOp Pit b * U) *
        (phaseOp Pi c * star U * phaseOp Pit e * U) := by
  have h4 : Even 4 := by decide
  have h : (4 / 2 : ℕ) = 2 := rfl
  simp [Uphi, phaseAt, h4, h, List.range_succ]

end Uphi

/-- `prog` on `n = 1`, in time order: `U`, then `e^{iφ₁(2Π̃−I)}`. -/
theorem prog_one {s : ℕ} (a : ℝ) :
    prog (s := s) ![a] = onSystem .U :: phaseProg .cPit a := by
  simp [prog, List.finRange_succ]

/-- `prog` on `n = 2`, in time order: `U`, then `e^{iφ₂(2Π̃−I)}`, then `U†`, then `e^{iφ₁(2Π−I)}`, as
`Figure 1d` draws from the left. -/
theorem prog_two {s : ℕ} (a b : ℝ) :
    prog (s := s) ![a, b] =
      (onSystem .U :: phaseProg .cPit b) ++ (onSystem .Udag :: phaseProg .cPi a) := by
  simp [prog, List.finRange_succ, Fin.rev]

/-! ### 2. The hypotheses can hold -/

section Identity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem one_unitary : (1 : E →L[ℂ] E) ∈ unitary (E →L[ℂ] E) :=
  one_mem _

theorem one_starProj : IsStarProjection (1 : E →L[ℂ] E) :=
  IsStarProjection.one _

theorem zero_starProj : IsStarProjection (0 : E →L[ℂ] E) :=
  IsStarProjection.zero _

/-- The identity with `Π = Π̃ = I` has a singular value decomposition on every `E`, all values `1`. -/
theorem isSVD_id : ∃ (d : ℕ) (ς : ℕ → ℝ) (ψ : ℕ → E),
    IsSVD (1 : E →L[ℂ] E) 1 ((1 : E →L[ℂ] E) * 1 * 1) d d ς ψ ψ := by
  let b := stdOrthonormalBasis ℂ E
  let d := Module.finrank ℂ E
  let ψ : ℕ → E := fun i => if h : i < d then b ⟨i, h⟩ else 0
  have hψ : ∀ i : Fin d, ψ i = b i := fun i => by simp [ψ]
  have hor : Orthonormal ℂ (fun i : Fin d => ψ i) := by
    convert b.orthonormal using 1
    funext i; exact hψ i
  have hsp : Submodule.span ℂ (Set.range fun i : Fin d => ψ i) = ⊤ := by
    have : (fun i : Fin d => ψ i) = b := by funext i; exact hψ i
    rw [this]; exact b.toBasis.span_eq.symm ▸ by simp
  refine ⟨d, fun i => if i < d then 1 else 0, ψ, hor, ?_, hor, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp]; exact (LinearMap.range_eq_top.mpr fun x => ⟨x, rfl⟩).symm
  · rw [hsp]; exact (LinearMap.range_eq_top.mpr fun x => ⟨x, rfl⟩).symm
  · intro i; show (0 : ℝ) ≤ if i < d then 1 else 0; split_ifs <;> norm_num
  · intro i j hij
    by_cases hj : j < d
    · have hi : i < d := lt_of_le_of_lt hij hj
      simp [hi, hj]
    · show (if j < d then (1 : ℝ) else 0) ≤ if i < d then 1 else 0
      simp only [hj, ite_false]; split_ifs <;> norm_num
  · intro i hi
    have : ¬ i < d := by simpa using hi
    simp [this]
  · ext x
    have hexp := b.sum_repr' x
    have hstep : ∀ i : Fin d, ((1 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (ψ i) (ψ i) x = ⟪b i, x⟫_ℂ • b i := by
      intro i; rw [hψ i]; simp
    simp only [mul_one, min_self]
    rw [_root_.sum_apply, Finset.sum_range]
    show x = _
    conv_lhs => rw [← hexp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < d := i.2
    simp only [hi, ite_true, smul_apply]
    exact (hstep i).symm

end Identity

/-- Lemma 9's phases relate `T_n` and `Φ` for every `n ≥ 1`. -/
theorem achieves_cheb (n : ℕ) (hn : 1 ≤ n) : Achieves (chebPhases n) (chebC n) := by
  intro x hx
  rw [lemma9 n hn x hx, chebC, Polynomial.eval_map, ← Complex.ofRealHom_eq_coe, ← Polynomial.eval₂_at_apply]
  rfl

/-- `T_n` meets Corollary 18's hypotheses for every `n ≥ 1` (for `n = 0` the corollary is false). -/
theorem cor18_hyps_cheb (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree = n ∧
      QCertBench.QSPCHAR.HasParity (Polynomial.Chebyshev.T ℝ (n : ℤ)) (n : ℤ) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x| ≤ 1 :=
  cor10_hyps_cheb n

/-! ### 3. A value inside `(0, 1)` on one qubit -/

/-- `R(x)` on one qubit is unitary, for `x ∈ [−1, 1]`. -/
theorem op1_R_unitary {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    op1 (R x) ∈ Matrix.unitaryGroup (Qubits 1) ℂ :=
  op1_mem_unitaryGroup (by rw [R_conjTranspose, R_mul_self hx])

/-- `|a⟩⟨a|` applied to a state. -/
theorem act_proj {m : ℕ} (a : Qubits m) (v : State m) : act (proj a) v = v a • ket a := by
  ext y
  rw [act_apply]
  simp only [proj, Matrix.single_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : y = a
  · subst h; simp
  · have h' : ¬ a = y := Ne.symm h
    simp [h, h']

/-- `|a⟩⟨a|` is an orthogonal projector. -/
theorem isProjOp_proj {m : ℕ} (a : Qubits m) : IsProjOp (proj a) := by
  constructor
  · simp [proj]
  · simp [proj, Matrix.conjTranspose_single]

theorem isProjOp_zero {m : ℕ} : IsProjOp (0 : Op m) := by
  simp [IsProjOp]

theorem isProjOp_one {m : ℕ} : IsProjOp (1 : Op m) := by
  simp [IsProjOp]

theorem starProj_act_proj {m : ℕ} (a : Qubits m) : IsStarProjection (act (proj a)) := by
  obtain ⟨h1, h2⟩ := isProjOp_proj a
  refine ⟨?_, ?_⟩
  · show act (proj a) * act (proj a) = act (proj a)
    rw [← act_mul, h1]
  · show star (act (proj a)) = act (proj a)
    rw [star_act, h2]

theorem inner_ket_left {m : ℕ} (a : Qubits m) (v : State m) : ⟪ket a, v⟫_ℂ = v a := by
  simp [ket, EuclideanSpace.inner_single_left]

/-- `U = R(x)` for `x ∈ [0, 1]`, `Π = Π̃ = |0⟩⟨0|`: `A = x|0⟩⟨0|`, with `d = d̃ = 1`. For `x = 1` the
block is one-dimensional; for `x = 0` it is `H^R`, `H^L`; otherwise it is two-dimensional. -/
theorem isSVD_R (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsSVD (act (proj ![0])) (act (proj ![0]))
      (act (proj ![0]) * act (op1 (R x)) * act (proj ![0])) 1 1
      (fun i => if i = 0 then x else 0) (fun _ => ket ![0]) (fun _ => ket ![0]) := by
  have hor : Orthonormal ℂ (fun _ : Fin 1 => (ket ![0] : State 1)) :=
    ⟨fun _ => norm_ket _, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hsp : Submodule.span ℂ (Set.range fun _ : Fin 1 => (ket ![0] : State 1)) =
      LinearMap.range (act (proj ![0]) : State 1 →ₗ[ℂ] State 1) := by
    rw [Set.range_const]
    ext v
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c • ket ![0], ?_⟩
      rw [map_smul, act_proj, ket_apply]; simp
    · rintro ⟨w, rfl⟩
      exact ⟨w ![0], (act_proj _ _).symm⟩
  refine ⟨hor, hsp, hor, hsp, ?_, ?_, ?_, ?_⟩
  · intro i; show (0 : ℝ) ≤ if i = 0 then x else 0; split_ifs; exacts [hx.1, le_rfl]
  · intro i j hij
    show (if j = 0 then x else 0) ≤ if i = 0 then x else 0
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      simp [hi, hj]
    · simp only [hj, ite_false]; split_ifs; exacts [hx.1, le_rfl]
  · intro i hi
    have : i ≠ 0 := by simp at hi; omega
    simp [this]
  · ext1 w
    have h00 : (act (op1 (R x)) (ket ![0])) ![0] = (x : ℂ) := by
      rw [act_ket]; simpa [R] using op1_apply (R x) 0 0
    simp only [min_self, Finset.sum_range_one, ite_true, mul_apply_eq_comp,
      smul_apply, InnerProductSpace.rankOne_apply, inner_ket_left]
    rw [act_proj ![0] w, map_smul, act_proj ![0] (w ![0] • _)]
    simp only [PiLp.smul_apply, smul_eq_mul, h00, smul_smul]
    congr 1; ring

/-- `|0⟩⟨0| ⊗ I`, the block-encoding projector, is an orthogonal projector. -/
theorem isProjOp_block {a s : ℕ} (x : Qubits a) :
    IsProjOp (Matrix.reindex (Fin.appendEquiv a s) (Fin.appendEquiv a s)
      (Matrix.kroneckerMap (· * ·) (proj x) (1 : Op s))) := by
  obtain ⟨h1, h2⟩ := isProjOp_proj x
  constructor
  · rw [reindex_mul_reindex]
    show Matrix.reindex _ _ ((proj x ⊗ₖ (1 : Op s)) * (proj x ⊗ₖ (1 : Op s))) = _
    rw [← Matrix.mul_kronecker_mul, h1, mul_one]
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, h2,
      Matrix.conjTranspose_one]

/-! ### 5. What the print gets wrong -/

open Polynomial in
/-- The hypotheses of Corollary 18 hold for `P_ℜ = 1/2` at `n = 0`. -/
theorem corollary18_hyps_zero :
    (C (1 / 2 : ℝ)).natDegree = 0 ∧ QCertBench.QSPCHAR.HasParity (C (1 / 2 : ℝ)) ((0 : ℕ) : ℤ) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C (1 / 2 : ℝ)).eval x| ≤ 1 := by
  refine ⟨natDegree_C _, Or.inl ⟨by simp, ?_⟩, ?_⟩
  · intro k hk
    have hk0 : k ≠ 0 := fun e => by simp [e] at hk
    simp [coeff_C, hk0]
  · intro x _
    rw [eval_C, abs_of_pos (by norm_num)]
    norm_num

open Polynomial in
/-- **Corollary 18 is false at `n = 0`** (QSVT-4): the empty sequence gives `Π`, not `Π/2`. -/
theorem corollary18_false_at_zero :
    ¬ ∃ Φ : Fin 0 → ℝ, ∀ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → ℂ),
      IsSVD (1 : ℂ →L[ℂ] ℂ) 1 ((1 : ℂ →L[ℂ] ℂ) * 1 * 1) d dt ς ψ ψt →
      (svEven (realPolyFun (C (1 / 2 : ℝ))) d ς ψ : ℂ →ₗ[ℂ] ℂ) =
        averaged (1 : ℂ →L[ℂ] ℂ) 1 1 1 Φ := by
  rintro ⟨Φ, h⟩
  obtain ⟨d, ς, ψ, hs⟩ := isSVD_id (E := ℂ)
  have h1 := congrArg (fun T : ℂ →ₗ[ℂ] ℂ => T 1) (h d d ς ψ ψ hs)
  simp only [averaged_apply, uphi_zero, ContinuousLinearMap.coe_coe, svEven_apply] at h1
  have hexp := hs.pi_apply one_starProj (1 : ℂ)
  have hsum : ∑ i ∈ Finset.range d, realPolyFun (C (1 / 2 : ℝ)) (ς i) • ⟪ψ i, (1 : ℂ)⟫_ℂ • ψ i =
      (1 / 2 : ℂ) • ∑ i ∈ Finset.range d, ⟪ψ i, (1 : ℂ)⟫_ℂ • ψ i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [realPolyFun]
  rw [hsum, ← hexp] at h1
  simp at h1

/-- **Figure 1d at `n = 1`** has no `C_ΠNOT` and two `C_Π̃NOT`, not one of each (QSVT-2). -/
theorem counts_one {s : ℕ} (a : ℝ) :
    countPi (prog (s := s) ![a]) = 0 ∧ countPit (prog (s := s) ![a]) = 2 := by
  have h := counts_progL (s := s) [a]
  rw [prog_eq_progL, show List.ofFn ![a] = [a] by simp]
  exact ⟨by simpa using h.2.2.2.1, by simpa using h.2.2.2.2.1⟩

/-- **On an ancilla in `|1⟩`, Figure 1b is `e^{−iφ(2Π−I)}`,** not the operator of the printed display
(QSVT-3). -/
theorem phaseProg_on_one {s : ℕ} {Q : Op s} (hQ : IsProjOp Q) (U : Op s) (CPit : Op (1 + s)) (φ : ℝ)
    (v : State s) :
    act (Circuit.eval (Sym.mat U (cNot Q) CPit) (phaseProg (s := s) .cPi φ)) (tensor (ket ![1]) v) =
      tensor (ket ![1]) (phaseOp (act Q) (-φ) v) := by
  have := act_phaseProg hQ U (cNot Q) CPit Sym.cPi rfl φ 1 v
  simpa using this

/-- **Definition 16's even form over all of `H_U` is not `ΠU_ΦΠ`** (reading 7): on `E = ℂ`, with `Π = 0`,
`f = 1`, the sum over the one basis vector of `E` is `1`, and `ΠU_ΦΠ = 0`. The source's `A ∈ ℂ^{d̃×d}` has
to be the map between `img Π` and `img Π̃`. -/
theorem even_on_whole_space {n : ℕ} (Φ : Fin n → ℝ) :
    svEven (fun _ => (1 : ℂ)) 1 (fun _ => 0) (fun _ => (1 : ℂ)) ≠
      (0 : ℂ →L[ℂ] ℂ) * Uphi (1 : ℂ →L[ℂ] ℂ) 0 0 Φ * 0 := by
  intro h
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h
  simp [svEven_apply] at h1

end

end QCertBench.QSVT.Sanity
