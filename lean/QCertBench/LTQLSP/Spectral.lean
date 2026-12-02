import QCertBench.LTQLSP.Statement
import QCertBench.EIGFILTER.Main
import QCertBench.QLSP.Main
import QCertBench.QLSP.Sanity
import QCertBench.ADIABATIC.Main
import QCertBench.CAUCHY.Main
import QCertBench.CAUCHY.SanityDefs
import QCertBench.DENSITY.Basic

/-!
# LTQLSP: the null spaces and gaps of `H₁` and `H(f)` (`H1Spectral`, `PathSpectral`)

LT20 p. 11: the null space of `H₁` "by considering the null space of `H₁²`", and the gap (6), "A proof can
be found in [5]". Both are instances of one fact about `Hgen M Q = σ₊ ⊗ MQ + σ₋ ⊗ QM` with `M` Hermitian,
`‖Mv‖ ≥ g‖v‖`, and `Q = I − |b⟩⟨b|` (`ITEM.md`, step 1): `H₁ = Hgen A Q_b` and
`H(f) = Hgen ((1 − f)I + fA) Q_b`.
* `ker_Hgen`: the null space is `span{|0⟩w, |1⟩b}` for any `w ≠ 0` with `QMw = 0`;
* `gap_Hgen`: an eigenvector `(u, v)` with `μ ≠ 0` has `Mv = μu`, `QMu = μv`, `Qv = v` and `‖u‖ = ‖v‖`, so
  `|μ|‖v‖ = ‖Mv‖ ≥ g‖v‖`;
* `norm_act_hermFun_ge`: `‖g(A)v‖ ≥ c‖v‖` when `|g| ≥ c` on the eigenvalues, for `M = A` and `M = A(f)`.
-/

namespace QCertBench.LTQLSP

open Matrix Set QCertBench.CIRCUIT QCertBench.StatePrep
open QCertBench.QLSP (IsQLSPMatrix solState)
open QCertBench.ADIABATIC (realSpectrum)
open QCertBench.DENSITY (kron ketbra)
open QCertBench.CAUCHY (hermFun)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {n : ℕ}

/-! ### One qubit -/

theorem one_qubits_one : (1 : Qubits 1) = ![1] := by
  funext i
  fin_cases i
  rfl

theorem act_sigmaPlus_ket0 : act sigmaPlus (ket (0 : Qubits 1)) = 0 := by
  rw [EIGFILTER.zero_qubits_one, sigmaPlus, EIGFILTER.act_op1_ket]
  simp

theorem act_sigmaPlus_ket1 : act sigmaPlus (ket (1 : Qubits 1)) = ket 0 := by
  rw [one_qubits_one, EIGFILTER.zero_qubits_one, sigmaPlus, EIGFILTER.act_op1_ket]
  simp

theorem act_sigmaMinus_ket0 : act sigmaMinus (ket (0 : Qubits 1)) = ket 1 := by
  rw [one_qubits_one, EIGFILTER.zero_qubits_one, sigmaMinus, EIGFILTER.act_op1_ket]
  simp

theorem act_sigmaMinus_ket1 : act sigmaMinus (ket (1 : Qubits 1)) = 0 := by
  rw [one_qubits_one, sigmaMinus, EIGFILTER.act_op1_ket]
  simp

theorem sigmaPlus_conjTranspose : sigmaPlusᴴ = sigmaMinus := by
  rw [sigmaPlus, sigmaMinus, ← op1_conjTranspose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem sigmaMinus_conjTranspose : sigmaMinusᴴ = sigmaPlus := by
  rw [← sigmaPlus_conjTranspose, conjTranspose_conjTranspose]

theorem pauliX_eq : op1 pauliXMat = sigmaPlus + sigmaMinus := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y]
  generalize x 0 = a
  generalize y 0 = c
  rw [Matrix.add_apply, sigmaPlus, sigmaMinus, op1_apply, op1_apply, op1_apply]
  fin_cases a <;> fin_cases c <;> simp [pauliXMat]

theorem inner_ket0_ket1 : ⟪(ket (0 : Qubits 1) : State 1), ket 1⟫_ℂ = 0 := by
  rw [one_qubits_one, EIGFILTER.zero_qubits_one]
  simp [PiLp.inner_apply, ket_apply]

/-! ### Two registers -/

theorem act_kron {m : ℕ} (A : Op m) (B : Op n) (u : State m) (v : State n) :
    act (kron A B) (tensor u v) = tensor (act A u) (act B v) :=
  act_reindex_kronecker A B u v

theorem kron_add_left {m : ℕ} (A B : Op m) (C : Op n) : kron (A + B) C = kron A C + kron B C := by
  ext i j
  simp [kron, Matrix.kroneckerMap_apply, add_mul]

theorem kron_add_right {m : ℕ} (A : Op m) (B C : Op n) : kron A (B + C) = kron A B + kron A C := by
  ext i j
  simp [kron, Matrix.kroneckerMap_apply, mul_add]

theorem kron_smul_right {m : ℕ} (A : Op m) (c : ℂ) (B : Op n) : kron A (c • B) = c • kron A B := by
  ext i j
  simp [kron, Matrix.kroneckerMap_apply]
  ring

theorem tensor_zero_right {m : ℕ} (u : State m) : tensor u (0 : State n) = 0 := by
  ext z
  simp [tensor_apply]

theorem tensor_append {m : ℕ} (u : State m) (v : State n) (x : Qubits m) (y : Qubits n) :
    tensor u v (Fin.append x y) = u x * v y := by
  rw [tensor_apply]
  simp only [Fin.append_left, Fin.append_right]

/-- The part of `ψ` with first qubit `|0⟩`. -/
def top (ψ : State (1 + n)) : State n :=
  WithLp.toLp 2 fun y => ψ (Fin.append 0 y)

/-- The part of `ψ` with first qubit `|1⟩`. -/
def bot (ψ : State (1 + n)) : State n :=
  WithLp.toLp 2 fun y => ψ (Fin.append 1 y)

theorem qubits1_cases (x : Qubits 1) : x = 0 ∨ x = 1 := by
  rw [qubits1_eq x, EIGFILTER.zero_qubits_one, one_qubits_one]
  generalize x 0 = a
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zero_ne_one_q1 : (0 : Qubits 1) ≠ 1 := by
  rw [EIGFILTER.zero_qubits_one, one_qubits_one]
  intro h
  have := congrFun h 0
  simp at this

/-- `ψ = |0⟩ ⊗ top ψ + |1⟩ ⊗ bot ψ`. -/
theorem decomp (ψ : State (1 + n)) : ψ = tensor (ket 0) (top ψ) + tensor (ket 1) (bot ψ) := by
  ext z
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.append x y :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
  rw [PiLp.add_apply, tensor_append, tensor_append]
  simp only [top, bot, ket_apply]
  rcases qubits1_cases x with rfl | rfl
  · simp [zero_ne_one_q1]
  · simp [zero_ne_one_q1.symm]

theorem top_eq (a b : State n) : top (tensor (ket (0 : Qubits 1)) a + tensor (ket 1) b) = a := by
  ext y
  simp [top, tensor_append, ket_apply, zero_ne_one_q1]

theorem bot_eq (a b : State n) : bot (tensor (ket (0 : Qubits 1)) a + tensor (ket 1) b) = b := by
  ext y
  simp [bot, tensor_append, ket_apply, zero_ne_one_q1.symm]

/-- The two parts are unique. -/
theorem parts_eq {a b c d : State n}
    (h : tensor (ket (0 : Qubits 1)) a + tensor (ket 1) b = tensor (ket 0) c + tensor (ket 1) d) :
    a = c ∧ b = d := by
  constructor
  · rw [← top_eq a b, h, top_eq]
  · rw [← bot_eq a b, h, bot_eq]

/-! ### `Q_b` -/

/-- `⟨a|U†|b⟩ = ⟨Ua|b⟩`. -/
theorem inner_act_conj {N : ℕ} (U : Op N) (a c : State N) : ⟪a, act Uᴴ c⟫_ℂ = ⟪act U a, c⟫_ℂ := by
  rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem act_ketbra (v w : State n) : act (ketbra v) w = ⟪v, w⟫_ℂ • v := by
  ext i
  rw [act_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DENSITY.ketbra_apply, RCLike.inner_apply, Complex.star_def]
  ring

theorem act_Qb (b x : State n) : act (Qb b) x = x - ⟪b, x⟫_ℂ • b := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n) (1 - ketbra b) x = _
  rw [map_sub, map_one]
  show x - act (ketbra b) x = _
  rw [act_ketbra]

theorem Qb_isHermitian (b : State n) : (Qb b).IsHermitian := by
  rw [Qb, IsHermitian, conjTranspose_sub, conjTranspose_one]
  congr 1
  ext x y
  simp [DENSITY.ketbra_apply, mul_comm]

theorem inner_self_one {b : State n} (hb : ‖b‖ = 1) : ⟪b, b⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hb]
  simp

theorem act_Qb_self {b : State n} (hb : ‖b‖ = 1) : act (Qb b) b = 0 := by
  rw [act_Qb, inner_self_one hb, one_smul, sub_self]

theorem act_Qb_Qb {b : State n} (hb : ‖b‖ = 1) (x : State n) :
    act (Qb b) (act (Qb b) x) = act (Qb b) x := by
  rw [act_Qb b (act (Qb b) x), act_Qb, inner_sub_right, inner_smul_right, inner_self_one hb, mul_one,
    sub_self, zero_smul, sub_zero]

/-! ### `σ₊ ⊗ MQ + σ₋ ⊗ QM` -/

/-- `σ₊ ⊗ MQ + σ₋ ⊗ QM`. -/
def Hgen (M Q : Op n) : Op (1 + n) :=
  kron sigmaPlus (M * Q) + kron sigmaMinus (Q * M)

theorem act_Hgen_top (M Q : Op n) (u : State n) :
    act (Hgen M Q) (tensor (ket 0) u) = tensor (ket 1) (act (Q * M) u) := by
  rw [Hgen, act_add, _root_.add_apply, act_kron, act_kron, act_sigmaPlus_ket0,
    act_sigmaMinus_ket0, tensor_zero_left, zero_add]

theorem act_Hgen_bot (M Q : Op n) (v : State n) :
    act (Hgen M Q) (tensor (ket 1) v) = tensor (ket 0) (act (M * Q) v) := by
  rw [Hgen, act_add, _root_.add_apply, act_kron, act_kron, act_sigmaPlus_ket1,
    act_sigmaMinus_ket1, tensor_zero_left, add_zero]

theorem act_Hgen (M Q : Op n) (u v : State n) :
    act (Hgen M Q) (tensor (ket 0) u + tensor (ket 1) v) =
      tensor (ket 0) (act (M * Q) v) + tensor (ket 1) (act (Q * M) u) := by
  rw [map_add, act_Hgen_top, act_Hgen_bot]
  exact add_comm _ _

theorem Hgen_isHermitian {M Q : Op n} (hM : M.IsHermitian) (hQ : Q.IsHermitian) :
    (Hgen M Q).IsHermitian := by
  rw [IsHermitian, Hgen, conjTranspose_add, DENSITY.kron_conjTranspose, DENSITY.kron_conjTranspose,
    sigmaPlus_conjTranspose, sigmaMinus_conjTranspose, conjTranspose_mul, conjTranspose_mul, hM.eq, hQ.eq]
  exact add_comm _ _

theorem H1_eq (A : Op n) (b : State n) : H1 A b = Hgen A (Qb b) :=
  rfl

theorem Hf_eq (A : Op n) (b : State n) (f : ℝ) : Hf A b f = Hgen (Af A f) (Qb b) := by
  rw [Hf, H0, H1, Hgen, Af, pauliX_eq, kron_add_left, add_mul, mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, one_mul, mul_one, kron_add_right, kron_add_right, kron_smul_right,
    kron_smul_right, kron_smul_right, kron_smul_right]
  module

/-- **The null space** of `Hgen M Q`. -/
theorem ker_Hgen {M : Op n} {b : State n} (hb : ‖b‖ = 1) (hM : Function.Injective (act M)) {w : State n}
    (hw0 : w ≠ 0) (hw : act (Qb b * M) w = 0) :
    LinearMap.ker (act (Hgen M (Qb b)) : State (1 + n) →ₗ[ℂ] State (1 + n)) =
      Submodule.span ℂ {tensor (ket 0) w, tensor (ket 1) b} := by
  have hMw : act M w = ⟪b, act M w⟫_ℂ • b := by
    rw [act_mul] at hw
    have h := hw
    change act (Qb b) (act M w) = 0 at h
    rw [act_Qb, sub_eq_zero] at h
    exact h
  set cw := ⟪b, act M w⟫_ℂ with hcw
  have hc : cw ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hMw
    exact hw0 (hM (hMw.trans (map_zero (act M)).symm))
  apply le_antisymm
  · intro ψ hψ
    rw [LinearMap.mem_ker] at hψ
    change act (Hgen M (Qb b)) ψ = 0 at hψ
    rw [decomp ψ, act_Hgen] at hψ
    obtain ⟨h1, h2⟩ := parts_eq (hψ.trans (by rw [tensor_zero_right, tensor_zero_right, add_zero]))
    set u := top ψ
    set v := bot ψ
    -- `MQv = 0` gives `v ∈ ℂb`.
    have hv : act (Qb b) v = 0 := by
      apply hM
      rw [map_zero]
      rw [act_mul] at h1
      exact h1
    rw [act_Qb, sub_eq_zero] at hv
    -- `QMu = 0` gives `u ∈ ℂw`.
    set cu := ⟪b, act M u⟫_ℂ with hcu
    have hMu : act M u = cu • b := by
      rw [act_mul] at h2
      change act (Qb b) (act M u) = 0 at h2
      rw [act_Qb, sub_eq_zero] at h2
      exact h2
    have hu : u = (cu / cw) • w := by
      apply hM
      rw [map_smul, hMw, smul_smul, div_mul_cancel₀ _ hc, hMu]
    rw [Submodule.mem_span_pair]
    refine ⟨cu / cw, ⟪b, v⟫_ℂ, ?_⟩
    rw [decomp ψ, ← tensor_smul_right, ← tensor_smul_right, ← hu, ← hv]
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · change act (Hgen M (Qb b)) (tensor (ket 0) w) = 0
      rw [act_Hgen_top, hw, tensor_zero_right]
    · change act (Hgen M (Qb b)) (tensor (ket 1) b) = 0
      rw [act_Hgen_bot, act_mul]
      change tensor (ket 0) (act M (act (Qb b) b)) = 0
      rw [act_Qb_self hb, map_zero, tensor_zero_right]

/-- The span of two nonzero orthogonal vectors has dimension `2`. -/
theorem finrank_span_pair {N : ℕ} {x y : State N} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ⟪x, y⟫_ℂ = 0) :
    Module.finrank ℂ (Submodule.span ℂ {x, y}) = 2 := by
  have hli : LinearIndependent ℂ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun z => ⟪x, z⟫_ℂ) hst
    have h2 := congrArg (fun z => ⟪y, z⟫_ℂ) hst
    simp only [inner_add_right, inner_smul_right, hxy, inner_zero_right, mul_zero, add_zero] at h1
    rw [inner_eq_zero_symm] at hxy
    simp only [inner_add_right, inner_smul_right, hxy, inner_zero_right, mul_zero, zero_add] at h2
    have hx' : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hx
    have hy' : ⟪y, y⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hy
    exact ⟨(mul_eq_zero.1 h1).resolve_right hx', (mul_eq_zero.1 h2).resolve_right hy'⟩
  have h := finrank_span_eq_card hli
  have hr : Set.range ![x, y] = {x, y} := by
    ext z
    simp [eq_comm, or_comm]
  rw [hr, Fintype.card_fin] at h
  exact h

theorem tensor01_ne_zero {w : State n} (hw : w ≠ 0) (c : Qubits 1) : tensor (ket c) w ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_tensor, norm_ket, one_mul, norm_zero, norm_eq_zero] at this
  exact hw this

theorem inner_tensor01 (w b : State n) :
    ⟪tensor (ket (0 : Qubits 1)) w, tensor (ket 1) b⟫_ℂ = 0 := by
  rw [QLSP.inner_tensor, inner_ket0_ket1, zero_mul]

/-- **The gap** of `Hgen M Q_b`: every eigenvalue `μ ≠ 0` has `|μ| ≥ g` when `‖Mv‖ ≥ g‖v‖`. -/
theorem gap_Hgen {M : Op n} {b : State n} (hb : ‖b‖ = 1) (hM : M.IsHermitian) {g : ℝ}
    (hg : ∀ v, g * ‖v‖ ≤ ‖act M v‖) {μ : ℝ} (hμ : μ ∈ realSpectrum (Hgen M (Qb b))) (hμ0 : μ ≠ 0) :
    g ≤ |μ| := by
  have hH := Hgen_isHermitian hM (Qb_isHermitian b)
  obtain ⟨j, hj⟩ := (ADIABATIC.mem_realSpectrum_iff hH).1 hμ
  set ψ : State (1 + n) := hH.eigenvectorBasis j
  have hψ1 : ‖ψ‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have hψ : act (Hgen M (Qb b)) ψ = (μ : ℂ) • ψ := by
    rw [act_eq, hH.mulVec_eigenvectorBasis j, hj]
    rfl
  set u := top ψ
  set v := bot ψ
  rw [decomp ψ, act_Hgen, smul_add, ← tensor_smul_right, ← tensor_smul_right] at hψ
  obtain ⟨h1, h2⟩ := parts_eq hψ
  rw [act_mul] at h1 h2
  change act M (act (Qb b) v) = (μ : ℂ) • u at h1
  change act (Qb b) (act M u) = (μ : ℂ) • v at h2
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ0
  -- `Qv = v`
  have hQv : act (Qb b) v = v := by
    have h := act_Qb_Qb hb (act M u)
    rw [h2, map_smul] at h
    exact smul_right_injective _ hμc h
  rw [hQv] at h1
  -- `‖u‖ = ‖v‖`
  have hMh : Mᴴ = M := hM.eq
  have hQh : (Qb b)ᴴ = Qb b := (Qb_isHermitian b).eq
  have e1 : ⟪u, act M v⟫_ℂ = (μ : ℂ) * ⟪u, u⟫_ℂ := by rw [h1, inner_smul_right]
  have e3 : ⟪act M u, act (Qb b) v⟫_ℂ = ⟪act (Qb b) (act M u), v⟫_ℂ := by
    have := inner_act_conj (Qb b) (act M u) v
    rwa [hQh] at this
  rw [hQv] at e3
  have e4 : ⟪u, act M v⟫_ℂ = ⟪act M u, v⟫_ℂ := by
    have := inner_act_conj M u v
    rwa [hMh] at this
  have e2 : ⟪u, act M v⟫_ℂ = (μ : ℂ) * ⟪v, v⟫_ℂ := by
    rw [e4, e3, h2, inner_smul_left, Complex.conj_ofReal]
  have huv : ⟪u, u⟫_ℂ = ⟪v, v⟫_ℂ := mul_left_cancel₀ hμc (e1.symm.trans e2)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at huv
  have huv' : ‖u‖ = ‖v‖ := by
    have h := huv
    norm_cast at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hv0 : v ≠ 0 := by
    intro hv
    have hu : u = 0 := by rw [← norm_eq_zero, huv', hv, norm_zero]
    have : ψ = 0 := by rw [decomp ψ]; simp only [u, v] at hu hv; rw [hu, hv, tensor_zero_right, tensor_zero_right,
      add_zero]
    rw [this, norm_zero] at hψ1
    exact zero_ne_one hψ1
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have key : g * ‖v‖ ≤ |μ| * ‖v‖ := by
    calc g * ‖v‖ ≤ ‖act M v‖ := hg v
      _ = |μ| * ‖v‖ := by rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, huv']
  exact le_of_mul_le_mul_right key hvpos

/-! ### Lower bounds for `A` and `A(f)` -/

/-- `‖g(A)v‖ ≥ c‖v‖` when `|g| ≥ c > 0` on the eigenvalues of the Hermitian `A`. -/
theorem norm_act_hermFun_ge {A : Op n} (hA : A.IsHermitian) (g : ℂ → ℂ) {c : ℝ} (hc : 0 < c)
    (hg : ∀ j, c ≤ ‖g (hA.eigenvalues j : ℂ)‖) (v : State n) : c * ‖v‖ ≤ ‖act (hermFun hA g) v‖ := by
  have hinv : hermFun hA (fun u => (g u)⁻¹) * hermFun hA g = 1 := by
    rw [CAUCHY.hermFun_mul, ← CAUCHY.hermFun_one hA]
    refine CAUCHY.hermFun_congr hA fun j => inv_mul_cancel₀ ?_
    intro h
    have := hg j
    rw [h, norm_zero] at this
    linarith
  have hn : ‖hermFun hA (fun u => (g u)⁻¹)‖ ≤ c⁻¹ := by
    refine ADIABATIC.norm_hermFun_le hA _ (inv_nonneg.2 hc.le) fun j => ?_
    rw [norm_inv]
    exact inv_anti₀ hc (hg j)
  have hv : v = act (hermFun hA (fun u => (g u)⁻¹)) (act (hermFun hA g) v) := by
    have h := congrArg (fun M => act M v) hinv
    simpa [act_mul, act_one] using h.symm
  have h1 : ‖v‖ ≤ c⁻¹ * ‖act (hermFun hA g) v‖ := by
    conv_lhs => rw [hv]
    calc _ ≤ ‖hermFun hA (fun u => (g u)⁻¹)‖ * ‖act (hermFun hA g) v‖ :=
          ADIABATIC.norm_op_apply_le _ _
      _ ≤ c⁻¹ * ‖act (hermFun hA g) v‖ := by gcongr
  calc c * ‖v‖ ≤ c * (c⁻¹ * ‖act (hermFun hA g) v‖) := by gcongr
    _ = ‖act (hermFun hA g) v‖ := by field_simp

theorem eigenvalues_mem_spectrum {A : Op n} (hA : A.IsHermitian) (j : Qubits n) :
    hA.eigenvalues j ∈ spectrum ℝ A := by
  have h := ADIABATIC.eigenvalue_mem_realSpectrum hA j
  rw [← spectrum.preimage_algebraMap ℂ]
  simpa [realSpectrum] using h

/-- `‖Av‖ ≥ ‖v‖/κ` under the QLSP promise. -/
theorem norm_act_ge_of_qlsp {κ : ℝ} {A : Op n} (hA : IsQLSPMatrix κ A) (v : State n) :
    κ⁻¹ * ‖v‖ ≤ ‖act A v‖ := by
  have hk : 0 < κ⁻¹ := inv_pos.2 (by linarith [hA.1])
  have h := norm_act_hermFun_ge hA.2.1 (fun u => u) hk (fun j => ?_) v
  · rwa [CAUCHY.hermFun_id] at h
  · have hm := hA.2.2 (eigenvalues_mem_spectrum hA.2.1 j)
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hm with hm | hm
    · rw [abs_of_neg (by linarith [hm.2])]
      linarith [hm.2]
    · rw [abs_of_pos (by linarith [hm.1])]
      exact hm.1

theorem gapLB_pos {κ f : ℝ} (hκ : 1 ≤ κ) (hf : f ∈ Icc (0 : ℝ) 1) : 0 < gapLB κ f := by
  have hk : 0 < κ := by linarith
  unfold gapLB
  rcases lt_or_eq_of_le hf.2 with h | h
  · have : 0 ≤ f / κ := div_nonneg hf.1 hk.le
    linarith
  · rw [h]
    simp [hk]

/-- `A(f) = (1 − f)I + fA` is `g(A)` for `g(u) = (1 − f) + fu`. -/
theorem Af_eq_hermFun {A : Op n} (hA : A.IsHermitian) (f : ℝ) :
    Af A f = hermFun hA fun u => ((1 - f : ℝ) : ℂ) + (f : ℂ) * u := by
  rw [ADIABATIC.hermFun_add hA (fun _ => ((1 - f : ℝ) : ℂ)) (fun u => (f : ℂ) * u),
    ← CAUCHY.hermFun_mul hA (fun _ => (f : ℂ)) (fun u => u), CAUCHY.hermFun_const, CAUCHY.hermFun_const,
    CAUCHY.hermFun_id, Matrix.smul_mul, one_mul, Af]

/-- `‖A(f)v‖ ≥ Δ_*(f)‖v‖` for positive definite `A` with eigenvalues in `[1/κ, 1]` and `f ∈ [0, 1]`. -/
theorem norm_act_Af_ge {κ f : ℝ} {A : Op n} (hA : IsPDQLSPMatrix κ A) (hf : f ∈ Icc (0 : ℝ) 1)
    (v : State n) : gapLB κ f * ‖v‖ ≤ ‖act (Af A f) v‖ := by
  rw [Af_eq_hermFun hA.1.2.1]
  refine norm_act_hermFun_ge hA.1.2.1 _ (gapLB_pos hA.1.1 hf) (fun j => ?_) v
  have hm := hA.2 (eigenvalues_mem_spectrum hA.1.2.1 j)
  have hκ : 0 < κ := by linarith [hA.1.1]
  have hval : ((1 - f : ℝ) : ℂ) + (f : ℂ) * (hA.1.2.1.eigenvalues j : ℂ) =
      ((1 - f + f * hA.1.2.1.eigenvalues j : ℝ) : ℂ) := by push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, gapLB]
  have h1 : f / κ ≤ f * hA.1.2.1.eigenvalues j := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hm.1 hf.1
  rw [abs_of_nonneg (by linarith [hf.2, mul_nonneg hf.1 (le_trans (inv_nonneg.2 hκ.le) hm.1)])]
  linarith

theorem Af_isHermitian {A : Op n} (hA : A.IsHermitian) (f : ℝ) : (Af A f).IsHermitian := by
  rw [IsHermitian, Af, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hA.eq]
  simp

theorem injective_of_ge {M : Op n} {g : ℝ} (hg0 : 0 < g) (hg : ∀ v, g * ‖v‖ ≤ ‖act M v‖) :
    Function.Injective (act M) := by
  intro x y hxy
  have h := hg (x - y)
  rw [map_sub, hxy, sub_self, norm_zero] at h
  have : ‖x - y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
  rwa [norm_eq_zero, sub_eq_zero] at this

theorem isUnit_of_ge {M : Op n} {g : ℝ} (hg0 : 0 < g) (hg : ∀ v, g * ‖v‖ ≤ ‖act M v‖) : IsUnit M := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h := injective_of_ge hg0 hg (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y) (by
    rw [act_eq, act_eq]
    simp [hxy])
  simpa using congrArg WithLp.ofLp h

/-! ### The claims -/

theorem b_ne_zero {b : State n} (hb : ‖b‖ = 1) : b ≠ 0 := by
  intro h
  rw [h, norm_zero] at hb
  exact zero_ne_one hb

/-- **`H1Spectral`**. -/
theorem h1Spectral : H1Spectral := by
  intro n κ A b hA hb
  have hk : 0 < κ⁻¹ := inv_pos.2 (by linarith [hA.1])
  have hinj := injective_of_ge hk (norm_act_ge_of_qlsp hA)
  have hU : IsUnit A := QLSP.invertible n κ A hA
  have hx : ‖solState A b‖ = 1 := QLSP.targetUnit n A b hU (b_ne_zero hb)
  have hx0 : solState A b ≠ 0 := b_ne_zero hx
  have hw : act (Qb b * A) (solState A b) = 0 := by
    rw [act_mul]
    change act (Qb b) (act A (solState A b)) = 0
    rw [solState, map_smul, QLSP.act_act_inv hU, map_smul, act_Qb_self hb, smul_zero]
  have hker := ker_Hgen hb hinj hx0 hw
  rw [H1_eq]
  refine ⟨Hgen_isHermitian hA.2.1 (Qb_isHermitian b), hker, ?_, fun μ hμ hμ0 => ?_⟩
  · rw [hker]
    exact finrank_span_pair (tensor01_ne_zero hx0 0) (tensor01_ne_zero (b_ne_zero hb) 1) (inner_tensor01 _ _)
  · exact gap_Hgen hb hA.2.1 (norm_act_ge_of_qlsp hA) hμ hμ0

/-- **`PathSpectral`**. -/
theorem pathSpectral : PathSpectral := by
  intro n κ f A b hA hb hf
  have hg := gapLB_pos hA.1.1 hf
  have hge := norm_act_Af_ge hA hf
  have hinj := injective_of_ge hg hge
  have hU : IsUnit (Af A f) := isUnit_of_ge hg hge
  have hx0 : act (Af A f)⁻¹ b ≠ 0 := by
    intro h
    have := QLSP.act_act_inv hU b
    rw [h, map_zero] at this
    exact b_ne_zero hb this.symm
  have hw : act (Qb b * Af A f) (act (Af A f)⁻¹ b) = 0 := by
    rw [act_mul]
    change act (Qb b) (act (Af A f) (act (Af A f)⁻¹ b)) = 0
    rw [QLSP.act_act_inv hU, act_Qb_self hb]
  have hker := ker_Hgen hb hinj hx0 hw
  rw [Hf_eq]
  refine ⟨Hgen_isHermitian (Af_isHermitian hA.1.2.1 f) (Qb_isHermitian b), hker, ?_, fun μ hμ hμ0 => ?_⟩
  · rw [hker]
    exact finrank_span_pair (tensor01_ne_zero hx0 0) (tensor01_ne_zero (b_ne_zero hb) 1) (inner_tensor01 _ _)
  · exact gap_Hgen hb (Af_isHermitian hA.1.2.1 f) hge hμ hμ0

end

end QCertBench.LTQLSP
