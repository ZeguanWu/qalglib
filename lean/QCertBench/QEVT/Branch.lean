import QCertBench.QEVT.SVFunction
import QCertBench.QSVT.Real
import QCertBench.QSVT.Exists
import QCertBench.QSVT.Circuit
import QCertBench.SVROBUST.Lemma22
import QCertBench.BEPROD.Basic

/-!
# QEVT: one part of the combination (`ITEM.md`, D3)

On `E = State (a + s)` with `Π = |0⟩⟨0|^{⊗a} ⊗ I` (`Qp`):
* `compress T` is the `s`-qubit matrix `⟨0^a y|T|0^a y'⟩`; `compress (act M) = block M`, and
  `‖compress T‖ ≤ ‖T‖`.
* `lift M = (|0⟩^{⊗a} ⊗ I)M(⟨0|^{⊗a} ⊗ I)`: `block (P(lift M)) = P(M)` (`block_aeval_lift`), and
  `ΠUΠ = lift (block U)`.
* `realPart_robust`: Lemma 22 for `P_ℜ = (Q + Q*)/2` (the step the SVROBUST hand-over leaves to
  `qevt`).
* `branch`: for an `(α, a, ε)`-block-encoding `U₀` of a Hermitian `A` with `‖A‖ ≤ α`, the average
  `½∑_b ⟨0|U_{(−1)^bΦ}|0⟩` (Corollary 18's right side, compressed) is within `4n√(ε/α)` of
  `P_ℜ(A/α)`, and equal to it when `P_ℜ` is constant.
-/

namespace QCertBench.QEVT

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QSVT
open QCertBench.QSPREAL (Achieves)
open QCertBench.QSPCHAR (IsEvenPoly IsOddPoly HasParity IsRePart conjPoly)
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

/-! ### Real parts and Lemma 22 -/

section RealPart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {Pi Pit X Y : E →L[ℂ] E} {d dt d' dt' : ℕ} {ς ς' : ℕ → ℝ} {ψ ψt ψ' ψt' : ℕ → E}

theorem svOdd_half {f g h : ℝ → ℂ} (hf : ∀ x, f x = (1 / 2 : ℂ) * (g x + h x)) :
    svOdd f d dt ς ψ ψt = (1 / 2 : ℂ) • (svOdd g d dt ς ψ ψt + svOdd h d dt ς ψ ψt) := by
  ext1 x
  rw [svOdd_congr_half hf]
  rfl

theorem svEven_half {f g h : ℝ → ℂ} (hf : ∀ x, f x = (1 / 2 : ℂ) * (g x + h x)) :
    svEven f d ς ψ = (1 / 2 : ℂ) • (svEven g d ς ψ + svEven h d ς ψ) := by
  ext1 x
  rw [svEven_congr_half hf]
  rfl

/-- `½‖(a − b) + (c − e)‖ ≤ k` from `‖a − b‖, ‖c − e‖ ≤ k`. -/
theorem norm_half_sub_le {a b c e : E →L[ℂ] E} {k : ℝ} (h1 : ‖a - b‖ ≤ k) (h2 : ‖c - e‖ ≤ k) :
    ‖(1 / 2 : ℂ) • (a + c) - (1 / 2 : ℂ) • (b + e)‖ ≤ k := by
  rw [← smul_sub, norm_smul, show a + c - (b + e) = (a - b) + (c - e) by abel]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith [norm_add_le (a - b) (c - e)]

/-- **Lemma 22 for the real part** `P_ℜ = (Q + Q*)/2`, `Q` achieved by `Φ`: the triangle inequality on
Lemma 22 for `Q` (by `Φ`) and `Q*` (by `−Φ`). -/
theorem realPart_robust {n : ℕ} {Pc : ℝ[X]} {Qc : ℂ[X]} {Φ : Fin n → ℝ} (hre : IsRePart Pc Qc)
    (hA : Achieves Φ Qc) (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (h : IsSVD Pi Pit X d dt ς ψ ψt)
    (h' : IsSVD Pi Pit Y d' dt' ς' ψ' ψt') :
    (Odd n → ‖svOdd (realPolyFun Pc) d dt ς ψ ψt - svOdd (realPolyFun Pc) d' dt' ς' ψ' ψt'‖ ≤
      4 * (n : ℝ) * √‖X - Y‖) ∧
    (Even n → ‖svEven (realPolyFun Pc) d ς ψ - svEven (realPolyFun Pc) d' ς' ψ'‖ ≤
      4 * (n : ℝ) * √‖X - Y‖) := by
  have h1 := SVROBUST.lemma22_of_achieves hA hP hPt hX hY h h'
  have h2 := SVROBUST.lemma22_of_achieves (achieves_neg hA) hP hPt hX hY h h'
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · rw [svOdd_half (realPolyFun_eq hre), svOdd_half (realPolyFun_eq hre)]
    exact norm_half_sub_le (h1.1 hn) (h2.1 hn)
  · rw [svEven_half (realPolyFun_eq hre), svEven_half (realPolyFun_eq hre)]
    exact norm_half_sub_le (h1.2 hn) (h2.2 hn)

/-- For a constant `P_ℜ` of parity `n`, `P_ℜ^{(SV)}` does not depend on the operator. -/
theorem realPart_const {n : ℕ} {Pc : ℝ[X]} (hpar : HasParity Pc n) (hdeg : Pc.natDegree = 0)
    (hP : IsStarProjection Pi) (h : IsSVD Pi Pit X d dt ς ψ ψt)
    (h' : IsSVD Pi Pit Y d' dt' ς' ψ' ψt') :
    (Odd n → svOdd (realPolyFun Pc) d dt ς ψ ψt = svOdd (realPolyFun Pc) d' dt' ς' ψ' ψt') ∧
    (Even n → svEven (realPolyFun Pc) d ς ψ = svEven (realPolyFun Pc) d' ς' ψ') := by
  have hC : Pc = C (Pc.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hfun : realPolyFun Pc = fun _ => ((Pc.coeff 0 : ℝ) : ℂ) := by
    funext x
    rw [realPolyFun, hC, eval_C, coeff_C_zero]
  refine ⟨fun hn => ?_, fun _ => ?_⟩
  · have h0 : Pc.coeff 0 = 0 := by
      rcases hpar with ⟨he, _⟩ | ⟨_, ho⟩
      · exact absurd (by exact_mod_cast he) (Nat.not_even_iff_odd.mpr hn)
      · exact ho 0 ⟨0, rfl⟩
    rw [hfun, h0]
    simp [svOdd]
  · rw [hfun, SVROBUST.svEven_const hP h, SVROBUST.svEven_const hP h']

end RealPart

/-! ### The register, `compress` and `lift` -/

variable {a s : ℕ}

/-- `|0^a⟩|y⟩` on `a + s` qubits. -/
def ketZ (y : Qubits s) : State (a + s) :=
  ket (Fin.append 0 y)

/-- `⟨0^a y|T|0^a y'⟩`: an operator on `a + s` qubits compressed to the system. -/
def compress (T : State (a + s) →L[ℂ] State (a + s)) : Op s :=
  Matrix.of fun y y' => ⟪(ketZ y : State (a + s)), T (ketZ y')⟫_ℂ

/-- `Π = |0⟩⟨0|^{⊗a} ⊗ I` on states. -/
def Qp (a s : ℕ) : State (a + s) →L[ℂ] State (a + s) :=
  act (zeroProj a s)

theorem inner_ket_act {n : ℕ} (M : Op n) (z z' : Qubits n) : ⟪ket z, act M (ket z')⟫_ℂ = M z z' := by
  rw [act_ket, ket, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem compress_act (M : Op (a + s)) : compress (act M) = block M := by
  ext y y'
  rw [compress, of_apply, ketZ, ketZ, inner_ket_act, block_apply]

theorem compress_add (T T' : State (a + s) →L[ℂ] State (a + s)) :
    compress (T + T') = compress T + compress T' := by
  ext y y'
  simp [compress]

theorem compress_sub (T T' : State (a + s) →L[ℂ] State (a + s)) :
    compress (T - T') = compress T - compress T' := by
  ext y y'
  simp [compress]

theorem compress_smul (c : ℂ) (T : State (a + s) →L[ℂ] State (a + s)) :
    compress (c • T) = c • compress T := by
  ext y y'
  simp [compress]

theorem act_symm (T : State (a + s) →L[ℂ] State (a + s)) :
    act ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits (a + s))).symm T) = T :=
  StarAlgEquiv.apply_symm_apply _ T

theorem norm_act {n : ℕ} (M : Op n) : ‖act M‖ = ‖M‖ :=
  Matrix.l2_opNorm_toEuclideanCLM M

theorem norm_compress_le (T : State (a + s) →L[ℂ] State (a + s)) : ‖compress T‖ ≤ ‖T‖ := by
  rw [← act_symm T, compress_act, norm_act]
  exact norm_block_le_norm _

theorem zeroProj_mul_self : zeroProj a s * zeroProj a s = zeroProj a s := by
  rw [zeroProj, Matrix.mul_assoc, ← Matrix.mul_assoc (zeroIn a s)ᴴ, zeroIn_conjTranspose_mul_self,
    Matrix.one_mul]

theorem isProjOp_zeroProj : IsProjOp (zeroProj a s) :=
  ⟨zeroProj_mul_self, by rw [zeroProj, conjTranspose_mul, conjTranspose_conjTranspose]⟩

theorem isStarProjection_Qp : IsStarProjection (Qp a s) :=
  starProj_act isProjOp_zeroProj

theorem zeroProj_mul_zeroIn : zeroProj a s * zeroIn a s = zeroIn a s := by
  rw [zeroProj, Matrix.mul_assoc, zeroIn_conjTranspose_mul_self, Matrix.mul_one]

theorem Qp_ketZ (y : Qubits s) : Qp a s (ketZ y) = ketZ y := by
  ext z
  rw [Qp, ketZ, act_ket]
  show zeroProj a s z (Fin.append 0 y) = ket (Fin.append 0 y) z
  have h := congrFun (congrFun zeroProj_mul_zeroIn z) y
  rw [mul_zeroIn_apply] at h
  rw [h, zeroIn_apply, ket_apply]

theorem compress_Qp (T : State (a + s) →L[ℂ] State (a + s)) :
    compress (Qp a s * T * Qp a s) = compress T := by
  ext y y'
  simp only [compress, of_apply, mul_apply_eq_comp, Qp_ketZ]
  rw [← proj_inner isStarProjection_Qp, Qp_ketZ]

/-- `lift M = (|0⟩^{⊗a} ⊗ I)M(⟨0|^{⊗a} ⊗ I)`. -/
def lift (a : ℕ) (M : Op s) : Op (a + s) :=
  zeroIn a s * M * (zeroIn a s)ᴴ

theorem block_lift (M : Op s) : block (lift a M) = M := by
  rw [block, lift, ← Matrix.mul_assoc, ← Matrix.mul_assoc, zeroIn_conjTranspose_mul_self,
    Matrix.one_mul, Matrix.mul_assoc, zeroIn_conjTranspose_mul_self, Matrix.mul_one]

theorem lift_mul (M N : Op s) : lift a M * lift a N = lift a (M * N) := by
  simp only [lift, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (zeroIn a s)ᴴ, zeroIn_conjTranspose_mul_self, Matrix.one_mul]

theorem lift_pow (M : Op s) : ∀ k : ℕ, 1 ≤ k → lift a M ^ k = lift a (M ^ k)
  | 0, h => absurd h (by norm_num)
  | 1, _ => by rw [pow_one, pow_one]
  | k + 2, _ => by
    rw [pow_succ, lift_pow M (k + 1) (by omega), lift_mul, ← pow_succ]

theorem block_lift_pow (M : Op s) (k : ℕ) : block (lift a M ^ k) = M ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero, block_one]
  · rw [lift_pow M k hk, block_lift]

theorem block_add (X Y : Op (a + s)) : block (X + Y) = block X + block Y := by
  rw [block, block, block, Matrix.mul_add, Matrix.add_mul]

theorem block_smul (c : ℂ) (X : Op (a + s)) : block (c • X) = c • block X := by
  rw [block, block, Matrix.mul_smul, Matrix.smul_mul]

theorem block_sum {ι : Type*} (t : Finset ι) (f : ι → Op (a + s)) :
    block (∑ i ∈ t, f i) = ∑ i ∈ t, block (f i) := by
  rw [block, Matrix.mul_sum, Matrix.sum_mul]
  rfl

/-- **`P(lift M)` compressed is `P(M)`.** -/
theorem block_aeval_lift (M : Op s) (P : ℂ[X]) : block (aeval (lift a M) P) = aeval M P := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, block_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [block_smul, block_lift_pow]

theorem block_mul_zeroProj (X : Op (a + s)) : block (X * zeroProj a s) = block X := by
  simp only [block, Matrix.mul_assoc, zeroProj_mul_zeroIn]

theorem zeroProj_mul_mul (U : Op (a + s)) :
    zeroProj a s * U * zeroProj a s = lift a (block U) := by
  simp only [zeroProj, lift, block, Matrix.mul_assoc]

theorem lift_conjTranspose (M : Op s) : (lift a M)ᴴ = lift a Mᴴ := by
  simp only [lift, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem norm_lift_le (M : Op s) : ‖lift a M‖ ≤ ‖M‖ := by
  calc ‖lift a M‖ ≤ ‖zeroIn a s * M‖ * ‖(zeroIn a s)ᴴ‖ := l2_opNorm_mul _ _
    _ ≤ (‖zeroIn a s‖ * ‖M‖) * 1 :=
        mul_le_mul (l2_opNorm_mul _ _) norm_zeroIn_conjTranspose_le (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (1 * ‖M‖) * 1 := by
        gcongr
        exact norm_zeroIn_le
    _ = ‖M‖ := by ring

theorem lift_mul_zeroProj (M : Op s) : lift a M * zeroProj a s = lift a M := by
  rw [lift, Matrix.mul_assoc, zeroProj, ← Matrix.mul_assoc (zeroIn a s)ᴴ,
    zeroIn_conjTranspose_mul_self, Matrix.one_mul]

theorem zeroProj_mul_lift (M : Op s) : zeroProj a s * lift a M = lift a M := by
  rw [lift, ← Matrix.mul_assoc, ← Matrix.mul_assoc, zeroProj_mul_zeroIn]

theorem act_aeval {n : ℕ} (M : Op n) (P : ℂ[X]) : aeval (act M) P = act (aeval M P) :=
  aeval_algHom_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) M P

/-! ### One part -/

/-- Corollary 18's right side for the unitary `V` and the projectors `Π = Π̃ = |0⟩⟨0|^{⊗a} ⊗ I`,
compressed to the system: `½(⟨0|U_Φ|0⟩ + ⟨0|U_{−Φ}|0⟩)`. -/
def avgBlock (V : State (a + s) →L[ℂ] State (a + s)) {n : ℕ} (Φ : Fin n → ℝ) : Op s :=
  (1 / 2 : ℂ) • (compress (Uphi V (Qp a s) (Qp a s) Φ) +
    compress (Uphi V (Qp a s) (Qp a s) (fun j => -Φ j)))

/-- The polynomial `P_ℜ` with complex coefficients. -/
def cpx (Pc : ℝ[X]) : ℂ[X] :=
  Pc.map (algebraMap ℝ ℂ)

theorem polyFun_cpx (Pc : ℝ[X]) : polyFun (cpx Pc) = realPolyFun Pc := by
  funext x
  rw [polyFun, realPolyFun, cpx, eval_map_algebraMap, show ((x : ℂ)) = algebraMap ℝ ℂ x from rfl,
    aeval_algebraMap_apply_eq_algebraMap_eval]
  rfl

theorem isOddPoly_cpx {Pc : ℝ[X]} (h : IsOddPoly Pc) : IsOddPoly (cpx Pc) := by
  intro k hk
  rw [cpx, coeff_map, h k hk, map_zero]

theorem isEvenPoly_cpx {Pc : ℝ[X]} (h : IsEvenPoly Pc) : IsEvenPoly (cpx Pc) := by
  intro k hk
  rw [cpx, coeff_map, h k hk, map_zero]

/-- **One part, the error.** For an `(α, a, ε)`-block-encoding `U₀` of a Hermitian `A` with `‖A‖ ≤ α`,
and `P_ℜ = ℜ[Q]` of parity `n` with `Q` achieved by `Φ ∈ ℝⁿ`: the compressed right side of (33) is
within `4m√(ε/α)` of `P_ℜ(A/α)`, with `m = n`, or `m = 0` if `P_ℜ` is constant. -/
theorem branch {α ε : ℝ} {A : Op s} {U₀ : Op (a + s)} (hBE : IsBlockEncoding α a ε A U₀)
    (hH : A.IsHermitian) (hAα : ‖A‖ ≤ α) {n : ℕ} {Pc : ℝ[X]} {Qc : ℂ[X]} {Φ : Fin n → ℝ}
    (hre : IsRePart Pc Qc) (hA : Achieves Φ Qc) (hpar : HasParity Pc n) :
    ‖avgBlock (act U₀) Φ - aeval ((α : ℂ)⁻¹ • A) Pc‖ ≤
      4 * (if Pc.natDegree = 0 then 0 else (n : ℝ)) * √(ε / α) := by
  obtain ⟨hU, hα, hε, hn⟩ := hBE
  set Q := Qp a s with hQdef
  have hQ : IsStarProjection Q := isStarProjection_Qp
  set M : Op s := ((α : ℂ)⁻¹ • A) with hM
  -- the two operators on `E`
  set B := Q * act U₀ * Q with hB
  set AE := act (lift a M) with hAE
  have hBlift : B = act (lift a (block U₀)) := by
    rw [hB, hQdef, Qp, ← act_mul, ← act_mul, zeroProj_mul_mul]
  have hBQ : B * Q = B := by
    rw [hBlift, hQdef, Qp, ← act_mul, lift_mul_zeroProj]
  have hQB : Q * B = B := by
    rw [hBlift, hQdef, Qp, ← act_mul, zeroProj_mul_lift]
  have hAQ : AE * Q = AE := by
    rw [hAE, hQdef, Qp, ← act_mul, lift_mul_zeroProj]
  have hQA : Q * AE = AE := by
    rw [hAE, hQdef, Qp, ← act_mul, zeroProj_mul_lift]
  have hUE : act U₀ ∈ unitary (State (a + s) →L[ℂ] State (a + s)) := unitary_act hU
  obtain ⟨d, dt, ς, ψ, ψt, hS⟩ := exists_svd Q Q B hQ hQ hBQ hQB
  obtain ⟨d', dt', ς', ψ', ψt', hS'⟩ := exists_svd Q Q AE hQ hQ hAQ hQA
  -- the norms
  have hMα : ‖M‖ ≤ 1 := by
    rw [hM, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
    rw [inv_mul_le_iff₀ hα, mul_one]
    exact hAα
  have hAE1 : ‖AE‖ ≤ 1 := by
    rw [hAE, norm_act]
    exact (norm_lift_le M).trans hMα
  have hB1 : ‖B‖ ≤ 1 := by
    rw [hBlift, norm_act]
    exact (norm_lift_le _).trans (norm_block_le_one hU)
  have hdiff : ‖B - AE‖ ≤ ε / α := by
    rw [hBlift, hAE, ← act_sub', norm_act, lift, lift, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine (norm_lift_le (block U₀ - M)).trans ?_
    have : block U₀ - M = -((α : ℂ)⁻¹ • (A - (α : ℂ) • block U₀)) := by
      rw [hM, smul_sub, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hα.ne'), one_smul]
      abel
    rw [this, norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le,
      inv_mul_le_iff₀ hα, mul_div_cancel₀ _ hα.ne']
    exact hn
  have hsqrt : √‖B - AE‖ ≤ √(ε / α) := Real.sqrt_le_sqrt hdiff
  -- the left side is `P_ℜ^{(SV)}(B)` compressed (Corollary 18)
  have hcor := corollary18_of_achieves hre hA hUE hQ hQ hS
  have havg : ∀ T : State (a + s) →L[ℂ] State (a + s),
      (T : State (a + s) →ₗ[ℂ] State (a + s)) = averaged (act U₀) Q Q Q Φ →
      avgBlock (act U₀) Φ = compress T := by
    intro T hT
    have hT' : T = (1 / 2 : ℂ) • (Q * Uphi (act U₀) Q Q Φ * Q +
        Q * Uphi (act U₀) Q Q (fun j => -Φ j) * Q) := by
      ext1 w
      have := congrArg (fun L : State (a + s) →ₗ[ℂ] State (a + s) => L w) hT
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this, averaged_apply]
      rfl
    rw [hT', compress_smul, compress_add, compress_Qp, compress_Qp]
    rfl
  -- the right side is `P_ℜ^{(SV)}(A_E)` compressed (`SVFunction`)
  have hsvf := svFunction (State (a + s)) Q Q AE hQ hQ ?_ d' dt' ς' ψ' ψt' hS' (cpx Pc)
  swap
  · rw [hAE, IsSelfAdjoint, star_act, lift_conjTranspose, hM, conjTranspose_smul, hH.eq, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
  have hrhs : aeval M Pc = aeval M (cpx Pc) := (aeval_map_algebraMap ℂ M Pc).symm
  have hcompA : compress (aeval AE (cpx Pc)) = aeval M Pc := by
    rw [hAE, act_aeval, compress_act, block_aeval_lift, hrhs]
  have hcompAQ : compress (aeval AE (cpx Pc) * Q) = aeval M Pc := by
    rw [hAE, act_aeval, hQdef, Qp, ← act_mul, compress_act, block_mul_zeroProj, block_aeval_lift,
      hrhs]
  have hrob := realPart_robust hre hA hQ hQ hB1 hAE1 hS hS'
  have hconst := fun h0 : Pc.natDegree = 0 => realPart_const hpar h0 hQ hS hS'
  rcases Nat.even_or_odd n with hev | hod
  · have hP : IsEvenPoly Pc := by
      rcases hpar with ⟨_, he⟩ | ⟨ho, _⟩
      · exact he
      · exact absurd (by exact_mod_cast ho) (Nat.not_odd_iff_even.mpr hev)
    have hL := havg _ (hcor.2 hev)
    have hR : aeval M Pc = compress (svEven (realPolyFun Pc) d' ς' ψ') := by
      rw [← polyFun_cpx, (hsvf.2 (isEvenPoly_cpx hP)), hcompAQ]
    rw [hL, hR, ← compress_sub]
    refine (norm_compress_le _).trans ?_
    split_ifs with h0
    · rw [(hconst h0).2 hev, sub_self, norm_zero]
      simp
    · calc _ ≤ 4 * (n : ℝ) * √‖B - AE‖ := hrob.2 hev
        _ ≤ 4 * (n : ℝ) * √(ε / α) := by gcongr
  · have hP : IsOddPoly Pc := by
      rcases hpar with ⟨he, _⟩ | ⟨_, ho⟩
      · exact absurd (by exact_mod_cast he) (Nat.not_even_iff_odd.mpr hod)
      · exact ho
    have hL := havg _ (hcor.1 hod)
    have hR : aeval M Pc = compress (svOdd (realPolyFun Pc) d' dt' ς' ψ' ψt') := by
      rw [← polyFun_cpx, (hsvf.1 (isOddPoly_cpx hP)), hcompA]
    rw [hL, hR, ← compress_sub]
    refine (norm_compress_le _).trans ?_
    split_ifs with h0
    · rw [(hconst h0).1 hod, sub_self, norm_zero]
      simp
    · calc _ ≤ 4 * (n : ℝ) * √‖B - AE‖ := hrob.1 hod
        _ ≤ 4 * (n : ℝ) * √(ε / α) := by gcongr

end

end QCertBench.QEVT
