import QCertBench.GRAPHBASIS.Statement
import QCertBench.VREG.Main

/-!
# GRAPHBASIS: `σ_z` and the correlation operators (proof of `ZCommutation`)

HDERVB06 p. 16: "`σ_z^b` commutes with all correlation operators `K_a` for `a ≠ b` and
anti-commutes with `K_b`." Here `K_a` and `σ_z^W` are both VREG site products (`vPauli`,
`onSet`), so the products `K_a σ_z^W` and `σ_z^W K_a` are site products of `2 × 2` matrices that
agree on every vertex except `a`, where `σ_x σ_z = -σ_z σ_x` gives the sign `(-1)^{W_a}`.

Also: `K_a` and `σ_z^W` are Hermitian and square to `1`, and `vact` of a Hermitian operator is
symmetric for the inner product.
-/

namespace QCertBench.GRAPHBASIS

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
open scoped InnerProductSpace

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Site products -/

omit [DecidableEq V] in
/-- A scalar on each factor comes out of a site product as their product. -/
lemma siteProd_smul_factor (c : V → ℂ) (B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    siteProd (fun a => c a • B a) = (∏ a, c a) • siteProd B := by
  ext x y
  simp only [siteProd_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma pauliX_mul_pauliZ : pauliXMat * pauliZMat = (-1 : ℂ) • (pauliZMat * pauliXMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

omit [Fintype V] in
/-- On one vertex `b`: the factor of `K_a` times the factor of `σ_z^W` is the reverse product
times `-1` if `b = a ∈ W`, and times `1` otherwise. -/
lemma corrFactor_mul (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (a b : V) :
    pauliMat (corrLabel G a b) * (if b ∈ W then pauliZMat else 1) =
      (if b = a ∧ b ∈ W then (-1 : ℂ) else 1) •
        ((if b ∈ W then pauliZMat else 1) * pauliMat (corrLabel G a b)) := by
  by_cases hW : b ∈ W
  · simp only [hW, ite_true, and_true]
    by_cases hb : b = a
    · simp only [corrLabel, hb, ite_true, pauliMat_one]
      exact pauliX_mul_pauliZ
    · simp only [hb, ite_false, one_smul, corrLabel]
      by_cases hab : G.Adj a b
      · simp only [hab, ite_true, pauliMat_three]
      · simp only [hab, ite_false, pauliMat_zero, one_mul, mul_one]
  · simp only [hW, ite_false, and_false, one_smul, mul_one, one_mul]

omit [Fintype V] in
lemma wSign_eq_ite (W : Finset V) (a : V) : wSign W a = if a ∈ W then -1 else 1 := by
  by_cases h : a ∈ W <;> simp [wSign, h]

/-- **`K_a σ_z^W = (-1)^{W_a} σ_z^W K_a`** (used in HDERVB06 Eq. (31)). -/
lemma corrOp_mul_onSet (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (a : V) :
    corrOp G a * onSet W pauliZMat = wSign W a • (onSet W pauliZMat * corrOp G a) := by
  rw [corrOp, vPauli, onSet, siteProd_mul, siteProd_mul]
  rw [siteProd_congr fun b => corrFactor_mul G W a b, siteProd_smul_factor]
  congr 1
  rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ a) h),
    wSign_eq_ite]
  by_cases h : a ∈ W <;> simp [h]

/-- `σ_z^b` commutes with `K_a` for `a ≠ b`. -/
lemma onSite_Z_commute (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (h : a ≠ b) :
    onSite b pauliZMat * corrOp G a = corrOp G a * onSite b pauliZMat := by
  rw [← onSet_singleton, corrOp_mul_onSet]
  simp [wSign_eq_ite, h]

/-- `σ_z^b` anticommutes with `K_b`. -/
lemma onSite_Z_anticommute (G : SimpleGraph V) [DecidableRel G.Adj] (b : V) :
    onSite b pauliZMat * corrOp G b = -(corrOp G b * onSite b pauliZMat) := by
  rw [← onSet_singleton, corrOp_mul_onSet]
  simp [wSign_eq_ite]

/-- **`ZCommutation`** (HDERVB06 p. 16). -/
theorem zCommutation : ZCommutation.{u} := by
  intro V _ _ G _
  exact ⟨fun a b h => onSite_Z_commute G h, onSite_Z_anticommute G, corrOp_mul_onSet G⟩

/-! ## Hermitian involutions -/

lemma vPauli_conjTranspose (s : V → Fin 4) : (vPauli s)ᴴ = vPauli s := by
  rw [vPauli, siteProd_conjTranspose]
  exact siteProd_congr fun a => pauliMat_conjTranspose (s a)

lemma vPauli_mul_self (s : V → Fin 4) : vPauli s * vPauli s = 1 := by
  rw [vPauli, siteProd_mul, siteProd_congr fun a => pauliMat_mul_self (s a)]
  exact siteProd_one

lemma corrOp_conjTranspose (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    (corrOp G a)ᴴ = corrOp G a :=
  vPauli_conjTranspose _

lemma corrOp_mul_self (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    corrOp G a * corrOp G a = 1 :=
  vPauli_mul_self _

lemma pauliZMat_conjTranspose' : pauliZMatᴴ = pauliZMat := by
  have h := pauliMat_conjTranspose 3
  rwa [pauliMat_three] at h

lemma pauliZMat_mul_self' : pauliZMat * pauliZMat = 1 := by
  have h := pauliMat_mul_self 3
  rwa [pauliMat_three] at h

lemma onSet_Z_conjTranspose (W : Finset V) : (onSet W pauliZMat)ᴴ = onSet W pauliZMat := by
  rw [onSet, siteProd_conjTranspose]
  refine siteProd_congr fun a => ?_
  by_cases h : a ∈ W
  · simp only [h, ite_true, pauliZMat_conjTranspose']
  · simp only [h, ite_false, conjTranspose_one]

lemma onSet_Z_mul_self (W : Finset V) : onSet W pauliZMat * onSet W pauliZMat = 1 := by
  rw [onSet_mul_onSet pauliZMat_mul_self', symmDiff_self, Finset.bot_eq_empty, onSet_empty]

/-! ## Inner products -/

/-- `vact` of a Hermitian operator is symmetric: `⟨Uφ, ψ⟩ = ⟨φ, Uψ⟩`. -/
lemma inner_vact_of_hermitian {U : VOp V} (hU : Uᴴ = U) (φ ψ : VState V) :
    ⟪vact U φ, ψ⟫_ℂ = ⟪φ, vact U ψ⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (vact U) = vact U := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_vact, hU]
  rw [← ContinuousLinearMap.adjoint_inner_right, h]

/-- `σ_z^W` preserves inner products. -/
lemma inner_onSet_Z (W : Finset V) (φ ψ : VState V) :
    ⟪vact (onSet W pauliZMat) φ, vact (onSet W pauliZMat) ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [inner_vact_of_hermitian (onSet_Z_conjTranspose W), ← vact_mul_apply, onSet_Z_mul_self,
    vact_one_apply]

end

end QCertBench.GRAPHBASIS
