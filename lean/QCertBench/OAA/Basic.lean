import QCertBench.OAA.Bridge
import QCertBench.BLOCKENC.Sanity

/-!
# OAA: the proof of BCCKS Lemma 3.6

The source's route (arXiv:1312.1414v2, proof of Lemma 3.6, PDF pp. 10–11):
* `eq17_existsUnique`, `eq17_facts`: Eqs. (16)–(19), from Lemma 3.7 (item `OAA2D`);
* `eq20`, `eq21`: the two calculations of `S`;
* `rotation`: "`S` acts as a rotation by `2θ` in the subspace `span{|Φ⟩, |Φ^⊥⟩}`";
* `act_zpow_planeVec`: "and the result follows", for every integer power, since `S` is unitary.
-/

namespace QCertBench.OAA

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QUBITIZATION
open scoped InnerProductSpace

noncomputable section

variable {μ n : ℕ}

/-! ## `R` -/

lemma act_reflR (φ : State (μ + n)) :
    act (reflR μ n) φ = (2 : ℂ) • act (zeroProj μ n) φ - φ := by
  have h : reflR μ n = (2 : ℂ) • zeroProj μ n + (-1 : ℂ) • (1 : Op (μ + n)) := by
    rw [reflR, neg_one_smul, sub_eq_add_neg]
  rw [h, act_add, act_smul, act_smul, act_one]
  simp [sub_eq_add_neg]

/-- `R|0^μ⟩|w⟩ = |0^μ⟩|w⟩`. -/
lemma act_reflR_tensor (w : State n) :
    act (reflR μ n) (tensor (ket 0) w) = tensor (ket 0) w := by
  rw [act_reflR, OAA2D.act_zeroProj, OAA2D.down_tensor, two_smul, add_sub_cancel_right]

/-- `R|χ⟩ = −|χ⟩` when `Π|χ⟩ = 0`. -/
lemma act_reflR_of_zeroProj {χ : State (μ + n)} (h : act (zeroProj μ n) χ = 0) :
    act (reflR μ n) χ = -χ := by
  rw [act_reflR, h, smul_zero, zero_sub]

lemma reflR_conjTranspose : (reflR μ n)ᴴ = reflR μ n := by
  rw [reflR, conjTranspose_sub, conjTranspose_smul, zeroProj_isProjector.2, conjTranspose_one]
  simp

lemma reflR_mul_self : reflR μ n * reflR μ n = 1 := by
  simp only [reflR, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    zeroProj_isProjector.1, mul_one, one_mul]
  module

lemma reflR_mem : reflR μ n ∈ unitaryGroup (Qubits (μ + n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reflR_conjTranspose, reflR_mul_self]

/-! ## `S` -/

lemma conjTranspose_mem {m : ℕ} {U : Op m} (hU : U ∈ unitaryGroup (Qubits m) ℂ) :
    Uᴴ ∈ unitaryGroup (Qubits m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose,
    ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.1 hU

/-- `S` is unitary. -/
lemma iterS_mem {U : Op (μ + n)} (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) :
    iterS U ∈ unitaryGroup (Qubits (μ + n)) ℂ := by
  have hA : U * reflR μ n * Uᴴ * reflR μ n ∈ unitaryGroup (Qubits (μ + n)) ℂ :=
    mul_mem (mul_mem (mul_mem hU reflR_mem) (conjTranspose_mem hU)) reflR_mem
  rw [mem_unitaryGroup_iff, iterS, star_eq_conjTranspose, conjTranspose_neg, neg_mul_neg,
    ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.1 hA

lemma iterS_adjoint_mul {U : Op (μ + n)} (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) :
    (iterS U)ᴴ * iterS U = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.1 (iterS_mem hU)

/-- `S|χ⟩ = −URU†R|χ⟩`, applied one factor at a time. -/
lemma act_iterS (U : Op (μ + n)) (χ : State (μ + n)) :
    act (iterS U) χ = -act U (act (reflR μ n) (act Uᴴ (act (reflR μ n) χ))) := by
  have h : iterS U = (-1 : ℂ) • (U * reflR μ n * Uᴴ * reflR μ n) := by
    rw [iterS, neg_one_smul]
  rw [h, act_smul, _root_.smul_apply, neg_one_smul, AA.act_mul_apply,
    AA.act_mul_apply, AA.act_mul_apply]

/-! ## Eqs. (17)–(19) -/

section Pair

variable {U : Op (μ + n)} {V : Op n} {θ : ℝ} {ψ : State n} {Φ Ψ : State (μ + n)}

/-- (17) has exactly one solution. -/
lemma eq17_existsUnique (hS : Setup U V θ) :
    ∃! Ψ : State (μ + n), act U Ψ =
      ((Real.cos θ : ℝ) : ℂ) • tensor (ket 0) (act V ψ) - ((Real.sin θ : ℝ) : ℂ) • Φ := by
  obtain ⟨hU, _, h0, h1, _⟩ := id hS
  obtain ⟨Ψ, hΨ, huniq⟩ :=
    OAA2D.existsUnique_complement (V := V) (p := Real.sin θ ^ 2) (ψ := ψ) (Φ := Φ) hU
  exact ⟨Ψ, (isComplement_iff h0 h1).1 hΨ, fun Ψ' h' => huniq Ψ' ((isComplement_iff h0 h1).2 h')⟩

/-- The solution of (17) is a state with `Π|Ψ^⊥⟩ = 0`, orthogonal to `|Ψ⟩`, with (18) and (19). -/
lemma eq17_facts (hS : Setup U V θ) (hψ : ‖ψ‖ = 1) (h : IsSplit U V θ ψ Φ)
    (hΨ : act U Ψ =
      ((Real.cos θ : ℝ) : ℂ) • tensor (ket 0) (act V ψ) - ((Real.sin θ : ℝ) : ℂ) • Φ) :
    ‖Ψ‖ = 1 ∧ act (zeroProj μ n) Ψ = 0 ∧ ⟪tensor (ket 0) ψ, Ψ⟫_ℂ = 0 ∧
      act Uᴴ (tensor (ket 0) (act V ψ)) =
        ((Real.sin θ : ℝ) : ℂ) • tensor (ket 0) ψ + ((Real.cos θ : ℝ) : ℂ) • Ψ ∧
      act Uᴴ Φ =
        ((Real.cos θ : ℝ) : ℂ) • tensor (ket 0) ψ - ((Real.sin θ : ℝ) : ℂ) • Ψ := by
  obtain ⟨hU, hV, h0, h1, _⟩ := id hS
  have hS' := (setup_iff h0 h1).1 hS
  have h' := (isSplit_iff h0 h1).1 h
  have hΨ' := (isComplement_iff h0 h1).2 hΨ
  have hp := sq_sin_pos h0 h1
  have hp1 := sq_sin_lt_one h0 h1
  refine ⟨OAA2D.norm_complement hU hV hp hp1 hψ h' hΨ', OAA2D.zeroProj_complement hS' h' hΨ',
    OAA2D.inner_complement hU hV hψ h' hΨ', ?_, ?_⟩
  · have := OAA2D.act_adjoint_good hU hp hp1 h' hΨ'
    rwa [sqrt_p h0 h1, sqrt_one_sub_p h0 h1] at this
  · have := OAA2D.act_adjoint_perp hU hp hp1 h' hΨ'
    rwa [sqrt_p h0 h1, sqrt_one_sub_p h0 h1] at this

/-! ## Eqs. (20)–(21) -/

/-- The double-angle formulas in the form the source's last lines use. -/
lemma cos_two_mul_eq (θ : ℝ) : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq θ]

/-- **Eq. (20).** -/
theorem eq20 (hS : Setup U V θ) (hψ : ‖ψ‖ = 1) (h : IsSplit U V θ ψ Φ) :
    act (iterS U) (tensor (ket 0) (act V ψ)) =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • tensor (ket 0) (act V ψ) -
        ((Real.sin (2 * θ) : ℝ) : ℂ) • Φ := by
  obtain ⟨Ψ, hΨ, _⟩ := eq17_existsUnique (ψ := ψ) (Φ := Φ) hS
  obtain ⟨_, hP, _, h18, _⟩ := eq17_facts hS hψ h hΨ
  rw [act_iterS, act_reflR_tensor, h18, map_add, map_smul, map_smul, act_reflR_tensor,
    act_reflR_of_zeroProj hP, map_add, map_smul, map_smul, h.2.2, map_neg, hΨ, cos_two_mul_eq,
    Real.sin_two_mul]
  push_cast
  module

/-- **Eq. (21).** -/
theorem eq21 (hS : Setup U V θ) (hψ : ‖ψ‖ = 1) (h : IsSplit U V θ ψ Φ) :
    act (iterS U) Φ =
      ((Real.sin (2 * θ) : ℝ) : ℂ) • tensor (ket 0) (act V ψ) +
        ((Real.cos (2 * θ) : ℝ) : ℂ) • Φ := by
  obtain ⟨Ψ, hΨ, _⟩ := eq17_existsUnique (ψ := ψ) (Φ := Φ) hS
  obtain ⟨_, hP, _, _, h19⟩ := eq17_facts hS hψ h hΨ
  rw [act_iterS, act_reflR_of_zeroProj h.2.1, map_neg, h19, map_neg, map_sub, map_smul, map_smul,
    act_reflR_tensor, act_reflR_of_zeroProj hP, map_neg, map_sub, map_smul, map_smul, h.2.2,
    map_neg, hΨ, cos_two_mul_eq, Real.sin_two_mul]
  push_cast
  module

/-- The vector at angle `φ` from `b` in `span{g, b}`. -/
def planeVec {m : ℕ} (g b : State m) (φ : ℝ) : State m :=
  ((Real.sin φ : ℝ) : ℂ) • g + ((Real.cos φ : ℝ) : ℂ) • b

/-- **"`S` acts as a rotation by `2θ` in the subspace `span{|Φ⟩, |Φ^⊥⟩}`."** -/
theorem rotation (hS : Setup U V θ) (hψ : ‖ψ‖ = 1) (h : IsSplit U V θ ψ Φ) (φ : ℝ) :
    act (iterS U) (planeVec (tensor (ket 0) (act V ψ)) Φ φ) =
      planeVec (tensor (ket 0) (act V ψ)) Φ (φ + 2 * θ) := by
  rw [planeVec, planeVec, map_add, map_smul, map_smul, eq20 hS hψ h, eq21 hS hψ h, Real.sin_add,
    Real.cos_add]
  push_cast
  module

end Pair

/-! ## Every integer power -/

/-- **"… and the result follows."** A unitary `S` that rotates the plane by `2θ` rotates it by
`2ℓθ` under `S^ℓ`, for every integer `ℓ`: forward by the rotation, backward because
`S(angle φ − 2θ) = angle φ` gives `S⁻¹(angle φ) = angle φ − 2θ`. -/
theorem act_zpow_planeVec {m : ℕ} {S : Op m} (hS : Sᴴ * S = 1) {g b : State m} {θ : ℝ}
    (hrot : ∀ φ : ℝ, act S (planeVec g b φ) = planeVec g b (φ + 2 * θ)) (ℓ : ℤ) :
    ∀ φ : ℝ, act (S ^ ℓ) (planeVec g b φ) = planeVec g b (φ + 2 * ℓ * θ) := by
  have hdet : IsUnit S.det := isUnit_det_of_left_inverse hS
  have hinv : S⁻¹ * S = 1 := nonsing_inv_mul S hdet
  have hback : ∀ φ : ℝ, act S⁻¹ (planeVec g b φ) = planeVec g b (φ - 2 * θ) := fun φ => by
    have h := hrot (φ - 2 * θ)
    rw [sub_add_cancel] at h
    rw [← h, ← AA.act_mul_apply, hinv, act_one]
    rfl
  induction ℓ using Int.induction_on with
  | zero =>
    intro φ
    rw [zpow_zero, act_one]
    simp
  | succ i ih =>
    intro φ
    rw [Matrix.zpow_add_one hdet, AA.act_mul_apply, hrot, ih]
    congr 1
    push_cast
    ring
  | pred i ih =>
    intro φ
    rw [Matrix.zpow_sub_one hdet, AA.act_mul_apply, hback, ih]
    congr 1
    push_cast
    ring

end

end QCertBench.OAA
