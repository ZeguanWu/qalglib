import QAlgLib.CTADAPTIVE.Basic

/-!
# CTADAPTIVE: the product form (60) of a Clifford circuit with Pauli postselection

`opOf 𝒞` is the product of the steps of `𝒞` without the normalizations: a Clifford unitary `C`, or
`I + P` for a postselection.
* A run is a multiple of `opOf 𝒞` applied to the input (`run_eq_smul`), which gives (60) once the
  steps are grouped as `C_{m+1} M_m C_m ⋯ M_1 C_1` (`exists_altProd`).
* If `opOf 𝒞` does not send the unit input to zero, the run is the normalized vector (`run_eq`).
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT
open QAlgLib.PAULI (UOp cliffordGroup)

noncomputable section

variable {n t a N m : ℕ}

/-- The operator of a step, without the normalization of a postselection. -/
def PostStep.op : PostStep N → Op N
  | .cliff C => ((C : UOp N) : Op N)
  | .post P => 1 + P.op

/-- The product of the steps of `𝒞`, first step first in time. -/
def opOf : PostCircuit N → Op N
  | [] => 1
  | s :: 𝒞 => opOf 𝒞 * s.op

lemma opOf_append (𝒞 𝒟 : PostCircuit N) : opOf (𝒞 ++ 𝒟) = opOf 𝒟 * opOf 𝒞 := by
  induction 𝒞 with
  | nil => rw [List.nil_append, opOf, Matrix.mul_one]
  | cons s 𝒞 ih => rw [List.cons_append, opOf, ih, opOf, Matrix.mul_assoc]

/-! ### A run is proportional to the product -/

lemma PostStep.run_eq_smul (s : PostStep N) (φ : State N) : ∃ c : ℂ, s.run φ = c • act s.op φ := by
  cases s with
  | cliff C => exact ⟨1, (one_smul ℂ _).symm⟩
  | post P => exact ⟨_, rfl⟩

lemma run_eq_smul (𝒞 : PostCircuit N) : ∀ φ : State N, ∃ c : ℂ, 𝒞.run φ = c • act (opOf 𝒞) φ := by
  induction 𝒞 with
  | nil =>
    intro φ
    refine ⟨1, ?_⟩
    rw [opOf, act_one, one_smul]
    rfl
  | cons s 𝒞 ih =>
    intro φ
    obtain ⟨c, hc⟩ := s.run_eq_smul φ
    obtain ⟨c', hc'⟩ := ih (s.run φ)
    refine ⟨c' * c, ?_⟩
    rw [opOf, AA.act_mul_apply, mul_smul, ← map_smul (act (opOf 𝒞)), ← hc]
    exact hc'

/-! ### Grouping the steps -/

/-- A Clifford unitary after the product goes into its last factor. -/
lemma mul_altProd (U : Op N) : ∀ (m : ℕ) (C : Fin (m + 1) → Op N) (M : Fin m → Op N),
    altProd m (Function.update C (Fin.last m) (U * C (Fin.last m))) M = U * altProd m C M
  | 0, C, M => by
    rw [altProd, altProd, show (0 : Fin 1) = Fin.last 0 from rfl, Function.update_self]
  | m + 1, C, M => by
    rw [altProd, altProd, Function.update_self, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 3
    congr 1
    funext j
    rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]

/-- **(60)**: the steps of `𝒞` grouped into `C_{m+1} M_m C_m ⋯ M_1 C_1`. -/
lemma exists_altProd (𝒞 : PostCircuit N) : ∀ m, 𝒞.numPost = m →
    ∃ (C : Fin (m + 1) → cliffordGroup N) (P : Fin m → HermPauli N),
      altProd m (fun j => ((C j : UOp N) : Op N)) (fun j => 1 + (P j).op) = opOf 𝒞 := by
  induction 𝒞 using List.reverseRecOn with
  | nil =>
    rintro m rfl
    exact ⟨fun _ => 1, fun j => j.elim0, rfl⟩
  | append_singleton 𝒞 s ih =>
    intro m hm
    rw [PostCircuit.numPost, List.countP_append] at hm
    cases s with
    | cliff U =>
      obtain ⟨C, P, h⟩ := ih m hm
      refine ⟨Function.update C (Fin.last m) (U * C (Fin.last m)), P, ?_⟩
      rw [opOf_append, ← h]
      change _ = 1 * ((U : UOp N) : Op N) * _
      rw [Matrix.one_mul, ← mul_altProd]
      congr 1
      funext j
      by_cases hj : j = Fin.last m
      · rw [hj, Function.update_self, Function.update_self]
        rfl
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    | post Q =>
      obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨List.countP PostStep.isPost 𝒞, hm.symm⟩
      obtain ⟨C, P, h⟩ := ih m (Nat.succ_injective hm)
      refine ⟨Fin.snoc C 1, Fin.snoc P Q, ?_⟩
      rw [opOf_append, ← h, altProd]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rfl

/-- **Claim `Eq60`**. -/
theorem eq60 : Eq60 := fun n t a m 𝒞 hm => by
  obtain ⟨C, P, h⟩ := exists_altProd 𝒞 m hm
  refine ⟨C, P, fun φin φout _ _ hio => ?_⟩
  obtain ⟨c, hc⟩ := run_eq_smul 𝒞 (tensor (tensor φin (magic t)) (ket 0))
  exact ⟨c, by rw [h, ← hc]; exact hio.symm⟩

/-! ### The normalized run -/

/-- The unit vector along `φ`; `0` if `φ = 0`. -/
def unitOf (φ : State N) : State N :=
  ((‖φ‖ : ℂ))⁻¹ • φ

lemma norm_unitOf {φ : State N} (h : φ ≠ 0) : ‖unitOf φ‖ = 1 := by
  rw [unitOf, norm_smul, norm_inv, Complex.norm_real, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- A positive factor does not change the unit vector. -/
lemma unitOf_smul {c : ℝ} (hc : 0 < c) (φ : State N) : unitOf ((c : ℂ) • φ) = unitOf φ := by
  rw [unitOf, unitOf, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  push_cast
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_mul]

lemma PostStep.run_eq (s : PostStep N) {φ : State N} (hφ : ‖φ‖ = 1) :
    s.run φ = unitOf (act s.op φ) := by
  cases s with
  | cliff C =>
    change act ((C : UOp N) : Op N) φ = unitOf (act ((C : UOp N) : Op N) φ)
    rw [unitOf, AA.norm_act_unitary (C : UOp N).2, hφ, Complex.ofReal_one, inv_one, one_smul]
  | post P => rfl

/-- If the product of the steps does not send the unit input to zero, the run is the normalized
vector. -/
lemma run_eq (𝒞 : PostCircuit N) : ∀ φ : State N, ‖φ‖ = 1 → act (opOf 𝒞) φ ≠ 0 →
    𝒞.run φ = unitOf (act (opOf 𝒞) φ) := by
  induction 𝒞 with
  | nil =>
    intro φ hφ _
    change φ = unitOf (act 1 φ)
    rw [act_one, unitOf]
    change φ = ((‖φ‖ : ℂ))⁻¹ • φ
    rw [hφ, Complex.ofReal_one, inv_one, one_smul]
  | cons s 𝒞 ih =>
    intro φ hφ h0
    rw [opOf, AA.act_mul_apply] at h0 ⊢
    have h1 : act s.op φ ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have hpos : 0 < ‖act s.op φ‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h1)
    have h2 : act (opOf 𝒞) (s.run φ) = ((‖act s.op φ‖⁻¹ : ℝ) : ℂ) • act (opOf 𝒞) (act s.op φ) := by
      rw [s.run_eq hφ, unitOf, map_smul, Complex.ofReal_inv]
    change PostCircuit.run 𝒞 (s.run φ) = _
    rw [ih (s.run φ) (by rw [s.run_eq hφ, norm_unitOf h1]) (by
      rw [h2]
      exact smul_ne_zero (by exact_mod_cast hpos.ne') h0), h2, unitOf_smul hpos]

end

end QAlgLib.CTADAPTIVE
