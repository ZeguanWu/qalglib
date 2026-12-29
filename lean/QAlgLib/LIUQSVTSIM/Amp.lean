import QAlgLib.LIUQSVTSIM.Base
import QAlgLib.LIUQSVTSIM.Oblivious
import QAlgLib.LIUQSVTSIM.Output
import QAlgLib.EXACTAMP.Rotations

/-!
# LIUQSVTSIM: amplification on the circuit's register (GSLW Theorem 58, second part)

`K = Jd (sysW a n)` adds `c`, `b` and the `a` ancillas in `|0⟩`, and `Π = KK†`.
* `reflOp φ = e^{iφ(2Π−I)}` acts on `c`, `b` and the ancillas only (`act_reflOp`).
* `norm_amp_block_le`: if the block `K†BK` is within `ε` of `V/2`, then the block of
  `B R B† R B`, `R = reflOp (π/2)`, is within `6ε` of `V` (Theorem 28 with three steps). It is the case
  `K = Jd (sysW a n)` of `norm_block_three_le`, which holds for any isometry `K`.
* `norm_amp_output_le`: its full-output error is then at most `√(12ε)`.
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix QAlgLib.CIRCUIT QAlgLib.QSVT QAlgLib.QEVT
open QAlgLib.EXACTAMP (ancRot)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a n : ℕ}

/-! ### The projector and its phase operator -/

/-- `Π = |0⟩⟨0|` on `c`, `b` and the ancillas. -/
def regProj (a n : ℕ) : Op (1 + (1 + (a + n))) :=
  Jd (sysW a n) * (Jd (sysW a n))ᴴ

/-- The wires `c`, `b` and the ancillas: the first `a + 2`. -/
def ancW (a n : ℕ) : Fin (a + 2) ↪ Fin (1 + (1 + (a + n))) :=
  Fin.castLEEmb (by omega)

/-- `e^{iφ(2Π−I)}`, on the wires `c`, `b` and the ancillas. -/
def reflOp (a n : ℕ) (φ : ℝ) : Op (1 + (1 + (a + n))) :=
  embed (ancW a n) (ancRot (a + 2) φ)

theorem regProj_mul_self : regProj a n * regProj a n = regProj a n := by
  rw [regProj, Matrix.mul_assoc, ← Matrix.mul_assoc (Jd (sysW a n))ᴴ, Jd_conjTranspose_mul_self,
    Matrix.one_mul]

theorem isProjOp_regProj : IsProjOp (regProj a n) :=
  ⟨regProj_mul_self, by rw [regProj, conjTranspose_mul, conjTranspose_conjTranspose]⟩

theorem agree_sysW_iff (z : Qubits (1 + (1 + (a + n)))) :
    Agree (sysW a n) z 0 ↔ z ∘ ancW a n = 0 := by
  have hv : ∀ i : Fin n, ((sysW a n i : Fin _) : ℕ) = 1 + (1 + (a + i)) := fun i => rfl
  constructor
  · intro h
    funext i
    refine h (ancW a n i) fun j hj => ?_
    have h1 := congrArg Fin.val hj
    rw [hv] at h1
    have h2 : ((ancW a n i : Fin _) : ℕ) = i := rfl
    have := i.isLt
    omega
  · intro h j hj
    have hlt : (j : ℕ) < a + 2 := by
      by_contra hge
      have := j.isLt
      exact hj ⟨j - (a + 2), by omega⟩ (Fin.ext (by rw [hv]; simp only; omega))
    have h1 := congrFun h ⟨j, hlt⟩
    exact h1

theorem regProj_apply (z z' : Qubits (1 + (1 + (a + n)))) :
    regProj a n z z' = if z = z' ∧ z ∘ ancW a n = 0 then 1 else 0 := by
  rw [regProj, Jd_mul_conjTranspose_apply]
  simp only [agree_sysW_iff]

theorem reflOp_eq (φ : ℝ) : reflOp a n φ =
    Complex.exp ((φ : ℂ) * Complex.I) • regProj a n +
      Complex.exp (-((φ : ℂ) * Complex.I)) • (1 - regProj a n) := by
  ext z z'
  rw [reflOp, embed_apply, ancRot, diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.sub_apply, regProj_apply, one_apply]
  by_cases h : z = z'
  · subst h
    rw [ite_eq_left (Agree.refl _ _), ite_eq_left rfl, ite_eq_left rfl]
    by_cases h0 : z ∘ ancW a n = 0
    · rw [ite_eq_left h0, ite_eq_left ⟨rfl, h0⟩]
      simp
    · have h2 : ¬(z = z ∧ z ∘ ancW a n = 0) := fun e => h0 e.2
      rw [ite_eq_right h0, ite_eq_right h2]
      simp
  · have h2 : ¬(z = z' ∧ z ∘ ancW a n = 0) := fun e => h e.1
    rw [ite_eq_right h, ite_eq_right h2]
    have h1 : (if Agree (ancW a n) z z' then
        if z ∘ ancW a n = z' ∘ ancW a n then
          if z ∘ ancW a n = 0 then Complex.exp ((φ : ℂ) * Complex.I)
          else Complex.exp (-((φ : ℂ) * Complex.I))
        else 0
      else 0) = (0 : ℂ) := by
      split_ifs with h1 h2 <;> first | rfl | exact absurd (eq_of_agree_of_comp_eq h1 h2) h
    rw [h1]
    simp

/-- **`reflOp φ` is the phase operator `e^{iφ(2Π−I)}`** of GSLW (26). -/
theorem act_reflOp (φ : ℝ) : act (reflOp a n φ) = phaseOp (act (regProj a n)) φ := by
  rw [phaseOp_eq _ _ (starProj_act isProjOp_regProj), reflOp_eq, act_add, act_smul, act_smul,
    act_sub', act_one]

theorem reflOp_mem_unitaryGroup (φ : ℝ) :
    reflOp a n φ ∈ unitaryGroup (Qubits (1 + (1 + (a + n)))) ℂ :=
  embed_mem_unitaryGroup _ (EXACTAMP.mem_unitaryGroup_of_mul_J
    (mul_mem (mul_mem (EXACTAMP.toff_mem (a + 2)) (embed_mem_unitaryGroup _ (op1_mem_unitaryGroup
      (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (EXACTAMP.rzMat_mem φ)).1))))
      (EXACTAMP.toff_mem (a + 2))) (EXACTAMP.toff_rz_toff (a + 2) φ))

/-! ### Amplification -/

/-- `B R B† R B` with `R = e^{i(π/2)(2Π−I)}`. -/
def ampOf (B : Op (1 + (1 + (a + n)))) : Op (1 + (1 + (a + n))) :=
  B * reflOp a n (Real.pi / 2) * Bᴴ * reflOp a n (Real.pi / 2) * B

theorem ampOf_mem_unitaryGroup {B : Op (1 + (1 + (a + n)))}
    (hB : B ∈ unitaryGroup (Qubits (1 + (1 + (a + n)))) ℂ) :
    ampOf B ∈ unitaryGroup (Qubits (1 + (1 + (a + n)))) ℂ :=
  mul_mem (mul_mem (mul_mem (mul_mem hB (reflOp_mem_unitaryGroup _)) (Unitary.star_mem hB))
    (reflOp_mem_unitaryGroup _)) hB

theorem norm_apply_eq_of_star_mul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S T : E →L[ℂ] E} (h : star S * S = star T * T) (x : E) :
    ‖S x‖ = ‖T x‖ := by
  have h1 : inner ℂ (S x) (S x) = inner ℂ (T x) (T x) := by
    rw [← QSVT.inner_star_right, ← QSVT.inner_star_right]
    exact congrArg (fun R : E →L[ℂ] E => inner ℂ x (R x)) h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖S x‖ ^ 2 = ‖T x‖ ^ 2 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

section Isometry

variable {N k : ℕ} {K : Matrix (Qubits N) (Qubits k) ℂ}

theorem norm_le_one_of_isometry (hKK : Kᴴ * K = 1) : ‖K‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self K
  rw [hKK, CStarRing.norm_one] at h
  nlinarith [norm_nonneg K]

theorem norm_conj_le (hK : ‖K‖ ≤ 1) (M : Op k) : ‖K * M * Kᴴ‖ ≤ ‖M‖ := by
  have h2 : ‖Kᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose K).le.trans hK
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h2).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hK)))

theorem norm_conj_le' (hK : ‖K‖ ≤ 1) (M : Op N) : ‖Kᴴ * M * K‖ ≤ ‖M‖ := by
  have h2 : ‖Kᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose K).le.trans hK
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hK).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h2)))

theorem isProjOp_of_isometry (hKK : Kᴴ * K = 1) : IsProjOp (K * Kᴴ) :=
  ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, hKK, Matrix.one_mul],
    by rw [conjTranspose_mul, conjTranspose_conjTranspose]⟩

/-- `KVK†` is an isometry on the range of `Π = KK†`. -/
theorem norm_conj_apply (hKK : Kᴴ * K = 1) {V : Op k} (hVV : Vᴴ * V = 1) (x : State N) :
    ‖act (K * V * Kᴴ) x‖ = ‖act (K * Kᴴ) x‖ := by
  refine norm_apply_eq_of_star_mul_self ?_ x
  have e1 : (K * V * Kᴴ)ᴴ * (K * V * Kᴴ) = K * Kᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc K * (Vᴴ * Kᴴ) * (K * V * Kᴴ) = K * (Vᴴ * ((Kᴴ * K) * V)) * Kᴴ := by
          simp only [Matrix.mul_assoc]
      _ = K * Kᴴ := by rw [hKK, Matrix.one_mul, hVV, Matrix.mul_one]
  have e2 : (K * Kᴴ)ᴴ * (K * Kᴴ) = K * Kᴴ := by
    rw [(isProjOp_of_isometry hKK).2, (isProjOp_of_isometry hKK).1]
  rw [star_act, star_act, ← act_mul, ← act_mul, e1, e2]

/-- **Three steps of amplification** for an isometry `K`, `Π = KK†` and `R = e^{i(π/2)(2Π−I)}`. -/
theorem norm_block_three_le (hKK : Kᴴ * K = 1) {B R : Op N} (hB : B ∈ unitaryGroup (Qubits N) ℂ)
    (hR : act R = phaseOp (act (K * Kᴴ)) (Real.pi / 2)) {V : Op k}
    (hV : V ∈ unitaryGroup (Qubits k) ℂ) {ε : ℝ} (hε : ε ≤ 1 / 3)
    (h : ‖(1 / 2 : ℂ) • V - Kᴴ * B * K‖ ≤ ε) :
    ‖V - Kᴴ * (B * R * Bᴴ * R * B) * K‖ ≤ 6 * ε := by
  have hK := norm_le_one_of_isometry hKK
  have hPi := starProj_act (isProjOp_of_isometry hKK)
  have e1 : K * V * Kᴴ * (K * Kᴴ) = K * V * Kᴴ := by
    rw [Matrix.mul_assoc (K * V), ← Matrix.mul_assoc Kᴴ K, hKK, Matrix.one_mul]
  have e2 : K * Kᴴ * (K * V * Kᴴ) = K * V * Kᴴ := by
    rw [Matrix.mul_assoc K Kᴴ, Matrix.mul_assoc K V, ← Matrix.mul_assoc Kᴴ K, hKK, Matrix.one_mul]
  have h1 : ‖(1 / 2 : ℂ) • act (K * V * Kᴴ) - act (K * Kᴴ) * act B * act (K * Kᴴ)‖ ≤ ε := by
    have e : (1 / 2 : ℂ) • (K * V * Kᴴ) - K * Kᴴ * B * (K * Kᴴ) =
        K * ((1 / 2 : ℂ) • V - Kᴴ * B * K) * Kᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [← act_mul, ← act_mul, ← act_smul, ← act_sub', norm_act, e]
    exact (norm_conj_le hK _).trans h
  have h2 := amplify_three (unitary_act hB) hPi hPi (by rw [← act_mul, e1])
    (by rw [← act_mul, e2]) (norm_conj_apply hKK (mem_unitaryGroup_iff'.1 hV)) hε h1
  rw [← hR, star_act, ← act_mul, ← act_mul, ← act_mul, ← act_mul, ← act_mul, ← act_mul,
    ← act_sub', norm_act] at h2
  obtain ⟨M, hM⟩ : ∃ M, M = B * R * Bᴴ * R * B := ⟨_, rfl⟩
  rw [← hM] at h2 ⊢
  have c1 : Kᴴ * (K * V * Kᴴ) * K = V := by
    calc Kᴴ * (K * V * Kᴴ) * K = (Kᴴ * K) * V * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
      _ = V := by rw [hKK, Matrix.one_mul, Matrix.mul_one]
  have c2 : Kᴴ * (K * Kᴴ * M * (K * Kᴴ)) * K = Kᴴ * M * K := by
    calc Kᴴ * (K * Kᴴ * M * (K * Kᴴ)) * K = (Kᴴ * K) * (Kᴴ * M * K) * (Kᴴ * K) := by
          simp only [Matrix.mul_assoc]
      _ = Kᴴ * M * K := by rw [hKK, Matrix.one_mul, Matrix.mul_one]
  have e3 : V - Kᴴ * M * K = Kᴴ * (K * V * Kᴴ - K * Kᴴ * M * (K * Kᴴ)) * K := by
    rw [Matrix.mul_sub, Matrix.sub_mul, c1, c2]
  rw [e3]
  exact (norm_conj_le' hK _).trans h2

end Isometry

/-- **Three steps of amplification** (GSLW Theorem 58 by Theorem 28), for the blocks. -/
theorem norm_amp_block_le {B : Op (1 + (1 + (a + n)))}
    (hB : B ∈ unitaryGroup (Qubits (1 + (1 + (a + n)))) ℂ) {V : Op n}
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) {ε : ℝ} (hε : ε ≤ 1 / 3)
    (h : ‖(1 / 2 : ℂ) • V - (Jd (sysW a n))ᴴ * B * Jd (sysW a n)‖ ≤ ε) :
    ‖V - (Jd (sysW a n))ᴴ * ampOf B * Jd (sysW a n)‖ ≤ 6 * ε :=
  norm_block_three_le (Jd_conjTranspose_mul_self _) hB (act_reflOp _) hV hε h

/-- **The full-output error after the amplification** (Liu et al. p. 4: at most `√(2δ')`). -/
theorem norm_amp_output_le {B : Op (1 + (1 + (a + n)))}
    (hB : B ∈ unitaryGroup (Qubits (1 + (1 + (a + n)))) ℂ) {V : Op n}
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) {ε : ℝ} (hε : ε ≤ 1 / 3)
    (h : ‖(1 / 2 : ℂ) • V - (Jd (sysW a n))ᴴ * B * Jd (sysW a n)‖ ≤ ε) :
    ‖ampOf B * Jd (sysW a n) - Jd (sysW a n) * V‖ ≤ √(2 * (6 * ε)) :=
  norm_output_le (Jd_conjTranspose_mul_self _) (mem_unitaryGroup_iff'.1 (ampOf_mem_unitaryGroup hB))
    (mem_unitaryGroup_iff'.1 hV) (norm_amp_block_le hB hV hε h)

end

end QAlgLib.LIUQSVTSIM
