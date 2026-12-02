import QCertBench.CASQLSP.WalkGap

/-!
# CASQLSP: eigenvalues of the qubitized walk (`walk_eig`) and the separating rays
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QUBITIZATION (mv mv_mul act_eq_mv mv_smul)
open QCertBench.AA (act_mul_apply)
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

variable {m S : ℕ}

/-- The reflection about the ancillas in `|0^m⟩`: `2|0^m⟩⟨0^m| ⊗ I − I`. -/
def Rz (m S : ℕ) : Op (m + S) :=
  (2 : ℂ) • zeroProj m S - 1

lemma zeroProj_ct : (zeroProj m S)ᴴ = zeroProj m S := by
  rw [zeroProj, conjTranspose_mul, conjTranspose_conjTranspose]

lemma zeroProj_sq : zeroProj m S * zeroProj m S = zeroProj m S := by
  rw [zeroProj, Matrix.mul_assoc, ← Matrix.mul_assoc (zeroIn m S)ᴴ, zeroIn_conjTranspose_mul_self,
    Matrix.one_mul]

lemma Rz_ct : (Rz m S)ᴴ = Rz m S := by
  rw [Rz, conjTranspose_sub, conjTranspose_smul, zeroProj_ct, conjTranspose_one, star_ofNat]

lemma Rz_sq : Rz m S * Rz m S = 1 := by
  rw [Rz, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, zeroProj_sq, one_mul, mul_one, one_mul]
  module

lemma zeroIn_ct_zeroProj : (zeroIn m S)ᴴ * zeroProj m S = (zeroIn m S)ᴴ := by
  rw [zeroProj, ← Matrix.mul_assoc, zeroIn_conjTranspose_mul_self, Matrix.one_mul]

lemma act_sub_apply {k : ℕ} (A B : Op k) (v : State k) : act (A - B) v = act A v - act B v :=
  av_sub A B v

lemma conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp

/-- **Eigenvalues of the walk.** -/
theorem walk_eig {U : Op (m + S)} (hU : Uᴴ = U) (hUU : U * U = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (him : z.im ≠ 0) {v : State (m + S)} (hv : v ≠ 0) (hW : act (Rz m S * U) v = z • v) :
    ∃ p₀ : State S, p₀ ≠ 0 ∧ act (block U) p₀ = (z.re : ℂ) • p₀ := by
  have hRR : ∀ w, act (Rz m S) (act (Rz m S) w) = w := fun w => by
    rw [← act_mul_apply, Rz_sq, act_one]; rfl
  have hUv : act U v = z • act (Rz m S) v := by
    rw [act_mul_apply] at hW
    rw [← hRR (act U v), hW, map_smul]
  have hWu : (Rz m S * U) ∈ unitaryGroup (Qubits (m + S)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_mul, hU, Rz_ct]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, Rz_sq]
  have hWdag : act U (act (Rz m S) v) = conj z • v := by
    have h1 : act ((Rz m S * U)ᴴ) (act (Rz m S * U) v) = v := by
      rw [← act_mul_apply, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 hWu, act_one]; rfl
    rw [hW, map_smul, conjTranspose_mul, hU, Rz_ct, act_mul_apply] at h1
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; exact zero_ne_one hz
    rw [conj_eq_inv hz]
    calc act U (act (Rz m S) v) = z⁻¹ • (z • act U (act (Rz m S) v)) := by
          rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
      _ = z⁻¹ • v := by rw [h1]
  set p := act (zeroProj m S) v with hp
  have hPP : act (zeroProj m S) p = p := by rw [hp, ← act_mul_apply, zeroProj_sq]
  have hRv : act (Rz m S) v = (2 : ℂ) • p - v := by
    rw [Rz, act_sub_apply, act_smul, act_one]; rfl
  have hUp : (2 : ℂ) • act U p = z • ((2 : ℂ) • p - v) + conj z • v := by
    have : (2 : ℂ) • p = v + act (Rz m S) v := by rw [hRv]; abel
    conv_lhs => rw [← map_smul, this, map_add, hUv, hWdag, hRv]
  have hPUp : act (zeroProj m S) (act U p) = (z.re : ℂ) • p := by
    have h2 : (2 : ℂ) • act (zeroProj m S) (act U p) =
        z • ((2 : ℂ) • p - p) + conj z • p := by
      rw [← map_smul, hUp, map_add, map_smul, map_smul, map_sub, map_smul, hPP]
    have hre : (z.re : ℂ) = (z + conj z) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    rw [hre]
    calc act (zeroProj m S) (act U p) = (1 / 2 : ℂ) • ((2 : ℂ) • act (zeroProj m S) (act U p)) := by
          rw [smul_smul]; norm_num
      _ = ((z + conj z) / 2) • p := by rw [h2]; module
  set p₀ := mv (zeroIn m S)ᴴ v with hp₀
  have hpp₀ : p = mv (zeroIn m S) p₀ := by
    rw [hp, hp₀, act_eq_mv, zeroProj, mv_mul]
  refine ⟨p₀, ?_, ?_⟩
  · intro h0
    have hp0 : p = 0 := by rw [hpp₀, h0]; ext i; simp [mv]
    simp only [hp0, map_zero, smul_zero, zero_sub, smul_neg] at hUp
    have : (conj z - z) • v = 0 := by rw [sub_smul, hUp]; abel
    have hc : conj z - z ≠ 0 := by
      intro h1
      apply him
      have := congrArg Complex.im h1
      simp at this
      linarith
    exact hv ((smul_eq_zero.1 this).resolve_left hc)
  · have hid : ∀ w : State S, mv ((zeroIn m S)ᴴ * zeroIn m S) w = w := fun w => by
      rw [zeroIn_conjTranspose_mul_self]; ext i; simp [mv, Matrix.one_mulVec]
    calc act (block U) p₀ = mv (zeroIn m S)ᴴ (act U p) := by
          rw [block, act_eq_mv, mv_mul, mv_mul, ← hpp₀, ← act_eq_mv]
      _ = mv (zeroIn m S)ᴴ (act (zeroProj m S) (act U p)) := by
          rw [act_eq_mv (zeroProj m S), ← mv_mul, zeroIn_ct_zeroProj]
      _ = (z.re : ℂ) • p₀ := by
          rw [hPUp, mv_smul, hpp₀, ← mv_mul, hid]

end

end QCertBench.CASQLSP
