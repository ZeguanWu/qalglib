import QCertBench.CASQLSP.Null

/-!
# CASQLSP: the output of the adiabatic stage

`adiabatic_out`: for the concrete walk with angles `φ 0 = 0`, `φ T = π/2`, an even number `T` of steps
and CAS22 Theorem 3's hypotheses, the state `U_T(T)|0^m⟩|0⟩|1⟩|b'⟩` is fixed by `Z` and lies within
`√2 · bound3` of `c|0^m⟩|0⟩|0⟩|x̂⟩` for a phase `c`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc)
open QCertBench.QUBITIZATION (mv mv_mul act_eq_mv mv_smul mv_ancIn)
open QCertBench.AA (act_mul_apply)
open scoped InnerProductSpace

noncomputable section

variable {s n : ℕ}

lemma lift0_inj {k k' : State (Sy n)} (h : lift0 (s := s) k = lift0 k') : k = k' := by
  have e : ∀ k : State (Sy n), mv (zeroIn (Ma s) (Sy n))ᴴ (lift0 (s := s) k) = k := fun k => by
    rw [lift0_eq, ← mv_mul, zeroIn_conjTranspose_mul_self]; ext i; simp [mv]
  rw [← e k, h, e]

lemma zeroIn_ct_act_zeroProj (w : State (Ma s + Sy n)) :
    mv (zeroIn (Ma s) (Sy n))ᴴ (act (zeroProj (Ma s) (Sy n)) w) = mv (zeroIn (Ma s) (Sy n))ᴴ w := by
  rw [act_eq_mv, ← mv_mul, zeroIn_ct_zeroProj]

lemma norm_lift0 (k : State (Sy n)) : ‖lift0 (s := s) k‖ = ‖k‖ := by
  rw [lift0, norm_tensor, norm_ket, one_mul]

lemma lift0_smul (c : ℂ) (k : State (Sy n)) : lift0 (s := s) (c • k) = c • lift0 k := by
  rw [lift0, lift0, tensor_smul_right]

lemma norm_kStart {b' : State n} (hb : ‖b'‖ = 1) : ‖kStart b'‖ = 1 := by
  rw [kStart, norm_tensor, norm_tensor, norm_ket, norm_ket, hb]; ring

/-- A vector fixed by `Rw` is `|0^m⟩ ⊗ k`. -/
lemma eq_lift0_of_Rw {p : State (Ma s + Sy n)} (h : act (Rw s n) p = p) :
    p = lift0 (mv (zeroIn (Ma s) (Sy n))ᴴ p) := by
  have hP : act (zeroProj (Ma s) (Sy n)) p = p := by
    have e : act (Rw s n) p = (2 : ℂ) • act (zeroProj (Ma s) (Sy n)) p - p := by
      simp only [Rw, Rz]; rw [act_sub_apply, act_smul, act_one]; rfl
    rw [e] at h
    have : (2 : ℂ) • act (zeroProj (Ma s) (Sy n)) p = (2 : ℂ) • p := by
      rw [two_smul ℂ p]; nth_rewrite 2 [← h]; abel
    exact smul_right_injective _ two_ne_zero this
  rw [lift0_eq, ← mv_mul, ← zeroProj, ← act_eq_mv, hP]

/-- **The output of the adiabatic stage.** -/
theorem adiabatic_out {UA : Op (s + n)} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ)
    {b' : State n} (hb : ‖b'‖ = 1) (hA : IsUnit (block UA)) (φ : ℕ → ℝ) (hφ0 : φ 0 = 0) {T : ℕ}
    (hφT : φ T = Real.pi / 2) (hT : Even T) {c₁ c₂ Δ : ℕ → ℝ}
    (H : Hyp3 T (walk (Rw s n) (Vw UA b' φ)) sigI c₁ c₂ Δ) :
    act (Zbe s n) (act (evolution (walk (Rw s n) (Vw UA b' φ)) T) (lift0 (kStart b'))) =
        act (evolution (walk (Rw s n) (Vw UA b' φ)) T) (lift0 (kStart b')) ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧
        ‖act (evolution (walk (Rw s n) (Vw UA b' φ)) T) (lift0 (kStart b')) -
          c • lift0 (kEnd (block UA) b')‖ ≤ √2 * bound3 T c₁ c₂ Δ T := by
  have D := walkData hUA hb φ
  have hψZ : act (Zbe s n) (lift0 (kStart b')) = lift0 (kStart b') := by
    rw [Zbe_lift0, Zm_kStart]
  have hψR : act (Rw s n) (lift0 (kStart b')) = lift0 (kStart b') := Rw_lift0 _
  have hψW : act (walk (Rw s n) (Vw UA b' φ) 0 * walk (Rw s n) (Vw UA b' φ) 0)
      (lift0 (kStart b')) = -lift0 (kStart b') := by
    refine walk_sq_lift0 (Vw_sq φ hUA hb 0) ?_
    rw [block_Vw, hφ0]; exact Htil_zero_kStart _ hb
  obtain ⟨k, hk⟩ := hT
  refine ⟨?_, ?_⟩
  · rw [← act_mul_apply, show T = 2 * k by omega, D.Z_evolution k, act_mul_apply, hψZ]
  obtain ⟨p, hpR, hpZ, hpU, hn, hbound⟩ := D.final_state H ⟨k, hk⟩ (lift0 (kStart b')) hψW hψZ hψR
  rw [norm_lift0, norm_kStart hb, mul_one] at hbound
  have hpU' : act (Rw s n) (act (Vw UA b' φ T) p) = -act (Vw UA b' φ T) p := hpU
  have hpR' : act (Rw s n) p = p := hpR
  have hpZ' : act (Zbe s n) p = p := hpZ
  rw [norm_lift0, norm_kStart hb] at hn
  set p₀ := mv (zeroIn (Ma s) (Sy n))ᴴ p with hp₀
  have hpl := eq_lift0_of_Rw hpR'
  have hZp₀ : act (anc Zm 1) p₀ = p₀ := by
    apply lift0_inj (s := s)
    rw [← Zbe_lift0, ← hpl]; exact hpZ'
  have hHp₀ : act (Htil (Real.pi / 2) (block UA) (Pb b')) p₀ = 0 := by
    rw [← hφT, ← block_Vw (UA := UA) (b' := b') φ T]
    have hPU : act (zeroProj (Ma s) (Sy n)) (act (Vw UA b' φ T) p) = 0 := by
      have e : act (Rw s n) (act (Vw UA b' φ T) p) =
          (2 : ℂ) • act (zeroProj (Ma s) (Sy n)) (act (Vw UA b' φ T) p) - act (Vw UA b' φ T) p := by
        simp only [Rw, Rz]; rw [act_sub_apply, act_smul, act_one]; rfl
      rw [e] at hpU'
      have : (2 : ℂ) • act (zeroProj (Ma s) (Sy n)) (act (Vw UA b' φ T) p) = 0 := by
        rw [sub_eq_neg_self] at hpU'; exact hpU'
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    calc act (block (Vw UA b' φ T)) p₀
        = mv (zeroIn (Ma s) (Sy n))ᴴ (act (Vw UA b' φ T) (mv (zeroIn (Ma s) (Sy n)) p₀)) := by
          rw [block, act_eq_mv, mv_mul, mv_mul, act_eq_mv]
      _ = mv (zeroIn (Ma s) (Sy n))ᴴ (act (Vw UA b' φ T) p) := by rw [← lift0_eq, ← hpl]
      _ = mv (zeroIn (Ma s) (Sy n))ᴴ (act (zeroProj (Ma s) (Sy n)) (act (Vw UA b' φ T) p)) :=
          (zeroIn_ct_act_zeroProj _).symm
      _ = 0 := by rw [hPU]; ext i; simp [mv]
  obtain ⟨c', hc'⟩ := Htil_pi2_unique hA hb hHp₀ hZp₀
  have hb0 : b' ≠ 0 := by intro h0; rw [h0, norm_zero] at hb; exact zero_ne_one hb
  have hpk : p = c' • lift0 (kEnd (block UA) b') := by rw [hpl, ← hp₀, hc', lift0_smul]
  refine ⟨2 * c', ?_, ?_⟩
  · rw [hpk, smul_smul, norm_smul, norm_lift0, norm_kEnd hA hb0, mul_one] at hn; exact hn
  · rw [hpk, smul_smul] at hbound; exact hbound

end

end QCertBench.CASQLSP
