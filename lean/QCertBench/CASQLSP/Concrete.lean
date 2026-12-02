import QCertBench.CASQLSP.SysOp
import QCertBench.SVD.Model

/-!
# CASQLSP: the concrete walk

For `U_A` on `s + n` qubits, a unit vector `b'` (the output `U_b|0⟩`) and angles `φ j`:
* `Pb b' = |b'⟩⟨b'|`, `Bp = I_s ⊗ Pb` (the reflection of (E6) is `I − 2|1⟩⟨1| ⊗ Pb`);
* `Vw j = U_H(φ j)` in the block-encoding layout (`embed sig`), with block `Htil (φ j) A (Pb b')`;
* `Zbe = I_m ⊗ (σ_z on a₄)`, `Rw = 2|0^m⟩⟨0^m| ⊗ I − I`;
* `walkData`: the hypotheses `WalkData Rw Zbe Vw` of the symmetry argument;
* the start `ψ₀ = |0^m⟩|0⟩_{a₄}|1⟩_{a₁}|b'⟩` (CAS22 (121): `𝐛 = (0, b)`, the zero-energy state of
  `H(0)`), with `Rψ₀ = ψ₀`, `Zψ₀ = ψ₀` and `W₀²ψ₀ = −ψ₀` when `φ 0 = 0`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc anc_one anc_mul)
open QCertBench.QUBITIZATION (mv mv_mul act_eq_mv mv_smul mv_ancIn)
open QCertBench.AA (act_mul_apply)
open scoped InnerProductSpace

noncomputable section

variable {s n : ℕ}

/-- `|b'⟩⟨b'|`. -/
def Pb (b' : State n) : Op n := SVD.outer b' b'

/-- `I_s ⊗ |b'⟩⟨b'|`. -/
def Bp (s : ℕ) (b' : State n) : Op (s + n) := embed (Fin.natAddEmb s) (Pb b')

lemma act_Pb (b' w : State n) : act (Pb b') w = ⟪b', w⟫_ℂ • b' :=
  QUBITIZATION.act_outer b' w

lemma Pb_ct (b' : State n) : (Pb b')ᴴ = Pb b' := by
  ext x y; simp [Pb, SVD.outer, conjTranspose_apply, mul_comm]

lemma Pb_sq {b' : State n} (hb : ‖b'‖ = 1) : Pb b' * Pb b' = Pb b' := by
  refine AA.op_ext fun y => ?_
  rw [act_mul_apply, act_Pb b' (ket y), map_smul, act_Pb b' b', QUBITIZATION.inner_self_eq_one hb,
    one_smul]

lemma Bp_ct (b' : State n) : (Bp s b')ᴴ = Bp s b' := by
  rw [Bp, ← embed_conjTranspose, Pb_ct]

lemma Bp_sq {b' : State n} (hb : ‖b'‖ = 1) : Bp s b' * Bp s b' = Bp s b' := by
  rw [Bp, ← embed_mul, Pb_sq hb]

/-- The walk's encodings `U_H(φ j)` in the block-encoding layout. -/
def Vw (UA : Op (s + n)) (b' : State n) (φ : ℕ → ℝ) (j : ℕ) : Op (Ma s + Sy n) :=
  embed (sig s n) (Unest UA (Bp s b') (φ j))

/-- `σ_z` on `a₄`, in the block-encoding layout. -/
def Zbe (s n : ℕ) : Op (Ma s + Sy n) := embed (Fin.natAddEmb (Ma s)) (anc Zm 1)

/-- The reflection about the ancillas in `|0^m⟩`. -/
abbrev Rw (s n : ℕ) : Op (Ma s + Sy n) := Rz (Ma s) (Sy n)

lemma Zbe_eq : Zbe s n = embed (sig s n) Zn := by
  have h := embed_sig_sys (s := s) (n := n) Zm 1 (1 : Op n)
  rw [embed_one, anc_one] at h
  rw [Zbe, Zn, ← h]

section Walk

variable {UA : Op (s + n)} {b' : State n} (φ : ℕ → ℝ)

lemma Vw_ct (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ) (hb : ‖b'‖ = 1) (j : ℕ) :
    (Vw UA b' φ j)ᴴ = Vw UA b' φ j := by
  have h1 : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hUA
  have h2 : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.1 hUA
  rw [Vw, ← embed_conjTranspose, Unest_ct _ h1 h2 (Bp_sq hb) (Bp_ct b')]

lemma Vw_sq (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ) (hb : ‖b'‖ = 1) (j : ℕ) :
    Vw UA b' φ j * Vw UA b' φ j = 1 := by
  have h1 : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hUA
  have h2 : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.1 hUA
  rw [Vw, ← embed_mul, Unest_mul_self _ h1 h2 (Bp_sq hb), embed_one]

lemma Zbe_Vw_Zbe (j : ℕ) : Zbe s n * Vw UA b' φ j * Zbe s n = -Vw UA b' φ j := by
  rw [Zbe_eq, Vw, ← embed_mul, ← embed_mul, Zn_Unest_Zn, ← neg_one_smul ℂ (Unest _ _ _), embed_smul,
    neg_one_smul]

lemma block_Vw (j : ℕ) : block (Vw UA b' φ j) = Htil (φ j) (block UA) (Pb b') :=
  block_Unest UA (Pb b') (φ j)

end Walk

lemma Zbe_ct : (Zbe s n)ᴴ = Zbe s n := by
  rw [Zbe_eq, ← embed_conjTranspose, Zn_ct]

lemma Zbe_sq : Zbe s n * Zbe s n = 1 := by
  rw [Zbe_eq, ← embed_mul, Zn_mul_Zn, embed_one]

lemma Rw_Zbe : Rw s n * Zbe s n = Zbe s n * Rw s n := by
  have h1 := zeroIn_ct_embed_natAdd (a := Ma s) (anc Zm (1 : Op (1 + n)))
  have h2 := embed_natAdd_zeroIn (a := Ma s) (anc Zm (1 : Op (1 + n)))
  have hP : zeroProj (Ma s) (Sy n) * Zbe s n = Zbe s n * zeroProj (Ma s) (Sy n) := by
    rw [zeroProj, Zbe, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc]
  simp only [Rw, Rz, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP]

/-- **The hypotheses of the symmetry argument hold for the concrete walk.** -/
theorem walkData {UA : Op (s + n)} {b' : State n} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (hb : ‖b'‖ = 1) (φ : ℕ → ℝ) : WalkData (Rw s n) (Zbe s n) (Vw UA b' φ) where
  hR := Rz_ct
  hRR := Rz_sq
  hZ := Zbe_ct
  hZZ := Zbe_sq
  hRZ := Rw_Zbe
  hU := Vw_ct φ hUA hb
  hUU := Vw_sq φ hUA hb
  hZU := Zbe_Vw_Zbe φ

/-! ## The start state -/

/-- `|0⟩_{a₄}|1⟩_{a₁}|b'⟩`, the zero-energy state of `H(0)` (CAS22 (121)). -/
def kStart (b' : State n) : State (Sy n) := tensor (ket ![0]) (tensor (ket ![1]) b')

/-- `|0^m⟩ ⊗ k`. -/
def lift0 (k : State (Sy n)) : State (Ma s + Sy n) := tensor (ket 0) k

lemma lift0_eq (k : State (Sy n)) : lift0 (s := s) k = mv (zeroIn (Ma s) (Sy n)) k := by
  rw [lift0, zeroIn, mv_ancIn]

lemma Rw_lift0 (k : State (Sy n)) : act (Rw s n) (lift0 k) = lift0 k := by
  simp only [Rw, Rz]
  rw [lift0_eq, act_eq_mv, ← mv_mul, Matrix.sub_mul, Matrix.smul_mul, zeroProj, Matrix.mul_assoc,
    zeroIn_conjTranspose_mul_self, Matrix.mul_one, Matrix.one_mul, two_smul, add_sub_cancel_right]

lemma Zbe_lift0 (k : State (Sy n)) : act (Zbe s n) (lift0 k) = lift0 (act (anc Zm 1) k) := by
  rw [Zbe, lift0, lift0, QUBITIZATION.act_embed_natAdd_tensor]

lemma Zm_kStart (b' : State n) : act (anc Zm 1) (kStart b') = kStart b' := by
  rw [kStart, act_anc_ket]
  simp [Zm, act_one]

/-- `W² (|0^m⟩k) = −|0^m⟩k` when `k` is a zero-energy vector of the block of a Hermitian involution. -/
lemma walk_sq_lift0 {U : Op (Ma s + Sy n)} (hUU : U * U = 1) {k : State (Sy n)}
    (hk : act (block U) k = 0) : act (Rw s n * U * (Rw s n * U)) (lift0 k) = -lift0 k := by
  have hRU : act (Rw s n * U) (lift0 k) = -act U (lift0 k) := by
    have h0 : act (zeroProj (Ma s) (Sy n)) (act U (lift0 k)) = 0 := by
      rw [lift0_eq, act_eq_mv, act_eq_mv, ← mv_mul, ← mv_mul, zeroProj, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mul_assoc (zeroIn _ _)ᴴ, ← block, mv_mul, ← act_eq_mv, hk]
      ext i; simp [mv]
    simp only [Rw, Rz]
    rw [act_mul_apply, act_sub_apply, act_smul, act_one]
    simp [h0]
  rw [show Rw s n * U * (Rw s n * U) = (Rw s n * U) * (Rw s n * U) from rfl, act_mul_apply, hRU,
    map_neg, act_mul_apply, ← act_mul_apply U U, hUU, act_one]
  show -act (Rw s n) (lift0 k) = -lift0 k
  rw [Rw_lift0]

end

end QCertBench.CASQLSP
