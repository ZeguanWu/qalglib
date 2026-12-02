import QCertBench.QUBSIM.Degree
import QCertBench.QUBSIM.Program
import QCertBench.HAMSIM.Compile
import QCertBench.HAMSIM.Lemma1
import QCertBench.LCUEXACT.Main
import QCertBench.QSP.Main

/-!
# QUBSIM: main theorem

`statement : Statement`.

* `act_evolution`: `e^{−iĤt}` on an eigenvector.
* `inner_sin`: `½(Ŵ + Ŵ†)(|G'⟩ ⊗ v) = |G'⟩ ⊗ Ĥv`, read on the eigenbasis of `iŴ` (`ITEM.md`, D5).
* `sig_vIdeal`: `⟨G'|e^{−it sin(·)}|G'⟩ = e^{−iĤt}` for the eigenphases of `iŴ`.
* `fourier_eq`, `approximates`: the coefficients of Eq. (33) in the form of item `QSP`'s Eq. (7).
* `simulates`: the program, `QSP.core`'s bound, and the ideal block together.
-/

namespace QCertBench.QUBSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query QCertBench.QUBITIZATION
open scoped InnerProductSpace

noncomputable section

variable {a s : ℕ}

/-! ## `e^{−iĤt}` -/

/-- `e^{−iĤt}` on an eigenvector of `Ĥ`. -/
lemma act_evolution {H : Op s} {v : State s} {l : ℝ} (h : act H v = (l : ℂ) • v) (t : ℝ) :
    act (evolution H t) v = Complex.exp (-(Complex.I * (t : ℂ)) * l) • v := by
  set c : ℂ := -(Complex.I * (t : ℂ)) with hc
  let V : Matrix (Qubits s) Unit ℂ := Matrix.of fun x _ => v x
  let B : Matrix Unit Unit ℂ := Matrix.diagonal fun _ => c * l
  have h1 : c • H * V = V * B := by
    ext x u
    have hx := congrArg (fun φ : State s => φ x) h
    simp only [act_apply, PiLp.smul_apply, smul_eq_mul] at hx
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, V, B, Matrix.of_apply,
      Matrix.diagonal_apply, Finset.univ_unique, Finset.sum_singleton, ite_true, mul_assoc,
      ← Finset.mul_sum, hx, PUnit.default_eq_unit]
    ring
  have h2 : NormedSpace.exp (c • H) * V = V * NormedSpace.exp B :=
    HAMSIM.exp_mul_of_intertwine h1
  have hB : NormedSpace.exp B = Matrix.diagonal fun _ => Complex.exp (c * l) := by
    rw [Matrix.exp_diagonal]
    congr 1
    funext _
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  ext x
  have hx := congrFun (congrFun h2 x) ()
  simp only [Matrix.mul_apply, V, B, hB, Matrix.of_apply, Matrix.diagonal_apply,
    Finset.univ_unique, Finset.sum_singleton, ite_true, PUnit.default_eq_unit] at hx
  rw [act_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
  exact hx

/-! ## `⟨G|` is a contraction -/

lemma norm_mv_ancIn_le {g : State a} (hg : ‖g‖ = 1) (y : State (a + s)) :
    ‖mv (ancIn s g)ᴴ y‖ ≤ ‖y‖ := by
  set w : State s := mv (ancIn s g)ᴴ y with hw
  have h1 : ⟪tensor g w, y⟫_ℂ = ⟪w, w⟫_ℂ := inner_tensor_mv g w y
  have h2 : ‖w‖ * ‖w‖ ≤ ‖w‖ * ‖y‖ := by
    calc ‖w‖ * ‖w‖ = ‖⟪w, w⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K]
          simp [sq]
      _ = ‖⟪tensor g w, y⟫_ℂ‖ := by rw [h1]
      _ ≤ ‖tensor g w‖ * ‖y‖ := norm_inner_le_norm _ _
      _ = ‖w‖ * ‖y‖ := by rw [norm_tensor, hg, one_mul]
  by_cases h0 : ‖w‖ = 0
  · rw [h0]
    exact norm_nonneg y
  · exact le_of_mul_le_mul_left h2 (lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0))

lemma sig_sub (g : State a) (M N : Op (a + s)) : sig g (M - N) = sig g M - sig g N := by
  rw [sig, sig, sig, Matrix.mul_sub, Matrix.sub_mul]

/-! ## The block of the program -/

/-- `⟨0|B† M B|0⟩ = ⟨B0|M|B0⟩`. -/
lemma block_conj {n : ℕ} (B : Op n) (M : Op (n + s)) :
    block (onAnc s Bᴴ * M * onAnc s B) = sig (act B (ket 0)) M := by
  have h1 : (ancIn s (ket (0 : Qubits n)))ᴴ * onAnc s Bᴴ = (ancIn s (act B (ket 0)))ᴴ := by
    rw [conjTranspose_ancIn_mul_onAnc, conjTranspose_conjTranspose]
  have h2 : onAnc s B * ancIn s (ket (0 : Qubits n)) = ancIn s (act B (ket 0)) := by
    have := congrArg conjTranspose h1
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, onAnc,
      ← embed_conjTranspose, conjTranspose_conjTranspose] at this
    exact this
  show (ancIn s (ket (0 : Qubits n)))ᴴ * (onAnc s Bᴴ * M * onAnc s B) * ancIn s (ket 0) = _
  have e : ∀ (A : Matrix (Qubits (n + s)) (Qubits s) ℂ) (X Y : Op (n + s)),
      Aᴴ * (X * M * Y) * A = (Aᴴ * X) * M * (Y * A) := by
    intro A X Y
    simp only [Matrix.mul_assoc]
  rw [e, h1, h2]
  rfl

/-- Outcome `0` of the ancilla register leaves `|0⟩ ⊗ ⟨0|M|0⟩ψ` (block `measure`). -/
lemma measProj_block {n : ℕ} (M : Op (n + s)) (ψ : State s) :
    measProj (Fin.castAddEmb s) (0 : Qubits n) (act M (tensor (ket 0) ψ)) =
      tensor (ket 0) (act (block M) ψ) := by
  have h0 : (proj (0 : Qubits n)) = SVD.outer (ket 0) (ket 0) := by
    have := mul_proj_zero_mul (1 : Op n)
    rwa [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, act_one_apply] at this
  have h := act_onAnc_outer_act (ket (0 : Qubits n)) M ψ
  rw [← h0] at h
  exact h

lemma act_gPrep_gPrep (G : Op a) :
    act (gPrep (gPrep G)) (ket 0) = gPrime (gPrime (act G (ket 0))) := by
  show act (embed (Fin.natAddEmb 1) (gPrep G) * onAnc (1 + a) Gate.H.mat) (ket 0) = _
  rw [act_gPrep_ket_zero]
  show gPrime (act (embed (Fin.natAddEmb 1) G * onAnc a Gate.H.mat) (ket 0)) = _
  rw [act_gPrep_ket_zero]

/-! ## The ideal block -/

section Ideal

variable {G : Op a} {U : Op (a + s)} {H : Op s}

lemma opV_mem (hG : G ∈ unitaryGroup (Qubits a) ℂ) (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    opV G U ∈ unitaryGroup (Qubits (1 + a + s)) ℂ := by
  have hg : ‖gPrime (act G (ket 0))‖ = 1 := norm_gPrime (AA.norm_act_ket_zero hG)
  have hW : opR (s := s) G * opA U ∈ unitaryGroup (Qubits (1 + a + s)) ℂ :=
    mul_mem (onAnc_reflG_mem hg) (mul_mem (embed_mem_unitaryGroup _ sPrime_mem) (uPrime_mem hU))
  rw [Matrix.mem_unitaryGroup_iff] at hW ⊢
  rw [opV, star_smul, Matrix.smul_mul, Matrix.mul_smul, hW, smul_smul]
  simp

/-- **D5**: `(iŴ − (iŴ)†)(|G'⟩ ⊗ v) = 2i |G'⟩ ⊗ Ĥv`. -/
lemma act_opV_sub (hSF : IsStandardForm H G U) (hH : H.IsHermitian) (v : State s) :
    act (opV G U) (tensor (gPrime (act G (ket 0))) v) -
        act (opV G U)ᴴ (tensor (gPrime (act G (ket 0))) v) =
      (2 * Complex.I) • tensor (gPrime (act G (ket 0))) (act H v) := by
  obtain ⟨hG, hU, _, hsig⟩ := hSF
  have hg0 : ‖act G (ket 0)‖ = 1 := AA.norm_act_ket_zero hG
  have hg : ‖gPrime (act G (ket 0))‖ = 1 := norm_gPrime hg0
  obtain ⟨-, h2, -⟩ := lemma10_conditions hg0 hU hH hsig
  set g := gPrime (act G (ket 0)) with hgdef
  have hR : act (opR (s := s) G) (tensor g v) = tensor g v := by
    have := act_refl_act g (1 : Op (1 + a + s)) v
    rw [act_one_apply, sig_one hg, act_one_apply, two_smul, add_sub_cancel_right] at this
    exact this
  have hRA := act_refl_act g (opA U) v
  have hAs : sig g (opA U) = H := h2
  rw [hAs] at hRA
  rw [opV_conjTranspose, opV, act_smul, act_smul, _root_.smul_apply, _root_.smul_apply,
    AA.act_mul_apply, AA.act_mul_apply, hR]
  have e : act (opR (s := s) G) (act (opA U) (tensor g v)) =
      (2 : ℂ) • tensor g (act H v) - act (opA U) (tensor g v) := hRA
  rw [e, smul_sub, smul_smul, neg_smul, sub_neg_eq_add, sub_add_cancel, mul_comm]

variable {u : OrthonormalBasis (Qubits (1 + a + s)) ℂ (State (1 + a + s))}
  {θ : Qubits (1 + a + s) → ℝ}

/-- On the eigenbasis of `iŴ`: `sin θ_m` acts on `|G'⟩ ⊗ v` as `λ`. -/
lemma inner_sin (hSF : IsStandardForm H G U) (hH : H.IsHermitian)
    (hdec : QSP.IsEigenDecomp (opV G U) u θ) {l : ℝ} {v : State s} (hv : act H v = (l : ℂ) • v)
    (m : Qubits (1 + a + s)) :
    ((Real.sin (θ m) : ℝ) : ℂ) * ⟪u m, tensor (gPrime (act G (ket 0))) v⟫_ℂ =
      (l : ℂ) * ⟪u m, tensor (gPrime (act G (ket 0))) v⟫_ℂ := by
  set x := tensor (gPrime (act G (ket 0))) v with hx
  have h1 := act_opV_sub hSF hH v
  rw [hv, tensor_smul_right, ← hx] at h1
  have h2 : ⟪u m, act (opV G U) x⟫_ℂ = Complex.exp ((θ m : ℂ) * Complex.I) * ⟪u m, x⟫_ℂ := by
    conv_lhs => rw [hdec]
    exact QSP.inner_act_sum_outer u _ x m
  have h3 : ⟪u m, act (opV G U)ᴴ x⟫_ℂ =
      Complex.exp (-((θ m : ℂ) * Complex.I)) * ⟪u m, x⟫_ℂ := by
    rw [QSP.conjTranspose_of_decomp u hdec]
    exact QSP.inner_act_sum_outer u _ x m
  have h4 := congrArg (fun y => ⟪u m, y⟫_ℂ) h1
  simp only [inner_sub_right, inner_smul_right, h2, h3] at h4
  have hexp : Complex.exp ((θ m : ℂ) * Complex.I) - Complex.exp (-((θ m : ℂ) * Complex.I)) =
      2 * Complex.I * ((Real.sin (θ m) : ℝ) : ℂ) := by
    have e : -((θ m : ℂ) * Complex.I) = ((-θ m : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h5 : (2 * Complex.I) * (((Real.sin (θ m) : ℝ) : ℂ) * ⟪u m, x⟫_ℂ) =
      (2 * Complex.I) * ((l : ℂ) * ⟪u m, x⟫_ℂ) := by
    rw [← sub_mul, hexp] at h4
    rw [← mul_assoc, h4]
  exact mul_left_cancel₀ (by simp) h5

/-- **D5**: the ideal operator on `|G'⟩ ⊗ v`, for an eigenvector `v` of `Ĥ`. -/
lemma act_vIdeal (hSF : IsStandardForm H G U) (hH : H.IsHermitian)
    (hdec : QSP.IsEigenDecomp (opV G U) u θ) (t : ℝ) {l : ℝ} {v : State s}
    (hv : act H v = (l : ℂ) • v) :
    act (QSP.vIdeal u θ fun x => -(t * Real.sin x)) (tensor (gPrime (act G (ket 0))) v) =
      Complex.exp (-(Complex.I * (t : ℂ)) * l) • tensor (gPrime (act G (ket 0))) v := by
  set x := tensor (gPrime (act G (ket 0))) v with hx
  rw [QSP.vIdeal, QSP.act_sum_outer]
  conv_rhs => rw [← u.sum_repr' x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul]
  congr 1
  by_cases h0 : ⟪u m, x⟫_ℂ = 0
  · rw [h0, mul_zero, mul_zero]
  · have hs := mul_right_cancel₀ h0 (inner_sin hSF hH hdec hv m)
    have hs' : Real.sin (θ m) = l := Complex.ofReal_injective hs
    rw [hs']
    congr 1
    congr 1
    push_cast
    ring

/-- **D5**: `⟨G'|e^{−it sin(·)}|G'⟩ = e^{−iĤt}`. -/
theorem sig_vIdeal (hSF : IsStandardForm H G U) (hH : H.IsHermitian)
    (hdec : QSP.IsEigenDecomp (opV G U) u θ) (t : ℝ) :
    sig (gPrime (act G (ket 0))) (QSP.vIdeal u θ fun x => -(t * Real.sin x)) = evolution H t := by
  have hg : ‖gPrime (act G (ket 0))‖ = 1 := norm_gPrime (AA.norm_act_ket_zero hSF.1)
  refine op_eq_of_eigen hH fun l v _ hv => ?_
  rw [act_sig, act_vIdeal hSF hH hdec t hv, mv_smul, mv_ancIn_conjTranspose_tensor_self hg,
    act_evolution hv]

end Ideal

/-! ## The coefficients -/

/-- The cosine coefficients of the truncation at `k < Q`, `Q` being the top of `N/2 = Q`. -/
def aCoef (t : ℝ) (Q k : ℕ) : ℝ :=
  if k < Q then (if k = 0 then JACOBIANGER.J 0 t else if Even k then 2 * JACOBIANGER.J k t else 0)
  else 0

/-- The sine coefficients of the truncation at `k < Q`. -/
def cCoef (t : ℝ) (Q k : ℕ) : ℝ :=
  if k < Q then (if Odd k then -(2 * JACOBIANGER.J k t) else 0) else 0

lemma fourier_eq (t θ : ℝ) (Q : ℕ) :
    ((QSP.fourierA (2 * Q) (aCoef t Q) θ : ℝ) : ℂ) +
        Complex.I * ((QSP.fourierC (2 * Q) (cCoef t Q) θ : ℝ) : ℂ) =
      JACOBIANGER.lcTrunc t Q θ := by
  have hd : 2 * Q / 2 = Q := by omega
  have hk : ∀ k : ℕ, ((aCoef t Q k * Real.cos (k * θ) : ℝ) : ℂ) +
      Complex.I * ((cCoef t Q k * Real.sin (k * θ) : ℝ) : ℂ) =
      if k < Q then JACOBIANGER.lcTerm t θ k else 0 := by
    intro k
    by_cases h : k < Q
    · rw [ite_eq_left h, aCoef, cCoef, ite_eq_left h, ite_eq_left h, JACOBIANGER.lcTerm]
      by_cases h0 : k = 0
      · subst h0
        simp
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases he : Even k
        · have ho : ¬ Odd k := Nat.not_odd_iff_even.mpr he
          rw [ite_eq_left he, ite_eq_right ho, ite_eq_left he]
          simp
        · have ho : Odd k := Nat.not_even_iff_odd.mp he
          rw [ite_eq_right he, ite_eq_left ho, ite_eq_right he]
          push_cast
          ring
    · simp [aCoef, cCoef, h]
  rw [QSP.fourierA, QSP.fourierC, hd, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_range_succ,
    JACOBIANGER.lcTrunc_eq, ite_eq_right (lt_irrefl Q), add_zero]
  exact Finset.sum_congr rfl fun k hk' => ite_eq_left (Finset.mem_range.1 hk')

/-- The coefficients that the program uses: the truncation if `ε < 4`, and `0` otherwise. -/
def aUse (t ε : ℝ) (Q k : ℕ) : ℝ :=
  if ε < 4 then aCoef t Q k else 0

/-- The coefficients that the program uses: the truncation if `ε < 4`, and `0` otherwise. -/
def cUse (t ε : ℝ) (Q k : ℕ) : ℝ :=
  if ε < 4 then cCoef t Q k else 0

/-- **Eq. (7) for `h(θ) = −t sin θ`**, by Eq. (33) (`ITEM.md`, D3). -/
lemma approximates {t ε : ℝ} (hb : tailBound t (degreeQ t ε) ≤ ε) :
    QSP.Approximates (2 * degreeQ t ε) (aUse t ε (degreeQ t ε)) (cUse t ε (degreeQ t ε))
      (fun x => -(t * Real.sin x)) ε := by
  intro θ
  set Q := degreeQ t ε with hQ
  have hexp : Complex.exp (Complex.I * ((-(t * Real.sin θ) : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((t * Real.sin θ : ℝ) : ℂ))) := by
    congr 1
    push_cast
    ring
  by_cases h4 : ε < 4
  · have ha : aUse t ε Q = aCoef t Q := funext fun k => ite_eq_left h4
    have hc : cUse t ε Q = cCoef t Q := funext fun k => ite_eq_left h4
    rw [ha, hc, fourier_eq, hexp, norm_sub_rev]
    exact (norm_sub_lcTrunc_le (abs_le_succ_of_tailBound (hb.trans_lt h4)) θ).trans hb
  · have ha : aUse t ε Q = fun _ => 0 := funext fun k => ite_eq_right h4
    have hc : cUse t ε Q = fun _ => 0 := funext fun k => ite_eq_right h4
    rw [ha, hc]
    simp only [QSP.fourierA, QSP.fourierC, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
      mul_zero, add_zero, zero_sub, norm_neg]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    linarith

/-! ## Theorem 1 -/

/-- One run of the program simulates `e^{−iĤt}`, given `QSP.core`'s bound on the phases. -/
theorem simulates {t ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : Even N) (φ : Fin N → ℝ)
    (herr : ∀ θ : ℝ, ‖QSP.plusEntry (QSP.qspSeq φ θ) -
      Complex.exp (Complex.I * ((-(t * Real.sin θ) : ℝ) : ℂ))‖ ≤ 8 * ε)
    {H : Op s} {G : Op a} {U : Op (a + s)} (hSF : IsStandardForm H G U) (hH : H.IsHermitian) :
    Simulates (Program.eval (boxes G U) (simProg a s φ)) H t ε := by
  have hG := hSF.1
  have hU := hSF.2.1
  obtain ⟨u, θ, hdec⟩ := QSP.spectral (1 + a + s) (opV G U) (opV_mem hG hU)
  set g := gPrime (act G (ket 0)) with hg
  have hg1 : ‖g‖ = 1 := norm_gPrime (AA.norm_act_ket_zero hG)
  have hM : Program.eval (boxes G U) (coreProg a s φ) = QSP.hatV u θ φ := by
    rw [eval_coreProg hG hU]
    exact QSP.evalAt_program hN hdec φ
  have hblock : block (Program.eval (boxes G U) (simProg a s φ)) =
      sig g (∑ l, QSP.plusEntry (QSP.qspSeq φ (θ l)) • SVD.outer (u l) (u l)) := by
    rw [eval_simProg, hM, block_conj, act_gPrep_gPrep, embed_regroup, gPrime,
      sig_tensor_submatrix, QSP.hatV_eq]
    congr 1
    exact QSP.plusBlock_diagSum u _
  have herrOp : ∀ ψ : State s, ‖ψ‖ = 1 →
      ‖act (block (Program.eval (boxes G U) (simProg a s φ)) - evolution H t) ψ‖ ≤ 8 * ε := by
    intro ψ hψ
    have hid := sig_vIdeal hSF hH hdec t
    have hdiff : block (Program.eval (boxes G U) (simProg a s φ)) - evolution H t =
        sig g (∑ l, (QSP.plusEntry (QSP.qspSeq φ (θ l)) -
          Complex.exp (Complex.I * ((-(t * Real.sin (θ l)) : ℝ) : ℂ))) •
            SVD.outer (u l) (u l)) := by
      rw [hblock, ← hid, ← sig_sub, QSP.vIdeal, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun l _ => (sub_smul _ _ _).symm
    rw [hdiff, act_sig]
    refine (norm_mv_ancIn_le hg1 _).trans ?_
    exact QSP.norm_act_diag_le u (by rw [norm_tensor, hg1, hψ, one_mul]) (by positivity)
      fun l => herr (θ l)
  intro ψ hψ
  have hm := measProj_block (Program.eval (boxes G U) (simProg a s φ)) ψ
  refine ⟨hm, ?_, herrOp ψ hψ⟩
  rw [prob, hm, norm_tensor, norm_ket, one_mul]
  have hE : ‖act (evolution H t) ψ‖ = 1 := by
    rw [evolution, AA.norm_act_unitary (HAMSIM.exp_mem_unitary hH t), hψ]
  set B := block (Program.eval (boxes G U) (simProg a s φ)) with hB
  have h1 : ‖act (evolution H t) ψ‖ ≤ ‖act B ψ‖ + ‖act (B - evolution H t) ψ‖ := by
    have e : act (evolution H t) ψ = act B ψ - act (B - evolution H t) ψ := by
      rw [AA.act_sub, _root_.sub_apply]
      abel
    rw [e]
    exact norm_sub_le _ _
  have h2 := herrOp ψ hψ
  rw [hE] at h1
  by_cases h8 : 1 - 8 * ε ≤ 0
  · have : 0 ≤ ‖act B ψ‖ ^ 2 := by positivity
    linarith
  · push Not at h8
    have h3 : 1 - 8 * ε ≤ ‖act B ψ‖ := by linarith
    have h4 := pow_le_pow_left₀ h8.le h3 2
    nlinarith [sq_nonneg ε]

/-- **LC16 Theorem 1**, without its gate count and without optimality. -/
theorem theorem1 : Theorem1 := by
  intro a s t ε hε
  obtain ⟨-, hb, -⟩ := qSpec t ε hε
  obtain ⟨φ, hφ⟩ := QSP.core (even_two_mul (degreeQ t ε)) (aUse t ε (degreeQ t ε))
    (cUse t ε (degreeQ t ε)) ε
  have h0 : Complex.exp (Complex.I * (((fun x : ℝ => -(t * Real.sin x)) 0 : ℝ) : ℂ)) = 1 := by
    simp
  obtain ⟨herr, -⟩ := hφ _ h0 (approximates hb)
  exact ⟨simProg a s φ, calls_simProg φ, queries_simProg φ, fun H G U hSF hH =>
    simulates hε (even_two_mul _) φ herr hSF hH⟩

/-- **LC16 Corollary 16**, from Theorem 1 at the time `‖α‖₁ t` and item `LCUEXACT`. -/
theorem corollary16 : Corollary16 := by
  intro b s w t ε hε
  obtain ⟨P, h1, h2, hP⟩ := theorem1 b s (w * t) ε hε
  refine ⟨P, h1, h2, fun m α V A hm h0 hne hV hA hprep hw hH => ?_⟩
  have hSF := (LCUEXACT.statement.1 m b s α V A hm h0 hne hV hA hprep).2.2.1
  rw [hw] at hSF
  have hw0 : w ≠ 0 := by
    intro hz
    apply hne
    funext i
    have hs : ∑ i, |α i| = 0 := by rw [← LCUEXACT.normOne, hw, hz]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (α i)).1 hs i (Finset.mem_univ i)
    exact abs_eq_zero.1 this
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw0
  have hH' : (((w : ℂ))⁻¹ • LCUEXACT.lcu α V).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, hH.eq]
    congr 1
    simp
  have he : evolution (((w : ℂ))⁻¹ • LCUEXACT.lcu α V) (w * t) = evolution (LCUEXACT.lcu α V) t := by
    rw [evolution, evolution, smul_smul]
    congr 2
    push_cast
    field_simp
  intro ψ hψ
  have := hP _ A (LCUEXACT.select b V) hSF hH' ψ hψ
  rwa [he] at this

/-- The statement of item `QUBSIM`. -/
theorem statement : Statement :=
  ⟨qSpec, qBound, truncation, theorem1, corollary16⟩

end

end QCertBench.QUBSIM
