import QCertBench.ROAA.Trace
import QCertBench.OAA2D.Sanity
import QCertBench.LCUEXACT.Main

/-!
# ROAA: sanity checks

1. **The hypotheses hold together.** `setup_of_unitary`: every unitary `W`, on any number of ancillas
   including `a = 0`, and every `s > 0` satisfy `Setup` with `Ũ = s (⟨0| ⊗ 𝟙)W(|0⟩ ⊗ 𝟙)`.
   `setup_scalar`, `hyps_hold`: for every `a = 1 + k`, `n`, unitary `V` and `0 < c < s` there is a
   unitary `W` with `Setup W (cV) s`, so `Ũ` need not be unitary, and `‖Ũ − V‖ ≤ δ`, `|s − 2| ≤ δ` hold
   for `δ = max(|c − 1|, |s − 2|)`, which takes every small positive value.
   `setup_lcu`: the source's own construction (6)–(9), through LCUEXACT.
2. **The printed forms.** `polyM_two`: at `s = 2` the operator of (14) is the edge's
   `(3/2)Ũ − (1/2)ŨŨ†Ũ`. `polyM_sin_three`: for `Ũ = (s sin θ)V`, it is `sin(3θ)V`, the `|0⟩` part of
   BCCKS Lemma 3.6's (7) at `ℓ = 1`.
3. **`‖ŨŨ† − 𝟙‖` needs a range** (`unitarity_not_linear`): no linear bound holds for all `δ`.
4. **`R`** (`reflP_eq_neg_reflection`, block `refl`): `𝟙 − 2P` is minus Mathlib's reflection in the range
   of `P`.
5. **`a = 0`** (`zeroProj_zero`, `ampA_zero`, `delta_ge_half_of_zero`): `P = 𝟙`, `A = −W`, and the
   hypotheses force `δ ≥ ½`.
6. **The norm in (16)** (`norm_le_traceNorm`): the operator norm is at most the trace norm.
-/

namespace QCertBench.ROAA

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QUBITIZATION
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {a n : ℕ}

/-! ## 1. The hypotheses hold together -/

/-- Every unitary `W` and every `s > 0` satisfy `Setup` with `Ũ = s (⟨0| ⊗ 𝟙)W(|0⟩ ⊗ 𝟙)`, for any
number of ancillas. -/
theorem setup_of_unitary {W : Op (a + n)} (hW : W ∈ unitaryGroup (Qubits (a + n)) ℂ) {s : ℝ}
    (hs : 0 < s) : Setup W (((s : ℝ) : ℂ) • block W) s := by
  refine ⟨hW, hs, ?_⟩
  have hs0 : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]

/-- For every `a = 1 + k`, `n`, unitary `V` and `0 < c < s`: a unitary `W` with `Setup W (cV) s`. It is
item `OAA2D`'s operator with `p = (c/s)²`. -/
theorem setup_scalar (k n : ℕ) {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) {c s : ℝ} (hc : 0 < c)
    (hcs : c < s) : ∃ W : Op ((1 + k) + n), Setup W ((c : ℂ) • V) s := by
  have hs : 0 < s := hc.trans hcs
  have hx : 0 < c / s := div_pos hc hs
  have hx1 : c / s < 1 := (div_lt_one hs).2 hcs
  have hp : 0 < (c / s) ^ 2 := by positivity
  have hp1 : (c / s) ^ 2 < 1 := by nlinarith
  obtain ⟨W, hW⟩ := OAA2D.setup_holds k n hp hp1 hV
  refine ⟨W, hW.1, hs, ?_⟩
  have hs0 : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hb : ∀ ψ : State n, ‖ψ‖ = 1 → act (block W) ψ = ((c / s : ℝ) : ℂ) • act V ψ := by
    intro ψ hψ
    obtain ⟨Φ, hΦ⟩ := hW.2.2.2.2 ψ hψ
    rw [OAA2D.act_block_of_split hΦ, Real.sqrt_sq hx.le]
  have hm : block W = ((c / s : ℝ) : ℂ) • V := by
    ext x y
    have h := congrArg (fun φ : State n => φ x) (hb (ket y) (OAA2D.norm_ket_label y))
    simpa [act_ket] using h
  rw [hm, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **All hypotheses of `Eq15` and `Eq16` hold together**, for every `a = 1 + k`, every `n`, every
unitary `V` and every `0 < c < s`, with `Ũ = cV`, `U = V`. -/
theorem hyps_hold (k n : ℕ) {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) {c s δ : ℝ} (hc : 0 < c)
    (hcs : c < s) (h1 : |c - 1| ≤ δ) (h2 : |s - 2| ≤ δ) :
    ∃ W : Op ((1 + k) + n), Setup W ((c : ℂ) • V) s ∧ ‖(c : ℂ) • V - V‖ ≤ δ ∧ |s - 2| ≤ δ := by
  obtain ⟨W, hW⟩ := setup_scalar k n hV hc hcs
  refine ⟨W, hW, ?_, h2⟩
  have hn : ‖V‖ = 1 := CStarRing.norm_of_mem_unitary hV
  have : (c : ℂ) • V - V = ((c - 1 : ℝ) : ℂ) • V := by
    rw [sub_eq_add_neg, Complex.ofReal_sub, sub_smul]
    simp [sub_eq_add_neg]
  rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [hn, mul_one]
  exact h1

/-- **The source's construction (6)–(9).** LCUEXACT's `(B† ⊗ 𝟙) select(V) (B ⊗ 𝟙)` satisfies `Setup` with
`Ũ = ∑β_jV_j` and `s = ∑β_j`. -/
theorem setup_lcu {m b : ℕ} {β : Fin m → ℝ} {V : Fin m → Op n} {B : Op b} (hm : m ≤ 2 ^ b)
    (hβ : ∀ i, 0 ≤ β i) (hβ0 : β ≠ 0) (hV : ∀ i, V i ∈ unitaryGroup (Qubits n) ℂ)
    (hB : B ∈ unitaryGroup (Qubits b) ℂ) (hBk : act B (ket 0) = LCUEXACT.prepState b β) :
    Setup (LCUEXACT.lcuOp B (LCUEXACT.select b V)) (LCUEXACT.lcu β V) (LCUEXACT.normOne β) :=
  (setupIff _ _ _ _ _).2 (LCUEXACT.statement.1 m b n β V B hm hβ hβ0 hV hB hBk).2.2.2.1

/-! ## 2. The printed forms -/

/-- At `s = 2`: the library edge's `(3/2)Ũ − (1/2)ŨŨ†Ũ`, since `4/2³ = 1/2`. -/
theorem polyM_two (Ut : Op n) :
    polyM 2 Ut = ((3 / 2 : ℝ) : ℂ) • Ut - ((1 / 2 : ℝ) : ℂ) • (Ut * Utᴴ * Ut) := by
  rw [polyM]
  norm_num

/-- For `Ũ = (s sin θ)V` with `V` unitary: `(3/s)Ũ − (4/s³)ŨŨ†Ũ = sin(3θ)V`, which is the `|0⟩` part of
BCCKS Lemma 3.6's (7) at `ℓ = 1`. -/
theorem polyM_sin_three {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) :
    polyM s (((s * Real.sin θ : ℝ) : ℂ) • V) = ((Real.sin (3 * θ) : ℝ) : ℂ) • V := by
  have hVV : V * Vᴴ * V = V := by rw [mul_star_self hV, Matrix.one_mul]
  have hstar : star ((s * Real.sin θ : ℝ) : ℂ) = ((s * Real.sin θ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsC : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [polyM, conjTranspose_smul, hstar]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVV]
  rw [← sub_smul, Real.sin_three_mul]
  congr 1
  push_cast
  field_simp

/-! ## 3. `‖ŨŨ† − 𝟙‖` needs a range -/

/-- No linear bound on `‖ŨŨ† − 𝟙‖` holds for all `δ`, even under `Setup`: for every `C` there are `δ`,
`Ũ = (1 + δ)𝟙` and `s = 2 + δ` with `‖ŨŨ† − 𝟙‖ > Cδ`, for every `a = 1 + k`, `n`. -/
theorem unitarity_not_linear (k n : ℕ) (C : ℝ) :
    ∃ (W : Op ((1 + k) + n)) (Ut : Op n) (s δ : ℝ), Setup W Ut s ∧ ‖Ut - 1‖ ≤ δ ∧ |s - 2| ≤ δ ∧
      C * δ < ‖Ut * Utᴴ - 1‖ := by
  have hone : (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ := one_mem _
  set δ : ℝ := max C 0 + 1 with hδ
  have hδ1 : 1 ≤ δ := by rw [hδ]; linarith [le_max_right C 0]
  have hδC : C < δ := by rw [hδ]; linarith [le_max_left C 0]
  have hc : (0 : ℝ) < 1 + δ := by linarith
  obtain ⟨W, hW⟩ := setup_scalar k n hone hc (show 1 + δ < 2 + δ by linarith)
  have hnone : ‖(1 : Op n)‖ = 1 := norm_of_mem hone
  refine ⟨W, ((1 + δ : ℝ) : ℂ) • 1, 2 + δ, δ, hW, ?_, ?_, ?_⟩
  · have h : ((1 + δ : ℝ) : ℂ) • (1 : Op n) - 1 = ((δ : ℝ) : ℂ) • 1 := by
      push_cast
      module
    rw [h, norm_smul, hnone, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  · rw [add_sub_cancel_left, abs_of_pos (by linarith)]
  · have h : ((1 + δ : ℝ) : ℂ) • (1 : Op n) * (((1 + δ : ℝ) : ℂ) • (1 : Op n))ᴴ - 1 =
        ((2 * δ + δ ^ 2 : ℝ) : ℂ) • 1 := by
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_one]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      push_cast
      rw [sub_eq_iff_eq_add]
      module
    rw [h, norm_smul, hnone, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith

/-! ## 4. `R` -/

/-- **Block `refl`.** `R = 𝟙 − 2P` is minus Mathlib's reflection in the range of `P`; OAA's `R` is that
reflection. -/
theorem reflP_eq_neg_reflection (φ : State (a + n)) :
    act (reflP a n) φ = -(OAA.ancZero a n).reflection φ := by
  rw [reflP_eq, AA.act_neg, _root_.neg_apply, OAA.reflR_eq_reflection]

/-! ## 5. No ancilla -/

/-- With no ancilla, `P = 𝟙`. -/
theorem zeroProj_zero (n : ℕ) : zeroProj 0 n = 1 := by
  have hz : ∀ z : Qubits (0 + n), z = Fin.append 0 (fun j => z (Fin.natAdd 0 j)) := fun z => by
    conv_lhs => rw [← DENSITY.append_split z]
    congr 1
    exact Subsingleton.elim _ _
  ext z z'
  rw [zeroProj, mul_apply, Finset.sum_eq_single (fun j => z (Fin.natAdd 0 j))]
  · rw [zeroIn_apply, ite_eq_left (hz z), zeroIn_conjTranspose_apply, ← hz z, one_mul, Matrix.one_apply]
    simp only [eq_comm]
  · intro y _ hy
    rw [zeroIn_apply, ite_eq_right, zero_mul]
    intro h
    apply hy
    funext j
    rw [h, Fin.append_right]
  · simp

/-- With no ancilla, `A = −W`, which is (14) with `Ũ/s = W`. -/
theorem ampA_zero {W : Op (0 + n)} (hW : W ∈ unitaryGroup (Qubits (0 + n)) ℂ) : ampA W = -W := by
  have hR : reflP 0 n = -1 := by
    rw [reflP, zeroProj_zero, two_smul]
    abel
  rw [ampA, hR]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg]
  rw [mul_star_self hW, Matrix.one_mul]

/-- With no ancilla the hypotheses of (15) force `δ ≥ ½`. -/
theorem delta_ge_half_of_zero {W : Op (0 + n)} {Ut U : Op n} {s δ : ℝ} (h : Setup W Ut s)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hE : ‖Ut - U‖ ≤ δ) (hs : |s - 2| ≤ δ) : 1 / 2 ≤ δ := by
  have hB : block W ∈ unitaryGroup (Qubits n) ℂ := by
    refine mem_unitaryGroup_iff'.2 ?_
    have h1 := block_chain Wᴴ 1 W
    rw [zeroProj_zero, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, star_mul_self h.1, block_one,
      Matrix.mul_one, block_conjTranspose] at h1
    rw [star_eq_conjTranspose, ← h1]
  have hs0 : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.2.1.ne'
  have hUt : Ut = ((s : ℝ) : ℂ) • block W := by
    rw [h.2.2, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have hn : ‖Ut‖ = s := by
    rw [hUt, norm_smul, norm_of_mem hB, mul_one, Complex.norm_real, Real.norm_of_nonneg h.2.1.le]
  have h1 := norm_sub_norm_le Ut U
  rw [hn, norm_of_mem hU] at h1
  linarith [(abs_le.1 hs).1]

/-! ## 6. The norm in (16) -/

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open QCertBench.SVD QCertBench.TRACEDIST QCertBench.HELSTROM in
/-- `‖X‖ ≤ ‖X‖₁`, so (16) in trace norm gives it in operator norm too. -/
theorem norm_le_traceNorm (X : Matrix ι ι ℂ) : ‖X‖ ≤ traceNorm X := by
  have hout : ∀ y v : EuclideanSpace ℂ ι, ‖outer y v‖ ≤ ‖y‖ * ‖v‖ := fun y v => by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (outer y v) x =
        (inner ℂ v x) • y := by
      ext i
      change (outer y v *ᵥ x.ofLp) i = _
      rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [outer, of_apply, RCLike.inner_apply, RCLike.star_def]
      ring
    rw [hact, norm_smul, mul_comm]
    have := norm_inner_le_norm (𝕜 := ℂ) v x
    nlinarith [norm_nonneg y]
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (traceNorm_nonneg X) fun v => ?_
  set y := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) X v with hy
  have hkey : hsInner (outer y v) X = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    have hc : (outer y v)ᴴ = outer v y := by
      ext i j
      simp [outer, mul_comm]
    rw [hsInner, hc, trace_mul_comm, trace_mul_outer]
    have h : (EuclideanSpace.equiv ι ℂ).symm (X *ᵥ v.ofLp) = y := rfl
    rw [h, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hH := norm_hsInner_le (outer y v) X
  rw [hkey, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hH
  have hb : ‖y‖ ^ 2 ≤ ‖y‖ * ‖v‖ * traceNorm X :=
    hH.trans (mul_le_mul_of_nonneg_right (hout y v) (traceNorm_nonneg X))
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]
    have := traceNorm_nonneg X
    positivity
  · nlinarith

end Norm

end

end QCertBench.ROAA
