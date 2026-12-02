import QCertBench.FVDG.Statement
import QCertBench.UHLMANN.Main

/-!
# FVDG: the route lemmas

Lemmas that later items can reuse, on the way to TQI Theorem 3.33:
* `l2_opNorm_le_one_of_mem`: a unitary matrix has spectral norm at most `1`;
* `exists_unitary_trace_eq`: the other side of **TQI (1.182)**, a unitary `W` with
  `Tr(WX) = ‖X‖₁` (from SVD's polar decomposition);
* `traceNorm_trB_le`: **TQI (1.183)**, `‖Tr_Y X‖₁ ≤ ‖X‖₁`, on DENSITY's joined qubit registers;
* `traceNorm_ge_trace_sq`: **TQI Lemma 3.34**, `‖P₀ − P₁‖₁ ≥ ‖√P₀ − √P₁‖₂² = Tr(√P₀ − √P₁)²`
  for positive semidefinite `P₀`, `P₁`, by TQI's proof;
* `exists_isometry_qubits`: a coordinate isometry `ℂ^ι → ℂ^{2^m}` for every finite `ι`.
-/

namespace QCertBench.FVDG

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY
  QCertBench.HELSTROM QCertBench.SVD QCertBench.UHLMANN
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

section Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix has spectral norm at most `1`: `‖U‖² = ‖U*U‖ = ‖1‖ ≤ 1`. -/
lemma l2_opNorm_le_one_of_mem {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_mul_self_of_mem hU] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := l2_opNorm_one_le
  have h0 := norm_nonneg U
  nlinarith

/-- The other side of **TQI (1.182)**: some unitary `W` has `Tr(WX) = ‖X‖₁`. With the polar
decomposition `X = S √(X*X)` (SVD's `exists_polar`), `W = S*`. -/
lemma exists_unitary_trace_eq (X : Matrix ι ι ℂ) :
    ∃ W ∈ unitaryGroup ι ℂ, trace (W * X) = (traceNorm X : ℂ) := by
  obtain ⟨S, hS, hX⟩ := SVD.exists_polar X
  refine ⟨Sᴴ, ?_, ?_⟩
  · rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hS
  · nth_rw 1 [hX]
    rw [← Matrix.mul_assoc, conjTranspose_mul_self_of_mem hS, Matrix.one_mul,
      trace_sqrt_eq_traceNorm]

/-- `|Tr(MX)| ≤ ‖X‖₁` for a matrix `M` with `‖M‖ ≤ 1` (HELSTROM's Hölder inequality). -/
lemma norm_trace_mul_le {M : Matrix ι ι ℂ} (hM : ‖M‖ ≤ 1) (X : Matrix ι ι ℂ) :
    ‖trace (M * X)‖ ≤ traceNorm X := by
  have h := norm_hsInner_le Mᴴ X
  rw [hsInner, conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hM (traceNorm_nonneg X)).trans_eq (one_mul _))

end Unitary

section PartialTrace

variable {m n : ℕ}

/-- `Tr_Y` is additive: `Tr_Y(X − X') = Tr_Y X − Tr_Y X'`. -/
lemma trB_sub (X X' : Op (m + n)) : trB (X - X') = trB X - trB X' := by
  rw [← trBₗ_apply, ← trBₗ_apply, ← trBₗ_apply, map_sub]

/-- `W ⊗ 1` is unitary when `W` is. -/
lemma kron_one_mem {W : Op m} (hW : W ∈ unitaryGroup (Qubits m) ℂ) :
    kron W (1 : Op n) ∈ unitaryGroup (Qubits (m + n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, kron_conjTranspose, kron_mul_kron,
    conjTranspose_one, Matrix.one_mul, mul_conjTranspose_self_of_mem hW, kron_one_one]

/-- **TQI (1.183)**: the trace norm does not increase under partial tracing,
`‖Tr_Y X‖₁ ≤ ‖X‖₁`, for every operator `X` on the joined registers. TQI's derivation: with a
unitary `W` attaining `‖Tr_Y X‖₁ = Tr(W Tr_Y X)` (1.182), `Tr(W Tr_Y X) = Tr((W ⊗ 1)X)`, and
`W ⊗ 1` is unitary, so the Hölder inequality bounds it by `‖X‖₁`. -/
theorem traceNorm_trB_le (X : Op (m + n)) : traceNorm (trB X) ≤ traceNorm X := by
  obtain ⟨W, hW, hWX⟩ := exists_unitary_trace_eq (trB X)
  have h := norm_trace_mul_le (l2_opNorm_le_one_of_mem (kron_one_mem (n := n) hW)) X
  rw [trace_kron_one_mul, hWX, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)] at h
  exact h

end PartialTrace

section Lemma334

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign function with `sgn 0 = 1`. On a Hermitian `H`, `sgn(H)` is TQI's `Π₀ − Π₁` of
(3.215) on the image of `H` and the identity on its kernel. -/
private def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma sgn_mul_self (x : ℝ) : sgn x * sgn x = 1 := by
  unfold sgn
  split_ifs <;> norm_num

private lemma sgn_mul_id (x : ℝ) : sgn x * x = |x| := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]
    ring

/-- The sign matrix of a Hermitian `H`: `M = sgn(H)` has `M*M = 1`, so `‖M‖ ≤ 1`, and
`MH = HM = |H|`. -/
private lemma sign_matrix {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ M : Matrix ι ι ℂ, ‖M‖ ≤ 1 ∧ M * H = cfc (fun x : ℝ => |x|) H ∧
      H * M = cfc (fun x : ℝ => |x|) H := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ H) := fun f =>
    (finite_real_spectrum (A := H)).continuousOn f
  have hMH : (cfc sgn H)ᴴ = cfc sgn H := by
    have : IsSelfAdjoint (cfc sgn H) := cfc_predicate sgn H
    rwa [IsSelfAdjoint, star_eq_conjTranspose] at this
  have hMM : cfc sgn H * cfc sgn H = 1 := by
    rw [← cfc_mul sgn sgn H (hc _) (hc _)]
    have : (fun x : ℝ => sgn x * sgn x) = fun _ => 1 := funext sgn_mul_self
    rw [this, cfc_const_one ℝ H]
  have hU : cfc sgn H ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hMH, hMM]
  have hAbs : cfc sgn H * H = cfc (fun x : ℝ => |x|) H := by
    rw [show cfc sgn H * H = cfc sgn H * cfc (fun x : ℝ => x) H by rw [cfc_id' ℝ H]]
    rw [← cfc_mul _ _ H (hc _) (hc _)]
    exact congrArg (fun f => cfc f H) (funext sgn_mul_id)
  have hAbs' : H * cfc sgn H = cfc (fun x : ℝ => |x|) H := by
    rw [show H * cfc sgn H = cfc (fun x : ℝ => x) H * cfc sgn H by rw [cfc_id' ℝ H]]
    rw [← cfc_mul _ _ H (hc _) (hc _)]
    exact congrArg (fun f => cfc f H) (funext fun x => by rw [mul_comm, sgn_mul_id])
  exact ⟨cfc sgn H, l2_opNorm_le_one_of_mem hU, hAbs, hAbs'⟩

/-- `|H| + H` is positive semidefinite for a Hermitian `H` (TQI's `2Q₀` of (3.214)). -/
private lemma posSemidef_abs_add {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (cfc (fun x : ℝ => |x|) H + H).PosSemidef := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ H) := fun f =>
    (finite_real_spectrum (A := H)).continuousOn f
  have h : cfc (fun x : ℝ => |x| + x) H = cfc (fun x : ℝ => |x|) H + H := by
    rw [cfc_add (a := H) (fun x : ℝ => |x|) (fun x : ℝ => x) (hc _) (hc _), cfc_id' ℝ H]
  rw [← h, ← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg fun x _ => by have := neg_abs_le x; linarith

/-- `|H| − H` is positive semidefinite for a Hermitian `H` (TQI's `2Q₁` of (3.214)). -/
private lemma posSemidef_abs_sub {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (cfc (fun x : ℝ => |x|) H - H).PosSemidef := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ H) := fun f =>
    (finite_real_spectrum (A := H)).continuousOn f
  have h : cfc (fun x : ℝ => |x| - x) H = cfc (fun x : ℝ => |x|) H - H := by
    rw [cfc_sub (fun x : ℝ => |x|) (fun x : ℝ => x) H (hc _) (hc _), cfc_id' ℝ H]
  rw [← h, ← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg fun x _ => by have := le_abs_self x; linarith

/-- **TQI Lemma 3.34**, (3.213), by TQI's proof (3.214)–(3.218): for positive semidefinite
`P₀`, `P₁` with square roots `R₀ = √P₀`, `R₁ = √P₁`, `‖P₀ − P₁‖₁ ≥ Tr(R₀ − R₁)²`, which is
`‖√P₀ − √P₁‖₂²` since `R₀ − R₁` is Hermitian. With `H = R₀ − R₁`, `K = R₀ + R₁` and the sign
matrix `M` of `H` (`‖M‖ ≤ 1`, `MH = HM = |H|`):
`‖P₀ − P₁‖₁ ≥ Re Tr(M(P₀ − P₁)) = Re Tr(|H|K) ≥ Re Tr(H²)`, using
`2(P₀ − P₁) = HK + KH` (3.216) and `Tr(|H|K) − Tr(H²) = Tr((|H| − H)R₀) + Tr((|H| + H)R₁) ≥ 0`
(3.218). -/
theorem traceNorm_ge_trace_sq {P₀ P₁ : Matrix ι ι ℂ} (h₀ : P₀.PosSemidef) (h₁ : P₁.PosSemidef) :
    (trace ((cfc Real.sqrt P₀ - cfc Real.sqrt P₁) * (cfc Real.sqrt P₀ - cfc Real.sqrt P₁))).re ≤
      traceNorm (P₀ - P₁) := by
  have hR₀p : (cfc Real.sqrt P₀).PosSemidef := posSemidef_sqrt h₀
  have hR₁p : (cfc Real.sqrt P₁).PosSemidef := posSemidef_sqrt h₁
  rw [show P₀ - P₁ = cfc Real.sqrt P₀ * cfc Real.sqrt P₀ - cfc Real.sqrt P₁ * cfc Real.sqrt P₁ by
    rw [sqrt_mul_sqrt h₀, sqrt_mul_sqrt h₁]]
  generalize cfc Real.sqrt P₀ = R₀ at hR₀p ⊢
  generalize cfc Real.sqrt P₁ = R₁ at hR₁p ⊢
  have hH : (R₀ - R₁).IsHermitian := hR₀p.isHermitian.sub hR₁p.isHermitian
  obtain ⟨M, hM, hMH, hHM⟩ := sign_matrix hH
  have hA := posSemidef_abs_add hH
  have hA' := posSemidef_abs_sub hH
  have hAH : (cfc (fun x : ℝ => |x|) (R₀ - R₁))ᴴ = cfc (fun x : ℝ => |x|) (R₀ - R₁) := by
    have : IsSelfAdjoint (cfc (fun x : ℝ => |x|) (R₀ - R₁)) := cfc_predicate _ _
    rwa [IsSelfAdjoint, star_eq_conjTranspose] at this
  generalize cfc (fun x : ℝ => |x|) (R₀ - R₁) = A at hMH hHM hA hA' hAH
  generalize hHdef : R₀ - R₁ = H at hH hMH hHM hA hA' hAH ⊢
  -- (3.216): `2(P₀ − P₁) = HK + KH`.
  have hsplit : (2 : ℂ) • (R₀ * R₀ - R₁ * R₁) = H * (R₀ + R₁) + (R₀ + R₁) * H := by
    rw [← hHdef]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, two_smul]
    abel
  -- `Tr(M(P₀ − P₁)) = Tr(|H|K)`.
  have htr : (2 : ℂ) • trace (M * (R₀ * R₀ - R₁ * R₁)) = (2 : ℂ) • trace (A * (R₀ + R₁)) := by
    rw [← trace_smul, ← Matrix.mul_smul, hsplit, Matrix.mul_add, trace_add, ← Matrix.mul_assoc,
      hMH, trace_mul_cycle' M (R₀ + R₁) H, ← Matrix.mul_assoc H M, hHM, two_smul]
  have htr' : trace (M * (R₀ * R₀ - R₁ * R₁)) = trace (A * (R₀ + R₁)) := by
    simp only [smul_eq_mul] at htr
    exact mul_left_cancel₀ two_ne_zero htr
  -- (3.218): `Tr(|H|K) − Tr(H²) = Tr((|H| − H)R₀) + Tr((|H| + H)R₁) ≥ 0`.
  have hHH : trace (H * H) = trace (H * R₀) - trace (H * R₁) := by
    rw [← trace_sub, ← Matrix.mul_sub, hHdef]
  have hdiff : trace (A * (R₀ + R₁)) - trace (H * H) =
      hsInner (A - H) R₀ + hsInner (A + H) R₁ := by
    rw [hsInner, hsInner, conjTranspose_sub, conjTranspose_add, hAH, hH.eq, hHH]
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, trace_add, trace_sub]
    ring
  have hnn : 0 ≤ trace (A * (R₀ + R₁)) - trace (H * H) := by
    rw [hdiff]
    exact add_nonneg (hsInner_nonneg hA' hR₀p) (hsInner_nonneg hA hR₁p)
  have hre : (trace (H * H)).re ≤ (trace (A * (R₀ + R₁))).re := by
    have := (Complex.le_def.1 hnn).1
    rw [Complex.zero_re, Complex.sub_re] at this
    linarith
  calc (trace (H * H)).re ≤ (trace (A * (R₀ + R₁))).re := hre
    _ = (trace (M * (R₀ * R₀ - R₁ * R₁))).re := by rw [htr']
    _ ≤ ‖trace (M * (R₀ * R₀ - R₁ * R₁))‖ := Complex.re_le_norm _
    _ ≤ traceNorm (R₀ * R₀ - R₁ * R₁) := norm_trace_mul_le hM _

end Lemma334

section Isometry

/-- A coordinate isometry `V : ℂ^ι → ℂ^{2^m}` (`V*V = 1`) into the register of `m = |ι|` qubits,
which has at least `|ι|` basis states. -/
lemma exists_isometry_qubits (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ V : Matrix (Qubits (Fintype.card ι)) ι ℂ, Vᴴ * V = 1 := by
  have h : Fintype.card ι ≤ Fintype.card (Qubits (Fintype.card ι)) := by
    rw [card_qubits]
    exact Nat.lt_two_pow_self.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨(1 : Matrix (Qubits (Fintype.card ι)) (Qubits (Fintype.card ι)) ℂ).submatrix id e, ?_⟩
  rw [conjTranspose_submatrix, conjTranspose_one]
  calc (1 : Matrix (Qubits (Fintype.card ι)) (Qubits (Fintype.card ι)) ℂ).submatrix e id *
        (1 : Matrix (Qubits (Fintype.card ι)) (Qubits (Fintype.card ι)) ℂ).submatrix id e
      = ((1 : Matrix (Qubits (Fintype.card ι)) (Qubits (Fintype.card ι)) ℂ) * 1).submatrix e e :=
        (submatrix_mul _ _ e id e Function.bijective_id).symm
    _ = 1 := by simp

/-- A density operator stays one under an isometry: `VρV*` is positive semidefinite with
`Tr(VρV*) = Tr ρ = 1`. -/
lemma isDensity_isometry_conj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) :
    IsDensity (V * ρ * Vᴴ) :=
  ⟨hρ.1.mul_mul_conjTranspose_same V, by rw [trace_isometry_conj hV, hρ.2]⟩

end Isometry

end

end QCertBench.FVDG
