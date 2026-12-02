import QCertBench.DIAMOND.Output

/-!
# DIAMOND: Hermitian-preserving maps (TQI Lemma 3.50, Theorem 3.51; KLLR17 (6))

* `IsHermitianPreserving.map_conjTranspose`: TQI Theorem 2.25, 1 ⇒ 2, `Φ(M*) = Φ(M)*`, by TQI's
  proof (2.111)–(2.112);
* `map_conjTranspose_of_cp`, `channelDifference`: completely positive maps commute with `*` (their
  Kraus form, CPTP's Theorem 2.22), so their differences are Hermitian preserving (TQI p. 178);
* `traceNorm_pinch`: `‖P₀*OP₁‖₁ + ‖P₁*OP₀‖₁ ≤ ‖O‖₁` for isometries `P₀`, `P₁` with orthogonal ranges,
  by the duality (1.182); it gives TQI's (3.286), `‖(Φ ⊗ 1)(H)‖₁ ≥ ‖Φ(X)‖₁`;
* `exists_pure_ge`: Lemma 3.50 and the proof of Theorem 3.51, with `Z = ℂ²` (here the second
  factor of `X × Fin 2`) and Lemma 3.45;
* `pureInputs`, `kimmelForm`: the claims `PureInputs` and `KimmelForm`.
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.FIDELITY
  QCertBench.DENSITY QCertBench.SVD
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

noncomputable section

universe c

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## Hermitian-preserving maps -/

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **TQI Theorem 2.25, 1 ⇒ 2**: `Φ(M*) = Φ(M)*` for a Hermitian-preserving `Φ`, by writing `M`
through the Hermitian `M + M*` and `i(M − M*)`. -/
theorem IsHermitianPreserving.map_conjTranspose {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    (h : IsHermitianPreserving Φ) (M : Matrix X X ℂ) : Φ Mᴴ = (Φ M)ᴴ := by
  have hH : (M + Mᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hK : (Complex.I • (M - Mᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have e1 : Mᴴ = (1 / 2 : ℂ) • (M + Mᴴ) + (Complex.I / 2) • (Complex.I • (M - Mᴴ)) := by
    ext i j
    simp only [conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    linear_combination (-(M i j - star (M j i)) / 2) * Complex.I_sq
  have e2 : M = (1 / 2 : ℂ) • (M + Mᴴ) - (Complex.I / 2) • (Complex.I • (M - Mᴴ)) := by
    ext i j
    simp only [conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    linear_combination ((M i j - star (M j i)) / 2) * Complex.I_sq
  have s1 : star (1 / 2 : ℂ) = 1 / 2 := by apply Complex.ext <;> simp
  have s2 : star (Complex.I / 2) = -(Complex.I / 2) := by
    apply Complex.ext <;> norm_num
  set H := M + Mᴴ with hHdef
  set K := Complex.I • (M - Mᴴ) with hKdef
  conv_lhs => rw [e1]
  conv_rhs => rw [e2]
  simp only [map_add, map_sub, map_smul]
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, (h H hH).eq, (h K hK).eq, s1, s2,
    neg_smul, sub_neg_eq_add]

omit [Fintype Y] [DecidableEq Y] in
/-- A completely positive map commutes with `*`: `Φ(M) = ∑_c A_c M A_c*` (CPTP's Theorem 2.22,
statement 4). -/
theorem map_conjTranspose_of_cp [Fintype Y] [DecidableEq Y] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    (hΦ : IsCompletelyPositive.{c} Φ) (M : Matrix X X ℂ) : Φ Mᴴ = (Φ M)ᴴ := by
  have ht : (cpConditions.{c, 0, 0} Φ).TFAE := tfae_cp Φ
  obtain ⟨S, _, A, hr⟩ := (ht.out 1 4).1 hΦ
  rw [hr Mᴴ, hr M, conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The claim `ChannelDifference`** (TQI p. 178 with Theorem 2.25). -/
theorem channelDifference : ChannelDifference := by
  intro X Y _ _ _ _ Φ Ψ hΦ hΨ H hH
  have h1 := map_conjTranspose_of_cp hΦ H
  have h2 := map_conjTranspose_of_cp hΨ H
  rw [hH.eq] at h1 h2
  show ((Φ - Ψ) H)ᴴ = (Φ - Ψ) H
  rw [LinearMap.sub_apply, conjTranspose_sub, ← h1, ← h2]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- If `Φ` commutes with `*`, so does `Φ ⊗ 1_{L(Z)}`. -/
theorem tensorId_conjTranspose {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    (h : ∀ M, Φ Mᴴ = (Φ M)ᴴ) (Z : Type*) (N : Matrix (X × Z) (X × Z) ℂ) :
    tensorId Φ Z Nᴴ = (tensorId Φ Z N)ᴴ := by
  ext p q
  rw [tensorId_apply, conjTranspose_apply, tensorId_apply]
  have hb : (Matrix.of fun x x' => Nᴴ (x, p.2) (x', q.2)) =
      (Matrix.of fun x x' => N (x, q.2) (x', p.2))ᴴ := by
    ext x x'
    simp [conjTranspose_apply]
  rw [hb, h, conjTranspose_apply]

/-! ## Pinching -/

/-- `‖P₀*OP₁‖₁ + ‖P₁*OP₀‖₁ ≤ ‖O‖₁` for isometries `P₀`, `P₁` with `P₀*P₁ = 0`: the duals
`S₀`, `S₁` of the two blocks give `B = P₀S₀P₁* + P₁S₁P₀*` with `B*B = P₁P₁* + P₀P₀*`, a projection. -/
theorem traceNorm_pinch {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P₀ P₁ : Matrix m n ℂ} (h₀ : P₀ᴴ * P₀ = 1) (h₁ : P₁ᴴ * P₁ = 1) (h₀₁ : P₀ᴴ * P₁ = 0)
    (O : Matrix m m ℂ) :
    traceNorm (P₀ᴴ * O * P₁) + traceNorm (P₁ᴴ * O * P₀) ≤ traceNorm O := by
  have h₁₀ : P₁ᴴ * P₀ = 0 := by
    have := congrArg conjTranspose h₀₁
    simpa [conjTranspose_mul] using this
  obtain ⟨S₀, hS₀, e₀⟩ := exists_unitary_hsInner_eq (P₀ᴴ * O * P₁)
  obtain ⟨S₁, hS₁, e₁⟩ := exists_unitary_hsInner_eq (P₁ᴴ * O * P₀)
  have r00 : ∀ Z : Matrix n m ℂ, P₀ᴴ * (P₀ * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, h₀, Matrix.one_mul]
  have r11 : ∀ Z : Matrix n m ℂ, P₁ᴴ * (P₁ * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have r01 : ∀ Z : Matrix n m ℂ, P₀ᴴ * (P₁ * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, h₀₁, Matrix.zero_mul]
  have r10 : ∀ Z : Matrix n m ℂ, P₁ᴴ * (P₀ * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, h₁₀, Matrix.zero_mul]
  have rs0 : ∀ Z : Matrix n m ℂ, S₀ᴴ * (S₀ * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hS₀, Matrix.one_mul]
  have rs1 : ∀ Z : Matrix n m ℂ, S₁ᴴ * (S₁ * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hS₁, Matrix.one_mul]
  set B := P₀ * S₀ * P₁ᴴ + P₁ * S₁ * P₀ᴴ with hBdef
  have hBB : Bᴴ * B = P₁ * P₁ᴴ + P₀ * P₀ᴴ := by
    simp only [hBdef, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, r00, r11, r01, r10, rs0, rs1,
      Matrix.mul_zero, add_zero, zero_add]
  have hB : ‖B‖ ≤ 1 := by
    refine norm_le_one_of_idem ?_
    rw [hBB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, r00, r11, r01, r10,
      Matrix.mul_zero, add_zero, zero_add]
  have hB0 : hsInner S₀ (P₀ᴴ * O * P₁) = hsInner (P₀ * S₀ * P₁ᴴ) O := by
    have := hsInner_mul_mul S₀ P₀ᴴ P₁ᴴ O
    simpa using this
  have hB1 : hsInner S₁ (P₁ᴴ * O * P₀) = hsInner (P₁ * S₁ * P₀ᴴ) O := by
    have := hsInner_mul_mul S₁ P₁ᴴ P₀ᴴ O
    simpa using this
  have hsum : hsInner B O = hsInner (P₀ * S₀ * P₁ᴴ) O + hsInner (P₁ * S₁ * P₀ᴴ) O := by
    simp only [hBdef, hsInner, conjTranspose_add, Matrix.add_mul, trace_add]
  calc traceNorm (P₀ᴴ * O * P₁) + traceNorm (P₁ᴴ * O * P₀) = (hsInner B O).re := by
        rw [hsum, Complex.add_re, ← hB0, ← hB1, e₀, e₁, Complex.ofReal_re, Complex.ofReal_re]
    _ ≤ ‖hsInner B O‖ := Complex.re_le_norm _
    _ ≤ traceNorm O := norm_hsInner_le_of_norm_le_one hB

/-! ## Lemma 3.50 and Theorem 3.51 -/

/-- The isometry `a ↦ (a, i)` of `X` into `X × Fin 2` (TQI's `z_i` in (3.284)). -/
def slotIso (i : Fin 2) : Matrix (X × Fin 2) X ℂ :=
  Matrix.of fun p a => if p = (a, i) then 1 else 0

theorem slotIso_mul (i j : Fin 2) :
    (slotIso (X := X) i)ᴴ * slotIso (X := X) j = if i = j then 1 else 0 := by
  ext a b
  simp only [mul_apply, conjTranspose_apply, slotIso, of_apply, apply_ite (star : ℂ → ℂ), star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · simp [hij]

omit [Fintype Y] [DecidableEq Y] in
theorem kron_slotIso_isometry (V : Type*) [Fintype V] [DecidableEq V] (i : Fin 2) :
    ((1 : Matrix V V ℂ) ⊗ₖ slotIso (X := X) i)ᴴ * ((1 : Matrix V V ℂ) ⊗ₖ slotIso (X := X) i) = 1 :=
  one_kronecker_isometry (U := slotIso (X := X) i) (by rw [slotIso_mul]; simp)

omit [Fintype Y] [DecidableEq Y] in
theorem kron_slotIso_orth (V : Type*) [Fintype V] [DecidableEq V] :
    ((1 : Matrix V V ℂ) ⊗ₖ slotIso (X := X) 0)ᴴ * ((1 : Matrix V V ℂ) ⊗ₖ slotIso (X := X) 1) = 0 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, slotIso_mul]
  simp

/-- **Spectral decomposition** of a Hermitian matrix as `∑_k λ_k u_k u_k*` (Mathlib's spectral
theorem; the form of DENSITY's `IsDensity.eq_sum_ketbra`). -/
theorem eq_sum_ketbra_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    H = ∑ k, (hH.eigenvalues k : ℂ) • ketbra (hH.eigenvectorBasis k) := by
  conv_lhs => rw [hH.spectral_theorem]
  ext x y
  simp only [Unitary.conjStarAlgAut_apply, mul_apply, star_apply, diagonal_apply,
    Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketbra,
    of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (RCLike.ofReal (hH.eigenvalues k) : ℂ) = (hH.eigenvalues k : ℂ) from rfl]
  ring

/-- **TQI Lemma 3.50 with Theorem 3.51**: if `Φ` commutes with `*` and `X` is nonempty, some unit
`u ∈ X ⊗ X` has `‖(Φ ⊗ 1_{L(X)})(uu*)‖₁ ≥ |||Φ|||₁`. With a maximizer `M` of `‖(Φ ⊗ 1)(M)‖₁`, the
Hermitian `H = ½ M ⊗ z₀z₁* + ½ M* ⊗ z₁z₀*` ((3.284)) has `‖H‖₁ ≤ 1` and
`‖(Φ ⊗ 1 ⊗ 1)(H)‖₁ ≥ ‖(Φ ⊗ 1)(M)‖₁` ((3.286), by `traceNorm_pinch`); its spectral decomposition
gives a unit eigenvector `x` with `‖(Φ ⊗ 1 ⊗ 1)(xx*)‖₁ ≥ |||Φ|||₁` ((3.288)–(3.290)), and Lemma 3.45
moves `x` to `X ⊗ X` ((3.295)). -/
theorem exists_pure_ge [Nonempty X] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    (hΦ : ∀ M, Φ Mᴴ = (Φ M)ᴴ) :
    ∃ u : EuclideanSpace ℂ (X × X), ‖u‖ = 1 ∧
      diamondNorm Φ ≤ traceNorm (tensorId Φ X (ketbra u)) := by
  obtain ⟨⟨M₀, hM₀, hval⟩, -⟩ := isGreatest_inducedTraceNorm (tensorId Φ X)
  have hM₀' : traceNorm M₀ ≤ 1 := hM₀
  set T := tensorId Φ X M₀ with hTdef
  have hT : traceNorm T = diamondNorm Φ := hval
  -- the isometries `1 ⊗ R_i`
  set Q₀ := (1 : Matrix X X ℂ) ⊗ₖ slotIso (X := X) 0
  set Q₁ := (1 : Matrix X X ℂ) ⊗ₖ slotIso (X := X) 1
  set P₀ := (1 : Matrix Y Y ℂ) ⊗ₖ slotIso (X := X) 0
  set P₁ := (1 : Matrix Y Y ℂ) ⊗ₖ slotIso (X := X) 1
  -- (3.284)
  set H := (1 / 2 : ℂ) • (Q₀ * M₀ * Q₁ᴴ) + (1 / 2 : ℂ) • (Q₁ * M₀ᴴ * Q₀ᴴ) with hHdef
  have hnorm2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hHn : traceNorm H ≤ 1 := by
    calc traceNorm H ≤ traceNorm ((1 / 2 : ℂ) • (Q₀ * M₀ * Q₁ᴴ)) +
          traceNorm ((1 / 2 : ℂ) • (Q₁ * M₀ᴴ * Q₀ᴴ)) := traceNorm_add_le _ _
      _ = 1 / 2 * traceNorm M₀ + 1 / 2 * traceNorm M₀ := by
          rw [traceNorm_smul, traceNorm_smul, hnorm2,
            traceNorm_isometry_mul_mul (kron_slotIso_isometry (X := X) X 0) (kron_slotIso_isometry (X := X) X 1),
            traceNorm_isometry_mul_mul (kron_slotIso_isometry (X := X) X 1) (kron_slotIso_isometry (X := X) X 0), traceNorm_conjTranspose]
      _ ≤ 1 := by linarith
  have hHh : H.IsHermitian := by
    have s : star (1 / 2 : ℂ) = 1 / 2 := by apply Complex.ext <;> simp
    rw [IsHermitian, hHdef, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, s,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
      add_comm]
    simp only [Matrix.mul_assoc]
  -- (3.285)
  set O := tensorId Φ (X × Fin 2) H with hOdef
  have hO : O = (1 / 2 : ℂ) • (P₀ * T * P₁ᴴ) + (1 / 2 : ℂ) • (P₁ * Tᴴ * P₀ᴴ) := by
    rw [hOdef, hHdef, map_add, map_smul, map_smul, tensorId_conj, tensorId_conj,
      tensorId_conjTranspose hΦ]
  -- (3.286): the lower bound
  have hlow : diamondNorm Φ ≤ traceNorm O := by
    have hp := traceNorm_pinch (kron_slotIso_isometry (X := X) Y 0) (kron_slotIso_isometry (X := X) Y 1) (kron_slotIso_orth (X := X) Y) O
    have r00 : ∀ Z : Matrix (Y × X) (Y × X) ℂ, P₀ᴴ * (P₀ * Z) = Z := fun Z => by
      rw [← Matrix.mul_assoc, kron_slotIso_isometry (X := X) Y 0, Matrix.one_mul]
    have r11 : ∀ Z : Matrix (Y × X) (Y × X) ℂ, P₁ᴴ * (P₁ * Z) = Z := fun Z => by
      rw [← Matrix.mul_assoc, kron_slotIso_isometry (X := X) Y 1, Matrix.one_mul]
    have h10 : P₁ᴴ * P₀ = 0 := by
      have := congrArg conjTranspose (kron_slotIso_orth (X := X) Y)
      simpa [conjTranspose_mul] using this
    have i0 : P₀ᴴ * P₀ = 1 := kron_slotIso_isometry (X := X) Y 0
    have i1 : P₁ᴴ * P₁ = 1 := kron_slotIso_isometry (X := X) Y 1
    have o01 : P₀ᴴ * P₁ = 0 := kron_slotIso_orth (X := X) Y
    have c0 : P₀ᴴ * O * P₁ = (1 / 2 : ℂ) • T := by
      rw [hO]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, r00, i1, o01, Matrix.mul_one, Matrix.mul_zero, smul_zero,
        add_zero]
    have c1 : P₁ᴴ * O * P₀ = (1 / 2 : ℂ) • Tᴴ := by
      rw [hO]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, r11, i0, h10, Matrix.mul_one, Matrix.mul_zero, smul_zero,
        zero_add]
    rw [c0, c1, traceNorm_smul, traceNorm_smul, hnorm2, traceNorm_conjTranspose, hT] at hp
    linarith
  -- (3.287)–(3.290): an eigenvector does at least as well
  set lam := hHh.eigenvalues
  set e := hHh.eigenvectorBasis
  set v : (X × (X × Fin 2)) → ℝ := fun k => traceNorm (tensorId Φ (X × Fin 2) (ketbra (e k)))
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hsuml : ∑ k, |lam k| ≤ 1 := by rw [← traceNorm_of_isHermitian hHh]; exact hHn
  have hv0 : 0 ≤ v k₀ := traceNorm_nonneg _
  have hup : traceNorm O ≤ v k₀ := by
    calc traceNorm O = traceNorm (∑ k, (lam k : ℂ) • tensorId Φ (X × Fin 2) (ketbra (e k))) := by
          congr 1
          rw [hOdef]
          conv_lhs => rw [eq_sum_ketbra_of_isHermitian hHh]
          rw [map_sum]
          simp only [map_smul]
          rfl
      _ ≤ ∑ k, traceNorm ((lam k : ℂ) • tensorId Φ (X × Fin 2) (ketbra (e k))) :=
          traceNorm_sum_le _ _
      _ = ∑ k, |lam k| * v k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ k, |lam k| * v k₀ :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk₀ k (Finset.mem_univ k))
            (abs_nonneg _)
      _ = (∑ k, |lam k|) * v k₀ := by rw [Finset.sum_mul]
      _ ≤ 1 * v k₀ := mul_le_mul_of_nonneg_right hsuml hv0
      _ = v k₀ := one_mul _
  -- (3.295): Lemma 3.45 moves the eigenvector to `X ⊗ X`
  have hcard : Fintype.card X ≤ Fintype.card (X × Fin 2) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨U, hU, u, hu⟩ := exists_isometry_vec (e k₀) hcard
  have hk : ketbra (e k₀) =
      ((1 : Matrix X X ℂ) ⊗ₖ U) * ketbra u * ((1 : Matrix X X ℂ) ⊗ₖ U)ᴴ :=
    outer_eq_conj hu hu
  have hun : ‖u‖ = 1 := by
    have h1 : traceNorm (ketbra (e k₀)) = traceNorm (ketbra u) := by
      rw [hk, traceNorm_isometry_mul_mul (one_kronecker_isometry hU) (one_kronecker_isometry hU)]
    rw [traceNorm_ketbra, traceNorm_ketbra, e.orthonormal.1 k₀, one_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 h1.symm
  refine ⟨u, hun, ?_⟩
  have hvk : v k₀ = traceNorm (tensorId Φ X (ketbra u)) := by
    show traceNorm (tensorId Φ (X × Fin 2) (ketbra (e k₀))) = _
    rw [hk, tensorId_conj, traceNorm_isometry_mul_mul (one_kronecker_isometry hU)
      (one_kronecker_isometry hU)]
  linarith

/-- **The claim `PureInputs`** (TQI Theorem 3.51). -/
theorem pureInputs : PureInputs := by
  intro X Y _ _ _ _ _ Φ hΦ
  obtain ⟨u, hu, hge⟩ := exists_pure_ge hΦ.map_conjTranspose
  have hle : ∀ v : EuclideanSpace ℂ (X × X), ‖v‖ = 1 →
      traceNorm (tensorId Φ X (ketbra v)) ≤ diamondNorm Φ := fun v hv =>
    le_inducedTraceNorm (tensorId Φ X) (by rw [traceNorm_ketbra, hv]; norm_num)
  exact ⟨⟨u, hu, le_antisymm (hle u hu) hge⟩, fun r ⟨v, hv, hr⟩ => hr ▸ hle v hv⟩

/-- **The claim `KimmelForm`** (KLLR17 (6)): the maximum over `k` and density operators on
`X ⊗ ℂ^k` is attained at `k = card X` by a pure state, the image of Theorem 3.51's `u` under an
isometry `X → ℂ^k`; every value is at most `½‖E₁ − E₂‖_⋄` by Theorem 3.46. -/
theorem kimmelForm : KimmelForm := by
  intro X Y _ _ _ _ _ E₁ E₂ h₁ h₂
  have hd := (channelDifference X Y E₁ E₂ h₁.1 h₂.1).map_conjTranspose
  obtain ⟨u, hu, hge⟩ := exists_pure_ge hd
  let f := (Fintype.equivFin X).toEmbedding
  have hE := embedIso_isometry f
  let x : EuclideanSpace ℂ (X × Fin (Fintype.card X)) :=
    WithLp.toLp 2 fun p => ∑ b, embedIso f p.2 b * u (p.1, b)
  have hx : ∀ a z, x (a, z) = ∑ b, embedIso f z b * u (a, b) := fun _ _ => rfl
  have hk : ketbra x = ((1 : Matrix X X ℂ) ⊗ₖ embedIso f) * ketbra u *
      ((1 : Matrix X X ℂ) ⊗ₖ embedIso f)ᴴ := outer_eq_conj hx hx
  have hxn : ‖x‖ = 1 := by
    have h1 : traceNorm (ketbra x) = traceNorm (ketbra u) := by
      rw [hk, traceNorm_isometry_mul_mul (one_kronecker_isometry hE) (one_kronecker_isometry hE)]
    rw [traceNorm_ketbra, traceNorm_ketbra, hu, one_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 h1
  refine ⟨⟨Fintype.card X, ketbra x, isDensity_ketbra hxn, ?_⟩, ?_⟩
  · have hle := le_inducedTraceNorm (tensorId (E₁ - E₂) X) (M := ketbra u)
      (by rw [traceNorm_ketbra, hu]; norm_num)
    have heq : diamondNorm (E₁ - E₂) = traceNorm (tensorId (E₁ - E₂) X (ketbra u)) :=
      le_antisymm hge hle
    have hsub : tensorId E₁ (Fin (Fintype.card X)) (ketbra x) -
        tensorId E₂ (Fin (Fintype.card X)) (ketbra x) =
        tensorId (E₁ - E₂) (Fin (Fintype.card X)) (ketbra x) := by
      rw [tensorId_sub]
      rfl
    rw [diamondDist, traceDist, hsub, hk, tensorId_conj,
      traceNorm_isometry_mul_mul (one_kronecker_isometry hE) (one_kronecker_isometry hE), heq]
  · rintro r ⟨k, ρ, hρ, rfl⟩
    exact traceDist_tensorId_le E₁ E₂ (Fin k) hρ

end

end QCertBench.DIAMOND
