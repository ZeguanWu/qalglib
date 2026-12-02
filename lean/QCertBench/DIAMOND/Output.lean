import QCertBench.DIAMOND.Channel

/-!
# DIAMOND: the trace distance of outputs (the block's last sentence)

* `traceDist_tensorId_le`: with a reference system `Z` of any size, from Theorem 3.46;
* `traceNorm_kronecker_one`, `traceDist_apply_le`: without a reference system (Cam18 (A3)), as the
  case `Z = Unit`;
* `outputBound`, and the claims `ChannelNorm`, `Submultiplicative`, `ChannelComposition`,
  `Subadditive`.
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.FIDELITY QCertBench.DENSITY
open scoped Kronecker ComplexOrder

noncomputable section

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `‖ρ‖₁ = 1` for a density operator. -/
theorem traceNorm_of_isDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensity ρ) : traceNorm ρ = 1 := by
  rw [traceNorm_of_posSemidef hρ.1, hρ.2, Complex.one_re]

/-- **With a reference system**: `D((Φ ⊗ 1)(ρ), (Ψ ⊗ 1)(ρ)) ≤ ½‖Φ − Ψ‖_⋄` for every finite `Z` and
density operator `ρ` on `X ⊗ Z` (TQI Theorem 3.46). -/
theorem traceDist_tensorId_le (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (Z : Type*) [Fintype Z]
    [DecidableEq Z] {ρ : Matrix (X × Z) (X × Z) ℂ} (hρ : IsDensity ρ) :
    traceDist (tensorId Φ Z ρ) (tensorId Ψ Z ρ) ≤ diamondDist Φ Ψ := by
  have h1 : tensorId Φ Z ρ - tensorId Ψ Z ρ = tensorId (Φ - Ψ) Z ρ := by rw [tensorId_sub]; rfl
  have h2 := traceNorm_tensorId_le (Φ - Ψ) ρ
  rw [traceNorm_of_isDensity hρ, mul_one] at h2
  rw [traceDist, diamondDist, h1]
  linarith

omit [DecidableEq X] in
/-- `‖A ⊗ 1_{ℂ^1}‖₁ = ‖A‖₁`: `A ⊗ 1 = EAE*` for the isometry `E = ∑_x e_{(x, ())} e_x*`. -/
theorem traceNorm_kronecker_one (A : Matrix X X ℂ) [DecidableEq X] :
    traceNorm (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) = traceNorm A := by
  let E : Matrix (X × Unit) X ℂ := Matrix.of fun p x => if p.1 = x then 1 else 0
  have hE : Eᴴ * E = 1 := by
    ext a b
    simp [E, mul_apply, conjTranspose_apply, apply_ite (star : ℂ → ℂ), one_apply,
      Fintype.sum_prod_type]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · simp [hab, hab.symm]
  have e : A ⊗ₖ (1 : Matrix Unit Unit ℂ) = E * A * Eᴴ := by
    ext ⟨x, u⟩ ⟨x', u'⟩
    simp [E, mul_apply, conjTranspose_apply, kroneckerMap_apply, apply_ite (star : ℂ → ℂ), ite_mul,
      mul_ite, Finset.sum_ite_eq]
  rw [e, traceNorm_isometry_mul_mul hE hE]

/-- **Without a reference system** (Cam18 (A3)): `D(Φ(ρ), Ψ(ρ)) ≤ ½‖Φ − Ψ‖_⋄`. -/
theorem traceDist_apply_le (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) {ρ : Matrix X X ℂ}
    (hρ : IsDensity ρ) : traceDist (Φ ρ) (Ψ ρ) ≤ diamondDist Φ Ψ := by
  have hρ' : IsDensity (ρ ⊗ₖ (1 : Matrix Unit Unit ℂ)) :=
    ⟨hρ.1.kronecker PosSemidef.one, by rw [trace_kronecker, hρ.2]; simp⟩
  have h := traceDist_tensorId_le Φ Ψ Unit hρ'
  have hs : Φ ρ ⊗ₖ (1 : Matrix Unit Unit ℂ) - Ψ ρ ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      (Φ ρ - Ψ ρ) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    ext p q
    simp [kroneckerMap_apply]
  rw [tensorId_kronecker, tensorId_kronecker, traceDist, hs, traceNorm_kronecker_one] at h
  exact h

/-- **The claim `OutputBound`**. -/
theorem outputBound : OutputBound := fun _ _ _ _ _ _ Φ Ψ =>
  ⟨fun _ hρ => traceDist_apply_le Φ Ψ hρ, fun Z _ _ _ hρ => traceDist_tensorId_le Φ Ψ Z hρ⟩

/-- **The claim `ChannelNorm`** (TQI Proposition 3.44, statement 2). -/
theorem channelNorm : ChannelNorm := fun _ _ _ _ _ _ _ _ hΦ => diamondNorm_channel hΦ

/-- **The claim `Submultiplicative`** (TQI Proposition 3.48, statement 1). -/
theorem submultiplicative : Submultiplicative := fun _ _ _ _ _ _ _ _ _ Φ Ψ =>
  diamondNorm_comp_le Φ Ψ

/-- **The claim `ChannelComposition`** (TQI Proposition 3.48, statement 2). -/
theorem channelComposition : ChannelComposition :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hΦ₀ _ _ hΨ₁ =>
    diamondNorm_comp_sub_le (diamondNorm_channel_le_one hΨ₁) (diamondNorm_channel_le_one hΦ₀)

/-- **The claim `Subadditive`** (the block; TQI (3.306); Cam18 (B13)). -/
theorem subadditive : Subadditive := by
  intro X _ _ N
  refine ⟨fun Φ Ψ hΦ hΨ => diamondNorm_chain_sub_le Φ Ψ (fun i => diamondNorm_channel_le_one (hΦ i))
    (fun i => diamondNorm_channel_le_one (hΨ i)), fun Φ Ψ hΦ hΨ => ?_⟩
  have h := diamondNorm_chain_sub_le (fun _ : Fin N => Φ) (fun _ : Fin N => Ψ)
    (fun _ => diamondNorm_channel_le_one hΦ) (fun _ => diamondNorm_channel_le_one hΨ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [diamondDist, diamondDist]
  linarith

end

end QCertBench.DIAMOND
