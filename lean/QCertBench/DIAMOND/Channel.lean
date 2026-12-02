import QCertBench.DIAMOND.Reference

/-!
# DIAMOND: channels (TQI Proposition 3.44, statement 2; Proposition 3.48)

* `traceNorm_kraus_le`: `‖∑_c K_c N K_c*‖₁ ≤ ‖N‖₁` when `∑_c K_c* K_c = 1`. With `⟨B, ·⟩` the duality
  of (1.182), `∑_c K_c* B K_c = L*(B ⊗ 1)L` for the isometry `L = ∑_c K_c ⊗ e_c`, of norm at most `1`.
  This replaces TQI's Corollary 3.40 (Russo–Dye) for channels (reading R9);
* `traceNorm_tensorId_channel_le`, `diamondNorm_channel_le_one`, `trace_tensorId`,
  `diamondNorm_channel`: the claim `ChannelNorm`;
* `diamondNorm_comp_le`, `diamondNorm_add_le`, `diamondNorm_neg`, `diamondNorm_comp_sub_le`: the
  claims `Submultiplicative` and `ChannelComposition` (TQI (3.274)–(3.275), (3.246));
* `diamondNorm_chain_le_one`, `diamondNorm_chain_sub_le`: the claim `Subadditive` ((3.306) by
  induction), and `diamondDist_le_one` (issue DIAMOND-2, not a claim).
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.FIDELITY
  QCertBench.DENSITY
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

noncomputable section

universe c

variable {X Y W : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W]
  [DecidableEq W]

/-! ## Contraction under a Kraus map -/

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- `(B ⊗ 1)(∑_c K_c ⊗ e_c) = ∑_c (B K_c) ⊗ e_c`. -/
theorem kronecker_one_mul_krausStack {m n S : Type*} [Fintype m] [DecidableEq S] [Fintype S]
    (B : Matrix m m ℂ) (K : S → Matrix m n ℂ) :
    (B ⊗ₖ (1 : Matrix S S ℂ)) * krausStack K = krausStack fun s => B * K s := by
  ext ⟨a, s⟩ j
  simp [mul_apply, krausStack, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul,
    mul_ite, Finset.sum_ite_eq]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- **Contraction under a trace-preserving Kraus map**: `‖∑_c K_c N K_c*‖₁ ≤ ‖N‖₁` when
`∑_c K_c* K_c = 1`. -/
theorem traceNorm_kraus_le {m n S : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype S] [DecidableEq S] (K : S → Matrix m n ℂ) (hK : ∑ s, (K s)ᴴ * K s = 1)
    (N : Matrix n n ℂ) : traceNorm (∑ s, K s * N * (K s)ᴴ) ≤ traceNorm N := by
  obtain ⟨B, hB, h⟩ := exists_unitary_hsInner_eq (∑ s, K s * N * (K s)ᴴ)
  have e : hsInner B (∑ s, K s * N * (K s)ᴴ) = hsInner (∑ s, (K s)ᴴ * B * K s) N := by
    simp only [hsInner, Matrix.mul_sum, trace_sum, conjTranspose_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun s _ => hsInner_mul_mul B (K s) (K s) N
  have hL : (krausStack K)ᴴ * krausStack K = 1 := by rw [conjTranspose_stack_mul, hK]
  have hD : (B ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (B ⊗ₖ (1 : Matrix S S ℂ)) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hB, conjTranspose_one, Matrix.one_mul,
      one_kronecker_one]
  have hsum : ∑ s, (K s)ᴴ * B * K s =
      (krausStack K)ᴴ * (B ⊗ₖ (1 : Matrix S S ℂ)) * krausStack K := by
    rw [Matrix.mul_assoc, kronecker_one_mul_krausStack, conjTranspose_stack_mul]
    simp only [Matrix.mul_assoc]
  have hnorm : ‖∑ s, (K s)ᴴ * B * K s‖ ≤ 1 := by
    rw [hsum]
    calc ‖(krausStack K)ᴴ * (B ⊗ₖ (1 : Matrix S S ℂ)) * krausStack K‖
        ≤ ‖(krausStack K)ᴴ * (B ⊗ₖ (1 : Matrix S S ℂ))‖ * ‖krausStack K‖ := l2_opNorm_mul _ _
      _ ≤ ‖(krausStack K)ᴴ‖ * ‖B ⊗ₖ (1 : Matrix S S ℂ)‖ * ‖krausStack K‖ := by
          gcongr; exact l2_opNorm_mul _ _
      _ ≤ 1 * 1 * 1 := by
          rw [l2_opNorm_conjTranspose]
          gcongr
          · exact norm_le_one_of_isometry hL
          · exact norm_le_one_of_isometry hD
          · exact norm_le_one_of_isometry hL
      _ = 1 := by ring
  have h1 : traceNorm (∑ s, K s * N * (K s)ᴴ) = (hsInner B (∑ s, K s * N * (K s)ᴴ)).re := by
    rw [h, Complex.ofReal_re]
  rw [h1, e]
  exact (Complex.re_le_norm _).trans (norm_hsInner_le_of_norm_le_one hnorm)

/-- **A channel does not increase the trace norm on `X ⊗ Z`**: from its Kraus form (CPTP's
Corollary 2.27, statement 3), `Φ ⊗ 1` has the Kraus operators `A_c ⊗ 1`. -/
theorem traceNorm_tensorId_channel_le {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (hΦ : IsChannel.{c} Φ)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (N : Matrix (X × Z) (X × Z) ℂ) :
    traceNorm (tensorId Φ Z N) ≤ traceNorm N := by
  have ht : (channelConditions.{c, 0, 0} Φ).TFAE := tfae_channel Φ
  obtain ⟨S, _, A, hs, hr⟩ := (ht.out 1 3).1 hΦ
  classical
  rw [isKrausRep_iff.1 hr, tensorId_krausMap_eq]
  refine traceNorm_kraus_le _ ?_ N
  have h1 : ∑ s, (A s ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * (A s ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (∑ s, (A s)ᴴ * A s) ⊗ₖ (1 : Matrix Z Z ℂ) := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    ext p q
    simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  rw [h1, hs, one_kronecker_one]

theorem diamondNorm_channel_le_one {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (hΦ : IsChannel.{c} Φ) :
    diamondNorm Φ ≤ 1 :=
  inducedTraceNorm_le zero_le_one fun N => by
    rw [one_mul]
    exact traceNorm_tensorId_channel_le hΦ X N

omit [DecidableEq X] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- `Tr((Φ ⊗ 1)(N)) = Tr N` for a trace-preserving `Φ`. -/
theorem trace_tensorId {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (hΦ : IsTracePreserving Φ)
    (Z : Type*) [Fintype Z] (N : Matrix (X × Z) (X × Z) ℂ) : trace (tensorId Φ Z N) = trace N := by
  simp only [trace, diag_apply, tensorId_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := hΦ (Matrix.of fun x x' => N (x, z) (x', z))
  simpa [trace] using h

/-- **TQI Proposition 3.44, statement 2**: `|||Φ|||₁ = 1` for a channel on a nonempty space. -/
theorem diamondNorm_channel [Nonempty X] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    (hΦ : IsChannel.{c} Φ) : diamondNorm Φ = 1 := by
  refine le_antisymm (diamondNorm_channel_le_one hΦ) ?_
  obtain ⟨p⟩ := (inferInstance : Nonempty (X × X))
  have hψ : ‖EuclideanSpace.single p (1 : ℂ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := X × X)).1 p
  set ρ := ketbra (EuclideanSpace.single p (1 : ℂ))
  have htr : trace ρ = 1 := by rw [trace_ketbra, hψ]; norm_num
  have hn : traceNorm ρ = 1 := by rw [traceNorm_ketbra, hψ]; norm_num
  calc (1 : ℝ) = ‖trace (tensorId Φ X ρ)‖ := by rw [trace_tensorId hΦ.2, htr, norm_one]
    _ ≤ traceNorm (tensorId Φ X ρ) := norm_trace_le_traceNorm _
    _ ≤ diamondNorm Φ := le_inducedTraceNorm (tensorId Φ X) hn.le

/-! ## Composition -/

/-- **TQI Proposition 3.48, statement 1**, (3.274), with Theorem 3.46 for `Ψ`. -/
theorem diamondNorm_comp_le (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (Ψ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ) :
    diamondNorm (Ψ ∘ₗ Φ) ≤ diamondNorm Ψ * diamondNorm Φ := by
  show inducedTraceNorm (tensorId (Ψ ∘ₗ Φ) X) ≤ _
  rw [tensorId_comp]
  calc inducedTraceNorm (tensorId Ψ X ∘ₗ tensorId Φ X)
      ≤ inducedTraceNorm (tensorId Ψ X) * inducedTraceNorm (tensorId Φ X) :=
        inducedTraceNorm_comp_le _ _
    _ ≤ diamondNorm Ψ * diamondNorm Φ :=
        mul_le_mul_of_nonneg_right (inducedTraceNorm_tensorId_le Ψ X) (diamondNorm_nonneg Φ)

theorem diamondNorm_add_le (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  show inducedTraceNorm (tensorId (Φ + Ψ) X) ≤ _
  rw [tensorId_add]
  exact inducedTraceNorm_add_le _ _

theorem diamondNorm_neg (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : diamondNorm (-Φ) = diamondNorm Φ := by
  show inducedTraceNorm (tensorId (-Φ) X) = _
  rw [tensorId_neg]
  exact inducedTraceNorm_neg _

theorem diamondNorm_sub_comm (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    diamondNorm (Φ - Ψ) = diamondNorm (Ψ - Φ) := by
  rw [← neg_sub, diamondNorm_neg]

omit [Fintype W] [DecidableEq W] in
theorem diamondNorm_zero : diamondNorm (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) = 0 := by
  refine le_antisymm (inducedTraceNorm_le le_rfl fun N => ?_) (diamondNorm_nonneg _)
  have : tensorId (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) X N = 0 := Matrix.ext fun _ _ => rfl
  rw [this, traceNorm_zero, zero_mul]

/-- **TQI (3.246)/(3.275)**: `‖Ψ₁Ψ₀ − Φ₁Φ₀‖_⋄ ≤ ‖Ψ₀ − Φ₀‖_⋄ + ‖Ψ₁ − Φ₁‖_⋄` when `‖Ψ₁‖_⋄ ≤ 1` and
`‖Φ₀‖_⋄ ≤ 1`. -/
theorem diamondNorm_comp_sub_le {Φ₀ Ψ₀ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {Φ₁ Ψ₁ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ} (hΨ₁ : diamondNorm Ψ₁ ≤ 1)
    (hΦ₀ : diamondNorm Φ₀ ≤ 1) :
    diamondNorm (Ψ₁ ∘ₗ Ψ₀ - Φ₁ ∘ₗ Φ₀) ≤ diamondNorm (Ψ₀ - Φ₀) + diamondNorm (Ψ₁ - Φ₁) := by
  have e : Ψ₁ ∘ₗ Ψ₀ - Φ₁ ∘ₗ Φ₀ = Ψ₁ ∘ₗ (Ψ₀ - Φ₀) + (Ψ₁ - Φ₁) ∘ₗ Φ₀ := by
    rw [LinearMap.comp_sub, LinearMap.sub_comp]
    abel
  rw [e]
  calc diamondNorm (Ψ₁ ∘ₗ (Ψ₀ - Φ₀) + (Ψ₁ - Φ₁) ∘ₗ Φ₀)
      ≤ diamondNorm (Ψ₁ ∘ₗ (Ψ₀ - Φ₀)) + diamondNorm ((Ψ₁ - Φ₁) ∘ₗ Φ₀) := diamondNorm_add_le _ _
    _ ≤ diamondNorm Ψ₁ * diamondNorm (Ψ₀ - Φ₀) + diamondNorm (Ψ₁ - Φ₁) * diamondNorm Φ₀ :=
        add_le_add (diamondNorm_comp_le _ _) (diamondNorm_comp_le _ _)
    _ ≤ 1 * diamondNorm (Ψ₀ - Φ₀) + diamondNorm (Ψ₁ - Φ₁) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_right hΨ₁ (diamondNorm_nonneg _))
          (mul_le_mul_of_nonneg_left hΦ₀ (diamondNorm_nonneg _))
    _ = diamondNorm (Ψ₀ - Φ₀) + diamondNorm (Ψ₁ - Φ₁) := by ring

omit [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
theorem diamondNorm_id_le_one :
    diamondNorm (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) ≤ 1 :=
  inducedTraceNorm_le zero_le_one fun N => by
    rw [one_mul, show tensorId (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) X N = N from
      Matrix.ext fun _ _ => rfl]

omit [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- A chain of maps of diamond norm at most `1` has diamond norm at most `1`. -/
theorem diamondNorm_chain_le_one {N : ℕ} (Ψ : Fin N → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ))
    (h : ∀ i, diamondNorm (Ψ i) ≤ 1) : diamondNorm (chain Ψ) ≤ 1 := by
  induction N with
  | zero => exact diamondNorm_id_le_one
  | succ N ih =>
    calc diamondNorm (chain Ψ) = diamondNorm (Ψ (Fin.last N) ∘ₗ chain fun i => Ψ i.castSucc) := rfl
      _ ≤ diamondNorm (Ψ (Fin.last N)) * diamondNorm (chain fun i => Ψ i.castSucc) :=
          diamondNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (h _) (ih _ fun i => h _) (diamondNorm_nonneg _) zero_le_one
      _ = 1 := by ring

omit [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- **The block's subadditivity**, TQI (3.306) for a chain, by induction from (3.246). -/
theorem diamondNorm_chain_sub_le {N : ℕ} (Φ Ψ : Fin N → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ))
    (hΦ : ∀ i, diamondNorm (Φ i) ≤ 1) (hΨ : ∀ i, diamondNorm (Ψ i) ≤ 1) :
    diamondNorm (chain Φ - chain Ψ) ≤ ∑ i, diamondNorm (Φ i - Ψ i) := by
  induction N with
  | zero =>
    simp only [chain, sub_self, Finset.univ_eq_empty, Finset.sum_empty]
    exact diamondNorm_zero.le
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := diamondNorm_comp_sub_le (Ψ₀ := chain fun i => Φ i.castSucc)
      (Φ₀ := chain fun i => Ψ i.castSucc) (Ψ₁ := Φ (Fin.last N)) (Φ₁ := Ψ (Fin.last N)) (hΦ _)
      (diamondNorm_chain_le_one _ fun i => hΨ _)
    have h2 := ih (fun i => Φ i.castSucc) (fun i => Ψ i.castSucc) (fun i => hΦ _) (fun i => hΨ _)
    exact h1.trans (by linarith)

/-- **Not a claim** (issue DIAMOND-2): the diamond distance of two channels is at most `1`, from
the triangle inequality and `‖Φ‖_⋄ ≤ 1`. -/
theorem diamondDist_le_one {Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (hΦ : IsChannel.{c} Φ)
    (hΨ : IsChannel.{c} Ψ) : diamondDist Φ Ψ ≤ 1 := by
  have h := diamondNorm_add_le Φ (-Ψ)
  rw [diamondNorm_neg, ← sub_eq_add_neg] at h
  have := diamondNorm_channel_le_one hΦ
  have := diamondNorm_channel_le_one hΨ
  rw [diamondDist]
  linarith

end

end QCertBench.DIAMOND
