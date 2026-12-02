import QCertBench.SZEGEDYSPEC.Table

/-!
# SZEGEDYSPEC: dimensions (Lemma 9), the eigenvalues of `M` (Lemmas 5, 7), norms (§13, Theorem 5)

* `finrank_map_of_injOn`: a map injective on `p` keeps the dimension of `p`.
* `tau_injOn`: Lemma 9, `τ±` injective on `S_λ` for `0 ≤ λ < 1`: from `ã + βb̃ = 0`, `R` gives
  `(λ + β)b̃ = ±i√(1 − λ²) b̃ = 0`.
* `inf_eq_map`, `finrank_inf`: `A ∩ B = {ã : (a, b) ∈ S₁}` with `d₁ = dim S₁` (Lemma 8.3; `ã = b̃`
  because `‖ã − b̃‖² = 0`).
* `eig_real`: Lemma 5, an eigenvalue `z` of `M` is real with `|z| ≤ 1`: `z(‖ã‖² + ‖b̃‖²) =
  2 Re⟨ã, b̃⟩`, as in (27) (with the real part, JROT-2).
* `finrank_eigM_neg`: Lemma 7, `(a, b) ↦ (a, −b)` maps `S_z` onto `S_{−z}`.
* `inner_tau`: §13, `⟨τ(c), τ(c')⟩ = (1 − λ²)⟨c, c'⟩` on `S_λ`, for `0 ≤ λ < 1`, from (42)–(44) and
  `λ⟨a, a'⟩ = λ⟨b, b'⟩` (this form of (45) holds at `λ = 0` too; SZS-2).
-/

namespace QCertBench.SZEGEDYSPEC

open scoped InnerProductSpace ComplexConjugate
open Matrix
open QCertBench.JORDANROT (refl reflProd)

theorem finrank_map_of_injOn {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : M →ₗ[ℂ] N) (p : Submodule ℂ M) (hf : Set.InjOn f p) :
    Module.finrank ℂ (p.map f) = Module.finrank ℂ p := by
  have hinj : Function.Injective (f ∘ₗ p.subtype) := fun x y h => Subtype.ext (hf x.2 y.2 h)
  rw [(LinearEquiv.ofInjective _ hinj).finrank_eq, LinearMap.range_comp, Submodule.range_subtype]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {v : ι → H} {w : κ → H}

theorem sqrt_pos_of_lt {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) : 0 < Real.sqrt (1 - l ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith)

/-- **Lemma 9**: `τ = ã + (−λ + σ√(1 − λ²)) b̃` with `σ = ±i` is injective on `S_λ`, `0 ≤ λ < 1`. -/
theorem tau_injOn (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) {σ : ℂ} (hσ : σ = Complex.I ∨ σ = -Complex.I) (τ : (ι ⊕ κ → ℂ) →ₗ[ℂ] H)
    (hτ : ∀ c, τ c = tildeA v w c + (-(l : ℂ) + σ * (Real.sqrt (1 - l ^ 2) : ℂ)) • tildeB v w c) :
    Set.InjOn τ (eigM v w l) := by
  intro c hc c' hc' h
  have hd : c - c' ∈ eigM v w l := Submodule.sub_mem _ hc hc'
  have h0 : τ (c - c') = 0 := by rw [map_sub, h, sub_self]
  rw [hτ] at h0
  obtain ⟨-, hRa⟩ := (mem_eigM_iff hv hw).1 hd
  set a := tildeA v w (c - c')
  set b := tildeB v w (c - c')
  have hRb : proj w b = b := proj_w_tildeB hw _
  have hs : σ * (Real.sqrt (1 - l ^ 2) : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.2 (sqrt_pos_of_lt hl0 hl1).ne')
    rcases hσ with rfl | rfl <;> simp
  have hb : b = 0 := by
    have h1 := congrArg (proj w) h0
    rw [map_add, map_smul, hRa, hRb, map_zero] at h1
    have h2 : (σ * (Real.sqrt (1 - l ^ 2) : ℂ)) • b = 0 := by
      linear_combination (norm := module) h1
    exact (smul_eq_zero.1 h2).resolve_left hs
  have ha : a = 0 := by rw [hb, smul_zero, add_zero] at h0; exact h0
  exact sub_eq_zero.1 (eq_zero_of_tilde hv hw ha hb)

theorem tauPlus_injOn (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) : Set.InjOn (tauPlus v w l) (eigM v w l) :=
  tau_injOn hv hw hl0 hl1 (Or.inl rfl) _ (tauPlus_eq v w l)

theorem tauMinus_injOn (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) : Set.InjOn (tauMinus v w l) (eigM v w l) :=
  tau_injOn hv hw hl0 hl1 (Or.inr rfl) _ fun c => by
    rw [tauMinus_eq]
    congr 2
    ring

/-- The `(a, b)~` map is injective on `S₀`. -/
theorem tilde_injOn (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    Set.InjOn (tilde v w) (eigM v w 0) := by
  intro c hc c' hc' h
  have hd : c - c' ∈ eigM v w 0 := Submodule.sub_mem _ hc hc'
  have h0 : tilde v w (c - c') = 0 := by rw [map_sub, h, sub_self]
  rw [tilde_apply] at h0
  obtain ⟨-, hRa⟩ := (mem_eigM_iff hv hw).1 hd
  have hb : tildeB v w (c - c') = 0 := by
    have h1 := congrArg (proj w) h0
    rwa [map_add, hRa, proj_w_tildeB hw, zero_smul, zero_add, map_zero] at h1
  have ha : tildeA v w (c - c') = 0 := by rw [hb, add_zero] at h0; exact h0
  exact sub_eq_zero.1 (eq_zero_of_tilde hv hw ha hb)

/-- `ã = b̃` for `(a, b) ∈ S₁` (Lemma 5, second part). -/
theorem tildeA_eq_tildeB (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {c : ι ⊕ κ → ℂ}
    (hc : c ∈ eigM v w 1) : tildeA v w c = tildeB v w c := by
  obtain ⟨h1, h2⟩ := (mem_eigM_iff hv hw).1 hc
  rw [one_smul] at h1 h2
  set a := tildeA v w c
  set b := tildeB v w c
  have hCa : proj v a = a := proj_v_tildeA hv c
  have hRb : proj w b = b := proj_w_tildeB hw c
  have haa : ⟪a, a⟫_ℂ = ⟪a, b⟫_ℂ := by
    calc ⟪a, a⟫_ℂ = ⟪a, proj v b⟫_ℂ := by rw [h1]
      _ = ⟪proj v a, b⟫_ℂ := (inner_proj_left _ _ _).symm
      _ = ⟪a, b⟫_ℂ := by rw [hCa]
  have hbb : ⟪b, b⟫_ℂ = ⟪b, a⟫_ℂ := by
    calc ⟪b, b⟫_ℂ = ⟪b, proj w a⟫_ℂ := by rw [h2]
      _ = ⟪proj w b, a⟫_ℂ := (inner_proj_left _ _ _).symm
      _ = ⟪b, a⟫_ℂ := by rw [hRb]
  have h : ⟪a - b, a - b⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, ← haa, ← hbb]
    ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h)

/-- **Row 1's dimension**: `A ∩ B = {ã : (a, b) ∈ S₁}`, and `ã` is injective on `S₁`. -/
theorem inf_eq_map (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    spanOf v ⊓ spanOf w = (eigM v w 1).map (tildeA v w) := by
  ext x
  rw [Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨c, hc, hcA, -⟩ := exists_eigM hv hw (z := 1) hA hB
      (by rw [proj_of_mem hv hA, one_smul]) (by rw [proj_of_mem hw hB, one_smul])
    exact ⟨c, hc, hcA⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨tildeA_mem v w c, (tildeA_eq_tildeB hv hw hc) ▸ tildeB_mem v w c⟩

theorem tildeA_injOn_one (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    Set.InjOn (tildeA v w) (eigM v w 1) := by
  intro c hc c' hc' h
  have hd : c - c' ∈ eigM v w 1 := Submodule.sub_mem _ hc hc'
  have ha : tildeA v w (c - c') = 0 := by rw [map_sub, h, sub_self]
  have hb : tildeB v w (c - c') = 0 := by rw [← tildeA_eq_tildeB hv hw hd, ha]
  exact sub_eq_zero.1 (eq_zero_of_tilde hv hw ha hb)

theorem finrank_inf (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    Module.finrank ℂ (spanOf v ⊓ spanOf w : Submodule ℂ H) = Module.finrank ℂ (eigM v w 1) := by
  rw [inf_eq_map hv hw, finrank_map_of_injOn _ _ (tildeA_injOn_one hv hw)]

/-- **Lemma 9**, the dimensions. -/
theorem dimensions (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) : Dimensions v w := by
  refine ⟨fun l hl0 hl1 => ⟨tauPlus_injOn hv hw hl0 hl1, tauMinus_injOn hv hw hl0 hl1⟩,
    fun l hl0 hl1 => ⟨?_, ?_⟩, ?_⟩
  · rw [eigOn_row2 hv hw hl0 hl1, finrank_map_of_injOn _ _ (tauPlus_injOn hv hw hl0.le hl1)]
  · rw [eigOn_row3 hv hw hl0 hl1, finrank_map_of_injOn _ _ (tauMinus_injOn hv hw hl0.le hl1)]
  · rw [eigOn_neg_one hv hw, finrank_map_of_injOn _ _ (tilde_injOn hv hw)]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem inner_self_ofReal (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- **Lemma 5**: an eigenvalue of `M` is real, in `[−1, 1]`. -/
theorem eig_real (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {z : ℂ}
    (hz : Module.End.HasEigenvalue (Matrix.toLin' (discr v w)) z) :
    ∃ l : ℝ, z = l ∧ -1 ≤ l ∧ l ≤ 1 := by
  obtain ⟨c, hc⟩ := hz.exists_hasEigenvector
  obtain ⟨h1, h2⟩ := (mem_eigM_iff hv hw).1 hc.1
  set a := tildeA v w c
  set b := tildeB v w c
  have hCa : proj v a = a := proj_v_tildeA hv c
  have hRb : proj w b = b := proj_w_tildeB hw c
  have haa : z * ⟪a, a⟫_ℂ = ⟪a, b⟫_ℂ := by
    rw [← inner_smul_right, ← h1, ← inner_proj_left, hCa]
  have hbb : z * ⟪b, b⟫_ℂ = ⟪b, a⟫_ℂ := by
    rw [← inner_smul_right, ← h2, ← inner_proj_left, hRb]
  have hN : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have ha : a = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg a, norm_nonneg b])
    have hb : b = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg a, norm_nonneg b])
    exact hc.2 (eq_zero_of_tilde hv hw ha hb)
  have hsum : z * ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) = ((2 * (⟪a, b⟫_ℂ).re : ℝ) : ℂ) := by
    rw [← Complex.add_conj, inner_conj_symm, ← haa, ← hbb, inner_self_ofReal, inner_self_ofReal]
    push_cast
    ring
  set N : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2
  refine ⟨2 * (⟪a, b⟫_ℂ).re / N, ?_, ?_⟩
  · rw [Complex.ofReal_div, ← hsum, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 hN.ne'),
      mul_one]
  · have hcs : |2 * (⟪a, b⟫_ℂ).re| ≤ N := by
      have h1 : |(⟪a, b⟫_ℂ).re| ≤ ‖a‖ * ‖b‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm a b)
      have h2 : 2 * (‖a‖ * ‖b‖) ≤ N := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      rw [abs_mul, abs_two]
      linarith
    rw [abs_le] at hcs
    constructor
    · rw [le_div_iff₀ hN]; linarith
    · rw [div_le_iff₀ hN]; linarith

/-- `(a, b) ↦ (a, −b)`. -/
def flip' : (ι ⊕ κ → ℂ) →ₗ[ℂ] (ι ⊕ κ → ℂ) where
  toFun c := Sum.elim (fun i => c (Sum.inl i)) (fun j => -c (Sum.inr j))
  map_add' c c' := by funext k; rcases k with i | j <;> simp; ring
  map_smul' r c := by funext k; rcases k with i | j <;> simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeA_flip (c : ι ⊕ κ → ℂ) : tildeA v w (flip' c) = tildeA v w c := by
  simp [tildeA_apply, flip']

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeB_flip (c : ι ⊕ κ → ℂ) : tildeB v w (flip' c) = -tildeB v w c := by
  simp [tildeB_apply, flip', ← Finset.sum_neg_distrib]

theorem flip_mem (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {z : ℂ} {c : ι ⊕ κ → ℂ}
    (hc : c ∈ eigM v w z) : flip' c ∈ eigM v w (-z) := by
  obtain ⟨h1, h2⟩ := (mem_eigM_iff hv hw).1 hc
  refine (mem_eigM_iff hv hw).2 ⟨?_, ?_⟩
  · rw [tildeB_flip, map_neg, h1, tildeA_flip, neg_smul]
  · rw [tildeA_flip, h2, tildeB_flip, neg_smul, smul_neg, neg_neg]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem flip_flip (c : ι ⊕ κ → ℂ) : flip' (flip' c) = c := by
  funext k
  rcases k with i | j
  · rfl
  · show -(-c (Sum.inr j)) = c (Sum.inr j)
    rw [neg_neg]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem flip_injective : Function.Injective (flip' : (ι ⊕ κ → ℂ) →ₗ[ℂ] (ι ⊕ κ → ℂ)) :=
  Function.LeftInverse.injective (g := flip') flip_flip

theorem finrank_eigM_le (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (z : ℂ) :
    Module.finrank ℂ (eigM v w z) ≤ Module.finrank ℂ (eigM v w (-z)) := by
  let f : eigM v w z →ₗ[ℂ] eigM v w (-z) := flip'.restrict fun c hc => flip_mem hv hw hc
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun c c' h => ?_
  exact Subtype.ext (flip_injective (congrArg Subtype.val h))

/-- **Lemma 7**: `λ` and `−λ` have the same multiplicity. -/
theorem finrank_eigM_neg (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (z : ℂ) :
    Module.finrank ℂ (eigM v w z) = Module.finrank ℂ (eigM v w (-z)) := by
  refine le_antisymm (finrank_eigM_le hv hw z) ?_
  have h := finrank_eigM_le hv hw (-z)
  rwa [neg_neg] at h

omit [DecidableEq ι] [DecidableEq κ] in
/-- `⟨ã, ã'⟩ = ⟨a, a'⟩` (Lemma 10 (42)). -/
theorem inner_tildeA_tildeA (hv : Orthonormal ℂ v) (c c' : ι ⊕ κ → ℂ) :
    ⟪tildeA v w c, tildeA v w c'⟫_ℂ = ∑ i, star (c (Sum.inl i)) * c' (Sum.inl i) := by
  rw [tildeA_apply, tildeA_apply, hv.inner_sum]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- `⟨b̃, b̃'⟩ = ⟨b, b'⟩` (Lemma 10 (43)). -/
theorem inner_tildeB_tildeB (hw : Orthonormal ℂ w) (c c' : ι ⊕ κ → ℂ) :
    ⟪tildeB v w c, tildeB v w c'⟫_ℂ = ∑ j, star (c (Sum.inr j)) * c' (Sum.inr j) := by
  rw [tildeB_apply, tildeB_apply, hw.inner_sum]
  rfl

/-- **§13**: `⟨ã + βb̃, ã' + βb̃'⟩ = (1 − λ²)⟨(a, b), (a', b')⟩` on `S_λ`, when `β + β̄ = −2λ` and
`β̄β = 1`. -/
theorem inner_tau (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l : ℝ} {β : ℂ}
    (hsum : β + conj β = -2 * l) (hprod : conj β * β = 1) {c c' : ι ⊕ κ → ℂ}
    (hc : c ∈ eigM v w l) (hc' : c' ∈ eigM v w l) :
    ⟪tildeA v w c + β • tildeB v w c, tildeA v w c' + β • tildeB v w c'⟫_ℂ =
      ((1 - l ^ 2 : ℝ) : ℂ) * ∑ k, star (c k) * c' k := by
  obtain ⟨h1, h2⟩ := (mem_eigM_iff hv hw).1 hc
  obtain ⟨h1', h2'⟩ := (mem_eigM_iff hv hw).1 hc'
  set a := tildeA v w c
  set b := tildeB v w c
  set a' := tildeA v w c'
  set b' := tildeB v w c'
  have hCa : proj v a = a := proj_v_tildeA hv c
  have hRb : proj w b = b := proj_w_tildeB hw c
  have hRb' : proj w b' = b' := proj_w_tildeB hw c'
  have hab : ⟪a, b'⟫_ℂ = (l : ℂ) * ⟪a, a'⟫_ℂ := by
    rw [← inner_smul_right, ← h1', ← inner_proj_left, hCa]
  have hba : ⟪b, a'⟫_ℂ = (l : ℂ) * ⟪b, b'⟫_ℂ := by
    rw [← inner_smul_right, ← h2', ← inner_proj_left, hRb]
  have hAB : (l : ℂ) * ⟪a, a'⟫_ℂ = (l : ℂ) * ⟪b, b'⟫_ℂ := by
    calc (l : ℂ) * ⟪a, a'⟫_ℂ = ⟪a, b'⟫_ℂ := hab.symm
      _ = ⟪a, proj w b'⟫_ℂ := by rw [hRb']
      _ = ⟪proj w a, b'⟫_ℂ := (inner_proj_left _ _ _).symm
      _ = (l : ℂ) * ⟪b, b'⟫_ℂ := by rw [h2, inner_smul_left, Complex.conj_ofReal]
  have hsplit : ∑ k, star (c k) * c' k = ⟪a, a'⟫_ℂ + ⟪b, b'⟫_ℂ := by
    rw [Fintype.sum_sum_type, inner_tildeA_tildeA hv, inner_tildeB_tildeB hw]
  rw [hsplit, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, hab, hba]
  push_cast
  linear_combination ⟪b, b'⟫_ℂ * hprod - (conj β + l) * hAB + ((l : ℂ) * ⟪a, a'⟫_ℂ) * hsum

theorem beta_conj (l : ℝ) {σ : ℂ} (hσ : σ = Complex.I ∨ σ = -Complex.I) (hl : l ^ 2 ≤ 1) :
    let β : ℂ := -(l : ℂ) + σ * (Real.sqrt (1 - l ^ 2) : ℂ)
    β + conj β = -2 * l ∧ conj β * β = 1 := by
  intro β
  have hs := sqrt_sq_complex hl
  rcases hσ with rfl | rfl
  · refine ⟨?_, ?_⟩ <;> simp only [β, map_add, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    · ring
    · linear_combination hs - (Real.sqrt (1 - l ^ 2) : ℂ) ^ 2 * Complex.I_sq
  · refine ⟨?_, ?_⟩ <;> simp only [β, map_add, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I, neg_neg]
    · ring
    · linear_combination hs - (Real.sqrt (1 - l ^ 2) : ℂ) ^ 2 * Complex.I_sq

/-- `‖x‖ = √r` from `⟨x, x⟩ = r`. -/
theorem norm_eq_sqrt_of_inner {x : H} {r : ℝ} (h : ⟪x, x⟫_ℂ = (r : ℂ)) : ‖x‖ = Real.sqrt r := by
  have h2 : ‖x‖ ^ 2 = r := by
    rw [@norm_sq_eq_re_inner ℂ, h]
    simp
  rw [← h2, Real.sqrt_sq (norm_nonneg x)]

/-- **§13 and Theorem 5.** -/
theorem norms (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) : Norms v w := by
  have key : ∀ l : ℝ, 0 ≤ l → l < 1 → ∀ (σ : ℂ), (σ = Complex.I ∨ σ = -Complex.I) →
      ∀ c ∈ eigM v w l, ∀ c' ∈ eigM v w l,
      ⟪tildeA v w c + (-(l : ℂ) + σ * (Real.sqrt (1 - l ^ 2) : ℂ)) • tildeB v w c,
        tildeA v w c' + (-(l : ℂ) + σ * (Real.sqrt (1 - l ^ 2) : ℂ)) • tildeB v w c'⟫_ℂ =
        ((1 - l ^ 2 : ℝ) : ℂ) * ∑ k, star (c k) * c' k := by
    intro l hl0 hl1 σ hσ c hc c' hc'
    obtain ⟨hs, hp⟩ := beta_conj l hσ (by nlinarith)
    exact inner_tau hv hw hs hp hc hc'
  have hminus : ∀ (l : ℝ) c, tauMinus v w l c =
      tildeA v w c + (-(l : ℂ) + (-Complex.I) * (Real.sqrt (1 - l ^ 2) : ℂ)) • tildeB v w c := by
    intro l c
    rw [tauMinus_eq]
    congr 2
    ring
  have hinner : ∀ l : ℝ, 0 ≤ l → l < 1 → ∀ c ∈ eigM v w l, ∀ c' ∈ eigM v w l,
      ⟪tauPlus v w l c, tauPlus v w l c'⟫_ℂ = ((1 - l ^ 2 : ℝ) : ℂ) * ∑ k, star (c k) * c' k ∧
      ⟪tauMinus v w l c, tauMinus v w l c'⟫_ℂ = ((1 - l ^ 2 : ℝ) : ℂ) * ∑ k, star (c k) * c' k := by
    intro l hl0 hl1 c hc c' hc'
    refine ⟨?_, ?_⟩
    · rw [tauPlus_eq, tauPlus_eq]
      exact key l hl0 hl1 _ (Or.inl rfl) c hc c' hc'
    · rw [hminus, hminus]
      exact key l hl0 hl1 _ (Or.inr rfl) c hc c' hc'
  have hunit : ∀ c : ι ⊕ κ → ℂ, ∑ k, ‖c k‖ ^ 2 = 1 → ∑ k, star (c k) * c k = 1 := by
    intro c h
    have : ∑ k, star (c k) * c k = ((∑ k, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun k _ => Complex.conj_mul' (c k)
    rw [this, h]
    simp
  refine ⟨hinner, fun l hl0 hl1 c hc h1 => ⟨?_, ?_⟩, fun a _ h1 => ?_⟩
  · refine norm_eq_sqrt_of_inner ?_
    rw [(hinner l hl0 hl1 c hc c hc).1, hunit c h1, mul_one]
  · refine norm_eq_sqrt_of_inner ?_
    rw [(hinner l hl0 hl1 c hc c hc).2, hunit c h1, mul_one]
  · have h : ⟪∑ i, a i • v i, ∑ i, a i • v i⟫_ℂ = ((1 : ℝ) : ℂ) := by
      rw [hv.inner_sum]
      have : ∑ i, conj (a i) * a i = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' (a i)
      rw [this, h1]
    rw [norm_eq_sqrt_of_inner h, Real.sqrt_one]

end QCertBench.SZEGEDYSPEC
