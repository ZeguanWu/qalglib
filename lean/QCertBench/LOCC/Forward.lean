import QCertBench.LOCC.Polar

/-!
# LOCC: NC Theorem 12.15, "only if", for every LOCC protocol

The route (R7, accepted by the coordinating session): by induction on the protocol tree, Alice's reduced state at
every node is in the cone `{Σ_t q_t W_t ρ_φ W_t† : q_t ≥ 0, W_t unitary}` (`inCone_of_ends`).
* At a leaf the state is `c|φ⟩`, so `ρ = |c|² ρ_φ`.
* At a measurement of Alice's, NC's step (12.160)–(12.163): polar decomposition gives
  `√ρ M_j†M_j √ρ = V_j†(M_j ρ M_j†)V_j`, and summing with `Σ_j M_j†M_j = I`, `ρ = Σ_j V_j†(M_j ρ M_j†)V_j`; each
  `M_j ρ M_j†` is the reduced state of a child.
* At a measurement of Bob's, `Σ_j ρ_A((I ⊗ L_j)|Ψ⟩) = ρ_A(|Ψ⟩)` (completeness of Bob's operators).
At the root, `ρ_ψ = Σ_t q_t W_t ρ_φ W_t†` with `Σ_t q_t = Tr ρ_ψ = 1`, and Theorem 12.13 gives `λ_ψ ≺ λ_φ` (12.163).
-/

namespace QCertBench.LOCC

open Matrix QCertBench.FIDELITY
open scoped Kronecker ComplexOrder

universe u v

noncomputable section

/-! ## The cone of unitary conjugates -/

section Cone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `ρ = Σ_t q_t W_t σ W_t†` with `q_t ≥ 0` and `W_t` unitary. -/
def InCone (ρ σ : Matrix n n ℂ) : Prop :=
  ∃ (k : ℕ) (q : Fin k → ℝ) (W : Fin k → Matrix n n ℂ), (∀ t, 0 ≤ q t) ∧ (∀ t, W t ∈ unitaryGroup n ℂ) ∧
    ρ = ∑ t, (q t : ℂ) • (W t * σ * (W t)ᴴ)

lemma InCone.add {ρ₁ ρ₂ σ : Matrix n n ℂ} (h₁ : InCone ρ₁ σ) (h₂ : InCone ρ₂ σ) : InCone (ρ₁ + ρ₂) σ := by
  obtain ⟨k₁, q₁, W₁, hq₁, hW₁, rfl⟩ := h₁
  obtain ⟨k₂, q₂, W₂, hq₂, hW₂, rfl⟩ := h₂
  refine ⟨k₁ + k₂, Fin.append q₁ q₂, Fin.append W₁ W₂, fun t => ?_, fun t => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) t
    · rw [Fin.append_left]; exact hq₁ i
    · rw [Fin.append_right]; exact hq₂ i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) t
    · rw [Fin.append_left]; exact hW₁ i
    · rw [Fin.append_right]; exact hW₂ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma InCone.sum {σ : Matrix n n ℂ} :
    ∀ {k : ℕ} {ρ : Fin k → Matrix n n ℂ}, (∀ j, InCone (ρ j) σ) → InCone (∑ j, ρ j) σ := by
  intro k
  induction k with
  | zero =>
    intro ρ _
    exact ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, by simp⟩
  | succ k ih =>
    intro ρ h
    rw [Fin.sum_univ_succ]
    exact (h 0).add (ih fun j => h j.succ)

lemma InCone.conj {ρ σ V : Matrix n n ℂ} (h : InCone ρ σ) (hV : V ∈ unitaryGroup n ℂ) :
    InCone (V * ρ * Vᴴ) σ := by
  obtain ⟨k, q, W, hq, hW, rfl⟩ := h
  refine ⟨k, q, fun t => V * W t, hq, fun t => Submonoid.mul_mem _ hV (hW t), ?_⟩
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
    Matrix.mul_assoc]

lemma trace_conj {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (σ : Matrix n n ℂ) :
    (W * σ * Wᴴ).trace = σ.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem hW, Matrix.one_mul]

end Cone

/-! ## States as coefficient matrices -/

section States

variable {ιA : Type u} {ιB : Type v} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The coefficient matrix `Ψ_{ab} = ψ(a, b)` of a vector of `ℂ^{ιA} ⊗ ℂ^{ιB}`. -/
def coeff (ψ : ιA × ιB → ℂ) : Matrix ιA ιB ℂ := Matrix.of fun a b => ψ (a, b)

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
lemma coeff_injective {ψ ψ' : ιA × ιB → ℂ} (h : coeff ψ = coeff ψ') : ψ = ψ' := by
  funext x
  exact congrFun (congrFun h x.1) x.2

omit [Fintype ιA] [DecidableEq ιA] [DecidableEq ιB] in
lemma reducedA_eq (ψ : ιA × ιB → ℂ) : reducedA ψ = coeff ψ * (coeff ψ)ᴴ := by
  ext a a'
  simp [reducedA, coeff, Matrix.mul_apply]

omit [DecidableEq ιA] [DecidableEq ιB] in
lemma reducedA_posSemidef (ψ : ιA × ιB → ℂ) : (reducedA ψ).PosSemidef := by
  rw [reducedA_eq]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq ιA] [DecidableEq ιB] in
lemma reducedA_isHermitian (ψ : ιA × ιB → ℂ) : (reducedA ψ).IsHermitian :=
  (reducedA_posSemidef ψ).isHermitian

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
lemma coeff_smul (c : ℂ) (φ : ιA × ιB → ℂ) : coeff (c • φ) = c • coeff φ := by
  ext a b
  simp [coeff]

omit [DecidableEq ιA] in
lemma coeff_onA (K : Matrix ιA ιA ℂ) (ψ : ιA × ιB → ℂ) : coeff (onA K ψ) = K * coeff ψ := by
  ext a b
  simp [coeff, onA, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply]

omit [DecidableEq ιB] in
lemma coeff_onB (L : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) : coeff (onB L ψ) = coeff ψ * Lᵀ := by
  ext a b
  simp [coeff, onB, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply, mul_comm]

omit [DecidableEq ιA] in
lemma reducedA_onA (K : Matrix ιA ιA ℂ) (ψ : ιA × ιB → ℂ) :
    reducedA (onA K ψ) = K * reducedA ψ * Kᴴ := by
  rw [reducedA_eq, reducedA_eq, coeff_onA, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype ιA] [DecidableEq ιA] [DecidableEq ιB] in
lemma reducedA_smul (c : ℂ) (φ : ιA × ιB → ℂ) :
    reducedA (c • φ) = ((‖c‖ ^ 2 : ℝ) : ℂ) • reducedA φ := by
  rw [reducedA_eq, reducedA_eq, coeff_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Bob's measurement leaves Alice's average reduced state unchanged**: `Σ_j ρ_A((I ⊗ L_j)|Ψ⟩) = ρ_A(|Ψ⟩)`. -/
lemma sum_reducedA_onB {k : ℕ} (L : Fin k → Matrix ιB ιB ℂ) (hL : IsMeasurement L) (ψ : ιA × ιB → ℂ) :
    ∑ j, reducedA (onB (L j) ψ) = reducedA ψ := by
  have h1 : ∑ j, (L j)ᵀ * ((L j)ᵀ)ᴴ = 1 := by
    ext b b'
    have h := congrFun (congrFun hL b') b
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, transpose_apply] at h ⊢
    calc ∑ j, ∑ c, L j c b * star (L j c b') = ∑ j, ∑ c, star (L j c b') * L j c b :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => mul_comm _ _
      _ = (1 : Matrix ιB ιB ℂ) b' b := h
      _ = (1 : Matrix ιB ιB ℂ) b b' := by simp [Matrix.one_apply, eq_comm]
  calc ∑ j, reducedA (onB (L j) ψ) = coeff ψ * (∑ j, (L j)ᵀ * ((L j)ᵀ)ᴴ) * (coeff ψ)ᴴ := by
        simp only [reducedA_eq, coeff_onB, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = reducedA ψ := by rw [h1, Matrix.mul_one, reducedA_eq]

omit [DecidableEq ιA] [DecidableEq ιB] in
lemma trace_reducedA {ψ : ιA × ιB → ℂ} (hψ : IsState ψ) : (reducedA ψ).trace = 1 := by
  have e : ∀ x : ιA × ιB, ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h : (reducedA ψ).trace = ∑ x : ιA × ιB, ψ x * star (ψ x) := by
    simp only [trace, diag, reducedA, of_apply]
    rw [← Fintype.sum_prod_type']
  rw [h]
  simp only [e]
  exact_mod_cast hψ

/-! ## The induction over the protocol -/

/-- **At every node of a protocol that ends in `|φ⟩`, Alice's reduced state is in the cone of `ρ_φ`.** -/
theorem inCone_of_ends (Φ : ιA × ιB → ℂ) :
    ∀ (P : Protocol ιA ιB) (Ψ : ιA × ιB → ℂ), P.Valid → P.Ends Ψ Φ → InCone (reducedA Ψ) (reducedA Φ) := by
  intro P
  induction P with
  | done =>
    intro Ψ _ hends
    obtain ⟨c, hc⟩ := hends
    refine ⟨1, fun _ => ‖c‖ ^ 2, fun _ => 1, fun _ => sq_nonneg _, fun _ => one_mem _, ?_⟩
    rw [hc, reducedA_smul]
    simp
  | alice k M next ih =>
    intro Ψ hvalid hends
    obtain ⟨hM, hnext⟩ := hvalid
    have hch : ∀ j, InCone (M j * reducedA Ψ * (M j)ᴴ) (reducedA Φ) := fun j => by
      rw [← reducedA_onA]
      exact ih j _ (hnext j) (hends j)
    have hρ := reducedA_posSemidef Ψ
    have hR : (cfc Real.sqrt (reducedA Ψ))ᴴ = cfc Real.sqrt (reducedA Ψ) := sqrt_conjTranspose hρ
    have hRR : cfc Real.sqrt (reducedA Ψ) * cfc Real.sqrt (reducedA Ψ) = reducedA Ψ := sqrt_mul_sqrt hρ
    choose V hV hpol using fun j => polar_conj (M j) (cfc Real.sqrt (reducedA Ψ)) hR
    have hsum : reducedA Ψ = ∑ j, (V j)ᴴ * (M j * reducedA Ψ * (M j)ᴴ) * (V j)ᴴᴴ := by
      calc reducedA Ψ = cfc Real.sqrt (reducedA Ψ) * (∑ j, (M j)ᴴ * M j) * cfc Real.sqrt (reducedA Ψ) := by
            rw [hM, Matrix.mul_one, hRR]
        _ = ∑ j, cfc Real.sqrt (reducedA Ψ) * (M j)ᴴ * M j * cfc Real.sqrt (reducedA Ψ) := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        _ = ∑ j, (V j)ᴴ * (M j * reducedA Ψ * (M j)ᴴ) * (V j)ᴴᴴ := by
            simp only [hpol, hRR, conjTranspose_conjTranspose]
    rw [hsum]
    exact InCone.sum fun j => (hch j).conj (conjTranspose_mem (hV j))
  | bob k L next ih =>
    intro Ψ hvalid hends
    obtain ⟨hL, hnext⟩ := hvalid
    rw [← sum_reducedA_onB L hL Ψ]
    exact InCone.sum fun j => ih j _ (hnext j) (hends j)

end States

/-- **NC Theorem 12.15, "only if"**, for every deterministic LOCC protocol. -/
theorem theorem15 : Theorem15.{u, v} := by
  intro ιA ιB _ _ _ _ ψ φ hψ hφ hloc
  obtain ⟨P, hP, hends⟩ := hloc
  obtain ⟨k, q, W, hq, hW, hρ⟩ := inCone_of_ends φ P ψ hP hends
  have hsum : ∑ t, q t = 1 := by
    have h := congrArg trace hρ
    rw [trace_reducedA hψ, trace_sum] at h
    simp only [trace_smul, trace_conj (hW _), trace_reducedA hφ, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  exact ⟨reducedA_isHermitian ψ, reducedA_isHermitian φ,
    hmajorized_of_unitary_mix _ _ hq hsum hW hρ⟩

end

end QCertBench.LOCC
