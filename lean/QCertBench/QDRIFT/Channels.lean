import QCertBench.QDRIFT.Basic
import QCertBench.CPTP.Theorems

/-!
# QDRIFT: the channels and the random circuit

* `Channels`: `ρ ↦ U ρ U*` with `U*U = 1` has the one Kraus operator `U`, and `ℰ` has the Kraus
  operators `√(h_j/λ) e^{iτH_j}` with `∑_j (h_j/λ) e^{−iτH_j} e^{iτH_j} = 1` (CPTP's
  `isCompletelyPositive_of_kraus`, `isTracePreserving_of_kraus`).
* `Average` (Eqs. (4)–(5)): the channel of a sample's circuit is the chain of its gates' channels,
  and `(∑_i p_i Φ_i)^N = ∑_j (∏_k p_{j_k}) Φ_{j_N} ⋯ Φ_{j_1}`.
* The gate list of Fig. 1, read in time order, multiplies to `circuit` (first part of `GateCount`).
-/

namespace QCertBench.QDRIFT

open Matrix QCertBench.CPTP QCertBench.DIAMOND
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Channels -/

lemma isKrausRep_conjMap {X : Type} [Fintype X] [DecidableEq X] (U : Matrix X X ℂ) :
    IsKrausRep (conjMap U) (fun _ : Unit => U) (fun _ => U) := fun M => by
  simp [conjMap_apply]

/-- `ρ ↦ U ρ U*` is a channel when `U*U = 1`. -/
lemma isChannel_conjMap {X : Type} [Fintype X] [DecidableEq X] {U : Matrix X X ℂ}
    (hU : Uᴴ * U = 1) : IsChannel.{0} (conjMap U) :=
  ⟨isCompletelyPositive_of_kraus (isKrausRep_conjMap U),
    isTracePreserving_of_kraus (by simpa using hU) (isKrausRep_conjMap U)⟩

section Kraus

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι]

/-- The Kraus operators `√(h_j/λ) e^{iτH_j}` of `ℰ`. -/
def krausQ (h : ι → ℝ) (Hs : ι → Matrix X X ℂ) (t : ℝ) (N : ℕ) (j : ι) : Matrix X X ℂ :=
  ((Real.sqrt (h j / lam h) : ℝ) : ℂ) • expI (Hs j) (tau h t N)

lemma krausQ_mul {h : ι → ℝ} (hh : ∀ j, 0 ≤ h j) (hl : 0 < lam h) (Hs : ι → Matrix X X ℂ)
    (t : ℝ) (N : ℕ) (j : ι) (A : Matrix X X ℂ) :
    krausQ h Hs t N j * A * (krausQ h Hs t N j)ᴴ =
      ((h j / lam h : ℝ) : ℂ) • (expI (Hs j) (tau h t N) * A * (expI (Hs j) (tau h t N))ᴴ) := by
  rw [krausQ, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (hh j) hl.le)]

lemma isKrausRep_qdrift {h : ι → ℝ} (hh : ∀ j, 0 ≤ h j) (hl : 0 < lam h)
    (Hs : ι → Matrix X X ℂ) (t : ℝ) (N : ℕ) :
    IsKrausRep (qdriftChannel h Hs t N) (krausQ h Hs t N) (krausQ h Hs t N) := fun M => by
  simp only [qdriftChannel, LinearMap.sum_apply, LinearMap.smul_apply, conjMap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (krausQ_mul hh hl Hs t N j M).symm

lemma sum_krausQ {h : ι → ℝ} {Hs : ι → Matrix X X ℂ} (hd : IsDecomposition h Hs)
    (hl : 0 < lam h) (t : ℝ) (N : ℕ) : ∑ j, (krausQ h Hs t N j)ᴴ * krausQ h Hs t N j = 1 := by
  have e : ∀ j, (krausQ h Hs t N j)ᴴ * krausQ h Hs t N j = ((h j / lam h : ℝ) : ℂ) • 1 :=
    fun j => by
      rw [krausQ, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (hd.1 j).le hl.le), expI_unitary (hd.2 j).1]
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_smul, sum_prob_complex hl.ne', one_smul]

end Kraus

/-- **The claim `Channels`.** -/
theorem channels : Channels := by
  intro X ι _ _ _ _ h Hs hd t N
  have hl := lam_pos hd
  have hh : ∀ j, 0 ≤ h j := fun j => (hd.1 j).le
  exact ⟨⟨isCompletelyPositive_of_kraus (isKrausRep_qdrift hh hl Hs t N),
      isTracePreserving_of_kraus (sum_krausQ hd hl t N) (isKrausRep_qdrift hh hl Hs t N)⟩,
    isChannel_conjMap (expI_unitary (ham_isHermitian hd) _),
    isChannel_conjMap (expI_unitary (ham_isHermitian hd) _)⟩

/-! ## The random circuit -/

section Circuit

variable {X ι : Type*} [Fintype X] [DecidableEq X]

/-- The channel of a sample's circuit is the chain of the channels of its gates. -/
lemma conjMap_circuit (Hs : ι → Matrix X X ℂ) (τ : ℝ) :
    ∀ {N : ℕ} (j : Fin N → ι), conjMap (circuit Hs τ j) = chain fun k => conjMap (expI (Hs (j k)) τ)
  | 0, _ => conjMap_one
  | N + 1, j => by
    show conjMap (expI (Hs (j (Fin.last N))) τ * circuit Hs τ fun k => j k.castSucc) = _
    rw [conjMap_mul, conjMap_circuit Hs τ fun k => j k.castSucc]
    rfl

omit [DecidableEq X] in
lemma sum_comp' {κ : Type*} (s : Finset κ) (f : κ → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ))
    (g : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext ρ : 1
  simp [LinearMap.sum_apply]

omit [DecidableEq X] in
lemma comp_sum' {κ : Type*} (s : Finset κ) (f : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
    (g : κ → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)) : f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘ₗ g i := by
  ext ρ : 1
  simp [LinearMap.sum_apply, map_sum]

/-- `(∑_i p_i Φ_i)^N = ∑_j (∏_k p_{j_k}) Φ_{j_N} ⋯ Φ_{j_1}`. -/
lemma chain_sum_expand [Fintype ι] (p : ι → ℂ) (Φ : ι → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)) :
    ∀ N : ℕ, (chain fun _ : Fin N => ∑ i, p i • Φ i) =
      ∑ j : Fin N → ι, (∏ k, p (j k)) • chain fun k => Φ (j k)
  | 0 => by
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
      one_smul]
    rfl
  | N + 1 => by
    rw [show (chain fun _ : Fin (N + 1) => ∑ i, p i • Φ i) =
        (∑ i, p i • Φ i) ∘ₗ chain (fun _ : Fin N => ∑ i, p i • Φ i) from rfl,
      chain_sum_expand p Φ N, sum_comp']
    simp_rw [comp_sum', LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_comm]
    congr 1
    show _ = Φ (Fin.snoc (α := fun _ => ι) j i (Fin.last N)) ∘ₗ
      chain fun k : Fin N => Φ (Fin.snoc (α := fun _ => ι) j i k.castSucc)
    simp only [Fin.snoc_last, Fin.snoc_castSucc]

end Circuit

/-- **The claim `Average`.** -/
theorem average : Average := by
  intro X ι _ _ _ h Hs t N
  simp only [qdriftChannel]
  rw [chain_sum_expand]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjMap_circuit, sampleProb, Complex.ofReal_prod]

/-! ## The gate list -/

section Gates

variable {X ι : Type*} [Fintype X] [DecidableEq X]

/-- The gate list in time order multiplies, last gate on the left, to `circuit`. -/
lemma gates_reverse_prod (Hs : ι → Matrix X X ℂ) (τ : ℝ) :
    ∀ {N : ℕ} (j : Fin N → ι), (gates Hs τ j).reverse.prod = circuit Hs τ j
  | 0, _ => by simp [gates, circuit]
  | N + 1, j => by
    rw [gates, List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons]
    rw [show (List.ofFn fun i : Fin N => expI (Hs (j i.castSucc)) τ) =
        gates Hs τ (fun k => j k.castSucc) from rfl, gates_reverse_prod Hs τ]
    rfl

end Gates

/-- **The first part of `GateCount`**: a sample's gate list has `N` gates and multiplies to its
circuit. -/
theorem gateList : ∀ (X ι : Type) [Fintype X] [DecidableEq X] (Hs : ι → Matrix X X ℂ) (τ : ℝ)
    (N : ℕ) (j : Fin N → ι), (gates Hs τ j).length = N ∧ (gates Hs τ j).reverse.prod = circuit Hs τ j :=
  fun _ _ _ _ Hs τ _ j => ⟨List.length_ofFn, gates_reverse_prod Hs τ j⟩

end

end QCertBench.QDRIFT
