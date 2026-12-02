import QCertBench.BOUNDEDSIM.Local
import QCertBench.ENTWIDTH.Cut

/-!
# BOUNDEDSIM: the Schmidt decomposition across a cut

For a cut `(A, V ∖ A)` and a vector `ψ`, with `ρ_A` (item ENTWIDTH's `cutState`) and its eigenvectors `b_i`:
* `su A ψ k`, `k < χ = rank ρ_A`: the eigenvectors with nonzero eigenvalue, as functions of the full label (vectors on
  `A`, `u_k`);
* `sxi A ψ k = ⟨u_k|ψ⟩_A` (vectors on `V ∖ A`, `ξ_k`);
* `expand_schmidt`: `ψ = Σ_k u_k ξ_k` (an eigenvector of eigenvalue `0` is orthogonal to every column of `ψ`);
* `orth_su`, `orth_sxi`: both families are orthogonal with nonzero members;
* `su_eq_pip`: `u_k = ⟨λ_k⁻¹ ξ_k|ψ⟩_{V∖A}`, so `u_k` is a contraction of `ψ` over the qubits off `A`.
-/

namespace QCertBench.BOUNDEDSIM

open Matrix QCertBench.ENTWIDTH QCertBench.VREG
open scoped ComplexOrder

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (ψ : VState V)

/-- The label with `s` on `A` and `t` off `A`. -/
def comb (s : VQubits {a // a ∈ A}) (t : VQubits {a // a ∉ A}) : VQubits V :=
  fun a => if h : a ∈ A then s ⟨a, h⟩ else t ⟨a, h⟩

omit [Fintype V] in
lemma patch_mem_eq (x : VQubits V) (s : VQubits {a // a ∈ A}) :
    patch (· ∈ A) x s = comb A s (res (· ∉ A) x) := by
  funext a
  by_cases h : a ∈ A <;> simp [patch, comb, res, h]

omit [Fintype V] in
lemma patch_not_mem_eq (x : VQubits V) (t : VQubits {a // a ∉ A}) :
    patch (· ∉ A) x t = comb A (res (· ∈ A) x) t := by
  funext a
  by_cases h : a ∈ A <;> simp [patch, comb, res, h]

omit [Fintype V] in
@[simp] lemma res_mem_comb (s : VQubits {a // a ∈ A}) (t : VQubits {a // a ∉ A}) : res (· ∈ A) (comb A s t) = s := by
  funext a
  simp [res, comb, a.2]

omit [Fintype V] in
@[simp] lemma res_not_mem_comb (s : VQubits {a // a ∈ A}) (t : VQubits {a // a ∉ A}) :
    res (· ∉ A) (comb A s t) = t := by
  funext a
  simp [res, comb, a.2]

omit [Fintype V] in
lemma comb_res (x : VQubits V) : comb A (res (· ∈ A) x) (res (· ∉ A) x) = x := by
  funext a
  by_cases h : a ∈ A <;> simp [comb, res, h]

/-- The entries of `ρ_A`: `ρ_A(s, s′) = Σ_t ψ(s t) ψ(s′ t)*`. -/
lemma cutState_apply (s s' : VQubits {a // a ∈ A}) :
    cutState A ψ s s' = ∑ t, ψ (comb A s t) * star (ψ (comb A s' t)) := by
  rw [cutState_eq]
  rfl

/-! ## Contractions with the columns of `ψ` -/

/-- `g_v(t) = Σ_s v(s)* ψ(s t)`: a vector on `A` contracted with `ψ`. -/
def gcol (v : VQubits {a // a ∈ A} → ℂ) (t : VQubits {a // a ∉ A}) : ℂ :=
  ∑ s, star (v s) * ψ (comb A s t)

/-- `Σ_t g_v(t)* g_w(t) = w† ρ_A v`. -/
lemma sum_gcol (v w : VQubits {a // a ∈ A} → ℂ) :
    ∑ t, star (gcol A ψ v t) * gcol A ψ w t = dotProduct (star w) (cutState A ψ *ᵥ v) := by
  simp only [gcol, dotProduct, mulVec, cutState_apply, star_sum, star_mul', star_star, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-! ## The eigenvectors -/

/-- `ρ_A` is Hermitian. -/
lemma herm : (cutState A ψ).IsHermitian :=
  cutState_isHermitian A ψ

/-- The eigenvectors of `ρ_A`, as functions. -/
def bv (i : VQubits {a // a ∈ A}) : VQubits {a // a ∈ A} → ℂ :=
  ⇑((herm A ψ).eigenvectorBasis i)

lemma mulVec_bv (i : VQubits {a // a ∈ A}) :
    cutState A ψ *ᵥ bv A ψ i = ((herm A ψ).eigenvalues i : ℂ) • bv A ψ i := by
  rw [bv, (herm A ψ).mulVec_eigenvectorBasis i]
  funext s
  simp [Complex.real_smul]

lemma inner_bv (i j : VQubits {a // a ∈ A}) :
    dotProduct (star (bv A ψ i)) (bv A ψ j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (herm A ψ).eigenvectorBasis.orthonormal i j
  rw [PiLp.inner_apply] at h
  rw [← h, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [RCLike.inner_apply', bv, Pi.star_apply, Complex.star_def]
  rfl

/-- `Σ_t g_{b_i}(t)* g_{b_j}(t) = λ_i [i = j]`. -/
lemma sum_gcol_bv (i j : VQubits {a // a ∈ A}) :
    ∑ t, star (gcol A ψ (bv A ψ i) t) * gcol A ψ (bv A ψ j) t =
      if j = i then ((herm A ψ).eigenvalues i : ℂ) else 0 := by
  rw [sum_gcol, mulVec_bv, dotProduct_smul, inner_bv]
  split_ifs <;> simp

lemma gcol_eq_zero {i : VQubits {a // a ∈ A}} (hi : (herm A ψ).eigenvalues i = 0) (t : VQubits {a // a ∉ A}) :
    gcol A ψ (bv A ψ i) t = 0 := by
  have h := sum_gcol_bv A ψ i i
  rw [ite_eq_left (rfl : i = i), hi, Complex.ofReal_zero] at h
  have hnn : ∀ t ∈ Finset.univ, 0 ≤ star (gcol A ψ (bv A ψ i) t) * gcol A ψ (bv A ψ i) t := fun t _ => star_mul_self_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h t (Finset.mem_univ t)
  rcases mul_eq_zero.1 this with h0 | h0
  · exact star_eq_zero.1 h0
  · exact h0

/-! ## The Schmidt vectors -/

/-- The nonzero eigenvalues are indexed by `Fin χ`, `χ = rank ρ_A` (item ENTWIDTH's `cutRank`). -/
def idx : Fin (cutRank A ψ) ≃ {i // (herm A ψ).eigenvalues i ≠ 0} :=
  (Fintype.equivFinOfCardEq ((herm A ψ).rank_eq_card_non_zero_eigs).symm).symm

/-- The `k`-th nonzero eigenvalue `λ_k`. -/
def lam (k : Fin (cutRank A ψ)) : ℝ :=
  (herm A ψ).eigenvalues (idx A ψ k).1

lemma lam_ne_zero (k : Fin (cutRank A ψ)) : lam A ψ k ≠ 0 :=
  (idx A ψ k).2

/-- **The Schmidt vectors on `A`**: `u_k(x) = b_{i_k}(x_A)`. -/
def su (k : Fin (cutRank A ψ)) : VQubits V → ℂ :=
  fun x => bv A ψ (idx A ψ k).1 (res (· ∈ A) x)

/-- **The Schmidt vectors on `V ∖ A`**: `ξ_k = ⟨u_k|ψ⟩_A`. -/
def sxi (k : Fin (cutRank A ψ)) : VQubits V → ℂ :=
  pip (· ∈ A) (su A ψ k) fun x => ψ x

lemma sxi_eq (k : Fin (cutRank A ψ)) (x : VQubits V) :
    sxi A ψ k x = gcol A ψ (bv A ψ (idx A ψ k).1) (res (· ∉ A) x) := by
  simp only [sxi, pip, gcol, su]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [res_patch, patch_mem_eq]

lemma dependsOn_su (k : Fin (cutRank A ψ)) : DependsOn (A : Set V) (su A ψ k) := by
  intro x y h
  simp only [su]
  congr 1
  funext a
  exact h a.1 a.2

lemma dependsOn_sxi (k : Fin (cutRank A ψ)) : DependsOn (A : Set V)ᶜ (sxi A ψ k) := by
  have h := dependsOn_pip (p := (· ∈ A)) (dependsOn_su A ψ k) (dependsOn_univ fun x => ψ x)
  exact h.mono fun a ha => ha.2

/-- **`ψ = Σ_k u_k ξ_k`.** -/
theorem expand_schmidt (x : VQubits V) : ψ x = ∑ k, su A ψ k x * sxi A ψ k x := by
  set t := res (· ∉ A) x
  set s₀ := res (· ∈ A) x
  let c : EuclideanSpace ℂ (VQubits {a // a ∈ A}) := WithLp.toLp 2 fun s => ψ (comb A s t)
  have hc := (herm A ψ).eigenvectorBasis.sum_repr' c
  have hcx : ψ x = c s₀ := by
    simp only [c, s₀, t, comb_res]
  have hinner : ∀ i, inner ℂ ((herm A ψ).eigenvectorBasis i) c = gcol A ψ (bv A ψ i) t := by
    intro i
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply', bv, Complex.star_def]
  have h1 : ψ x = ∑ i, gcol A ψ (bv A ψ i) t * bv A ψ i s₀ := by
    rw [hcx]
    conv_lhs => rw [← hc]
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hinner]
    rfl
  rw [h1, ← Finset.sum_filter_of_ne (p := fun i => (herm A ψ).eigenvalues i ≠ 0)]
  · rw [Finset.sum_subtype (Finset.univ.filter fun i => (herm A ψ).eigenvalues i ≠ 0) (p := fun i =>
      (herm A ψ).eigenvalues i ≠ 0) (fun i => by simp)]
    rw [← Equiv.sum_comp (idx A ψ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sxi_eq]
    simp only [su, s₀, t]
    ring
  · intro i _ hne
    by_contra hz
    exact hne (by rw [gcol_eq_zero A ψ hz, zero_mul])

/-- Sums over all labels of a function of the labels on `A`, or off `A`. -/
lemma sum_res_mem (G : VQubits {a // a ∈ A} → ℂ) :
    ∑ x : VQubits V, G (res (· ∈ A) x) = Fintype.card (VQubits {a // a ∉ A}) * ∑ s, G s := by
  calc ∑ x, G (res (· ∈ A) x) = ∑ q : VQubits {a // a ∈ A} × VQubits {a // a ∉ A}, G q.1 :=
        Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => Fin 2) _ _ fun x => rfl
    _ = ∑ s : VQubits {a // a ∈ A}, ∑ _t : VQubits {a // a ∉ A}, G s := Fintype.sum_prod_type' fun s _ => G s
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_res_not_mem (G : VQubits {a // a ∉ A} → ℂ) :
    ∑ x : VQubits V, G (res (· ∉ A) x) = Fintype.card (VQubits {a // a ∈ A}) * ∑ t, G t := by
  calc ∑ x, G (res (· ∉ A) x) = ∑ q : VQubits {a // a ∈ A} × VQubits {a // a ∉ A}, G q.2 :=
        Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => Fin 2) _ _ fun x => rfl
    _ = ∑ _s : VQubits {a // a ∈ A}, ∑ t : VQubits {a // a ∉ A}, G t := Fintype.sum_prod_type' fun _ t => G t
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma idx_ne {i j : Fin (cutRank A ψ)} (hij : i ≠ j) : (idx A ψ i).1 ≠ (idx A ψ j).1 :=
  fun h => hij ((idx A ψ).injective (Subtype.ext h))

/-- The Schmidt vectors on `A` are orthogonal with nonzero members. -/
theorem orth_su : Orth (su A ψ) := by
  constructor
  · intro i j hij
    have h := sum_res_mem A fun s => star (bv A ψ (idx A ψ i).1 s) * bv A ψ (idx A ψ j).1 s
    rw [show (∑ x, star (su A ψ i x) * su A ψ j x) = _ from h]
    have h2 := inner_bv A ψ (idx A ψ i).1 (idx A ψ j).1
    rw [ite_eq_right (idx_ne A ψ hij)] at h2
    simp only [dotProduct, Pi.star_apply] at h2
    rw [h2, mul_zero]
  · intro i hi
    have h2 := inner_bv A ψ (idx A ψ i).1 (idx A ψ i).1
    rw [ite_eq_left rfl] at h2
    have hz : bv A ψ (idx A ψ i).1 = 0 := by
      funext s
      have := congrFun hi (comb A s fun _ => 0)
      simpa [su] using this
    rw [hz] at h2
    simp at h2

/-- The Schmidt vectors on `V ∖ A` are orthogonal with nonzero members. -/
theorem orth_sxi : Orth (sxi A ψ) := by
  constructor
  · intro i j hij
    have h := sum_res_not_mem A fun t =>
      star (gcol A ψ (bv A ψ (idx A ψ i).1) t) * gcol A ψ (bv A ψ (idx A ψ j).1) t
    simp only [sxi_eq]
    rw [h, sum_gcol_bv, ite_eq_right (idx_ne A ψ hij).symm, mul_zero]
  · intro i hi
    have h := sum_gcol_bv A ψ (idx A ψ i).1 (idx A ψ i).1
    rw [ite_eq_left rfl] at h
    have hz : ∀ t, gcol A ψ (bv A ψ (idx A ψ i).1) t = 0 := by
      intro t
      have := congrFun hi (comb A (fun _ => 0) t)
      rwa [sxi_eq, res_not_mem_comb] at this
    simp only [hz, star_zero, mul_zero, Finset.sum_const_zero] at h
    exact lam_ne_zero A ψ i (by exact_mod_cast h.symm)

/-- **`u_k = ⟨λ_k⁻¹ ξ_k|ψ⟩_{V∖A}`**: the Schmidt vectors on `A` are contractions of `ψ` over the qubits off `A`. -/
theorem su_eq_pip (k : Fin (cutRank A ψ)) (x : VQubits V) :
    su A ψ k x = pip (· ∉ A) (fun y => ((lam A ψ k : ℂ))⁻¹ * sxi A ψ k y) (fun y => ψ y) x := by
  rw [pip_smul_left]
  have hexp : ∀ t : VQubits {a // a ∉ A}, ψ (patch (· ∉ A) x t) =
      ∑ j, bv A ψ (idx A ψ j).1 (res (· ∈ A) x) * gcol A ψ (bv A ψ (idx A ψ j).1) t := by
    intro t
    rw [expand_schmidt A ψ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sxi_eq, patch_not_mem_eq, res_not_mem_comb]
    simp [su]
  have hsxi : ∀ t : VQubits {a // a ∉ A}, sxi A ψ k (patch (· ∉ A) x t) = gcol A ψ (bv A ψ (idx A ψ k).1) t := by
    intro t
    rw [sxi_eq, patch_not_mem_eq, res_not_mem_comb]
  have hp : pip (· ∉ A) (sxi A ψ k) (fun y => ψ y) x = (lam A ψ k : ℂ) * su A ψ k x := by
    simp only [pip, hexp, hsxi]
    calc ∑ t, star (gcol A ψ (bv A ψ (idx A ψ k).1) t) *
          ∑ j, bv A ψ (idx A ψ j).1 (res (· ∈ A) x) * gcol A ψ (bv A ψ (idx A ψ j).1) t
        = ∑ j, bv A ψ (idx A ψ j).1 (res (· ∈ A) x) *
            ∑ t, star (gcol A ψ (bv A ψ (idx A ψ k).1) t) * gcol A ψ (bv A ψ (idx A ψ j).1) t := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = ∑ j, bv A ψ (idx A ψ j).1 (res (· ∈ A) x) *
            (if j = k then (lam A ψ k : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_gcol_bv]
          by_cases hjk : j = k
          · subst hjk
            rw [ite_eq_left rfl, ite_eq_left rfl]
            rfl
          · rw [ite_eq_right (fun h => hjk ((idx A ψ).injective (Subtype.ext h))), ite_eq_right hjk]
      _ = (lam A ψ k : ℂ) * su A ψ k x := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [mul_comm]
          rfl
  rw [hp]
  have hl : (lam A ψ k : ℂ) ≠ 0 := by exact_mod_cast lam_ne_zero A ψ k
  rw [show star ((lam A ψ k : ℂ))⁻¹ = ((lam A ψ k : ℂ))⁻¹ by simp [Complex.conj_ofReal], ← mul_assoc,
    inv_mul_cancel₀ hl, one_mul]

end

end QCertBench.BOUNDEDSIM
