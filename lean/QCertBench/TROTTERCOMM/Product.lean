import QCertBench.TROTTERCOMM.Refined
import QCertBench.TROTTER.Lemma6

/-!
# TROTTERCOMM: the product formula as a list of factors

For a list `L = [B₀, …, B_{N−1}]` of generators, item TROTTER's `listExp L τ = e^{τB₀} ⋯ e^{τB_{N−1}}`
(`productFormula = listExp (pfList …)`):
* `hasDerivAt_listExp`: `𝒮′(τ) = G(τ) 𝒮(τ)` with `G(τ) = ∑_k e^{τB₀} ⋯ e^{τB_{k−1}} B_k e^{−τB_{k−1}} ⋯
  e^{−τB₀}`, the conjugation of `B_k` by the factors to its left (item HADAMARDLEMMA's `conj` with the
  layers `B_{k−1}, …, B₀`, innermost first). So `𝒮′ − H𝒮 = (G − H)𝒮 = ℰ𝒮`, the exponentiated-form
  error of CSTWZ Theorem 8 (33).
* `norm_remainder_mul_listExp_le`: the remainder of Theorem 10 for the `k`-th conjugation, times
  `𝒮(τ)`, is at most `α_comm τ^p/p! e^{τ∑_j w_j}` (`norm_remainder_mul_le` and
  `𝒮 = e^{τB₀} ⋯ e^{τB_{k−1}} · e^{τB_k} ⋯ e^{τB_{N−1}}`).
-/

namespace QCertBench.TROTTERCOMM

open Matrix QCertBench.HADAMARDLEMMA QCertBench.TROTTER
open scoped Matrix.Norms.L2Operator Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

theorem ofFn_get_comp {α β : Type*} (l : List α) (f : α → β) :
    List.ofFn (fun i => f (l.get i)) = l.map f := by
  rw [show (fun i => f (l.get i)) = f ∘ l.get from rfl, ← List.map_ofFn, List.ofFn_get]

/-- `conj` with the layers given as a list, innermost first. -/
noncomputable def conjL (l : List M) (X : M) (τ : ℝ) : M :=
  (l.map fun B => expPath B τ).reverse.prod * X *
    (l.map fun B => NormedSpace.exp (-(τ • B))).prod

theorem conj_get (l : List M) (X : M) (τ : ℝ) : conj l.get X τ = conjL l X τ := by
  simp only [conj, conjL, expPath]
  rw [ofFn_get_comp l (fun B => NormedSpace.exp (τ • B)),
    ofFn_get_comp l (fun B => NormedSpace.exp (-(τ • B)))]

theorem leftU_get (l : List M) (τ : ℝ) :
    leftU l.get τ = (l.map fun B => expPath B τ).reverse.prod := by
  simp only [leftU, expPath]
  rw [ofFn_get_comp l (fun B => NormedSpace.exp (τ • B))]

theorem conjL_nil (X : M) (τ : ℝ) : conjL [] X τ = X := by
  simp [conjL]

theorem conjL_append_single (l : List M) (B X : M) (τ : ℝ) :
    conjL (l ++ [B]) X τ = expPath B τ * conjL l X τ * NormedSpace.exp (-(τ • B)) := by
  simp [conjL, List.map_append, List.reverse_append, List.prod_append, mul_assoc]

/-- `G(τ) = ∑_k conj(B_{k−1}, …, B₀; B_k)`, the generator of `𝒮′𝒮⁻¹`. -/
noncomputable def genSum (L : List M) (τ : ℝ) : M :=
  ∑ k : Fin L.length, conjL (L.take k).reverse (L.get k) τ

theorem genSum_nil (τ : ℝ) : genSum ([] : List M) τ = 0 := by
  simp [genSum]

theorem genSum_cons (B : M) (L : List M) (τ : ℝ) :
    genSum (B :: L) τ = B + expPath B τ * genSum L τ * NormedSpace.exp (-(τ • B)) := by
  show ∑ k : Fin (L.length + 1), conjL ((B :: L).take k).reverse ((B :: L).get k) τ = _
  rw [Fin.sum_univ_succ]
  congr 1
  · simp [conjL_nil]
  · rw [genSum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.val_succ, List.take_succ_cons, List.reverse_cons]
    rw [conjL_append_single]
    rfl

/-- **`𝒮′ = G 𝒮`** for `𝒮(τ) = e^{τB₀} ⋯ e^{τB_{N−1}}`. -/
theorem hasDerivAt_listExp : ∀ (L : List M) (τ : ℝ),
    HasDerivAt (listExp L) (genSum L τ * listExp L τ) τ
  | [], τ => by
    rw [listExp_nil, genSum_nil, zero_mul]
    exact hasDerivAt_const τ 1
  | B :: L, τ => by
    rw [listExp_cons]
    have h := (hasDerivAt_expPath B τ).mul (hasDerivAt_listExp L τ)
    convert h using 1
    rw [genSum_cons]
    have hinv : NormedSpace.exp (-(τ • B)) * expPath B τ = 1 := exp_neg_mul_exp (τ • B)
    calc (B + expPath B τ * genSum L τ * NormedSpace.exp (-(τ • B))) * (expPath B τ * listExp L τ)
        = B * expPath B τ * listExp L τ + expPath B τ * genSum L τ *
            (NormedSpace.exp (-(τ • B)) * expPath B τ) * listExp L τ := by
          simp only [add_mul, mul_assoc]
      _ = _ := by rw [hinv, mul_one, mul_assoc (expPath B τ)]

/-- `𝒮 = (e^{τB₀} ⋯ e^{τB_{k−1}}) (e^{τB_k} ⋯ e^{τB_{N−1}})`, the first factor `leftU` of the layers. -/
theorem listExp_eq_leftU_mul (L : List M) (k : ℕ) (τ : ℝ) :
    listExp L τ = leftU (L.take k).reverse.get τ * listExp (L.drop k) τ := by
  rw [leftU_get, List.map_reverse, List.reverse_reverse, listExp, listExp, List.map_take,
    List.map_drop, List.prod_take_mul_prod_drop]

theorem norm_listExp_le (L : List M) (w : M → ℝ) (τ : ℝ)
    (h : ∀ B ∈ L, ‖expPath B τ‖ ≤ Real.exp (τ * w B)) :
    ‖listExp L τ‖ ≤ Real.exp (τ * (L.map w).sum) := by
  induction L with
  | nil => simpa [listExp] using norm_one_le
  | cons B L ih =>
    rw [listExp_cons, List.map_cons, List.sum_cons, mul_add, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (h B (by simp)) (ih fun B' hB' => h B' (by simp [hB']))
      (norm_nonneg _) (Real.exp_pos _).le)

/-- **One remainder times `𝒮(τ)`** (CSTWZ App. C, pp. 52–53): for the `k`-th conjugation,
`‖𝒞_k(τ) 𝒮(τ)‖ ≤ α_comm(B_{k−1}, …, B₀; B_k) τ^p/p! e^{τ∑_j w(B_j)}`, for `τ ≥ 0` and weights with
`‖e^{uB}‖ ≤ e^{u w(B)}` for `0 ≤ u ≤ τ`. -/
theorem norm_remainder_mul_listExp_le (L : List M) (w : M → ℝ) (p : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hw0 : ∀ B ∈ L, 0 ≤ w B)
    (hw : ∀ B ∈ L, ∀ u : ℝ, 0 ≤ u → u ≤ τ → ‖NormedSpace.exp (u • B)‖ ≤ Real.exp (u * w B))
    (k : Fin L.length) :
    ‖remainder (L.take k).reverse.get (L.get k) p τ * listExp L τ‖ ≤
      alphaComm (L.take k).reverse.get (L.get k) p * τ ^ p / p ! *
        Real.exp (τ * (L.map w).sum) := by
  set l := (L.take k).reverse
  have hmem : ∀ i, l.get i ∈ L := fun i =>
    List.mem_of_mem_take (List.mem_reverse.1 (List.get_mem l i))
  have h1 := norm_remainder_mul_le l.get (fun i => w (l.get i)) (L.get k) p τ hτ
    (fun i => hw0 _ (hmem i)) (fun i u h₁ h₂ => hw _ (hmem i) u h₁ h₂)
  have hsum : ∑ i, w (l.get i) = ((L.take k).map w).sum := by
    rw [← List.sum_ofFn, ofFn_get_comp l w, List.map_reverse, List.sum_reverse]
  have h2 : ‖listExp (L.drop k) τ‖ ≤ Real.exp (τ * ((L.drop k).map w).sum) :=
    norm_listExp_le _ w τ fun B hB => by
      simpa [expPath] using hw B (List.mem_of_mem_drop hB) τ hτ le_rfl
  rw [listExp_eq_leftU_mul L k τ, ← mul_assoc]
  calc ‖remainder l.get (L.get k) p τ * leftU l.get τ * listExp (L.drop k) τ‖
      ≤ ‖remainder l.get (L.get k) p τ * leftU l.get τ‖ * ‖listExp (L.drop k) τ‖ := norm_mul_le _ _
    _ ≤ alphaComm l.get (L.get k) p * τ ^ p / p ! * Real.exp (τ * ((L.take k).map w).sum) *
          Real.exp (τ * ((L.drop k).map w).sum) := by
        rw [← hsum]
        exact mul_le_mul h1 h2 (norm_nonneg _) (by
          have := alphaComm_nonneg l.get (L.get k) p
          positivity)
    _ = alphaComm l.get (L.get k) p * τ ^ p / p ! * Real.exp (τ * (L.map w).sum) := by
        rw [mul_assoc, ← Real.exp_add, ← mul_add, List.map_take, List.map_drop,
          List.sum_take_add_sum_drop]

end QCertBench.TROTTERCOMM
