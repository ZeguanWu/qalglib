import QCertBench.TROTTERCOMM.Product
import QCertBench.TROTTER.Taylor

/-!
# TROTTERCOMM: the order condition removes the low orders (CSTWZ (51)–(53), Lemma B.1)

For `𝒮 = listExp L` of order `p ≥ 1` for `H` (item TROTTER's `IsOrder`):
* `isBigO_error`: `𝒮′ − H𝒮 = O(τ^p)` (the order condition of Theorem 9 in the form `ℰ𝒮 = O(τ^p)`):
  with `D = 𝒮 − e^{τH} = O(τ^{p+1})`, `𝒮′ − H𝒮 = D′ − HD`, and the derivatives of `D` of order `≤ p`
  vanish at `0` (item TROTTER's Taylor lemmas).
* `error_eq_sum_remainder`: by Theorem 10 (item HADAMARDLEMMA, `p ≥ 1`) each conjugation in
  `G = 𝒮′𝒮⁻¹` is a polynomial of degree `< p` plus its remainder `𝒞_k`; the polynomial part of `G − H`
  times `𝒮` is `O(τ^p)`, hence (with `𝒮⁻¹` bounded) the polynomial is `O(τ^p)`, so all its coefficients
  vanish (Lemma B.1; item TROTTER's `coeff_eq_zero_of_isLittleO`). Hence
  `𝒮′(τ) − H𝒮(τ) = ∑_k 𝒞_k(τ) 𝒮(τ)` for every `τ`.
-/

namespace QCertBench.TROTTERCOMM

open Matrix Filter Topology Asymptotics QCertBench.HADAMARDLEMMA QCertBench.TROTTER
open scoped Matrix.Norms.L2Operator Nat ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

/-- `𝒮′ − H𝒮`, the exponentiated-form error times `𝒮`. -/
noncomputable def errF (L : List M) (H : M) (τ : ℝ) : M :=
  genSum L τ * listExp L τ - H * listExp L τ

/-- The inverse product `e^{−τB_{N−1}} ⋯ e^{−τB₀}`. -/
noncomputable def listExpInv (L : List M) (τ : ℝ) : M :=
  ((L.map fun B => NormedSpace.exp (-(τ • B))).reverse).prod

theorem listExp_mul_inv : ∀ (L : List M) (τ : ℝ), listExp L τ * listExpInv L τ = 1
  | [], τ => by simp [listExp, listExpInv]
  | B :: L, τ => by
    rw [listExp_cons]
    simp only [listExpInv, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    have h := listExp_mul_inv L τ
    simp only [listExpInv] at h
    calc expPath B τ * listExp L τ *
          ((L.map fun B => NormedSpace.exp (-(τ • B))).reverse.prod * NormedSpace.exp (-(τ • B)))
        = expPath B τ * (listExp L τ *
            (L.map fun B => NormedSpace.exp (-(τ • B))).reverse.prod) *
            NormedSpace.exp (-(τ • B)) := by simp only [mul_assoc]
      _ = 1 := by
        rw [h, mul_one, expPath, ← Matrix.exp_add_of_commute _ _ (Commute.refl (τ • B)).neg_right,
          add_neg_cancel, NormedSpace.exp_zero]

theorem continuous_listExpInv (L : List M) : Continuous (listExpInv L) := by
  unfold listExpInv
  induction L with
  | nil => simpa using continuous_const
  | cons B L ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one]
    exact ih.mul ((contDiff_expPath (-B)).continuous.congr fun τ => by simp [expPath])

/-- **The order condition for `𝒮′ − H𝒮`**: if `𝒮` is of order `p ≥ 1` for `H`, then
`𝒮′ − H𝒮 = O(τ^p)`. -/
theorem isBigO_error (L : List M) (H : M) {p : ℕ} (hp : 1 ≤ p) (h : IsOrder p (listExp L) H) :
    errF L H =O[𝓝 0] fun τ : ℝ => τ ^ p := by
  set D : ℝ → M := fun τ => listExp L τ - expPath H τ with hD
  have hDc : ContDiff ℝ ∞ D := (contDiff_listExp L).sub (contDiff_expPath H)
  have hDO : D =O[𝓝 0] fun τ : ℝ => τ ^ (p + 1) := h
  have h0 := iteratedDeriv_eq_zero_of_isBigO hDc hDO
  have hderiv : ∀ τ, deriv D τ = genSum L τ * listExp L τ - H * expPath H τ := fun τ =>
    ((hasDerivAt_listExp L τ).sub (hasDerivAt_expPath H τ)).deriv
  have hdc : ContDiff ℝ ∞ (deriv D) := by
    simpa using ContDiff.iterate_deriv 1 hDc
  have hd0 : ∀ k ≤ p - 1, iteratedDeriv k (deriv D) 0 = 0 := fun k hk => by
    rw [← iteratedDeriv_succ']
    exact h0 (k + 1) (by omega)
  have hdO : deriv D =O[𝓝 0] fun τ : ℝ => τ ^ p := by
    have := isBigO_of_iteratedDeriv_eq_zero hdc hd0
    rwa [Nat.sub_add_cancel hp] at this
  have hHD : (fun τ => H * D τ) =O[𝓝 0] fun τ : ℝ => τ ^ p := by
    refine (IsBigO.of_bound ‖H‖ (Eventually.of_forall fun τ => norm_mul_le _ _)).trans
      (hDO.trans (isLittleO_pow_pow (by omega)).isBigO)
  refine (hdO.sub hHD).congr_left fun τ => ?_
  rw [hderiv, errF, hD]
  simp only [mul_sub]
  abel

/-- **The low orders vanish** (CSTWZ (52)–(53)): if `𝒮 = listExp L` is of order `p ≥ 1` for `H`, then
`𝒮′(τ) − H𝒮(τ) = ∑_k 𝒞_k(τ) 𝒮(τ)` for every `τ`, with `𝒞_k` the remainder (47) of the conjugation of
`B_k` by `B_{k−1}, …, B₀`. -/
theorem error_eq_sum_remainder (L : List M) (H : M) {p : ℕ} (hp : 1 ≤ p)
    (h : IsOrder p (listExp L) H) (τ : ℝ) :
    errF L H τ = ∑ k : Fin L.length,
      remainder (L.take k).reverse.get (L.get k) p τ * listExp L τ := by
  -- Theorem 10, (46), for each conjugation
  have hexp := fun k : Fin L.length =>
    ((theorem10 ι _ (L.take k).reverse.get (L.get k) p).1 hp)
  choose C hC using hexp
  set R : ℝ → M := fun τ => ∑ k : Fin L.length, remainder (L.take k).reverse.get (L.get k) p τ
  set c : ℕ → M := fun j =>
    if hj : j < p then (∑ k, C k ⟨j, hj⟩) - (if j = 0 then H else 0) else 0
  set P : ℝ → M := fun τ => ∑ j ∈ Finset.range p, τ ^ j • c j
  have hG : ∀ τ, genSum L τ - H = P τ + R τ := by
    intro τ
    simp only [genSum, ← conj_get, hC, Finset.sum_add_distrib, R, P, c]
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun j => τ ^ j • _) p]
    simp only [Fin.is_lt, dite_true, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
    have hH : ∑ j : Fin p, τ ^ (j : ℕ) • (if (j : ℕ) = 0 then H else 0) = H := by
      rw [Finset.sum_eq_single ⟨0, hp⟩]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
        simp [this]
      · simp
    rw [hH]
    abel
  have hF : ∀ τ, errF L H τ = P τ * listExp L τ + R τ * listExp L τ := fun τ => by
    rw [errF, ← sub_mul, hG, add_mul]
  -- `R 𝒮 = O(τ^p)` from (48)
  have hS1 : listExp L =O[𝓝 0] fun _ : ℝ => (1 : ℝ) :=
    ((contDiff_listExp L).continuous.tendsto 0).isBigO_one ℝ
  have hR : R =O[𝓝 0] fun τ : ℝ => τ ^ p := by
    show (fun τ => ∑ k : Fin L.length, remainder (L.take k).reverse.get (L.get k) p τ) =O[𝓝 0]
      (fun τ : ℝ => τ ^ p)
    refine IsBigO.fun_sum (fun k _ => ?_)
    set A := (L.take k).reverse.get
    have hb := fun τ => (theorem10 ι _ A (L.get k) p).2.1 τ
    refine IsBigO.of_bound (alphaComm A (L.get k) p / p ! * Real.exp (2 * ∑ i, ‖A i‖)) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with τ hτ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
    refine (hb τ).trans ?_
    rw [norm_pow, Real.norm_eq_abs]
    have hα := alphaComm_nonneg A (L.get k) p
    have hsum : 0 ≤ ∑ i, ‖A i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have he : Real.exp (2 * |τ| * ∑ i, ‖A i‖) ≤ Real.exp (2 * ∑ i, ‖A i‖) :=
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg τ])
    calc alphaComm A (L.get k) p * |τ| ^ p / p ! * Real.exp (2 * |τ| * ∑ i, ‖A i‖)
        ≤ alphaComm A (L.get k) p * |τ| ^ p / p ! * Real.exp (2 * ∑ i, ‖A i‖) := by gcongr
      _ = _ := by ring
  have hRS : (fun τ => R τ * listExp L τ) =O[𝓝 0] fun τ : ℝ => τ ^ p := by
    simpa using hR.mul hS1
  -- `P 𝒮 = O(τ^p)`, so `P = O(τ^p)`
  have hPS : (fun τ => P τ * listExp L τ) =O[𝓝 0] fun τ : ℝ => τ ^ p :=
    ((isBigO_error L H hp h).sub hRS).congr_left fun τ => by rw [hF]; abel
  have hP : P =O[𝓝 0] fun τ : ℝ => τ ^ p := by
    have hinv : listExpInv L =O[𝓝 0] fun _ : ℝ => (1 : ℝ) :=
      ((continuous_listExpInv L).tendsto 0).isBigO_one ℝ
    refine (hPS.mul hinv).congr' (Eventually.of_forall fun τ => ?_) (Eventually.of_forall
      fun τ => by simp)
    simp only
    rw [mul_assoc, listExp_mul_inv, mul_one]
  -- Lemma B.1: the coefficients vanish
  have hPo : (fun τ : ℝ => ∑ j ∈ Finset.range (p - 1 + 1), τ ^ j • c j) =o[𝓝[≠] 0]
      fun τ : ℝ => τ ^ (p - 1) := by
    rw [Nat.sub_add_cancel hp]
    exact (hP.trans_isLittleO (isLittleO_pow_pow (by omega))).mono nhdsWithin_le_nhds
  have hc0 := coeff_eq_zero_of_isLittleO (p - 1) c hPo
  have hPz : ∀ τ, P τ = 0 := fun τ =>
    Finset.sum_eq_zero fun j hj => by
      rw [hc0 j (by have := Finset.mem_range.1 hj; omega), smul_zero]
  rw [hF, hPz, zero_mul, zero_add, Finset.sum_mul]

end QCertBench.TROTTERCOMM
