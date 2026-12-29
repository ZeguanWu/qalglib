import QAlgLib.LIUUSYN.Duhamel
import QAlgLib.LIUUSYN.Log

/-!
# LIUUSYN, part 1: product telescoping and (E9)

`eq9 : Eq9` (App. E2, pp. 23–24: "Duhamel's formula and product telescoping therefore give" (E9)).

* `norm_orderedProd_le`, `norm_orderedProd_sub_le`: for factors of norm at most one, the product
  has norm at most one and `‖∏ V − ∏ V′‖ ≤ ∑_u ‖V_{K_u} − V′_{K_u}‖` (product telescoping).
* `norm_expI_sub_expI_le`: `‖e^{iτA} − e^{iτK̃}‖ ≤ τ‖A − K̃‖` for `τ ≥ 0` (Duhamel's bound).
* The durations `τ = λ/(N_q‖A_k‖)` are nonnegative, so the rounded product is within
  `r ∑_u α_{K_u} τ_u` of the unrounded one, and the triangle inequality gives (E9)'s first
  inequality.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-- A product of factors of norm at most one has norm at most one. -/
lemma norm_orderedProd_le {ι : Type} (V : ι → Op n) (hV : ∀ k, ‖V k‖ ≤ 1) :
    ∀ {N : ℕ} (K : Fin N → ι), ‖LIUQDRIFT.orderedProd V K‖ ≤ 1
  | 0, _ => by
    simp only [LIUQDRIFT.orderedProd]
    exact CStarRing.norm_one.le
  | N + 1, K => by
    simp only [LIUQDRIFT.orderedProd]
    calc ‖V (K (Fin.last N)) * LIUQDRIFT.orderedProd V (Fin.init K)‖
        ≤ ‖V (K (Fin.last N))‖ * ‖LIUQDRIFT.orderedProd V (Fin.init K)‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hV _) (norm_orderedProd_le V hV _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Product telescoping**: `‖∏ V − ∏ V′‖ ≤ ∑_u ‖V_{K_u} − V′_{K_u}‖` for factors of norm at most
one. -/
lemma norm_orderedProd_sub_le {ι : Type} (V V' : ι → Op n) (hV : ∀ k, ‖V k‖ ≤ 1)
    (hV' : ∀ k, ‖V' k‖ ≤ 1) :
    ∀ {N : ℕ} (K : Fin N → ι), ‖LIUQDRIFT.orderedProd V K - LIUQDRIFT.orderedProd V' K‖ ≤
      ∑ j, ‖V (K j) - V' (K j)‖
  | 0, _ => by simp [LIUQDRIFT.orderedProd]
  | N + 1, K => by
    simp only [LIUQDRIFT.orderedProd]
    set a := K (Fin.last N)
    set P := LIUQDRIFT.orderedProd V (Fin.init K)
    set P' := LIUQDRIFT.orderedProd V' (Fin.init K)
    have ih : ‖P - P'‖ ≤ ∑ j, ‖V (Fin.init K j) - V' (Fin.init K j)‖ :=
      norm_orderedProd_sub_le V V' hV hV' (Fin.init K)
    have hP' : ‖P'‖ ≤ 1 := norm_orderedProd_le V' hV' _
    have hsplit : V a * P - V' a * P' = V a * (P - P') + (V a - V' a) * P' := by noncomm_ring
    have h1 : ‖V a * (P - P')‖ ≤ ‖P - P'‖ :=
      (norm_mul_le _ _).trans (by
        have := hV a
        have := norm_nonneg (P - P')
        nlinarith)
    have h2 : ‖(V a - V' a) * P'‖ ≤ ‖V a - V' a‖ :=
      (norm_mul_le _ _).trans (by
        have := norm_nonneg (V a - V' a)
        have := norm_nonneg P'
        nlinarith)
    rw [hsplit, Fin.sum_univ_castSucc]
    calc ‖V a * (P - P') + (V a - V' a) * P'‖
        ≤ ‖V a * (P - P')‖ + ‖(V a - V' a) * P'‖ := norm_add_le _ _
      _ ≤ ‖P - P'‖ + ‖V a - V' a‖ := add_le_add h1 h2
      _ ≤ ∑ j, ‖V (Fin.init K j) - V' (Fin.init K j)‖ + ‖V a - V' a‖ := by linarith
      _ = ∑ j : Fin N, ‖V (K (Fin.castSucc j)) - V' (K (Fin.castSucc j))‖ +
            ‖V (K (Fin.last N)) - V' (K (Fin.last N))‖ := rfl

/-- `e^{isK} = e^{i(sK)}`. -/
lemma expI_eq_expI_smul_one (K : Op n) (s : ℝ) : QDRIFT.expI K s = QDRIFT.expI (s • K) 1 := by
  rw [LIUQDRIFT.expI_eq_exp_I_smul, expI_one]

/-- `‖e^{iτA} − e^{iτK̃}‖ ≤ τ‖A − K̃‖` for Hermitian `A`, `K̃` and `τ ≥ 0`. -/
lemma norm_expI_sub_expI_le {A Kt : Op n} (hA : A.IsHermitian) (hK : Kt.IsHermitian) {τ : ℝ}
    (hτ : 0 ≤ τ) : ‖QDRIFT.expI A τ - QDRIFT.expI Kt τ‖ ≤ τ * ‖A - Kt‖ := by
  rw [expI_eq_expI_smul_one A τ, expI_eq_expI_smul_one Kt τ]
  refine (expLipschitz n _ _ (LIUQDRIFT.isHermitian_real_smul hA τ)
    (LIUQDRIFT.isHermitian_real_smul hK τ)).trans (le_of_eq ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]

/-- The durations `τ = λ/(N_q‖A_k‖)` are nonnegative. -/
lemma time_nonneg {ι : Type} [Fintype ι] (A : ι → Op n) (Nq : ℕ) (k : ι) :
    0 ≤ LIUQDRIFT.time A Nq k := by
  unfold LIUQDRIFT.time LIUQDRIFT.lam
  exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- **(E9), first inequality.** -/
theorem eq9 : Eq9 := by
  intro n ι _ A Kt α r Nq K E e hA hK hr hE
  have hseg : ∀ k, ‖LIUQDRIFT.segment A Nq k‖ ≤ 1 := fun k =>
    LIUQDRIFT.norm_expI_le_one (hA k) _
  have hrnd : ∀ k, ‖QDRIFT.expI (Kt k) (LIUQDRIFT.time A Nq k)‖ ≤ 1 := fun k =>
    LIUQDRIFT.norm_expI_le_one (hK k) _
  have hstep : ∀ k, ‖LIUQDRIFT.segment A Nq k - QDRIFT.expI (Kt k) (LIUQDRIFT.time A Nq k)‖ ≤
      α k * LIUQDRIFT.time A Nq k * r := by
    intro k
    have h1 := norm_expI_sub_expI_le (hA k) (hK k) (time_nonneg A Nq k)
    have h2 : ‖A k - Kt k‖ ≤ r * α k := by rw [norm_sub_rev]; exact hr k
    have h3 := time_nonneg A Nq k
    unfold LIUQDRIFT.segment
    calc ‖QDRIFT.expI (A k) (LIUQDRIFT.time A Nq k) -
          QDRIFT.expI (Kt k) (LIUQDRIFT.time A Nq k)‖
        ≤ LIUQDRIFT.time A Nq k * ‖A k - Kt k‖ := h1
      _ ≤ LIUQDRIFT.time A Nq k * (r * α k) := mul_le_mul_of_nonneg_left h2 h3
      _ = α k * LIUQDRIFT.time A Nq k * r := by ring
  have htel := norm_orderedProd_sub_le (LIUQDRIFT.segment A Nq)
    (fun k => QDRIFT.expI (Kt k) (LIUQDRIFT.time A Nq k)) hseg hrnd K
  have hsum : ∑ j, ‖LIUQDRIFT.segment A Nq (K j) -
      QDRIFT.expI (Kt (K j)) (LIUQDRIFT.time A Nq (K j))‖ ≤
      r * LIUQDRIFT.weightedTime α A Nq K := by
    unfold LIUQDRIFT.weightedTime
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hstep (K j)
    linarith
  calc ‖LIUQDRIFT.orderedProd (fun k => QDRIFT.expI (Kt k) (LIUQDRIFT.time A Nq k)) K - E‖
      = ‖(LIUQDRIFT.orderedProd (LIUQDRIFT.segment A Nq) K - E) -
          (LIUQDRIFT.orderedProd (LIUQDRIFT.segment A Nq) K -
            LIUQDRIFT.orderedProd (fun k => QDRIFT.expI (Kt k) (LIUQDRIFT.time A Nq k)) K)‖ := by
        congr 1
        abel
    _ ≤ ‖LIUQDRIFT.orderedProd (LIUQDRIFT.segment A Nq) K - E‖ +
          ‖LIUQDRIFT.orderedProd (LIUQDRIFT.segment A Nq) K -
            LIUQDRIFT.orderedProd (fun k => QDRIFT.expI (Kt k) (LIUQDRIFT.time A Nq k)) K‖ :=
        norm_sub_le _ _
    _ ≤ e + r * LIUQDRIFT.weightedTime α A Nq K := add_le_add hE (htel.trans hsum)

end

end QAlgLib.LIUUSYN
