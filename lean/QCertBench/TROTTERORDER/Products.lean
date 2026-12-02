import QCertBench.TROTTERORDER.Statement
import QCertBench.TROTTER.ExpPath

/-!
# TROTTERORDER: derivatives of ordered products of exponentials

For a list `L = [q₁, …, qₙ]` of indices, generators `g`, and a strict order `R` along which `L` is
sorted, `lprod g L τ = ←∏_{q ∈ L} e^{τ g_q} = e^{τ g_{qₙ}} ⋯ e^{τ g_{q₁}}` (CSTWZ (6), (158)). Its
derivative has the two forms CSTWZ (165)–(166) and (160)–(163) use:
* `𝒮′ = (∑_p ←∏_{≻p} e^{τg} g_p →∏_{≻p} e^{−τg}) 𝒮` (`hasDerivAt_lprod_left`);
* `𝒮′ = 𝒮 (∑_p →∏_{≺p} e^{−τg} g_p ←∏_{≺p} e^{τg})` (`hasDerivAt_lprod_right`).
Both are proved by induction on `L`, peeling off the first factor to act (`q₁`, the rightmost).
-/

namespace QCertBench.TROTTERORDER

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Exp

theorem exp_smul_add (X : Matrix ι ι ℂ) (s u : ℝ) :
    NormedSpace.exp ((s + u) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (u • X) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right u)

theorem exp_neg_mul_exp (X : Matrix ι ι ℂ) (s : ℝ) :
    NormedSpace.exp ((-s) • X) * NormedSpace.exp (s • X) = 1 := by
  rw [← exp_smul_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

theorem exp_mul_exp_neg (X : Matrix ι ι ℂ) (s : ℝ) :
    NormedSpace.exp (s • X) * NormedSpace.exp ((-s) • X) = 1 := by
  rw [← exp_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

theorem commute_exp (X : Matrix ι ι ℂ) (s : ℝ) : Commute X (NormedSpace.exp (s • X)) :=
  ((Commute.refl X).smul_right s).exp_right

theorem continuous_exp_smul (X : Matrix ι ι ℂ) :
    Continuous fun s : ℝ => NormedSpace.exp (s • X) :=
  (TROTTER.contDiff_expPath X).continuous

end Exp

section Lists

variable {κ : Type*} (g : κ → Matrix ι ι ℂ)

/-- `e^{τ g_q}`. -/
noncomputable def ex (τ : ℝ) (q : κ) : Matrix ι ι ℂ :=
  NormedSpace.exp (τ • g q)

/-- `←∏_{q ∈ L} e^{τ g_q}`: the first element of `L` is the rightmost factor. -/
noncomputable def lprod (L : List κ) (τ : ℝ) : Matrix ι ι ℂ :=
  (L.map (ex g τ)).reverse.prod

/-- `→∏_{q ∈ L} e^{−τ g_q}`, the inverse of `lprod g L τ`. -/
noncomputable def rprodNeg (L : List κ) (τ : ℝ) : Matrix ι ι ℂ :=
  (L.map (ex g (-τ))).prod

theorem lprod_nil : lprod g ([] : List κ) = fun _ => 1 := by
  funext τ; simp [lprod]

theorem lprod_cons (x : κ) (L : List κ) (τ : ℝ) :
    lprod g (x :: L) τ = lprod g L τ * ex g τ x := by
  simp [lprod]

theorem rprodNeg_nil (τ : ℝ) : rprodNeg g ([] : List κ) τ = 1 := by
  simp [rprodNeg]

theorem rprodNeg_cons (x : κ) (L : List κ) (τ : ℝ) :
    rprodNeg g (x :: L) τ = ex g (-τ) x * rprodNeg g L τ := by
  simp [rprodNeg]

theorem ex_neg_mul_ex (τ : ℝ) (q : κ) : ex g (-τ) q * ex g τ q = 1 :=
  exp_neg_mul_exp (g q) τ

theorem ex_mul_ex_neg (τ : ℝ) (q : κ) : ex g τ q * ex g (-τ) q = 1 :=
  exp_mul_exp_neg (g q) τ

theorem ex_zero (q : κ) : ex g 0 q = 1 := by
  simp [ex]

theorem commute_ex (τ : ℝ) (q : κ) : Commute (g q) (ex g τ q) :=
  commute_exp (g q) τ

theorem rprodNeg_mul_lprod (L : List κ) (τ : ℝ) : rprodNeg g L τ * lprod g L τ = 1 := by
  induction L with
  | nil => simp [rprodNeg, lprod]
  | cons x L ih =>
    rw [rprodNeg_cons, lprod_cons, mul_assoc, ← mul_assoc (rprodNeg g L τ), ih, one_mul,
      ex_neg_mul_ex]

theorem lprod_mul_rprodNeg (L : List κ) (τ : ℝ) : lprod g L τ * rprodNeg g L τ = 1 := by
  induction L with
  | nil => simp [rprodNeg, lprod]
  | cons x L ih =>
    rw [rprodNeg_cons, lprod_cons, mul_assoc, ← mul_assoc (ex g τ x), ex_mul_ex_neg, one_mul, ih]

theorem lprod_zero (L : List κ) : lprod g L 0 = 1 := by
  simp [lprod, show ex g 0 = fun _ => (1 : Matrix ι ι ℂ) from funext (ex_zero g)]

theorem hasDerivAt_ex (q : κ) (τ : ℝ) : HasDerivAt (fun s => ex g s q) (g q * ex g τ q) τ :=
  hasDerivAt_exp_smul_const' (g q) τ

theorem continuous_ex (q : κ) : Continuous fun s => ex g s q :=
  continuous_exp_smul (g q)

theorem continuous_lprod (L : List κ) : Continuous (lprod g L) := by
  have : lprod g L = fun τ => (L.reverse.map fun q => ex g τ q).prod := by
    funext τ; simp [lprod, List.map_reverse]
  rw [this]
  exact continuous_list_prod _ fun q _ => continuous_ex g q

theorem continuous_rprodNeg (L : List κ) : Continuous (rprodNeg g L) := by
  have : rprodNeg g L = fun τ => (L.map fun q => ex g (-τ) q).prod := rfl
  rw [this]
  exact continuous_list_prod _ fun q _ => (continuous_ex g q).comp continuous_neg

variable (R : κ → κ → Prop) [DecidableRel R]

/-- `∑_{p ∈ L} ←∏_{q ≻ p} e^{τg_q} g_p →∏_{q ≻ p} e^{−τg_q}` (CSTWZ (166), (33)). -/
noncomputable def eSum (L : List κ) (τ : ℝ) : Matrix ι ι ℂ :=
  (L.map fun p => lprod g (L.filter fun q => R p q) τ * g p *
    rprodNeg g (L.filter fun q => R p q) τ).sum

/-- `∑_{p ∈ L} →∏_{q ≺ p} e^{−τg_q} g_p ←∏_{q ≺ p} e^{τg_q}` (CSTWZ (163), (32)). -/
noncomputable def tSum (L : List κ) (τ : ℝ) : Matrix ι ι ℂ :=
  (L.map fun p => rprodNeg g (L.filter fun q => R q p) τ * g p *
    lprod g (L.filter fun q => R q p) τ).sum

theorem continuous_eSum (L : List κ) : Continuous (eSum g R L) := by
  have : eSum g R L = fun τ => (L.map fun p => lprod g (L.filter fun q => R p q) τ * g p *
      rprodNeg g (L.filter fun q => R p q) τ).sum := rfl
  rw [this]
  exact continuous_list_sum _ fun p _ =>
    ((continuous_lprod g _).mul continuous_const).mul (continuous_rprodNeg g _)

theorem continuous_tSum (L : List κ) : Continuous (tSum g R L) := by
  have : tSum g R L = fun τ => (L.map fun p => rprodNeg g (L.filter fun q => R q p) τ * g p *
      lprod g (L.filter fun q => R q p) τ).sum := rfl
  rw [this]
  exact continuous_list_sum _ fun p _ =>
    ((continuous_rprodNeg g _).mul continuous_const).mul (continuous_lprod g _)

variable {R}

/-- The splitting of `eSum` at the first element. -/
theorem eSum_cons (hirr : ∀ x, ¬ R x x) (hasymm : ∀ x y, R x y → ¬ R y x) (x : κ) (L : List κ)
    (hx : ∀ y ∈ L, R x y) (τ : ℝ) :
    eSum g R (x :: L) τ = lprod g L τ * g x * rprodNeg g L τ + eSum g R L τ := by
  have h1 : ((x :: L).filter fun q => R x q) = L := by
    rw [List.filter_cons_of_neg (by simpa using hirr x), List.filter_eq_self]
    intro y hy; simpa using hx y hy
  have h2 : ∀ p ∈ L, ((x :: L).filter fun q => R p q) = L.filter fun q => R p q := by
    intro p hp
    rw [List.filter_cons_of_neg (by simpa using hasymm x p (hx p hp))]
  simp only [eSum, List.map_cons, List.sum_cons, h1]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun p hp => by rw [h2 p hp])

/-- The splitting of `tSum` at the first element. -/
theorem tSum_cons (hirr : ∀ x, ¬ R x x) (hasymm : ∀ x y, R x y → ¬ R y x) (x : κ) (L : List κ)
    (hx : ∀ y ∈ L, R x y) (τ : ℝ) :
    tSum g R (x :: L) τ = g x + ex g (-τ) x * tSum g R L τ * ex g τ x := by
  have h1 : ((x :: L).filter fun q => R q x) = [] := by
    rw [List.filter_cons_of_neg (by simpa using hirr x), List.filter_eq_nil_iff]
    intro y hy; simpa using hasymm x y (hx y hy)
  have h2 : ∀ p ∈ L, ((x :: L).filter fun q => R q p) = x :: L.filter fun q => R q p := by
    intro p hp
    rw [List.filter_cons_of_pos (by simpa using hx p hp)]
  simp only [tSum, List.map_cons, List.sum_cons, h1, rprodNeg_nil, lprod_nil, one_mul, mul_one]
  congr 1
  rw [List.map_congr_left fun p hp => by rw [h2 p hp, rprodNeg_cons, lprod_cons]]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [mul_assoc]

/-- **CSTWZ (165)–(166)**: `d/dτ ←∏ e^{τg} = (∑_p ←∏_{≻p} e^{τg} g_p →∏_{≻p} e^{−τg}) ←∏ e^{τg}`. -/
theorem hasDerivAt_lprod_left (hirr : ∀ x, ¬ R x x) (hasymm : ∀ x y, R x y → ¬ R y x)
    (L : List κ) (hL : L.Pairwise R) (τ : ℝ) :
    HasDerivAt (lprod g L) (eSum g R L τ * lprod g L τ) τ := by
  induction L with
  | nil =>
    rw [lprod_nil]
    simpa [eSum] using hasDerivAt_const τ (1 : Matrix ι ι ℂ)
  | cons x L ih =>
    rw [List.pairwise_cons] at hL
    have hfun : lprod g (x :: L) = fun s => lprod g L s * ex g s x := by
      funext s; exact lprod_cons g x L s
    have hd := (ih hL.2).mul (hasDerivAt_ex g x τ)
    rw [hfun]
    convert hd using 1
    beta_reduce
    rw [eSum_cons g hirr hasymm x L hL.1]
    have hc := (commute_ex g τ x).eq
    calc (lprod g L τ * g x * rprodNeg g L τ + eSum g R L τ) * (lprod g L τ * ex g τ x)
        = lprod g L τ * g x * (rprodNeg g L τ * lprod g L τ) * ex g τ x +
            eSum g R L τ * lprod g L τ * ex g τ x := by noncomm_ring
      _ = eSum g R L τ * lprod g L τ * ex g τ x + lprod g L τ * (g x * ex g τ x) := by
            rw [rprodNeg_mul_lprod, mul_one, add_comm, mul_assoc (lprod g L τ)]

/-- **CSTWZ (160)–(163)**: `d/dτ ←∏ e^{τg} = ←∏ e^{τg} (∑_p →∏_{≺p} e^{−τg} g_p ←∏_{≺p} e^{τg})`. -/
theorem hasDerivAt_lprod_right (hirr : ∀ x, ¬ R x x) (hasymm : ∀ x y, R x y → ¬ R y x)
    (L : List κ) (hL : L.Pairwise R) (τ : ℝ) :
    HasDerivAt (lprod g L) (lprod g L τ * tSum g R L τ) τ := by
  induction L with
  | nil =>
    rw [lprod_nil]
    simpa [tSum] using hasDerivAt_const τ (1 : Matrix ι ι ℂ)
  | cons x L ih =>
    rw [List.pairwise_cons] at hL
    have hfun : lprod g (x :: L) = fun s => lprod g L s * ex g s x := by
      funext s; exact lprod_cons g x L s
    have hd := (ih hL.2).mul (hasDerivAt_ex g x τ)
    rw [hfun]
    convert hd using 1
    beta_reduce
    rw [tSum_cons g hirr hasymm x L hL.1]
    have hc := (commute_ex g τ x).eq
    calc lprod g L τ * ex g τ x * (g x + ex g (-τ) x * tSum g R L τ * ex g τ x)
        = lprod g L τ * (ex g τ x * g x) +
            lprod g L τ * (ex g τ x * ex g (-τ) x) * tSum g R L τ * ex g τ x := by
          noncomm_ring
      _ = lprod g L τ * tSum g R L τ * ex g τ x + lprod g L τ * (g x * ex g τ x) := by
            rw [ex_mul_ex_neg, mul_one, ← hc, add_comm]

end Lists

end QCertBench.TROTTERORDER
