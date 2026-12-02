import QCertBench.BACKTRACK.Program
import QCertBench.BACKTRACK.Path
import QCertBench.ELECWALK.Detect

/-!
# BACKTRACK: the two cases of the proof of Lemma 6

* **Positive case** (`accept_pos`). With a marked `x0` and the root unmarked, `Mon18` (1),
  `φ = √n|r⟩ + ∑_{x ≠ r, x ⇝ x0} (−1)^{ℓ(x)}|x⟩`, is orthogonal to every `ψ_x` of an unmarked `x`, so `R_B R_A φ = φ`
  (`walk_phi`). With `⟨φ, r⟩ = √n` and `‖φ‖² ≤ n + ℓ(x0) ≤ 2n`, a round accepts with probability at least `1/2`, at
  every precision.
* **Negative case** (`accept_neg`). With no marked vertex, `η = |r⟩ + √n ∑_{x ≠ r}|x⟩` has `Π_A η = 0` and
  `Π_B η = |r⟩` (`projA_eta`, `projB_eta`), and `‖η‖² ≤ n|V|`. EFFGAP's `lmr_bound` with the window `4π/2^s` (twice
  the mesh) bounds the small phases by `(2π/2^s)² n|V|`, and QPE's amplitude bound the large ones by `1/16`.
-/

namespace QCertBench.BACKTRACK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE QCertBench.JORDANROT QCertBench.EFFGAP
open Matrix

universe u

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type u} [Fintype V] {root : V} {parent : V → V} {depth : V → ℕ}

/-! ## `⟨ψ_x, v⟩` -/

lemma sum_coef (x : V) (S : Finset V) (c a : ℂ) (v : EuclideanSpace ℂ V) :
    ∑ z, c * ((if z = x then 1 else 0) + a * (if z ∈ S then 1 else 0)) * v z =
      c * (v x + a * ∑ y ∈ S, v y) := by
  have h : ∀ z, c * ((if z = x then (1 : ℂ) else 0) + a * (if z ∈ S then 1 else 0)) * v z =
      c * (if z = x then v z else 0) + c * a * (if z ∈ S then v z else 0) := by
    intro z
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_ite_mem, Finset.univ_inter]
  ring

lemma inner_psi_root (n : ℕ) (v : EuclideanSpace ℂ V) :
    ⟪psi root parent n root, v⟫_ℂ =
      (((Real.sqrt (1 + degree root parent root * n))⁻¹ : ℝ) : ℂ) *
        (v root + ((Real.sqrt n : ℝ) : ℂ) * ∑ y ∈ children root parent root, v y) := by
  rw [inner_psi, ← sum_coef]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [psiCoef, if_pos rfl]
  split_ifs <;> push_cast <;> ring

lemma inner_psi_ne (n : ℕ) {x : V} (hx : x ≠ root) (v : EuclideanSpace ℂ V) :
    ⟪psi root parent n x, v⟫_ℂ =
      (((Real.sqrt (degree root parent x))⁻¹ : ℝ) : ℂ) * (v x + 1 * ∑ y ∈ children root parent x, v y) := by
  rw [inner_psi, ← sum_coef]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [psiCoef, if_neg hx]
  split_ifs <;> push_cast <;> ring

/-! ## A generic step: a fixed vector has phase `0` -/

lemma theta_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {U : E →L[ℂ] E} (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) {m : ℕ}
    {b : OrthonormalBasis (Fin m) ℂ E} {θ : Fin m → ℝ} (hb : IsPhaseEigenbasis U b θ) {v : E}
    (hv : U v = v) (i : Fin m) (h : ⟪b i, v⟫_ℂ ≠ 0) : θ i = 0 := by
  have h1 : U v = (1 : ℂ) • v := by rw [hv, one_smul]
  have h2 := eigen_eq_of_inner_ne_zero hU (hb i).2 h1 h
  have h3 : Complex.exp ((θ i : ℂ) * Complex.I) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
    rw [h2]
    simp
  have h4 := abs_le_of_exp_eq (hb i).1 h3
  simpa using h4

/-! ## The positive case -/

variable (root parent depth) in
/-- `Mon18` (1): `φ = √n|r⟩ + ∑_{x ≠ r, x ⇝ x0} (−1)^{ℓ(x)}|x⟩`. -/
def phiVec (n : ℕ) (x0 : V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun z =>
    if z = root then ((Real.sqrt n : ℝ) : ℂ)
    else if IsAnc parent depth z x0 then (-1 : ℂ) ^ depth z else 0

lemma phiVec_apply (n : ℕ) (x0 z : V) :
    phiVec root parent depth n x0 z =
      if z = root then ((Real.sqrt n : ℝ) : ℂ)
      else if IsAnc parent depth z x0 then (-1 : ℂ) ^ depth z else 0 := rfl

lemma sum_children_phi (ht : IsRootedTree root parent depth) {n : ℕ} {x0 x : V}
    (hx : IsAnc parent depth x x0) (hne : x ≠ x0) :
    ∑ y ∈ children root parent x, phiVec root parent depth n x0 y = (-1 : ℂ) ^ (depth x + 1) := by
  obtain ⟨y0, hy0, ha0⟩ := ht.anc_child_exists hx hne
  rw [Finset.sum_eq_single_of_mem y0 hy0]
  · rw [phiVec_apply, if_neg (mem_children.1 hy0).1, if_pos ha0, ht.depth_child hy0]
  · intro y hy hne'
    have hna : ¬ IsAnc parent depth y x0 := fun ha => hne' (ht.anc_child_unique hy hy0 ha ha0)
    rw [phiVec_apply, if_neg (mem_children.1 hy).1, if_neg hna]

lemma sum_children_phi_off (ht : IsRootedTree root parent depth) {n : ℕ} {x0 x : V}
    (hx : ¬ IsAnc parent depth x x0) :
    ∑ y ∈ children root parent x, phiVec root parent depth n x0 y = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [phiVec_apply, if_neg (mem_children.1 hy).1, if_neg (ht.not_anc_child hx hy)]

/-- `φ` is orthogonal to `ψ_x` for every unmarked `x`. -/
lemma inner_psi_phi (ht : IsRootedTree root parent depth) {n : ℕ} {M : Finset V} {x0 : V}
    (hx0 : x0 ∈ M) (hr : root ∉ M) {x : V} (hx : x ∉ M) :
    ⟪psi root parent n x, phiVec root parent depth n x0⟫_ℂ = 0 := by
  have hx0r : x0 ≠ root := fun h => hr (h ▸ hx0)
  by_cases hxr : x = root
  · rw [hxr, inner_psi_root, sum_children_phi ht (ht.anc_root x0) (Ne.symm hx0r), ht.depth_root,
      phiVec_apply, if_pos rfl]
    ring
  · rw [inner_psi_ne n hxr]
    by_cases ha : IsAnc parent depth x x0
    · have hne : x ≠ x0 := fun h => hx (h ▸ hx0)
      rw [sum_children_phi ht ha hne, phiVec_apply, if_neg hxr, if_pos ha]
      ring
    · rw [sum_children_phi_off ht ha, phiVec_apply, if_neg hxr, if_neg ha]
      ring

/-- `R_B R_A φ = φ`. -/
lemma walk_phi (ht : IsRootedTree root parent depth) {n : ℕ} {M : Finset V} {x0 : V}
    (hx0 : x0 ∈ M) (hr : root ∉ M) :
    walkOp root parent depth n M (phiVec root parent depth n x0) = phiVec root parent depth n x0 := by
  have hA : reflA root parent depth n M (phiVec root parent depth n x0) =
      phiVec root parent depth n x0 := by
    rw [reflA, Finset.sum_eq_zero (fun x hx => by
      rw [inner_psi_phi ht hx0 hr (Finset.mem_filter.1 hx).2.2, zero_smul]), smul_zero, sub_zero]
  have hB : reflB root parent depth n M (phiVec root parent depth n x0) =
      phiVec root parent depth n x0 := by
    rw [reflB, Finset.sum_eq_zero (fun x hx => by
      rw [inner_psi_phi ht hx0 hr (Finset.mem_filter.1 hx).2.2, zero_smul]), smul_zero, sub_zero]
  rw [walkOp_apply, hA, hB]

lemma inner_phi_root (n : ℕ) (x0 : V) :
    ⟪phiVec root parent depth n x0, bvec root⟫_ℂ = ((Real.sqrt n : ℝ) : ℂ) := by
  rw [bvec, EuclideanSpace.inner_single_right, phiVec_apply, if_pos rfl, Complex.conj_ofReal, one_mul]

lemma norm_sq_phi (ht : IsRootedTree root parent depth) (n : ℕ) (x0 : V) :
    ‖phiVec root parent depth n x0‖ ^ 2 ≤ n + depth x0 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ z, ‖phiVec root parent depth n x0 z‖ ^ 2 =
      (if z = root then (n : ℝ) else 0) +
        (if z ≠ root ∧ IsAnc parent depth z x0 then 1 else 0) := by
    intro z
    rw [phiVec_apply]
    by_cases hz : z = root
    · simp [hz, Complex.norm_real, Real.sq_sqrt (Nat.cast_nonneg n)]
    · by_cases ha : IsAnc parent depth z x0
      · simp [hz, ha]
      · simp [hz, ha]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_boole]
  have := ht.card_anc_le x0
  have hc : ((Finset.univ.filter fun z => z ≠ root ∧ IsAnc parent depth z x0).card : ℝ) ≤ depth x0 := by
    exact_mod_cast this
  linarith

/-- **The positive case**: with a marked vertex and the root unmarked, a round accepts with
probability at least `1/2`, at every number `s` of estimate qubits. -/
theorem accept_pos (ht : IsRootedTree root parent depth) {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ x, depth x ≤ n) {M : Finset V} (hM : M.Nonempty) (hr : root ∉ M) {q : ℕ}
    {enc : V ↪ Qubits q} {UA UB : Op q} (hA : IsReflBox (reflA root parent depth n M) enc UA)
    (hB : IsReflBox (reflB root parent depth n M) enc UB) (s : ℕ) :
    1 / 2 ≤ roundProb s q enc root UA UB 0 := by
  obtain ⟨x0, hx0⟩ := hM
  obtain ⟨b, θ, hb⟩ := exists_phaseEigenbasis (walkOp root parent depth n M) (walkOp_inner ht n M)
  rw [roundProb_formula s n M hA hB hb]
  set v := phiVec root parent depth n x0 with hv
  set χ : EuclideanSpace ℂ V := bvec root with hχ
  have hfix : walkOp root parent depth n M v = v := walk_phi ht hx0 hr
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ : Finset (Fin _))
    (r := fun i => ‖⟪v, b i⟫_ℂ‖ * ‖⟪b i, χ⟫_ℂ‖) (f := fun i => ‖⟪b i, v⟫_ℂ‖ ^ 2)
    (g := fun i => ‖⟪b i, χ⟫_ℂ‖ ^ 2 * ‖amp s (ELECWALK.phaseOf (θ i)) 0‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun _ _ => by positivity) (fun i _ => by
      rw [norm_inner_symm v (b i)]
      by_cases h : ⟪b i, v⟫_ℂ = 0
      · simp [h]
      · rw [theta_zero (walkOp_inner ht n M) hb hfix i h, ELECWALK.amp_zero]
        ring)
  rw [b.sum_sq_norm_inner_right v] at hcs
  have hin : ‖⟪v, χ⟫_ℂ‖ ≤ ∑ i, ‖⟪v, b i⟫_ℂ‖ * ‖⟪b i, χ⟫_ℂ‖ := by
    rw [← b.sum_inner_mul_inner v χ]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => norm_mul _ _
  have hval : ‖⟪v, χ⟫_ℂ‖ ^ 2 = n := by
    rw [hv, hχ, inner_phi_root, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnorm : ‖v‖ ^ 2 ≤ 2 * n := by
    have h1 := norm_sq_phi ht n x0
    have h2 : (depth x0 : ℝ) ≤ n := by exact_mod_cast hd x0
    rw [hv]
    linarith
  set A := ∑ i, ‖⟪b i, χ⟫_ℂ‖ ^ 2 * ‖amp s (ELECWALK.phaseOf (θ i)) 0‖ ^ 2 with hAdef
  have h1 : (n : ℝ) ≤ ‖v‖ ^ 2 * A := by
    rw [← hval]
    exact (pow_le_pow_left₀ (norm_nonneg _) hin 2).trans hcs
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  have h2 : (n : ℝ) ≤ 2 * n * A := h1.trans (mul_le_mul_of_nonneg_right hnorm hA0)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-! ## The negative case -/

lemma sum_coef_real (x : V) (S : Finset V) (c a : ℝ) (f : V → ℝ) :
    ∑ z, c * ((if z = x then 1 else 0) + a * (if z ∈ S then 1 else 0)) * f z =
      c * (f x + a * ∑ y ∈ S, f y) := by
  have h : ∀ z, c * ((if z = x then (1 : ℝ) else 0) + a * (if z ∈ S then 1 else 0)) * f z =
      c * (if z = x then f z else 0) + c * a * (if z ∈ S then f z else 0) := by
    intro z
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_ite_mem, Finset.univ_inter]
  ring

variable (root) in
/-- The coordinates of `η`: `1` at the root, `√n` elsewhere. -/
def etaR (n : ℕ) (z : V) : ℝ := if z = root then 1 else Real.sqrt n

variable (root) in
/-- `η = |r⟩ + √n ∑_{x ≠ r}|x⟩` (proof of Lemma 6, p. 8). -/
def etaVec (n : ℕ) : EuclideanSpace ℂ V := WithLp.toLp 2 fun z => ((etaR root n z : ℝ) : ℂ)

lemma etaVec_apply (n : ℕ) (z : V) : etaVec root n z = ((etaR root n z : ℝ) : ℂ) := rfl

variable (root parent) in
/-- `⟨ψ_x, η⟩`, a real number. -/
def kappa (n : ℕ) (x : V) : ℝ := ∑ z, psiCoef root parent n x z * etaR root n z

lemma inner_psi_eta (n : ℕ) (x : V) :
    ⟪psi root parent n x, etaVec root n⟫_ℂ = ((kappa root parent n x : ℝ) : ℂ) := by
  rw [inner_psi, kappa]
  push_cast
  rfl

lemma sum_children_etaR (n : ℕ) (x : V) :
    ∑ y ∈ children root parent x, etaR root n y = (children root parent x).card * Real.sqrt n := by
  rw [Finset.sum_congr rfl fun y hy => by rw [etaR, if_neg (mem_children.1 hy).1],
    Finset.sum_const, nsmul_eq_mul]

/-- `⟨ψ_x, η⟩ ψ_x(z) = η(z)` for `z ∈ H_x`. -/
lemma kappa_mul_coef (ht : IsRootedTree root parent depth) (n : ℕ) {x z : V}
    (hz : z = x ∨ z ∈ children root parent x) :
    kappa root parent n x * psiCoef root parent n x z = etaR root n z := by
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  by_cases hxr : x = root
  · rw [hxr] at hz ⊢
    set k := (children root parent root).card with hk
    have hd : (degree root parent root : ℝ) = k := by simp [degree, hk]
    have hpos : (0 : ℝ) < 1 + k * n := by positivity
    have hc : Real.sqrt (1 + k * n) ^ 2 = 1 + k * n := Real.sq_sqrt hpos.le
    have hkap : kappa root parent n root = (Real.sqrt (1 + k * n))⁻¹ * (1 + k * n) := by
      rw [kappa]
      simp only [psiCoef, if_true]
      rw [sum_coef_real, sum_children_etaR, etaR, if_pos rfl, hd, ← hk]
      rw [show (1 : ℝ) + Real.sqrt n * (k * Real.sqrt n) = 1 + k * Real.sqrt n ^ 2 by ring, hs]
    rw [hkap]
    rcases hz with hz | hz
    · rw [hz, psiCoef, if_pos rfl, if_pos rfl, if_neg (root_not_mem_children root), hd,
        etaR, if_pos rfl]
      rw [show (Real.sqrt (1 + k * n))⁻¹ * (1 + k * n) * ((Real.sqrt (1 + k * n))⁻¹ *
          (1 + Real.sqrt n * 0)) = (1 + k * n) * (Real.sqrt (1 + k * n) ^ 2)⁻¹ by ring, hc,
        mul_inv_cancel₀ hpos.ne']
    · have hzr : z ≠ root := (mem_children.1 hz).1
      rw [psiCoef, if_pos rfl, if_neg hzr, if_pos hz, hd, etaR, if_neg hzr]
      rw [show (Real.sqrt (1 + k * n))⁻¹ * (1 + k * n) * ((Real.sqrt (1 + k * n))⁻¹ *
          (0 + Real.sqrt n * 1)) = Real.sqrt n * ((1 + k * n) * (Real.sqrt (1 + k * n) ^ 2)⁻¹) by
          ring, hc, mul_inv_cancel₀ hpos.ne', mul_one]
  · set k := (children root parent x).card with hk
    have hd : (degree root parent x : ℝ) = k + 1 := by simp [degree, hxr, hk]
    have hpos : (0 : ℝ) < k + 1 := by positivity
    have hc : Real.sqrt (k + 1) ^ 2 = k + 1 := Real.sq_sqrt hpos.le
    have hkap : kappa root parent n x = (Real.sqrt (k + 1))⁻¹ * (Real.sqrt n * (k + 1)) := by
      rw [kappa]
      simp only [psiCoef, if_neg hxr]
      have h1 : ∀ z, (Real.sqrt (degree root parent x))⁻¹ *
          ((if z = x then (1 : ℝ) else 0) + (if z ∈ children root parent x then 1 else 0)) *
            etaR root n z = (Real.sqrt (degree root parent x))⁻¹ *
          ((if z = x then (1 : ℝ) else 0) + 1 * (if z ∈ children root parent x then 1 else 0)) *
            etaR root n z := fun z => by rw [one_mul]
      rw [Finset.sum_congr rfl fun z _ => h1 z, sum_coef_real, sum_children_etaR, etaR, if_neg hxr,
        hd, ← hk]
      ring
    have hcoef : psiCoef root parent n x z = (Real.sqrt (k + 1))⁻¹ := by
      rw [psiCoef, if_neg hxr, hd]
      rcases hz with hz | hz
      · have hnc : z ∉ children root parent x := by rw [hz]; exact ht.not_mem_children_self x
        rw [if_pos hz, if_neg hnc]
        ring
      · have hzx : z ≠ x := fun h => ht.not_mem_children_self x (h ▸ hz)
        rw [if_neg hzx, if_pos hz]
        ring
    have hzr : z ≠ root := by
      rcases hz with hz | hz
      · rw [hz]; exact hxr
      · exact (mem_children.1 hz).1
    rw [hkap, hcoef, etaR, if_neg hzr]
    rw [show (Real.sqrt (k + 1))⁻¹ * (Real.sqrt n * (k + 1)) * (Real.sqrt (k + 1))⁻¹ =
        Real.sqrt n * ((k + 1) * (Real.sqrt (k + 1) ^ 2)⁻¹) by ring, hc, mul_inv_cancel₀ hpos.ne',
      mul_one]

/-- The coordinate of `∑_{x ∈ P} ⟨ψ_x, η⟩ ψ_x` at `z`. -/
lemma sum_part_apply (P : Finset V) (n : ℕ) (z : V) :
    (∑ x ∈ P, ⟪psi root parent n x, etaVec root n⟫_ℂ • psi root parent n x) z =
      ((∑ x ∈ P, kappa root parent n x * psiCoef root parent n x z : ℝ) : ℂ) := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, inner_psi_eta, smul_eq_mul]
  rw [show (psi root parent n x).ofLp z = psi root parent n x z from rfl, psi_apply]

/-- If `z ∈ H_{x*}` with `x* ∈ P`, `P` inside one part, the sum is `η(z)`. -/
lemma sum_part_eq (ht : IsRootedTree root parent depth) (n : ℕ) {P : Finset V}
    (hP : ∀ x ∈ P, ∀ x' ∈ P, SameParity depth x x') {z x' : V} (hx' : x' ∈ P)
    (hz : z = x' ∨ z ∈ children root parent x') :
    ∑ x ∈ P, kappa root parent n x * psiCoef root parent n x z = etaR root n z := by
  rw [Finset.sum_eq_single_of_mem x' hx', kappa_mul_coef ht n hz]
  intro x hx hne
  have h0 : psiCoef root parent n x z = 0 := by
    by_contra h
    exact mem_H_disjoint ht hne (hP x hx x' hx') (psiCoef_ne_zero h) hz
  rw [h0, mul_zero]

/-- If `z` is in no `H_x` with `x ∈ P`, the sum is `0`. -/
lemma sum_part_eq_zero (n : ℕ) {P : Finset V} {z : V}
    (hz : ∀ x ∈ P, ¬ (z = x ∨ z ∈ children root parent x)) :
    ∑ x ∈ P, kappa root parent n x * psiCoef root parent n x z = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  have h0 : psiCoef root parent n x z = 0 := by
    by_contra h
    exact hz x hx (psiCoef_ne_zero h)
  rw [h0, mul_zero]

lemma exists_cover_A (ht : IsRootedTree root parent depth) (z : V) :
    ∃ x, Even (depth x) ∧ (z = x ∨ z ∈ children root parent x) := by
  by_cases hz : Even (depth z)
  · exact ⟨z, hz, Or.inl rfl⟩
  · have hzr : z ≠ root := fun h => hz (by rw [h, ht.depth_root]; exact ⟨0, rfl⟩)
    have hc : z ∈ children root parent (parent z) := mem_children.2 ⟨hzr, rfl⟩
    exact ⟨parent z, by rw [ht.even_child hc] at hz; tauto, Or.inr hc⟩

lemma exists_cover_B (ht : IsRootedTree root parent depth) {z : V} (hz : z ≠ root) :
    ∃ x, ¬ Even (depth x) ∧ (z = x ∨ z ∈ children root parent x) := by
  by_cases hev : Even (depth z)
  · have hc : z ∈ children root parent (parent z) := mem_children.2 ⟨hz, rfl⟩
    exact ⟨parent z, by rw [ht.even_child hc] at hev; exact hev, Or.inr hc⟩
  · exact ⟨z, hev, Or.inl rfl⟩

/-- `Π_A η = 0`, with no marked vertex. -/
lemma projA_eta (ht : IsRootedTree root parent depth) (n : ℕ) :
    projA root parent depth n ∅ (etaVec root n) = 0 := by
  rw [projA, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, projSum_apply,
    sub_eq_zero]
  refine PiLp.ext fun z => ?_
  rw [sum_part_apply]
  obtain ⟨x', hx'e, hz⟩ := exists_cover_A ht z
  rw [sum_part_eq ht n (fun x hx x' hx' => by
      simp only [Finset.mem_filter] at hx hx'; unfold SameParity; tauto)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'e, Finset.notMem_empty _⟩) hz, etaVec_apply]

/-- `Π_B η = |r⟩`, with no marked vertex. -/
lemma projB_eta (ht : IsRootedTree root parent depth) (n : ℕ) :
    projB root parent depth n ∅ (etaVec root n) = bvec root := by
  rw [projB, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, projSum_apply]
  refine PiLp.ext fun z => ?_
  rw [PiLp.sub_apply, sum_part_apply, bvec_apply, etaVec_apply]
  by_cases hzr : z = root
  · have hnot : ∀ x ∈ Finset.univ.filter (fun x => ¬ Even (depth x) ∧ x ∉ (∅ : Finset V)),
        ¬ (z = x ∨ z ∈ children root parent x) := by
      intro x hx
      rw [hzr]
      rintro (h | h)
      · have hx2 := (Finset.mem_filter.1 hx).2.1
        exact hx2 (by rw [← h, ht.depth_root]; exact ⟨0, rfl⟩)
      · exact root_not_mem_children x h
    rw [sum_part_eq_zero n hnot, if_pos hzr, etaR, if_pos hzr]
    simp
  · obtain ⟨x', hx'e, hz⟩ := exists_cover_B ht hzr
    rw [sum_part_eq ht n (fun x hx x' hx' => by
        simp only [Finset.mem_filter] at hx hx'; unfold SameParity; tauto)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'e, Finset.notMem_empty _⟩) hz, if_neg hzr]
    simp

lemma norm_sq_eta {n : ℕ} (hn : 1 ≤ n) : ‖etaVec root n‖ ^ 2 ≤ n * Fintype.card V := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ z, ‖etaVec root n z‖ ^ 2 ≤ n := by
    intro z
    rw [etaVec_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, etaR]
    split_ifs
    · norm_num
      exact_mod_cast hn
    · rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ z, ‖etaVec root n z‖ ^ 2 ≤ ∑ _z : V, (n : ℝ) := Finset.sum_le_sum fun z _ => hterm z
    _ = n * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- QPE's amplitude of `0^m` for a phase `|θ| > 2πc/2^m` is at most `1/(4c²)` in square. -/
lemma norm_amp_large' {m : ℕ} {θ c : ℝ} (hc : 0 < c) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hlarge : 2 * Real.pi * c / 2 ^ m < |θ|) :
    ‖amp m (ELECWALK.phaseOf θ) 0‖ ^ 2 ≤ 1 / (4 * c ^ 2) := by
  have hpi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  set v := θ / (2 * Real.pi) with hv
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have habs : |v| = |θ| / (2 * Real.pi) := by rw [hv, abs_div, abs_of_pos h2pi]
  have hv1 : c / 2 ^ m < |v| := by
    rw [habs, lt_div_iff₀ h2pi]
    calc c / 2 ^ m * (2 * Real.pi) = 2 * Real.pi * c / 2 ^ m := by ring
      _ < |θ| := hlarge
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, abs_zero] at hv1
    exact absurd hv1 (not_lt.2 (by positivity))
  have hv2 : |v| ≤ 1 / 2 := by
    rw [habs, div_le_iff₀ h2pi]
    have : |θ| ≤ Real.pi := abs_le.2 ⟨hθ.1.le, hθ.2⟩
    linarith
  have hgeo : ‖amp m (ELECWALK.phaseOf θ) 0‖ = ‖geo m v‖ := by
    have h0 : ELECWALK.phaseOf θ - ((0 : ℕ) : ℝ) / 2 ^ m = ELECWALK.phaseOf θ := by simp
    rw [amp_eq_geo, h0]
    unfold ELECWALK.phaseOf
    split_ifs
    · rfl
    · have := geo_add_int m v 1
      simp only [Int.cast_one] at this
      rw [this]
  have hle : ‖geo m v‖ ≤ 1 / (2 * c) := by
    refine (norm_geo_le hv0 hv2).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have : c < 2 ^ m * |v| := by
      rwa [div_lt_iff₀ hp, mul_comm] at hv1
    nlinarith
  rw [hgeo]
  calc ‖geo m v‖ ^ 2 ≤ (1 / (2 * c)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 1 / (4 * c ^ 2) := by ring

/-- **The negative case**: with no marked vertex, a round with `s` estimate qubits accepts with
probability at most `(2π/2^s)² n|V| + 1/16`. -/
theorem accept_neg (ht : IsRootedTree root parent depth) {n : ℕ} (hn : 1 ≤ n) {q : ℕ}
    {enc : V ↪ Qubits q} {UA UB : Op q} (hA : IsReflBox (reflA root parent depth n ∅) enc UA)
    (hB : IsReflBox (reflB root parent depth n ∅) enc UB) (s : ℕ) :
    roundProb s q enc root UA UB 0 ≤ (2 * Real.pi / 2 ^ s) ^ 2 * (n * Fintype.card V) + 1 / 16 := by
  obtain ⟨b, θ, hb⟩ := exists_phaseEigenbasis (walkOp root parent depth n ∅) (walkOp_inner ht n ∅)
  rw [roundProb_formula s n ∅ hA hB hb]
  set χ : EuclideanSpace ℂ V := bvec root with hχ
  set Θ := 2 * Real.pi * 2 / 2 ^ s with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hgap := lmr_bound (projA_isStarProjection ht n ∅) (projB_isStarProjection ht n ∅) hb hΘ0
    (projA_eta ht n)
  rw [projB_eta ht n] at hgap
  have hsmall : ∑ i ∈ Finset.univ.filter (fun i => |θ i| ≤ Θ), ‖⟪b i, χ⟫_ℂ‖ ^ 2 ≤
      (2 * Real.pi / 2 ^ s) ^ 2 * (n * Fintype.card V) := by
    rw [← norm_sum_sq b.orthonormal]
    have hη := norm_sq_eta (root := root) hn
    calc ‖∑ i ∈ Finset.univ.filter (fun i => |θ i| ≤ Θ), ⟪b i, χ⟫_ℂ • b i‖ ^ 2
        ≤ (Θ / 2 * ‖etaVec root n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgap 2
      _ = (2 * Real.pi / 2 ^ s) ^ 2 * ‖etaVec root n‖ ^ 2 := by rw [hΘ]; ring
      _ ≤ (2 * Real.pi / 2 ^ s) ^ 2 * (n * Fintype.card V) :=
          mul_le_mul_of_nonneg_left hη (by positivity)
  have htotal : ∑ i, ‖⟪b i, χ⟫_ℂ‖ ^ 2 = 1 := by
    rw [b.sum_sq_norm_inner_right, hχ, bvec,
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := V)).1 root, one_pow]
  have hterm : ∀ i, ‖⟪b i, χ⟫_ℂ‖ ^ 2 * ‖amp s (ELECWALK.phaseOf (θ i)) 0‖ ^ 2 ≤
      (if |θ i| ≤ Θ then ‖⟪b i, χ⟫_ℂ‖ ^ 2 else 0) + 1 / 16 * ‖⟪b i, χ⟫_ℂ‖ ^ 2 := by
    intro i
    have hn0 : 0 ≤ ‖⟪b i, χ⟫_ℂ‖ ^ 2 := sq_nonneg _
    split_ifs with h
    · nlinarith [ELECWALK.norm_amp_le_one s (ELECWALK.phaseOf (θ i))]
    · have hl : 2 * Real.pi * 2 / 2 ^ s < |θ i| := by
        rw [hΘ] at h
        exact not_le.1 h
      have := norm_amp_large' (c := 2) (by norm_num) (hb i).1 hl
      norm_num at this
      nlinarith
  calc ∑ i, ‖⟪b i, χ⟫_ℂ‖ ^ 2 * ‖amp s (ELECWALK.phaseOf (θ i)) 0‖ ^ 2
      ≤ ∑ i, ((if |θ i| ≤ Θ then ‖⟪b i, χ⟫_ℂ‖ ^ 2 else 0) + 1 / 16 * ‖⟪b i, χ⟫_ℂ‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i ∈ Finset.univ.filter (fun i => |θ i| ≤ Θ), ‖⟪b i, χ⟫_ℂ‖ ^ 2 + 1 / 16 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htotal, Finset.sum_filter, mul_one]
    _ ≤ _ := by linarith

end

end QCertBench.BACKTRACK
