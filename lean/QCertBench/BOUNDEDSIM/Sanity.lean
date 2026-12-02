import QCertBench.BOUNDEDSIM.Assemble
import QCertBench.ENTWIDTH.Trees
import QCertBench.VREG.Basic

/-!
# BOUNDEDSIM: sanity checks

* **The hypotheses hold together**, and **the printed Eq. (19) is false**: the four-qubit GHZ state
  `(|0000⟩ + |1111⟩)/√2` is a state, and on the tree `T₄` with leaves `{0, 1}` on one side of `e₀` and `{2, 3}` on the
  other, every edge cut has Schmidt rank `2` (`cutRank_ghz`). So `Theorem3` gives a network with `D = max(2, 2) = 2`,
  while the printed `log₂ D = max_{e∈T} χ_e = 2` would give `D = 4` (`printed_eq19_false`).
* **`n = 2` fails** (R3): on the only subcubic tree with two leaves, no tree tensor network describes `|00⟩`
  (`two_qubits_fail`): the network has no tensor, and its contraction is `|00⟩ + |11⟩`.
-/

namespace QCertBench.BOUNDEDSIM

open Matrix QCertBench.ENTWIDTH QCertBench.VREG

noncomputable section

/-! ## The GHZ state -/

section GHZ

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The constant label `|v…v⟩`. -/
def cst {W : Type} (v : Fin 2) : VQubits W := fun _ => v

/-- `1/√2`. -/
def ghzc : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma ghzc_sq : star ghzc * ghzc = 1 / 2 := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [ghzc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, h]
  push_cast
  ring

lemma star_ind (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

/-- **The GHZ state** `(|0…0⟩ + |1…1⟩)/√2`. -/
def ghz : VState V := WithLp.toLp 2 fun z => if z = cst 0 then ghzc else if z = cst 1 then ghzc else 0

omit [Fintype V] [DecidableEq V] in
lemma cst_ne {W : Type} (w : W) : (cst 0 : VQubits W) ≠ cst 1 := fun h => by
  have := congrFun h w
  simp [cst] at this

omit [Fintype V] in
lemma comb_eq_cst (A : Finset V) (s : VQubits {x // x ∈ A})
    (t : VQubits {x // x ∉ A}) (v : Fin 2) : comb A s t = cst v ↔ s = cst v ∧ t = cst v := by
  constructor
  · intro h
    constructor
    · funext x
      have := congrFun h x.1
      simpa [comb, x.2, cst] using this
    · funext x
      have := congrFun h x.1
      simpa [comb, x.2, cst] using this
  · rintro ⟨rfl, rfl⟩
    funext x
    by_cases hx : x ∈ A <;> simp [comb, cst, hx]

lemma ghz_comb (A : Finset V) {a b : V} (ha : a ∈ A) (hb : b ∉ A) (s : VQubits {x // x ∈ A})
    (t : VQubits {x // x ∉ A}) :
    ghz (comb A s t) =
      ghzc * ((if s = cst 0 then 1 else 0) * (if t = cst 0 then 1 else 0) +
        (if s = cst 1 then 1 else 0) * (if t = cst 1 then 1 else 0)) := by
  have hs01 : (cst 0 : VQubits {x // x ∈ A}) ≠ cst 1 := cst_ne ⟨a, ha⟩
  have ht01 : (cst 0 : VQubits {x // x ∉ A}) ≠ cst 1 := cst_ne ⟨b, hb⟩
  simp only [ghz, PiLp.toLp_apply, comb_eq_cst A]
  by_cases h0 : s = cst 0 <;> by_cases h0' : t = cst 0 <;> by_cases h1 : s = cst 1 <;> by_cases h1' : t = cst 1 <;>
    simp_all

/-- **`ρ_A` of the GHZ state** across a cut with both sides nonempty: `diag(1/2 at |0…0⟩, 1/2 at |1…1⟩)`. -/
lemma cutState_ghz (A : Finset V) {a b : V} (ha : a ∈ A) (hb : b ∉ A) :
    cutState A (ghz (V := V)) =
      diagonal fun s => if s = cst 0 then (1 / 2 : ℂ) else if s = cst 1 then 1 / 2 else 0 := by
  have hs01 : (cst 0 : VQubits {x // x ∈ A}) ≠ cst 1 := cst_ne ⟨a, ha⟩
  have ht01 : (cst 0 : VQubits {x // x ∉ A}) ≠ cst 1 := cst_ne ⟨b, hb⟩
  ext s s'
  rw [cutState_apply, diagonal_apply]
  simp only [ghz_comb A ha hb, star_mul', star_add, star_ind]
  have hsum : ∀ (p q : VQubits {x // x ∉ A}),
      ∑ t : VQubits {x // x ∉ A}, (if t = p then (1 : ℂ) else 0) * (if t = q then 1 else 0) = if p = q then 1 else 0 := by
    intro p q
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ q]
    simp [eq_comm]
  have expand : ∀ t : VQubits {x // x ∉ A},
      ghzc * ((if s = cst 0 then 1 else 0) * (if t = cst 0 then 1 else 0) +
          (if s = cst 1 then 1 else 0) * (if t = cst 1 then 1 else 0)) *
        (star ghzc * ((if s' = cst 0 then 1 else 0) * (if t = cst 0 then 1 else 0) +
          (if s' = cst 1 then 1 else 0) * (if t = cst 1 then 1 else 0))) =
      star ghzc * ghzc * ((if s = cst 0 then 1 else 0) * (if s' = cst 0 then 1 else 0) *
          ((if t = cst 0 then (1 : ℂ) else 0) * (if t = cst 0 then 1 else 0)) +
        (if s = cst 0 then 1 else 0) * (if s' = cst 1 then 1 else 0) *
          ((if t = cst 0 then 1 else 0) * (if t = cst 1 then 1 else 0)) +
        (if s = cst 1 then 1 else 0) * (if s' = cst 0 then 1 else 0) *
          ((if t = cst 1 then 1 else 0) * (if t = cst 0 then 1 else 0)) +
        (if s = cst 1 then 1 else 0) * (if s' = cst 1 then 1 else 0) *
          ((if t = cst 1 then 1 else 0) * (if t = cst 1 then 1 else 0))) := by
    intro t
    ring
  rw [Finset.sum_congr rfl fun t _ => expand t, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ghzc_sq, ht01, Ne.symm ht01, ite_true, ite_false]
  by_cases h0 : s = cst 0 <;> by_cases h1 : s = cst 1 <;> by_cases h0' : s' = cst 0 <;> by_cases h1' : s' = cst 1 <;>
    simp_all <;> first | exact fun h => h0' h.symm | exact fun h => h1' h.symm

/-- **Every cut of the GHZ state with both sides nonempty has Schmidt rank `2`.** -/
theorem cutRank_ghz (A : Finset V) {a b : V} (ha : a ∈ A) (hb : b ∉ A) : cutRank A (ghz (V := V)) = 2 := by
  have hs01 : (cst 0 : VQubits {x // x ∈ A}) ≠ cst 1 := cst_ne ⟨a, ha⟩
  rw [cutRank, cutState_ghz A ha hb, rank_diagonal, Fintype.card_subtype]
  have : (Finset.univ.filter fun s : VQubits {x // x ∈ A} =>
      (if s = cst 0 then (1 / 2 : ℂ) else if s = cst 1 then 1 / 2 else 0) ≠ 0) = {cst 0, cst 1} := by
    ext s
    by_cases h0 : s = cst 0 <;> by_cases h1 : s = cst 1 <;> simp_all
  rw [this, Finset.card_pair hs01]

theorem norm_ghz [Nonempty V] : ‖(ghz : VState V)‖ = 1 := by
  obtain ⟨w⟩ := ‹Nonempty V›
  have h01 : (cst 0 : VQubits V) ≠ cst 1 := cst_ne w
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have hpt : ∀ z : VQubits V, ‖(ghz : VState V) z‖ ^ 2 =
      (if z = cst 0 then (1 / 2 : ℝ) else 0) + (if z = cst 1 then 1 / 2 else 0) := by
    intro z
    have hc : ‖ghzc‖ ^ 2 = 1 / 2 := by
      rw [ghzc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    by_cases h0 : z = cst 0
    · subst h0
      simp [ghz, h01, hc]
    · by_cases h1 : z = cst 1
      · subst h1
        simp [ghz, Ne.symm h01, hc]
      · simp [ghz, h0, h1]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

end GHZ

/-! ## Four qubits: the printed Eq. (19) is false -/

/-- The tree `T₄`: leaves `0, 1` below one end of `e₀`, `2, 3` below the other. -/
def T4 : SubcubicTree (Fin 4) where
  left := .node (.leaf 0) (.leaf 1)
  right := .node (.leaf 2) (.leaf 3)
  nodup := by decide
  complete := by decide

lemma cuts_T4 : T4.cuts = {{0, 1}, {0}, {1}, {2}, {3}} := by
  decide

/-- **The printed Eq. (19) is false** (MBR-4, R7): for the four-qubit GHZ state on `T₄`, `Theorem3` gives a network of
dimension `D = 2`, while every edge has `χ = 2`, so the printed `log₂ D = max_{e∈T} χ_e` would ask `log₂ D = 2`. -/
theorem printed_eq19_false :
    ∃ N : TTN T4, N.Describes ghz ∧ N.NormalForm ghz ∧ N.Bonds ghz ∧ N.dim = 2 ∧
      T4.maxCut (fun A => (cutRank A (ghz (V := Fin 4)) : ℝ)) = 2 ∧
      Real.logb 2 N.dim ≠ T4.maxCut fun A => (cutRank A (ghz (V := Fin 4)) : ℝ) := by
  have hcut : ∀ C ∈ T4.cuts, cutRank C (ghz (V := Fin 4)) = 2 := by
    intro C hC
    rw [cuts_T4] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact cutRank_ghz _ (a := 0) (b := 2) (by decide) (by decide)
    · exact cutRank_ghz _ (a := 0) (b := 2) (by decide) (by decide)
    · exact cutRank_ghz _ (a := 1) (b := 2) (by decide) (by decide)
    · exact cutRank_ghz _ (a := 2) (b := 0) (by decide) (by decide)
    · exact cutRank_ghz _ (a := 3) (b := 0) (by decide) (by decide)
  have hinner : maxInner T4 (ghz (V := Fin 4)) = 2 := by
    have : innerCuts T4 = {{0, 1}} := by decide
    rw [maxInner, this, Finset.sup_singleton]
    exact cutRank_ghz _ (a := 0) (b := 2) (by decide) (by decide)
  have hmax : T4.maxCut (fun A => (cutRank A (ghz (V := Fin 4)) : ℝ)) = 2 := by
    apply le_antisymm
    · exact T4.maxCut_le _ fun C hC => by rw [hcut C hC]; norm_num
    · have hmem : ({0, 1} : Finset (Fin 4)) ∈ T4.cuts := by rw [cuts_T4]; decide
      have := T4.le_maxCut (fun A => (cutRank A (ghz (V := Fin 4)) : ℝ)) hmem
      rw [hcut _ hmem] at this
      exact_mod_cast this
  obtain ⟨N, hd, hn, hb, hdim⟩ := theorem3 (Fin 4) T4 ghz (by simp) norm_ghz
  rw [hinner] at hdim
  refine ⟨N, hd, hn, hb, hdim, hmax, ?_⟩
  rw [hmax, hdim]
  norm_num [Real.logb_self_eq_one]

/-! ## Two qubits -/

/-- The only subcubic tree on two qubits: one edge. -/
def T2 : SubcubicTree (Fin 2) := twoLeaves 0 1 (by decide) (by decide)

/-- **`n = 2` fails** (R3, BOUNDEDSIM-3): no tree tensor network on `T2` describes `|00⟩`. -/
theorem two_qubits_fail : ¬ ∃ N : TTN T2, N.Describes (vket fun _ => 0) := by
  rintro ⟨⟨d, nl, nr⟩, hN⟩
  change Net (.leaf 0) d at nl
  change Net (.leaf 1) d at nr
  cases nl
  cases nr
  have h := hN fun _ => 1
  simp only [vket_apply, TTN.state, Net.vec, Fin.sum_univ_two] at h
  simp at h
  exact absurd (congrFun h 0) (by decide)

end

end QCertBench.BOUNDEDSIM
