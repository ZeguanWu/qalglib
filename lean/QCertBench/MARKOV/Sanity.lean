import QCertBench.MARKOV.Electric
import QCertBench.MARKOV.Search

/-!
# MARKOV: sanity checks (not part of the proof)

* `exists_chain`: a trajectory exists for every initial distribution and every stochastic matrix,
  so `IsChain` is not vacuous.
* `chainHyps_family`: for every state space, every positive `π`, every `δ ∈ (0, 1]` and every
  non-empty `M`, `ChainHyps` holds with `ε = π(M)`, and the gap is at least `δ`. So the hypotheses
  hold on the whole parameter range of the source.
* `symmetricHyps_family`: the same for MNRS's printed hypotheses, with the uniform `π`.
* `search_stops_at_hit`: Search Algorithm 2 stops at the hitting time, with that many updates and
  one more check (MNRS p. 3: "the stopping time of Search Algorithm 2 is the average hitting time").
* `no_output_not_correct`: the program that gives up at once is not `SearchCorrect`, so the success
  condition does not accept every program.
* `path`: the path `0 — 1 — 2` with unit weights is a weighted graph, with total weight `2`. On it,
  the flow to `M` is unique, `effRes` is computed from the definition, and Theorem 1 is checked
  against first-step equations (`commute_arithmetic`, `average_arithmetic`), with `s ≠ t`.
* `average_path`, `commute_path`: on actual trajectories of that walk, the first-step route gives
  `H_{π,{2}} = 5/2` and `H_{0,2} + H_{2,0} = 8`, and the main theorem's `2W R` gives the same numbers.
* `absorbing_bound`: the form `szegedydetect` will need (Sze04 Lemma 2): removing the marked states
  contracts by `√(1 − δε)`; not a claim of this item.
-/

namespace QCertBench.MARKOV.Sanity

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

/-! ## A trajectory exists -/

/-- A finite law on `X` as a measure. -/
def lawOf [MeasurableSpace X] (v : X → ℝ) : Measure X :=
  ∑ x, ENNReal.ofReal (v x) • Measure.dirac x

lemma lawOf_singleton [MeasurableSpace X] [MeasurableSingletonClass X] {v : X → ℝ} (x : X) :
    lawOf v {x} = ENNReal.ofReal (v x) := by
  classical
  simp only [lawOf, Measure.coe_finset_sum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Measure.dirac_apply, Set.indicator, Ne.symm hy, hy]
  · simp

lemma lawOf_isProb [MeasurableSpace X] {v : X → ℝ} (h0 : ∀ x, 0 ≤ v x) (h1 : ∑ x, v x = 1) :
    IsProbabilityMeasure (lawOf v) := by
  constructor
  simp only [lawOf, Measure.coe_finset_sum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x, h1, ENNReal.ofReal_one]

/-- The trajectory driven by a table of independent choices: `ω none` is the start and
`ω (some (t, x))` is the state after `x` at time `t`. -/
def tableY : ℕ → (Option (ℕ × X) → X) → X
  | 0, ω => ω none
  | t + 1, ω => ω (some (t, tableY t ω))

/-- **A trajectory exists** for every initial distribution and every stochastic matrix. -/
theorem exists_chain {σ : X → ℝ} {P : Matrix X X ℝ} (h0 : ∀ x, 0 ≤ σ x) (h1 : ∑ x, σ x = 1)
    (hP : P ∈ rowStochastic ℝ X) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℕ → Ω → X), IsChain μ Y σ P := by
  classical
  letI : MeasurableSpace X := ⊤
  haveI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  obtain ⟨hP0, hP1⟩ := mem_rowStochastic_iff_sum.1 hP
  let ν : (i : Option (ℕ × X)) → Measure X := fun i =>
    match i with
    | none => lawOf σ
    | some (_, z) => lawOf (P z)
  haveI : ∀ i, IsProbabilityMeasure (ν i) := by
    intro i
    cases i with
    | none => exact lawOf_isProb h0 h1
    | some a => exact lawOf_isProb (hP0 a.2) (hP1 a.2)
  have hmeas : ∀ t, Measurable (tableY (X := X) t) := by
    intro t
    induction t with
    | zero => exact measurable_pi_apply _
    | succ t ih =>
      refine measurable_to_countable' fun x => ?_
      have : tableY (t + 1) ⁻¹' {x} =
          ⋃ z : X, (tableY t ⁻¹' {z}) ∩ {ω : Option (ℕ × X) → X | ω (some (t, z)) = x} := by
        ext ω
        simp [tableY]
      rw [this]
      refine MeasurableSet.iUnion fun z => (ih (measurableSet_singleton z)).inter ?_
      have hmz : Measurable fun ω : Option (ℕ × X) → X => ω (some (t, z)) := measurable_pi_apply _
      exact hmz (measurableSet_singleton x)
  refine ⟨_, inferInstance, Measure.infinitePi ν, inferInstance, tableY, ?_, ?_⟩
  · exact fun t x => hmeas t (measurableSet_singleton x)
  intro t x
  let s : Finset (Option (ℕ × X)) :=
    insert none (Finset.univ.image fun i : Fin t => some ((i : ℕ), x i.castSucc))
  let A : Option (ℕ × X) → Set X := fun i =>
    match i with
    | none => {x 0}
    | some (k, _) => if h : k < t then {x (Fin.succ ⟨k, h⟩)} else Set.univ
  have hA : ∀ (j : Fin t) (z : X), A (some ((j : ℕ), z)) = {x j.succ} := fun j _ =>
    dif_pos j.isLt
  have hset : {ω | ∀ i : Fin (t + 1), tableY (i : ℕ) ω = x i} = Set.pi s A := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi]
    constructor
    · intro h i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simpa [A, tableY] using h 0
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        have hj := h j.succ
        have hj2 := h j.castSucc
        simp only [Fin.val_succ, tableY, Fin.val_castSucc] at hj hj2
        rw [hj2] at hj
        rw [hA j (x j.castSucc)]
        exact hj
    · intro h i
      induction i using Fin.induction with
      | zero =>
        have := h none (Finset.mem_insert_self _ _)
        simpa [A, tableY] using this
      | succ j ih =>
        have hmem : some ((j : ℕ), x j.castSucc) ∈ s :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have := h _ hmem
        simp only [Fin.val_succ, tableY]
        have ih2 : tableY (j : ℕ) ω = x j.castSucc := by simpa using ih
        rw [ih2]
        rw [hA j (x j.castSucc)] at this
        exact this
  have hm : ∀ i ∈ s, MeasurableSet (A i) := fun i _ => by
    cases i with
    | none => exact measurableSet_singleton _
    | some a =>
      obtain ⟨k, z⟩ := a
      by_cases h : k < t
      · simp [A, h]
      · simp [A, h]
  have hinj : Function.Injective fun i : Fin t => (some ((i : ℕ), x i.castSucc) :
      Option (ℕ × X)) := by
    intro i j hij
    simp only [Option.some.injEq, Prod.mk.injEq] at hij
    exact Fin.ext hij.1
  rw [hset, Measure.real, Measure.infinitePi_pi _ hm, Finset.prod_insert (by simp),
    Finset.prod_image fun _ _ _ _ h => hinj h]
  have hval : ∀ i : Fin t,
      ν (some ((i : ℕ), x i.castSucc)) (A (some ((i : ℕ), x i.castSucc)))
        = ENNReal.ofReal (P (x i.castSucc) (x i.succ)) := by
    intro i
    rw [hA i (x i.castSucc)]
    exact lawOf_singleton _
  rw [Finset.prod_congr rfl fun i _ => hval i]
  have h00 : ν none (A none) = ENNReal.ofReal (σ (x 0)) := lawOf_singleton _
  rw [h00, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_ofReal (h0 _)]
  congr 1
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (hP0 _ _)

/-! ## The hypotheses hold on the whole parameter range -/

/-- Stay with probability `1 − δ`, else jump to a fresh sample of `π`. Its eigenvalues are `1` and
`1 − δ`. -/
def family (π : X → ℝ) (δ : ℝ) : Matrix X X ℝ :=
  (1 - δ) • (1 : Matrix X X ℝ) + δ • Matrix.of fun _ y => π y

omit [Fintype X] in
lemma family_apply (π : X → ℝ) (δ : ℝ) (x y : X) :
    family π δ x y = (if x = y then 1 - δ else 0) + δ * π y := by
  simp [family, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]

variable {π : X → ℝ} {δ : ℝ}

lemma family_stochastic (hπ : ∀ x, 0 < π x) (h1 : ∑ x, π x = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    family π δ ∈ rowStochastic ℝ X := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun x y => ?_, fun x => ?_⟩
  · rw [family_apply]
    have := mul_pos hδ (hπ y)
    split_ifs <;> linarith
  · simp_rw [family_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    simp

omit [Fintype X] in
lemma family_pos (hπ : ∀ x, 0 < π x) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x y : X) :
    0 < family π δ x y := by
  rw [family_apply]
  have := mul_pos hδ (hπ y)
  split_ifs <;> linarith

/-- An eigenvalue of `family` is `1` or `1 − δ`. -/
lemma family_spectrum (h1 : ∑ x, π x = 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((family π δ).map (algebraMap ℝ ℂ))) :
    μ = 1 ∨ μ = ((1 - δ : ℝ) : ℂ) := by
  classical
  by_contra hne
  rw [not_or] at hne
  apply hμ
  show IsUnit _
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hsub : μ - ((1 - δ : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 hne.2
  set c : ℂ := ∑ y, (π y : ℂ) * v y with hc
  have hrow : ∀ x, (μ - ((1 - δ : ℝ) : ℂ)) * v x = (δ : ℂ) * c := by
    intro x
    have h3 := congrFun hv x
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      at h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    have h2 : ((family π δ).map (algebraMap ℝ ℂ) *ᵥ v) x
        = ((1 - δ : ℝ) : ℂ) * v x + (δ : ℂ) * c := by
      simp only [mulVec, dotProduct, Matrix.map_apply, family_apply]
      have hy : ∀ y, (algebraMap ℝ ℂ) ((if x = y then 1 - δ else 0) + δ * π y) * v y
          = (if x = y then ((1 - δ : ℝ) : ℂ) * v y else 0) + (δ : ℂ) * ((π y : ℂ) * v y) := by
        intro y
        by_cases h : x = y
        · subst h
          simp only [if_true, Complex.coe_algebraMap]
          push_cast
          ring
        · simp only [h, if_false, Complex.coe_algebraMap]
          push_cast
          ring
      simp_rw [hy]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, hc, Finset.mul_sum]
      simp
    rw [h2] at h3
    linear_combination h3
  set κ : ℂ := (δ : ℂ) * c / (μ - ((1 - δ : ℝ) : ℂ)) with hκ
  have hconst : ∀ x, v x = κ := fun x => by
    rw [hκ, eq_div_iff hsub, mul_comm]
    exact hrow x
  have hcκ : c = κ := by
    rw [hc]
    simp_rw [hconst]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, h1]
    simp
  have hκ0 : κ ≠ 0 := by
    intro h0
    apply hv0
    funext x
    rw [hconst, h0]
    rfl
  have hne2 : Nonempty X := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    exact hv0 (Subsingleton.elim _ _)
  have h4 : (μ - ((1 - δ : ℝ) : ℂ)) * κ = (δ : ℂ) * κ := by
    have := hrow (Classical.choice hne2)
    rw [hconst, hcκ] at this
    exact this
  have h5 := mul_right_cancel₀ hκ0 h4
  apply hne.1
  push_cast at h5
  linear_combination h5

lemma lam_family_le (h1 : ∑ x, π x = 1) (hδ1 : δ ≤ 1) :
    lam (family π δ) ≤ 1 - δ := by
  refine Real.sSup_le ?_ (by linarith)
  rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
  rcases family_spectrum h1 hz with h | h
  · exact absurd h hz1
  · show ‖z‖ ≤ 1 - δ
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

lemma family_irreducible (hπ : ∀ x, 0 < π x) (h1 : ∑ x, π x = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (family π δ).IsIrreducible := by
  have hP := mem_rowStochastic_iff_sum.1 (family_stochastic hπ h1 hδ hδ1)
  refine (Matrix.isIrreducible_iff_exists_pow_pos hP.1).2 fun x y => ⟨1, one_pos, ?_⟩
  rw [pow_one]
  exact family_pos hπ hδ hδ1 x y

lemma family_ergodic (hπ : ∀ x, 0 < π x) (h1 : ∑ x, π x = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsErgodic (family π δ) := by
  refine ⟨family_irreducible hπ h1 hδ hδ1, fun x d hd => ?_⟩
  have := hd 1 (by rw [pow_one]; exact family_pos hπ hδ hδ1 x x)
  exact Nat.dvd_one.1 this

omit [Fintype X] in
lemma family_reversible (δ : ℝ) (π : X → ℝ) : IsReversible π (family π δ) := by
  intro x y
  rw [family_apply, family_apply]
  by_cases h : x = y
  · subst h; ring
  · have h2 : ¬ y = x := fun e => h e.symm
    simp only [h, h2, if_false]
    ring

lemma family_stationary (hπ : ∀ x, 0 < π x) (h1 : ∑ x, π x = 1) (δ : ℝ) :
    IsStationary π (family π δ) := by
  refine ⟨fun x => (hπ x).le, h1, ?_⟩
  funext y
  simp only [vecMul, dotProduct]
  have h2 : ∀ x, π x * family π δ x y = π y * family π δ y x := fun x => family_reversible δ π x y
  simp_rw [h2, ← Finset.mul_sum, family_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  simp

/-- **`ChainHyps` holds on the whole parameter range:** every `π > 0`, every `δ ∈ (0, 1]`, every
non-empty `M`, with `ε = π(M)`. -/
theorem chainHyps_family (hπ : ∀ x, 0 < π x) (h1 : ∑ x, π x = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {M : Finset X} (hM : M.Nonempty) :
    ChainHyps (family π δ) π δ (∑ x ∈ M, π x) M where
  stochastic := family_stochastic hπ h1 hδ hδ1
  ergodic := family_ergodic hπ h1 hδ hδ1
  stationary := family_stationary hπ h1 δ
  reversible := family_reversible δ π
  δ_pos := hδ
  δ_le := by
    rw [eigGap]
    linarith [lam_family_le h1 hδ1]
  ε_pos := Finset.sum_pos (fun x _ => hπ x) hM
  ε_le := by
    rw [← h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => (hπ x).le
  mass := fun _ => le_rfl

/-- **MNRS's printed hypotheses hold on the whole parameter range:** every non-empty `X`, every
`δ ∈ (0, 1]`, every non-empty `M`, with `ε = |M|/|X|`. -/
theorem symmetricHyps_family [Nonempty X] (hδ : 0 < δ) (hδ1 : δ ≤ 1) {M : Finset X}
    (hM : M.Nonempty) :
    SymmetricHyps (family (fun _ : X => 1 / (Fintype.card X : ℝ)) δ) δ
      ((M.card : ℝ) / (Fintype.card X : ℝ)) M := by
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hπ : ∀ _ : X, 0 < 1 / (Fintype.card X : ℝ) := fun _ => by positivity
  have h1 : ∑ _ : X, 1 / (Fintype.card X : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine
    { stochastic := family_stochastic hπ h1 hδ hδ1
      ergodic := family_ergodic hπ h1 hδ hδ1
      symmetric := ?_
      δ_pos := hδ
      δ_le := ?_
      ε_pos := ?_
      ε_le := ?_
      mass := fun _ => le_rfl }
  · ext x y
    rw [Matrix.transpose_apply, family_apply, family_apply]
    by_cases h : x = y
    · subst h; rfl
    · have h2 : ¬ y = x := fun e => h e.symm
      simp only [h, h2, if_false]
  · rw [eigGap]
    linarith [lam_family_le h1 hδ1]
  · have : (0 : ℝ) < M.card := by exact_mod_cast hM.card_pos
    positivity
  · rw [div_le_one hcard]
    exact_mod_cast Finset.card_le_univ M

/-! ## The programs -/

omit [Fintype X] in
/-- If the path first enters `M` at time `j`, then with `r > j` rounds left Search Algorithm 2 stops
there: its output is `y j`, with `j` updates and `j + 1` checks. -/
theorem search_stops_at_hit {M : Finset X} {y : ℕ → X} {j : ℕ} (hj : y j ∈ M)
    (hb : ∀ i < j, y i ∉ M) {t : ℕ} (ht : j < t) :
    (searchRun M 1 t y).output = some (y j) ∧ (searchRun M 1 t y).updates = j ∧
      (searchRun M 1 t y).checks = j + 1 := by
  have key : ∀ (j r k : ℕ), y (k + j) ∈ M → (∀ i < j, y (k + i) ∉ M) → j < r →
      (searchLoop M 1 y r k).output = some (y (k + j)) ∧ (searchLoop M 1 y r k).updates = j ∧
        (searchLoop M 1 y r k).checks = j + 1 := by
    intro j
    induction j with
    | zero =>
      intro r k h _ hr
      obtain ⟨r, rfl⟩ : ∃ r2, r = r2 + 1 := ⟨r - 1, by omega⟩
      simp only [add_zero] at h
      simp [searchLoop, h]
    | succ j ih =>
      intro r k h hb hr
      obtain ⟨r, rfl⟩ : ∃ r2, r = r2 + 1 := ⟨r - 1, by omega⟩
      have h0 : y k ∉ M := by simpa using hb 0 (Nat.succ_pos j)
      have e : k + 1 + j = k + (j + 1) := by omega
      have h1 := ih r (k + 1) (by rwa [e])
        (fun i hi => by
          have := hb (i + 1) (by omega)
          have e2 : k + 1 + i = k + (i + 1) := by omega
          rwa [e2]) (by omega)
      rw [e] at h1
      simp [searchLoop, h0, h1.1, h1.2.1, h1.2.2]
  have := key j t 0 (by simpa using hj) (by simpa using hb) ht
  simpa [searchRun] using this

/-- The program that gives up at once is not correct on a non-empty `M`: the success condition does
not accept every program. -/
theorem no_output_not_correct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : Finset X} (hM : M.Nonempty) :
    ¬ SearchCorrect μ M (fun _ : Ω => (⟨none, 1, 0, 0⟩ : Run X)) := by
  rintro ⟨-, h⟩
  have := h hM
  simp at this
  linarith

/-! ## The path `0 — 1 — 2` -/

/-- The path `0 — 1 — 2` with unit weights. -/
def path : Fin 3 → Fin 3 → ℝ := fun u v => if (u.val + 1 = v.val ∨ v.val + 1 = u.val) then 1 else 0

lemma path_isWeightedGraph : IsWeightedGraph path where
  symm := by
    intro u v
    simp only [path, or_comm]
  nonneg := by
    intro u v
    simp only [path]
    split_ifs <;> norm_num
  loopless := by
    intro u
    simp [path]
  connected := by
    have e01 : (0 : ℝ) < path 0 1 := by simp [path]
    have e10 : (0 : ℝ) < path 1 0 := by simp [path]
    have e12 : (0 : ℝ) < path 1 2 := by simp [path]
    have e21 : (0 : ℝ) < path 2 1 := by simp [path]
    have to1 : ∀ u : Fin 3, Relation.ReflTransGen (fun a b => 0 < path a b) u 1 := by
      intro u
      fin_cases u
      · exact Relation.ReflTransGen.single e01
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single e21
    have from1 : ∀ u : Fin 3, Relation.ReflTransGen (fun a b => 0 < path a b) 1 u := by
      intro u
      fin_cases u
      · exact Relation.ReflTransGen.single e10
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single e12
    exact fun u v => (to1 u).trans (from1 v)

lemma path_entries :
    path 0 0 = 0 ∧ path 0 1 = 1 ∧ path 0 2 = 0 ∧ path 1 0 = 1 ∧ path 1 1 = 0 ∧ path 1 2 = 1 ∧
      path 2 0 = 0 ∧ path 2 1 = 1 ∧ path 2 2 = 0 := by
  simp [path]

lemma totalWeight_path : totalWeight path = 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := path_entries
  simp only [totalWeight, Fin.sum_univ_three, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

lemma statDist_path :
    statDist path 0 = 1 / 4 ∧ statDist path 1 = 1 / 2 ∧ statDist path 2 = 1 / 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := path_entries
  simp only [statDist, totalWeight_path, deg, Fin.sum_univ_three, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- On the path, every flow from `σ` to `{2}` has energy `a² + (σ₁ + a)²` with `a = σ₀`. -/
lemma energy_path_flow {σ : Fin 3 → ℝ} {p : Fin 3 → Fin 3 → ℝ} (hp : IsFlow path σ {2} p) :
    energy path p = σ 0 ^ 2 + (σ 1 + σ 0) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := path_entries
  have p00 := hp.on_edges 0 0 h1
  have p02 := hp.on_edges 0 2 h3
  have p11 := hp.on_edges 1 1 h5
  have p20 := hp.on_edges 2 0 h7
  have p22 := hp.on_edges 2 2 h9
  have n0 := hp.node 0 (by decide)
  have n1 := hp.node 1 (by decide)
  rw [Fin.sum_univ_three, p00, p02] at n0
  rw [Fin.sum_univ_three, p11] at n1
  have a10 := hp.antisymm 1 0
  have a21 := hp.antisymm 2 1
  have e01 : p 0 1 = σ 0 := by linarith
  have e10 : p 1 0 = -σ 0 := by linarith
  have e12 : p 1 2 = σ 1 + σ 0 := by linarith
  have e21 : p 2 1 = -(σ 1 + σ 0) := by linarith
  simp only [energy, Fin.sum_univ_three, h1, h2, h3, h4, h5, h6, h7, h8, h9, p00, p02, p11, p20, p22,
    e01, e10, e12, e21]
  ring

/-- The flow on the path from `σ` to `{2}`. -/
def pathFlow (σ : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun u v =>
  if u = 0 ∧ v = 1 then σ 0 else if u = 1 ∧ v = 0 then -σ 0
  else if u = 1 ∧ v = 2 then σ 1 + σ 0 else if u = 2 ∧ v = 1 then -(σ 1 + σ 0) else 0

lemma pathFlow_isFlow (σ : Fin 3 → ℝ) : IsFlow path σ {2} (pathFlow σ) where
  antisymm := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [pathFlow]
  on_edges := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [pathFlow, path]
  node := by
    intro u hu
    fin_cases u
    · simp [pathFlow, Fin.sum_univ_three]
    · simp [pathFlow, Fin.sum_univ_three]
    · simp at hu

/-- The node law decides the flow, so `R` is computed from the definition. -/
theorem effRes_path (σ : Fin 3 → ℝ) : effRes path σ {2} = σ 0 ^ 2 + (σ 1 + σ 0) ^ 2 := by
  have : energy path '' {p | IsFlow path σ {2} p} = {σ 0 ^ 2 + (σ 1 + σ 0) ^ 2} := by
    ext e
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact energy_path_flow hp
    · rintro rfl
      exact ⟨_, pathFlow_isFlow σ, energy_path_flow (pathFlow_isFlow σ)⟩
  rw [effRes, this, csInf_singleton]

/-- `R_{π,{2}} = (1/4)² + (3/4)² = 5/8`. -/
theorem effRes_path_average : effRes path (statDist path) {2} = 5 / 8 := by
  rw [effRes_path, statDist_path.1, statDist_path.2.1]
  norm_num

/-- `R_{0,2} = 2`, with `s = 0 ≠ t = 2`. -/
theorem effRes_path_commute : effRes path (pointDist 0) {2} = 2 := by
  rw [effRes_path]
  simp [pointDist]
  norm_num

/-- First-step equations on the path for the target `2`: `H₂ = 0`, `H₀ = 1 + H₁`,
`H₁ = 1 + (H₀ + H₂)/2`, solved by `(4, 3, 0)`. By the mirror symmetry the target `0` has
`(0, 3, 4)`. So `H_{0,2} + H_{2,0} = 8 = 2W R_{0,2}`. -/
theorem commute_arithmetic :
    (4 : ℝ) = 1 + 3 ∧ (3 : ℝ) = 1 + (4 + 0) / 2 ∧
      (4 : ℝ) + 4 = 2 * totalWeight path * effRes path (pointDist 0) {2} := by
  rw [totalWeight_path, effRes_path_commute]
  norm_num

/-- `H_{π,{2}} = ¼·4 + ½·3 + ¼·0 = 5/2 = 2W R_{π,{2}}`. -/
theorem average_arithmetic :
    statDist path 0 * 4 + statDist path 1 * 3 + statDist path 2 * 0
      = 2 * totalWeight path * effRes path (statDist path) {2} := by
  rw [effRes_path_average, statDist_path.1, statDist_path.2.1, statDist_path.2.2, totalWeight_path]
  norm_num

/-! ## Theorem 1 on trajectories of the path -/

lemma walk_path_entries :
    walk path 0 0 = 0 ∧ walk path 0 1 = 1 ∧ walk path 0 2 = 0 ∧
    walk path 1 0 = 1 / 2 ∧ walk path 1 1 = 0 ∧ walk path 1 2 = 1 / 2 ∧
    walk path 2 0 = 0 ∧ walk path 2 1 = 1 ∧ walk path 2 2 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := path_entries
  simp only [walk, deg, Fin.sum_univ_three, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

section Trajectories

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : ℕ → Ω → Fin 3} {σ : Fin 3 → ℝ}

/-- `H_{σ,{2}}` from the first-step solution `(4, 3, 0)`, not through the resistance. -/
theorem hit_two (hσ : ∀ x, 0 ≤ σ x) (hY : IsChain μ Y σ (walk path)) :
    expectedHit μ Y {2} = ENNReal.ofReal (σ 0 * 4 + σ 1 * 3) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := walk_path_entries
  have := expectedHit_eq_of_firstStep (h := ![4, 3, 0]) hY hσ {2}
    (by intro x; fin_cases x <;> simp)
    (by simp)
    (by
      intro x hx
      fin_cases x
      · simp [Fin.sum_univ_three, w1, w2, w3]
        norm_num
      · simp [Fin.sum_univ_three, w4, w5, w6]
        norm_num
      · simp at hx)
  rw [this]
  congr 1
  simp [Fin.sum_univ_three]

/-- `H_{σ,{0}}` from the first-step solution `(0, 3, 4)`. -/
theorem hit_zero (hσ : ∀ x, 0 ≤ σ x) (hY : IsChain μ Y σ (walk path)) :
    expectedHit μ Y {0} = ENNReal.ofReal (σ 1 * 3 + σ 2 * 4) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := walk_path_entries
  have := expectedHit_eq_of_firstStep (h := ![0, 3, 4]) hY hσ {0}
    (by intro x; fin_cases x <;> simp)
    (by simp)
    (by
      intro x hx
      fin_cases x
      · simp at hx
      · simp [Fin.sum_univ_three, w4, w5, w6]
        norm_num
      · simp [Fin.sum_univ_three, w7, w8, w9]
        norm_num)
  rw [this]
  congr 1
  simp [Fin.sum_univ_three]

/-- **Theorem 1 (b) on the path:** `H_{π,{2}} = 5/2` from the first-step equations, which is
`2W R_{π,{2}}` with `R` from the definition, and what `AverageHitting` says. -/
theorem average_path (hY : IsChain μ Y (statDist path) (walk path)) :
    expectedHit μ Y {2} = ENNReal.ofReal (5 / 2) ∧
      expectedHit μ Y {2}
        = ENNReal.ofReal (2 * totalWeight path * effRes path (statDist path) {2}) := by
  have hσ : ∀ x, 0 ≤ statDist path x := by
    intro x
    obtain ⟨h1, h2, h3⟩ := statDist_path
    fin_cases x
    · show 0 ≤ statDist path 0
      rw [h1]; norm_num
    · show 0 ≤ statDist path 1
      rw [h2]; norm_num
    · show 0 ≤ statDist path 2
      rw [h3]; norm_num
  have h := hit_two hσ hY
  rw [statDist_path.1, statDist_path.2.1] at h
  rw [h, effRes_path_average, totalWeight_path]
  constructor <;> congr 1 <;> norm_num

omit [IsProbabilityMeasure μ] in
lemma pointDist_nonneg (s x : Fin 3) : 0 ≤ pointDist s x := by
  simp only [pointDist]
  split_ifs <;> norm_num

/-- **Theorem 1 (a) on the path, with `s = 0 ≠ t = 2`:** `H_{0,2} + H_{2,0} = 8` from the first-step
equations, which is `2W R_{0,2}` with `R` from the definition. -/
theorem commute_path {Ω₂ : Type*} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {Y₂ : ℕ → Ω₂ → Fin 3} (hY : IsChain μ Y (pointDist 0) (walk path))
    (hY₂ : IsChain μ₂ Y₂ (pointDist 2) (walk path)) :
    expectedHit μ Y {2} + expectedHit μ₂ Y₂ {0} = ENNReal.ofReal 8 ∧
      expectedHit μ Y {2} + expectedHit μ₂ Y₂ {0}
        = ENNReal.ofReal (2 * totalWeight path * effRes path (pointDist 0) {2}) := by
  rw [hit_two (pointDist_nonneg 0) hY, hit_zero (pointDist_nonneg 2) hY₂, effRes_path_commute,
    totalWeight_path]
  simp only [pointDist]
  norm_num

end Trajectories

/-! ## The form that `szegedydetect` will need -/

/-- **Not a claim of this item.** Sze04 Lemma 2's matrix `P₁`, as the map "apply `D`, then remove the
marked states": for `ψ` vanishing on `M`, `‖P₁ψ‖² ≤ (1 − δε)‖ψ‖²`, where `D = disc π P`. For symmetric
`P`, `D = P`. -/
theorem absorbing_bound {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ} {π : X → ℝ}
    {δ ε : ℝ} {M : Finset X} (hy : ChainHyps P π δ ε M) (hM : M.Nonempty) {ψ : X → ℝ}
    (hψ : ∀ x ∈ M, ψ x = 0) :
    ∑ x, (if x ∈ M then 0 else (disc π P *ᵥ ψ) x) ^ 2 ≤ (1 - δ * ε) * ∑ x, ψ x ^ 2 := by
  classical
  have hP := hy.stochastic
  have hπ := pi_pos hP hy.ergodic.1 hy.stationary
  have hδ1 : δ ≤ 1 := hy.δ_le.trans (eigGap_le_one P)
  have hasq : ∀ x, Real.sqrt (π x) ^ 2 = π x := fun x => Real.sq_sqrt (hπ x).le
  have hoff : ∑ x ∈ Finset.univ.filter (· ∉ M), Real.sqrt (π x) ^ 2 ≤ 1 - ε := by
    simp_rw [hasq]
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M) π
    have h2 : Finset.univ.filter (· ∈ M) = M := by
      ext x
      simp
    rw [h2, hy.stationary.sum_eq_one] at h1
    linarith [hy.mass hM]
  have h1 := contract (disc_transpose hπ hy.reversible) (disc_mulVec_root hπ hP)
    (by simp_rw [hasq]; exact hy.stationary.sum_eq_one) (r := 1 - δ)
    (by nlinarith [hy.δ_pos])
    (fun f hf => disc_bound hπ hy.stationary hy.reversible hP hy.ergodic.1 hy.δ_le hf) hoff hψ
  have hψ0 : 0 ≤ ∑ x, ψ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  calc _ ≤ ∑ x, (disc π P *ᵥ ψ) x ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact sq_nonneg _
        · exact le_rfl
    _ ≤ _ := h1
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hψ0
        nlinarith [mul_nonneg hy.ε_pos.le (mul_nonneg hy.δ_pos.le (sub_nonneg.2 hδ1))]

end

end QCertBench.MARKOV.Sanity
