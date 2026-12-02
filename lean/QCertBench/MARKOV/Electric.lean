import QCertBench.MARKOV.Trajectory

/-!
# MARKOV: hitting times and effective resistance

* `expectedHit_eq_of_firstStep`: for any chain, a nonnegative solution `h` of the first-step equations
  gives `H_{σ,M} = ∑ σ_x h_x`, by telescoping the survival mass.
* `exists_potential`: on a connected graph with `M` non-empty, `Lφ = b` on `Mᶜ`, `φ = 0` on `M` has a
  solution.
* `flow_isLeast`: **Thomson's principle** (LPW Thm 9.10, AF Prop. 3.39): the flow `w∇φ` is the flow of
  least energy, and its energy is `∑ σ_u φ_u`.
* `walkFacts`, `resistanceAttained`, `averageForm`, `commute`, `averageHitting`: the claims.
-/

namespace QCertBench.MARKOV

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

universe u v

/-! ## Hitting times from the first-step equations -/

section FirstStep

variable {X : Type u} [Fintype X] [DecidableEq X] {Ω : Type v} [MeasurableSpace Ω]
  {μ : Measure Ω} {Y : ℕ → Ω → X} {σ : X → ℝ} {P : Matrix X X ℝ}

/-- **The hitting time from the first-step equations.** Let `h ≥ 0`, `h = 0` on `M`, and
`h_x = 1 + ∑ P_xy h_y` off `M`. Then `H_{σ,M} = ∑ σ_x h_x`. -/
theorem expectedHit_eq_of_firstStep [IsProbabilityMeasure μ] (hc : IsChain μ Y σ P)
    (hσ : ∀ x, 0 ≤ σ x) (M : Finset X) {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x)
    (hM : ∀ x ∈ M, h x = 0) (hstep : ∀ x, x ∉ M → h x = 1 + ∑ y, P x y * h y) :
    expectedHit μ Y M = ENNReal.ofReal (∑ x, σ x * h x) := by
  classical
  -- the survival mass at time `k`
  set f : ℕ → X → ℝ := fun k x => surv μ Y M 1 k x with hf
  have hf0 : ∀ k x, 0 ≤ f k x := fun k x => surv_nonneg M 1 k x
  have hfM : ∀ k, ∀ x ∈ M, f k x = 0 := fun k x hx => surv_of_mem hx 1 k
  set A : ℕ → ℝ := fun k => ∑ x, f k x * h x with hA
  set s : ℕ → ℝ := fun k => ∑ x, f k x with hs
  have hstepA : ∀ k, A (k + 1) = A k - s k := by
    intro k
    have h1 : ∀ y, f (k + 1) y * h y = ∑ x, f k x * P x y * h y := by
      intro y
      simp only [hf]
      rw [surv_succ hc]
      by_cases hy : y ∈ M
      · simp [hy, hM y hy]
      · simp only [hy, if_false, pow_one, Finset.sum_mul]
    have h2 : A (k + 1) = ∑ x, f k x * ∑ y, P x y * h y := by
      simp only [hA]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [h2]
    simp only [hA, hs]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ M
    · simp [hfM k x hx]
    · rw [hstep x hx]
      ring
  have hA0 : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg fun x _ => mul_nonneg (hf0 k x) (h0 x)
  have hs0 : ∀ k, 0 ≤ s k := fun k => Finset.sum_nonneg fun x _ => hf0 k x
  -- the decay
  set κ : ℝ := 1 + ∑ x, h x with hκ
  have hκ1 : 1 ≤ κ := by
    have : 0 ≤ ∑ x, h x := Finset.sum_nonneg fun x _ => h0 x
    rw [hκ]
    linarith
  have hhκ : ∀ x, h x ≤ κ := fun x => by
    have := Finset.single_le_sum (f := h) (fun y _ => h0 y) (Finset.mem_univ x)
    rw [hκ]
    linarith
  have hAs : ∀ k, A k ≤ κ * s k := by
    intro k
    simp only [hA, hs]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm κ]
    exact mul_le_mul_of_nonneg_left (hhκ x) (hf0 k x)
  set q : ℝ := 1 - 1 / κ with hq
  have hκ0 : 0 < κ := by linarith
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one hκ0]
    exact hκ1
  have hq1 : q < 1 := by
    rw [hq]
    have : 0 < 1 / κ := by positivity
    linarith
  have hdecay : ∀ k, A k ≤ q ^ k * A 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : A (k + 1) ≤ q * A k := by
        rw [hstepA, hq]
        have h2 : A k / κ ≤ s k := by
          rw [div_le_iff₀ hκ0]
          linarith [hAs k]
        have h3 : (1 - 1 / κ) * A k = A k - A k / κ := by ring
        rw [h3]
        linarith
      calc _ ≤ _ := h1
        _ ≤ q * (q ^ k * A 0) := mul_le_mul_of_nonneg_left ih hq0
        _ = _ := by ring
  have hAlim : Filter.Tendsto A Filter.atTop (nhds 0) := by
    refine squeeze_zero hA0 hdecay ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (A 0)
  have htel : ∀ n, ∑ k ∈ Finset.range n, s k = A 0 - A n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hstepA]
      ring
  have hsum : HasSum s (A 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hs0]
    simp_rw [htel]
    simpa using hAlim.const_sub (A 0)
  have hA00 : A 0 = ∑ x, σ x * h x := by
    simp only [hA, hf]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [surv_zero hc]
    by_cases hx : x ∈ M
    · simp [hx, hM x hx]
    · simp [hx]
  have hreal : ∀ k, μ.real (evt Y (NotHit M 1 k)) = s k := fun k => real_notHit hc M 1 k
  rw [expectedHit_eq_tsum hc]
  simp_rw [hreal]
  rw [← ENNReal.ofReal_tsum_of_nonneg hs0 hsum.summable, hsum.tsum_eq, hA00]

end FirstStep

/-! ## Weighted graphs -/

section Graph

variable {V : Type u} [Fintype V] [DecidableEq V] {w : V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
/-- A vertex with a neighbour on the way to another vertex. -/
lemma exists_edge_of_ne (hw : IsWeightedGraph w) {u v : V} (h : u ≠ v) : ∃ x, 0 < w u x := by
  have := hw.connected u v
  rcases Relation.ReflTransGen.cases_head this with rfl | ⟨x, hx, -⟩
  · exact absurd rfl h
  · exact ⟨x, hx⟩

omit [DecidableEq V] in
lemma deg_pos [Nontrivial V] (hw : IsWeightedGraph w) (u : V) : 0 < deg w u := by
  obtain ⟨v, hv⟩ := exists_ne u
  obtain ⟨x, hx⟩ := exists_edge_of_ne hw hv.symm
  exact lt_of_lt_of_le hx (Finset.single_le_sum (f := w u) (fun y _ => hw.nonneg u y)
    (Finset.mem_univ x))

omit [DecidableEq V] in
lemma sum_deg (w : V → V → ℝ) : ∑ u, deg w u = 2 * totalWeight w := by
  simp only [deg, totalWeight]
  ring

omit [DecidableEq V] in
lemma totalWeight_pos [Nontrivial V] (hw : IsWeightedGraph w) : 0 < totalWeight w := by
  have : 0 < ∑ u, deg w u := by
    obtain ⟨u⟩ : Nonempty V := inferInstance
    exact Finset.sum_pos (fun u _ => deg_pos hw u) ⟨u, Finset.mem_univ u⟩
  rw [sum_deg] at this
  linarith

/-- The graph Laplacian, on a function. -/
def lap (w : V → V → ℝ) (φ : V → ℝ) (u : V) : ℝ := ∑ v, w u v * (φ u - φ v)

/-- Summation by parts for an antisymmetric `p`: `∑ ψ_u ∑ p_uv = ½ ∑∑ p_uv (ψ_u − ψ_v)`. -/
lemma sum_mul_sum_antisymm {p : V → V → ℝ} (hp : ∀ u v, p u v = -p v u) (ψ : V → ℝ) :
    ∑ u, ψ u * ∑ v, p u v = (∑ u, ∑ v, p u v * (ψ u - ψ v)) / 2 := by
  have h1 : ∑ u, ∑ v, p u v * ψ v = -∑ u, ψ u * ∑ v, p u v := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hp v u]
    ring
  have h2 : ∑ u, ∑ v, p u v * (ψ u - ψ v)
      = ∑ u, ψ u * ∑ v, p u v - ∑ u, ∑ v, p u v * ψ v := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [h2, h1]
  ring

omit [DecidableEq V] in
lemma grad_antisymm (hw : IsWeightedGraph w) (φ : V → ℝ) (u v : V) :
    w u v * (φ u - φ v) = -(w v u * (φ v - φ u)) := by
  rw [hw.symm v u]
  ring

/-- `∑ ψ_u (Lφ)_u = ½ ∑∑ w_uv (φ_u − φ_v)(ψ_u − ψ_v)`. -/
lemma sum_mul_lap (hw : IsWeightedGraph w) (φ ψ : V → ℝ) :
    ∑ u, ψ u * lap w φ u = (∑ u, ∑ v, w u v * (φ u - φ v) * (ψ u - ψ v)) / 2 :=
  sum_mul_sum_antisymm (p := fun u v => w u v * (φ u - φ v)) (grad_antisymm hw φ) ψ

/-- The sum of the Laplacian vanishes. -/
lemma sum_lap (hw : IsWeightedGraph w) (φ : V → ℝ) : ∑ u, lap w φ u = 0 := by
  have := sum_mul_lap hw φ fun _ => 1
  simpa using this

omit [Fintype V] [DecidableEq V] in
lemma const_of_edges (hw : IsWeightedGraph w) {φ : V → ℝ}
    (h : ∀ u v, 0 < w u v → φ u = φ v) (u v : V) : φ u = φ v := by
  induction hw.connected u v with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

/-- **Potentials exist.** On a connected graph with `M` non-empty, `Lφ = b` on `Mᶜ`, `φ = 0` on `M`
has a solution: the map is injective by the energy, hence surjective. -/
theorem exists_potential (hw : IsWeightedGraph w) {M : Finset V} (hM : M.Nonempty) (b : V → ℝ) :
    ∃ φ : V → ℝ, (∀ u ∈ M, φ u = 0) ∧ ∀ u, u ∉ M → lap w φ u = b u := by
  classical
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun φ u => if u ∈ M then φ u else lap w φ u
      map_add' := by
        intro φ ψ
        funext u
        by_cases hu : u ∈ M
        · simp [hu]
        · simp only [hu, if_false, lap, Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
      map_smul' := by
        intro c φ
        funext u
        by_cases hu : u ∈ M
        · simp [hu]
        · simp only [hu, if_false, lap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    have h0 : ∀ u ∈ M, φ u = 0 := fun u hu => by
      have := congrFun hφ u
      simpa [T, hu] using this
    have h1 : ∀ u, u ∉ M → lap w φ u = 0 := fun u hu => by
      have := congrFun hφ u
      simpa [T, hu] using this
    have h2 : ∑ u, φ u * lap w φ u = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ M
      · rw [h0 u hu, zero_mul]
      · rw [h1 u hu, mul_zero]
    rw [sum_mul_lap hw] at h2
    have hn : ∀ u v, 0 ≤ w u v * (φ u - φ v) * (φ u - φ v) := fun u v => by
      rw [mul_assoc]
      exact mul_nonneg (hw.nonneg u v) (mul_self_nonneg _)
    have h3 : ∑ u, ∑ v, w u v * (φ u - φ v) * (φ u - φ v) = 0 := by linarith
    have hedge : ∀ u v, 0 < w u v → φ u = φ v := by
      intro u v huv
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
        Finset.sum_nonneg fun v _ => hn u v).1 h3 u (Finset.mem_univ u)
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hn u v).1 h4 v (Finset.mem_univ v)
      rw [mul_assoc] at h5
      have h6 := (mul_eq_zero.1 h5).resolve_left huv.ne'
      have h7 := mul_self_eq_zero.1 h6
      linarith
    obtain ⟨m, hm⟩ := hM
    funext u
    rw [const_of_edges hw hedge u m, h0 m hm]
    rfl
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨φ, hφ⟩ := hsurj (fun u => if u ∈ M then 0 else b u)
  refine ⟨φ, fun u hu => ?_, fun u hu => ?_⟩
  · have := congrFun hφ u
    simpa [T, hu] using this
  · have := congrFun hφ u
    simpa [T, hu] using this

/-- The flow of a potential. -/
def gradFlow (w : V → V → ℝ) (φ : V → ℝ) : V → V → ℝ := fun u v => w u v * (φ u - φ v)

omit [Fintype V] [DecidableEq V] in
lemma gradFlow_on_edges {φ : V → ℝ} {u v : V} (h : w u v = 0) : gradFlow w φ u v = 0 := by
  simp [gradFlow, h]

lemma gradFlow_isFlow (hw : IsWeightedGraph w) {σ φ : V → ℝ} {M : Finset V}
    (hφ : ∀ u, u ∉ M → lap w φ u = σ u) : IsFlow w σ M (gradFlow w φ) where
  antisymm := grad_antisymm hw φ
  on_edges := fun _ _ h => gradFlow_on_edges h
  node := fun u hu => (hφ u hu).symm

/-- The energy of `w∇φ` is `∑ σ_u φ_u`. -/
lemma energy_gradFlow (hw : IsWeightedGraph w) {σ φ : V → ℝ} {M : Finset V}
    (h0 : ∀ u ∈ M, φ u = 0) (hφ : ∀ u, u ∉ M → lap w φ u = σ u) :
    energy w (gradFlow w φ) = ∑ u, σ u * φ u := by
  have h1 : ∑ u, φ u * lap w φ u = ∑ u, σ u * φ u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ M
    · rw [h0 u hu]
      ring
    · rw [hφ u hu]
      ring
  rw [← h1, sum_mul_lap hw, energy]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hz : w u v = 0
  · simp [gradFlow, hz]
  · simp only [gradFlow]
    field_simp

/-- **Thomson's principle** (LPW Thm 9.10, AF Prop. 3.39): `w∇φ` has least energy among the flows from
`σ` to `M`, by orthogonality. -/
theorem flow_isLeast (hw : IsWeightedGraph w) {σ φ : V → ℝ} {M : Finset V}
    (h0 : ∀ u ∈ M, φ u = 0) (hφ : ∀ u, u ∉ M → lap w φ u = σ u) :
    IsLeast (energy w '' {p | IsFlow w σ M p}) (∑ u, σ u * φ u) := by
  refine ⟨⟨_, gradFlow_isFlow hw hφ, energy_gradFlow hw h0 hφ⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [← energy_gradFlow hw h0 hφ]
  set p := gradFlow w φ with hp
  have hpf : IsFlow w σ M p := gradFlow_isFlow hw hφ
  set r : V → V → ℝ := fun u v => q u v - p u v with hr
  have hranti : ∀ u v, r u v = -r v u := fun u v => by
    simp only [hr]
    rw [hq.antisymm u v, hpf.antisymm u v]
    ring
  have hrnode : ∀ u, u ∉ M → ∑ v, r u v = 0 := fun u hu => by
    simp only [hr]
    rw [Finset.sum_sub_distrib, ← hq.node u hu, ← hpf.node u hu]
    ring
  have hcross : ∑ u, ∑ v, p u v * r u v / w u v = 0 := by
    have h1 : ∑ u, φ u * ∑ v, r u v = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ M
      · rw [h0 u hu, zero_mul]
      · rw [hrnode u hu, mul_zero]
    rw [sum_mul_sum_antisymm hranti] at h1
    have h2 : ∑ u, ∑ v, p u v * r u v / w u v = ∑ u, ∑ v, r u v * (φ u - φ v) := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hz : w u v = 0
      · have h3 : r u v = 0 := by
          simp only [hr]
          rw [hq.on_edges u v hz, hpf.on_edges u v hz, sub_zero]
        simp [h3, hz]
      · simp only [hp, gradFlow]
        field_simp
    rw [h2]
    linarith
  have hexp : energy w q = energy w p + energy w r + ∑ u, ∑ v, p u v * r u v / w u v := by
    simp only [energy]
    rw [← add_div]
    have h1 : ∀ u v, q u v ^ 2 / w u v
        = p u v ^ 2 / w u v + r u v ^ 2 / w u v + 2 * (p u v * r u v / w u v) := fun u v => by
      have : q u v = p u v + r u v := by
        simp only [hr]
        ring
      rw [this]
      ring
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hrpos : 0 ≤ energy w r := by
    refine div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_) (by norm_num)
    exact div_nonneg (sq_nonneg _) (hw.nonneg u v)
  rw [hexp, hcross]
  linarith

/-- `R_{σ,M}` is the energy of the potential's flow. -/
theorem effRes_eq (hw : IsWeightedGraph w) {σ φ : V → ℝ} {M : Finset V}
    (h0 : ∀ u ∈ M, φ u = 0) (hφ : ∀ u, u ∉ M → lap w φ u = σ u) :
    effRes w σ M = ∑ u, σ u * φ u :=
  (flow_isLeast hw h0 hφ).csInf_eq

/-! ## The walk -/

lemma walk_stochastic [Nontrivial V] (hw : IsWeightedGraph w) : walk w ∈ rowStochastic ℝ V := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun u v => ?_, fun u => ?_⟩
  · exact div_nonneg (hw.nonneg u v) (deg_pos hw u).le
  · simp only [walk]
    rw [← Finset.sum_div]
    exact div_self (deg_pos hw u).ne'

omit [DecidableEq V] in
lemma walk_reversible [Nontrivial V] (hw : IsWeightedGraph w) :
    IsReversible (statDist w) (walk w) := by
  intro u v
  have hu := (deg_pos hw u).ne'
  have hv := (deg_pos hw v).ne'
  simp only [statDist, walk]
  rw [hw.symm v u]
  field_simp

/-- **Bel13 p. 2, first paragraph.** -/
theorem walkFacts : WalkFacts.{u} := by
  intro V _ _ _ w hw
  refine ⟨walk_stochastic hw, ⟨fun u => ?_, ?_, ?_⟩, walk_reversible hw⟩
  · exact div_nonneg (deg_pos hw u).le (by linarith [totalWeight_pos hw])
  · simp only [statDist]
    rw [← Finset.sum_div, sum_deg]
    exact div_self (by linarith [totalWeight_pos hw] : 2 * totalWeight w ≠ 0)
  · funext v
    simp only [vecMul, dotProduct]
    have h1 : ∀ u, statDist w u * walk w u v = statDist w v * walk w v u := fun u =>
      walk_reversible hw u v
    simp_rw [h1]
    rw [← Finset.mul_sum, (mem_rowStochastic_iff_sum.1 (walk_stochastic hw)).2 v, mul_one]

/-- **Bel13 p. 2:** `R_{σ,M}` is a minimum. -/
theorem resistanceAttained : ResistanceAttained.{u} := by
  intro V _ _ _ w hw σ M hM
  obtain ⟨φ, h0, hφ⟩ := exists_potential hw hM σ
  have := flow_isLeast hw h0 hφ
  rw [effRes, this.csInf_eq]
  exact this

/-- The hitting potential: `h = 0` on `M`, `Lh = deg` off `M`, is nonnegative and solves the
first-step equations of the walk. -/
theorem exists_hitPotential [Nontrivial V] (hw : IsWeightedGraph w) {M : Finset V}
    (hM : M.Nonempty) :
    ∃ h : V → ℝ, (∀ u ∈ M, h u = 0) ∧ (∀ u, u ∉ M → lap w h u = deg w u) ∧ (∀ u, 0 ≤ h u) ∧
      ∀ u, u ∉ M → h u = 1 + ∑ v, walk w u v * h v := by
  obtain ⟨h, h0, hL⟩ := exists_potential hw hM (deg w)
  have hstep : ∀ u, u ∉ M → h u = 1 + ∑ v, walk w u v * h v := by
    intro u hu
    have hd := deg_pos hw u
    have h1 := hL u hu
    have h2 : lap w h u = deg w u * h u - ∑ v, w u v * h v := by
      simp only [lap, deg]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have h3 : ∑ v, walk w u v * h v = (∑ v, w u v * h v) / deg w u := by
      simp only [walk]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [h3]
    field_simp
    linarith
  refine ⟨h, h0, hL, ?_, hstep⟩
  -- the minimum principle
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ h (by
    obtain ⟨x, hx⟩ := hM
    exact ⟨x, Finset.mem_univ x⟩)
  have hmin : 0 ≤ h m := by
    by_cases hmM : m ∈ M
    · rw [h0 m hmM]
    · have h1 := hstep m hmM
      have hP := mem_rowStochastic_iff_sum.1 (walk_stochastic hw)
      have h2 : h m ≤ ∑ v, walk w m v * h v := by
        calc h m = ∑ v, walk w m v * h m := by
              rw [← Finset.sum_mul, hP.2, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hm v (Finset.mem_univ v)) (hP.1 m v)
      linarith
  exact fun u => hmin.trans (hm u (Finset.mem_univ u))

variable {Ω : Type v} [MeasurableSpace Ω]

/-- `H_{u,M} = h_u`. -/
lemma expectedHit_point [Nontrivial V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → V}
    {s : V} (hc : IsChain μ Y (pointDist s) (walk w)) {M : Finset V} {h : V → ℝ}
    (h0 : ∀ u ∈ M, h u = 0) (hn : ∀ u, 0 ≤ h u)
    (hstep : ∀ u, u ∉ M → h u = 1 + ∑ v, walk w u v * h v) :
    expectedHit μ Y M = ENNReal.ofReal (h s) := by
  rw [expectedHit_eq_of_firstStep hc (fun x => ?_) M hn h0 hstep]
  · congr 1
    simp [pointDist]
  · simp only [pointDist]
    split_ifs <;> norm_num

end Graph

/-- **Bel13 p. 2:** `H_{σ,M} = ∑_u σ_u H_{u,M}`. -/
theorem averageForm : AverageForm.{u, v} := by
  intro V _ _ _ w hw σ M hM hσ _ Ω _ μ _ Y hY Ω' _ μ' _ Y' hY'
  obtain ⟨h, h0, -, hn, hstep⟩ := exists_hitPotential hw hM
  rw [expectedHit_eq_of_firstStep hY hσ M hn h0 hstep,
    ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (hσ u) (hn u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [expectedHit_point (hY' u) h0 hn hstep, ENNReal.ofReal_mul (hσ u)]

/-- **Bel13 Theorem 1 (b).** -/
theorem averageHitting : AverageHitting.{u, v} := by
  intro V _ _ _ w hw M hM Ω _ μ _ Y hY
  obtain ⟨h, h0, hL, hn, hstep⟩ := exists_hitPotential hw hM
  have hW := totalWeight_pos hw
  have hstat := (walkFacts V w hw).2.1
  rw [expectedHit_eq_of_firstStep hY hstat.nonneg M hn h0 hstep]
  congr 1
  -- `φ = h / (2W)`
  set φ : V → ℝ := fun u => h u / (2 * totalWeight w) with hφ
  have hφ0 : ∀ u ∈ M, φ u = 0 := fun u hu => by
    simp only [hφ]
    rw [h0 u hu, zero_div]
  have hφL : ∀ u, u ∉ M → lap w φ u = statDist w u := by
    intro u hu
    have h1 := hL u hu
    have h2 : lap w φ u = lap w h u / (2 * totalWeight w) := by
      simp only [lap, hφ]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [h2, h1]
    rfl
  rw [effRes_eq hw hφ0 hφL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [hφ]
  field_simp

/-- **Bel13 Theorem 1 (a)**, by superposition. -/
theorem commute : Commute.{u, v} := by
  intro V _ _ _ w hw s t Ω₁ _ μ₁ _ Y₁ h₁ Ω₂ _ μ₂ _ Y₂ h₂
  obtain ⟨a, a0, aL, an, astep⟩ := exists_hitPotential (M := {t}) hw ⟨t, Finset.mem_singleton_self t⟩
  obtain ⟨b, b0, bL, bn, bstep⟩ := exists_hitPotential (M := {s}) hw ⟨s, Finset.mem_singleton_self s⟩
  have hW := totalWeight_pos hw
  have ht0 : a t = 0 := a0 t (Finset.mem_singleton_self t)
  have hs0 : b s = 0 := b0 s (Finset.mem_singleton_self s)
  rw [expectedHit_point h₁ a0 an astep, expectedHit_point h₂ b0 bn bstep,
    ← ENNReal.ofReal_add (an s) (bn t)]
  congr 1
  -- `φ = (a − b + b t) / (2W)`, zero at `t`
  set W2 : ℝ := 2 * totalWeight w with hW2
  have hW20 : W2 ≠ 0 := by
    rw [hW2]
    linarith
  set φ : V → ℝ := fun u => (a u - b u + b t) / W2 with hφ
  have hφ0 : ∀ u ∈ ({t} : Finset V), φ u = 0 := by
    intro u hu
    rw [Finset.mem_singleton.1 hu]
    simp only [hφ]
    rw [ht0]
    simp
  have hlap : ∀ u, lap w φ u = (lap w a u - lap w b u) / W2 := by
    intro u
    simp only [lap, hφ]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    field_simp
    ring
  have hbs : lap w b s = deg w s - W2 := by
    have h1 := sum_lap hw b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h1
    have h2 : ∑ u ∈ Finset.univ.erase s, lap w b u = ∑ u ∈ Finset.univ.erase s, deg w u :=
      Finset.sum_congr rfl fun u hu => bL u (by
        simpa using (Finset.mem_erase.1 hu).1)
    have h3 := Finset.add_sum_erase Finset.univ (deg w) (Finset.mem_univ s)
    rw [sum_deg] at h3
    rw [h2] at h1
    rw [hW2]
    linarith
  have hφL : ∀ u, u ∉ ({t} : Finset V) → lap w φ u = pointDist s u := by
    intro u hu
    rw [hlap, aL u hu]
    simp only [pointDist]
    by_cases hus : u = s
    · subst hus
      rw [if_pos rfl, hbs]
      field_simp
      ring
    · rw [if_neg hus, bL u (by simpa using hus)]
      simp
  rw [effRes_eq hw hφ0 hφL]
  have : ∑ u, pointDist s u * φ u = φ s := by
    simp [pointDist]
  rw [this]
  simp only [hφ]
  rw [hs0, sub_zero, ← mul_div_assoc, mul_div_cancel_left₀ _ hW20]

end

end QCertBench.MARKOV
