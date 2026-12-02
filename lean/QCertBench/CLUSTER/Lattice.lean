import QCertBench.CLUSTER.Statement

/-!
# CLUSTER: the lattice and the cluster's graph

The claim `Lattice`: RBB03's printed `γ_1, γ_2, γ_3`; lattice neighbours are the sites at `ℓ¹`
distance `1`; the cluster's graph is the lattice graph on `C`; and the pairs `(a, b)` of Eq. (5)
(`b - a ∈ γ_d`) give each edge `{a, b}` of Eq. (22) exactly once.
-/

namespace QCertBench.CLUSTER

noncomputable section

variable {d : ℕ}

lemma mem_gamma (v : Site d) : v ∈ gamma d ↔ ∃ i, Pi.single i 1 = v := by
  simp [gamma]

lemma single_apply_nonneg (i j : Fin d) : 0 ≤ (Pi.single i (1 : ℤ) : Site d) j := by
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

lemma abs_single_apply (i j : Fin d) :
    |(Pi.single i (1 : ℤ) : Site d) j| = (Pi.single i (1 : ℤ) : Site d) j :=
  abs_of_nonneg (single_apply_nonneg i j)

lemma sum_single (i : Fin d) : ∑ j, (Pi.single i (1 : ℤ) : Site d) j = 1 := by
  simp

/-- A unit vector is not zero. -/
lemma zero_notMem_gamma : (0 : Site d) ∉ gamma d := by
  rw [mem_gamma]
  rintro ⟨i, hi⟩
  have := congrFun hi i
  simp at this

/-- If `v ∈ γ_d` then `-v ∉ γ_d`. -/
lemma neg_notMem_gamma {v : Site d} (hv : v ∈ gamma d) : -v ∉ gamma d := by
  rw [mem_gamma] at hv ⊢
  obtain ⟨i, rfl⟩ := hv
  rintro ⟨j, hj⟩
  have h1 := congrFun hj i
  have h2 := single_apply_nonneg j i
  simp only [Pi.neg_apply, Pi.single_eq_same] at h1
  omega

/-- If one of `b - a`, `a - b` is a unit vector, the `ℓ¹` distance is `1`. -/
lemma sum_abs_of_sub_eq {a b : Site d} {i : Fin d} (h : Pi.single i 1 = b - a) :
    ∑ j, |a j - b j| = 1 := by
  have hj : ∀ j, |a j - b j| = (Pi.single i (1 : ℤ) : Site d) j := fun j => by
    have := congrFun h j
    simp only [Pi.sub_apply] at this
    rw [abs_sub_comm, ← this, abs_single_apply]
  simp only [hj, sum_single]

/-- **Lattice neighbours are the sites at `ℓ¹` distance `1`.** -/
theorem lattice_adj_iff (a b : Site d) : (lattice d).Adj a b ↔ ∑ i, |a i - b i| = 1 := by
  rw [lattice, SimpleGraph.fromRel_adj, mem_gamma, mem_gamma]
  constructor
  · rintro ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    · exact sum_abs_of_sub_eq hi
    · have := sum_abs_of_sub_eq (a := b) (b := a) hi
      simpa only [abs_sub_comm] using this
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra hne
      simp only [not_exists, ne_eq, not_not] at hne
      simp [hne] at h
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => |a j - b j|) (Finset.mem_univ i)
    have hpos : 1 ≤ |a i - b i| := Int.one_le_abs (sub_ne_zero.2 hi)
    have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |a j - b j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hi1 : |a i - b i| = 1 := by linarith
    have hrest : ∑ j ∈ Finset.univ.erase i, |a j - b j| = 0 := by linarith
    have hzero : ∀ j, j ≠ i → a j = b j := fun j hj => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 hrest j
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    refine ⟨fun hab => hi (congrFun hab i), ?_⟩
    rcases (abs_eq zero_le_one).1 hi1 with h1 | h1
    · refine Or.inr ⟨i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp [h1]
      · simp [hj, hzero j hj]
    · refine Or.inl ⟨i, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same, Pi.sub_apply]
        linarith
      · simp [hj, hzero j hj]

/-- RBB03's printed `γ_1 = {1}`. -/
lemma gamma_one : gamma 1 = {![1]} := by decide

/-- RBB03's printed `γ_2 = {(1,0)ᵀ, (0,1)ᵀ}`. -/
lemma gamma_two : gamma 2 = {![1, 0], ![0, 1]} := by decide

/-- RBB03's printed `γ_3 = {(1,0,0)ᵀ, (0,1,0)ᵀ, (0,0,1)ᵀ}`. -/
lemma gamma_three : gamma 3 = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by decide

variable (C : Finset (Site d))

lemma clusterGraph_adj (a b : C) :
    (clusterGraph C).Adj a b ↔ (lattice d).Adj (a : Site d) (b : Site d) :=
  Iff.rfl

lemma mem_latticePairs (p : C × C) :
    p ∈ latticePairs C ↔ (p.2 : Site d) - p.1 ∈ gamma d := by
  simp [latticePairs]

/-- A pair of Eq. (5) is an edge. -/
lemma adj_of_mem_latticePairs {p : C × C} (hp : p ∈ latticePairs C) :
    (clusterGraph C).Adj p.1 p.2 := by
  rw [mem_latticePairs] at hp
  rw [clusterGraph_adj, lattice, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl hp⟩
  rw [h, sub_self] at hp
  exact zero_notMem_gamma hp

/-- **Each edge comes from one pair only.** -/
theorem latticePairs_injOn :
    Set.InjOn (fun p : C × C => s(p.1, p.2)) (latticePairs C : Set (C × C)) := by
  intro p hp q hq hpq
  simp only at hpq
  rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have hp' := (mem_latticePairs C p).1 hp
    have hq' := (mem_latticePairs C q).1 hq
    rw [← h1, ← h2] at hq'
    have : -((p.2 : Site d) - p.1) = (p.1 : Site d) - p.2 := neg_sub _ _
    exact neg_notMem_gamma hp' (this ▸ hq')

/-- **The pairs of Eq. (5) give the edges of Eq. (22).** -/
theorem image_latticePairs :
    (latticePairs C).image (fun p : C × C => s(p.1, p.2)) = (clusterGraph C).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rw [Finset.mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨p, hp, hpe⟩
      have hadj := adj_of_mem_latticePairs C hp
      rcases Sym2.eq_iff.1 hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · rw [← h1, ← h2]
        exact hadj.symm
    · intro h
      rw [clusterGraph_adj, lattice, SimpleGraph.fromRel_adj] at h
      rcases h.2 with h' | h'
      · exact ⟨(u, v), (mem_latticePairs C _).2 h', rfl⟩
      · exact ⟨(v, u), (mem_latticePairs C _).2 h', Sym2.eq_swap⟩

/-- **The claim `Lattice`.** -/
theorem lattice_claim : Lattice :=
  ⟨gamma_one, gamma_two, gamma_three, fun _ =>
    ⟨lattice_adj_iff, fun C => ⟨clusterGraph_adj C, latticePairs_injOn C, image_latticePairs C⟩⟩⟩

end

end QCertBench.CLUSTER
