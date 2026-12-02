import QCertBench.CLUSTER2DUNIV.Side
import QCertBench.CLUSTER2DUNIV.Algebra

/-!
# CLUSTER2DUNIV: `σ_z` measurements of redundant qubits (operator lemmas)

For `N ⊆ C` and the redundant qubits `R = C ∖ N` measured along `ẑ` with outcomes `s`:
* the `ẑ` projectors are diagonal, `[x_a = s_a]` (`measProj_zDir`);
* the edges of `C` not inside `N` are the edges inside `R`, with a constant sign on `x|_R = s|_R`,
  and the edges between `N` and `R`, which give `(−1)^{Σ_b λ_b x_b}` with RBB03's flip bits
  `λ_b = Σ_{a ∈ nbgh(b) ∩ R} s_a` (Eq. (36)) (`rest_sign`);
* a projector in the `x`-`y` plane after `σ_z` is the projector of the other outcome before it
  (`blochProj_flip`, `measProj_flip`).
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GRAPHSTATE QCertBench.GADGETTHM

noncomputable section

variable {d : ℕ}

lemma czSign_eq {V : Type*} (a b : V) (x : V → Fin 2) :
    czSign a b x = (-1 : ℂ) ^ ((x a * x b : Fin 2) : ℕ) := by
  unfold czSign
  rcases fin2_cases (x a) with h | h <;> rcases fin2_cases (x b) with h' | h' <;> simp [h, h']

lemma blochProj_zDir (t u v : Fin 2) : blochProj zDir t u v = if u = v ∧ u = t then 1 else 0 := by
  fin_cases t <;> fin_cases u <;> fin_cases v <;>
    simp [blochProj, blochOp, zDir, pauliXMat, pauliYMat, pauliZMat] <;> norm_num

/-- **A projector in the `x`-`y` plane after `σ_z^l`** is `σ_z^l` after the projector of the outcome
`t + l`. -/
lemma blochProj_flip (r : EuclideanSpace ℝ (Fin 3)) (hr : r 2 = 0) (t l u v : Fin 2) :
    blochProj r t u v * (-1 : ℂ) ^ ((l * v : Fin 2) : ℕ) =
      (-1 : ℂ) ^ ((l * u : Fin 2) : ℕ) * blochProj r (t + l) u v := by
  have h2 : ((r 2 : ℝ) : ℂ) = 0 := by rw [hr]; simp
  fin_cases t <;> fin_cases l <;> fin_cases u <;> fin_cases v <;>
    simp [blochProj, blochOp, pauliXMat, pauliYMat, pauliZMat, h2] <;> ring

/-! ## The redundant qubits -/

variable {N C : Finset (Site d)}

/-- The redundant qubits `R = C ∖ C_N`. -/
def redund (C N : Finset (Site d)) : Finset C :=
  Finset.univ.filter fun a => a.1 ∉ N

/-- The flip bits on all of `C` (zero on `R`). -/
def flipAll (hN : N ⊆ C) (s : C → Fin 2) (a : C) : Fin 2 :=
  if h : a.1 ∈ N then flipBits hN s ⟨a.1, h⟩ else 0

lemma measProj_zDir (s : C → Fin 2) :
    GADGETTHM.measProj (redund C N) (fun _ => zDir) s =
      Matrix.diagonal fun x => ∏ a ∈ redund C N, (if x a = s a then (1 : ℂ) else 0) := by
  ext x y
  rw [GADGETTHM.measProj_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ redund C N)]
    rw [Finset.prod_eq_one (s := Finset.univ.filter fun a => ¬ a ∈ redund C N)
      fun a ha => by simp [(Finset.mem_filter.1 ha).2], mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    refine Finset.prod_congr rfl fun a ha => ?_
    simp only [ha, ite_true, blochProj_zDir, true_and]
  · rw [ite_eq_right hxy]
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ y a := by
      by_contra hc
      push Not at hc
      exact hxy (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    split_ifs
    · rw [blochProj_zDir, ite_eq_right fun h => ha h.1]
    · rfl

/-- `v ∈ γ_d` excludes `−v ∈ γ_d`. -/
lemma neg_not_mem_gamma {v : Site d} (hv : v ∈ gamma d) : -v ∉ gamma d := by
  intro hn
  simp only [gamma, Finset.mem_image, Finset.mem_univ, true_and] at hv hn
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨j, hj⟩ := hn
  have := congrFun hj i
  by_cases hij : j = i
  · subst hij
    simp at this
  · simp [hij] at this

lemma lattice_adj_iff' (u v : Site d) :
    (lattice d).Adj u v ↔ v - u ∈ gamma d ∨ u - v ∈ gamma d := by
  rw [lattice, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun huv => ?_, h⟩
    subst huv
    rcases h with h | h <;> simp [gamma] at h

/-- **The edges between `C_N` and the redundant qubits** (RBB03 Eq. (36)): with `x = s` on `R`,
the signs of the lattice pairs with one end in `R` multiply to `(−1)^{Σ_b λ_b x_b}`. -/
lemma cross_sum (hN : N ⊆ C) (s x : C → Fin 2) (hx : ∀ a ∈ redund C N, x a = s a) :
    (∑ p ∈ (latticePairs C).filter (fun p => (p.1.1 ∈ N ∧ p.2.1 ∉ N) ∨ (p.1.1 ∉ N ∧ p.2.1 ∈ N)),
      x p.1 * x p.2 : Fin 2) = ∑ a, flipAll hN s a * x a := by
  -- orient each pair with its end in `C_N` first
  rw [Finset.sum_nbij' (fun p => if p.1.1 ∈ N then p else p.swap)
    (fun q => if q.2.1 - q.1.1 ∈ gamma d then q else q.swap)
    (t := (Finset.univ : Finset (C × C)).filter fun q => q.1.1 ∈ N ∧ q.2.1 ∉ N ∧
      (lattice d).Adj q.1.1 q.2.1) (g := fun q => x q.1 * x q.2)]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [flipAll, flipBits]
    by_cases ha : a.1 ∈ N
    · rw [dite_eq_left ha, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun b hb => ?_
      · ext b
        simp [ha]
      · rw [hx b (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).2.1⟩)]
        exact mul_comm _ _
    · rw [dite_eq_right ha, zero_mul]
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro p hp
    obtain ⟨hpl, hpn⟩ := Finset.mem_filter.1 hp
    have hg := (Finset.mem_filter.1 hpl).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hpn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1]
      exact ⟨h1, h2, (lattice_adj_iff' _ _).2 (Or.inl hg)⟩
    · rw [ite_eq_right h1]
      exact ⟨h2, h1, (lattice_adj_iff' _ _).2 (Or.inr hg)⟩
  · intro q hq
    obtain ⟨h1, h2, hadj⟩ := (Finset.mem_filter.1 hq).2
    simp only [Finset.mem_filter, latticePairs, Finset.mem_univ, true_and]
    by_cases hg : q.2.1 - q.1.1 ∈ gamma d
    · rw [ite_eq_left hg]
      exact ⟨hg, Or.inl ⟨h1, h2⟩⟩
    · rw [ite_eq_right hg]
      exact ⟨((lattice_adj_iff' _ _).1 hadj).resolve_left hg, Or.inr ⟨h2, h1⟩⟩
  · intro p hp
    obtain ⟨hpl, hpn⟩ := Finset.mem_filter.1 hp
    have hg := (Finset.mem_filter.1 hpl).2
    by_cases h1 : p.1.1 ∈ N
    · rw [ite_eq_left h1, ite_eq_left hg]
    · rw [ite_eq_right h1]
      have hng : p.1.1 - p.2.1 ∉ gamma d := by
        rw [show p.1.1 - p.2.1 = -(p.2.1 - p.1.1) by abel]
        exact neg_not_mem_gamma hg
      simp only [Prod.fst_swap, Prod.snd_swap, ite_eq_right hng, Prod.swap_swap]
  · intro q hq
    obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.1 hq).2
    by_cases hg : q.2.1 - q.1.1 ∈ gamma d
    · rw [ite_eq_left hg, ite_eq_left h1]
    · rw [ite_eq_right hg]
      simp only [Prod.fst_swap, ite_eq_right h2, Prod.swap_swap]
  · intro p _
    by_cases h1 : p.1.1 ∈ N
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact mul_comm _ _

end

end QCertBench.CLUSTER2DUNIV
