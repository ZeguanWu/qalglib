import QCertBench.BOUCHET.Statement
import QCertBench.LOCALCOMP.Main

/-!
# BOUCHET: sanity checks

* **The hypotheses can hold, non-trivially.** The identity `Q` (`a = d = 1`, `b = c = 0`) satisfies
  Eq. (5) (`constraint_id`), and `QSR = S'` holds with `G' = G`, `R = I` (`reduction_refl`). For a
  non-trivial instance, item LOCALCOMP's `binaryTheorem2` (VDD04 Theorem 2, binary picture) gives a
  binary local Clifford `Q` and an invertible `R` with `QSR = S'` for `G' = τ_v(G)`, the local
  complement at any vertex `v` (`reduction_localComp`).
* **Bouchet's Lemma 1 is false as printed** (`lemma1Printed_false`; VDD04b p. 2, HDERVB06 Eq. (65);
  new issue BOUCHET-1). Take `n = 2` and `G = G'` the empty graph. Then (4) reduces to `b = 0`, so
  `𝒱 = {(a, 0, c, d)}` has dimension `6 > 4`, and the six unit vectors of `a`, `c`, `d` form a basis
  (the one Gauss elimination returns). The identity `(a, b, c, d) = (e, 0, 0, e)` satisfies (4)–(5),
  but every `b + b'` with `b, b'` in the basis has at most two non-zero entries, while (5) needs
  `a₁ = a₂ = d₁ = d₂ = 1`. So the test of VDD04b and HDERVB06 reports two equal graphs as
  inequivalent.
-/

namespace QCertBench.BOUCHET

open Matrix

/-! ## The hypotheses hold -/

theorem constraint_id {V : Type*} [Fintype V] [DecidableEq V] :
    Constraint (fun _ : V => (1 : ZMod 2)) 0 0 (fun _ => 1) := fun _ => by simp

theorem qMat_mul_genMat {V : Type*} [Fintype V] [DecidableEq V] (a b c d : V → ZMod 2)
    (θ : Matrix V V (ZMod 2)) :
    qMat a b c d * genMat θ =
      fromRows (diagonal a * θ + diagonal b) (diagonal c * θ + diagonal d) := by
  rw [qMat, genMat, fromBlocks_mul_fromRows, mul_one, mul_one]

/-- With `G' = G`: the identity `Q` and `R = I`. -/
theorem reduction_refl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Constraint (fun _ : V => (1 : ZMod 2)) 0 0 (fun _ => 1) ∧ IsUnit (1 : Matrix V V (ZMod 2)) ∧
      qMat (fun _ : V => (1 : ZMod 2)) 0 0 (fun _ => 1) * genMat (G.adjMatrix (ZMod 2)) *
          (1 : Matrix V V (ZMod 2)) =
        genMat (G.adjMatrix (ZMod 2)) := by
  refine ⟨constraint_id, isUnit_one, ?_⟩
  have h0 : diagonal (0 : V → ZMod 2) = 0 := diagonal_zero
  rw [Matrix.mul_one, qMat_mul_genMat, h0, diagonal_one, zero_mul, zero_add, add_zero, one_mul]
  rfl

/-- With `G' = τ_v(G)`: item LOCALCOMP's `binaryTheorem2` gives `Q = [[I, diag(θ_v)], [Λ_v, I]]`
and `R = (Λ_vθ + I)⁻¹`. -/
theorem reduction_localComp (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    ∃ a b c d : V → ZMod 2, Constraint a b c d ∧ ∃ R : Matrix V V (ZMod 2), IsUnit R ∧
      qMat a b c d * genMat (G.adjMatrix (ZMod 2)) * R =
        genMat ((LOCALCOMP.localComp G v).adjMatrix (ZMod 2)) := by
  have h := LOCALCOMP.binaryTheorem2 V G v
  simp only at h
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨fun _ => 1, fun j => G.adjMatrix (ZMod 2) v j, Pi.single v 1, fun _ => 1, ?_,
    (diagonal (Pi.single v 1) * G.adjMatrix (ZMod 2) + 1)⁻¹, ?_, ?_⟩
  · intro j
    have := h1 j
    simpa [diagonal_apply_eq] using this
  · exact (Matrix.isUnit_nonsing_inv_iff).2 h2
  · rw [one_mul] at h4
    rw [qMat_mul_genMat, diagonal_one, one_mul, genMat, fromRows_mul, h4,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h2)]

/-! ## Bouchet's Lemma 1 is false as printed -/

/-- **Bouchet's Lemma 1 as printed** (VDD04b p. 2, from Bouchet 1991; HDERVB06 Eq. (65)): if
`B = {b₁, …, b_k}` is a basis of `𝒱` and `k = dim 𝒱 > 4`, then the system (4)–(5) has a solution iff
`𝒱' = {b + b' | b, b' ∈ B}` contains a vector that satisfies the constraints (5). -/
def Lemma1Printed : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (k : ℕ) (B : Fin k → Unk V),
    (∀ i, B i ∈ solSet (G.adjMatrix (ZMod 2)) (G'.adjMatrix (ZMod 2))) →
    LinearIndependent (ZMod 2) B →
    (∀ x ∈ solSet (G.adjMatrix (ZMod 2)) (G'.adjMatrix (ZMod 2)),
      x ∈ Submodule.span (ZMod 2) (Set.range B)) →
    4 < k →
    ((∃ x ∈ solSet (G.adjMatrix (ZMod 2)) (G'.adjMatrix (ZMod 2)), Good x) ↔
      ∃ i j, Good (B i + B j))

/-- The unit vectors of `a`, `c` and `d` for `n = 2`. -/
def basis6 : Fin 6 → Unk (Fin 2) :=
  ![(Pi.single 0 1, 0, 0, 0), (Pi.single 1 1, 0, 0, 0), (0, 0, Pi.single 0 1, 0),
    (0, 0, Pi.single 1 1, 0), (0, 0, 0, Pi.single 0 1), (0, 0, 0, Pi.single 1 1)]

theorem mem_solSet_bot (x : Unk (Fin 2)) :
    x ∈ solSet ((⊥ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2))
      ((⊥ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2)) ↔ x.2.1 = 0 := by
  simp only [solSet, Set.mem_ofPred_eq, Eq4, SimpleGraph.adjMatrix_bot, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  constructor
  · intro h
    funext j
    simpa using h j j
  · intro h j k
    split_ifs <;> simp [h]

theorem basis6_mem (i : Fin 6) :
    basis6 i ∈ solSet ((⊥ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2))
      ((⊥ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2)) := by
  rw [mem_solSet_bot]
  fin_cases i <;> rfl

theorem basis6_li : LinearIndependent (ZMod 2) basis6 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 := congrArg (fun x : Unk (Fin 2) => x.1 0) hg
  have h2 := congrArg (fun x : Unk (Fin 2) => x.1 1) hg
  have h3 := congrArg (fun x : Unk (Fin 2) => x.2.2.1 0) hg
  have h4 := congrArg (fun x : Unk (Fin 2) => x.2.2.1 1) hg
  have h5 := congrArg (fun x : Unk (Fin 2) => x.2.2.2 0) hg
  have h6 := congrArg (fun x : Unk (Fin 2) => x.2.2.2 1) hg
  simp [basis6, Fin.sum_univ_succ] at h1 h2 h3 h4 h5 h6
  intro i
  fin_cases i <;> assumption

theorem basis6_span (x : Unk (Fin 2))
    (hx : x ∈ solSet ((⊥ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2))
      ((⊥ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2))) :
    x ∈ Submodule.span (ZMod 2) (Set.range basis6) := by
  rw [mem_solSet_bot] at hx
  have hx' : x = ∑ i, (![x.1 0, x.1 1, x.2.2.1 0, x.2.2.1 1, x.2.2.2 0, x.2.2.2 1] i) • basis6 i := by
    obtain ⟨a, b, c, d⟩ := x
    simp only at hx
    subst hx
    simp only [Fin.sum_univ_succ, basis6]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext j <;> fin_cases j <;> simp
  rw [hx']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem identity_good :
    ((fun _ => 1, 0, 0, fun _ => 1) : Unk (Fin 2)) ∈
        solSet ((⊥ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2))
          ((⊥ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2)) ∧
      Good ((fun _ => 1, 0, 0, fun _ => 1) : Unk (Fin 2)) :=
  ⟨(mem_solSet_bot _).2 rfl, constraint_id⟩

theorem basis6_pairs_bad : ¬ ∃ i j, Good (basis6 i + basis6 j) := by
  simp only [Good, Constraint]
  decide

/-- **Bouchet's Lemma 1 is false as printed** (issue BOUCHET-1). -/
theorem lemma1Printed_false : ¬ Lemma1Printed := by
  intro h
  have := (h (Fin 2) ⊥ ⊥ 6 basis6 basis6_mem basis6_li basis6_span (by norm_num)).1
    ⟨_, identity_good.1, identity_good.2⟩
  exact basis6_pairs_bad this

end QCertBench.BOUCHET
