import QCertBench.LOCALCOMP.Statement
import QCertBench.GRAPHBASIS.Sanity
import QCertBench.GRAPHSTATE.Graph

/-!
# LOCALCOMP: sanity checks

Direct computations, not part of the proof. They show that the definitions are the intended
objects on small graphs and that the printed exact Eq. (42) fails, so the statement's "up to a
global phase" is needed. The statement has no hypotheses beyond a finite vertex type, a simple
graph, a vertex and (for the wire forms) a bijection `e : V ≃ Fin n` and a unitary with the matrix
of `U^τ_a` on the wires; for one edge such a unitary exists.

* The 3-vertex path `0 — 1 — 2`: `τ` at the middle vertex gives the triangle; `τ` at a leaf leaves
  the graph unchanged (its neighbourhood has one vertex); `τ` is undone by a second `τ`. One step
  at the middle vertex is a sequence for `LCSequence`.
* VDD04's matrix form on the path at the middle vertex, with `Λ = diag(θ_{j1})`.
* `e^{iθσ_z} = diag(e^{iθ}, e^{−iθ})` and `e^{iθσ_x} = M e^{iθσ_z} M⁻¹` with `M = [[1, 1], [1, −1]]`;
  at `θ = ∓π/4` the two factors of `U^τ_a` in closed form.
* The LC rule on two vertices (one edge, `a = 0`): `τ_0` leaves the graph unchanged and
  `U^τ_0 |G⟩ = |G⟩` exactly, computed entry by entry; `U^τ_0` is unitary, so the wire form's
  hypothesis can hold.
* The printed Eq. (42) as an exact equality is false: on one vertex (`N_a = ∅`),
  `U^τ_a |+⟩ = e^{−iπ/4} |+⟩ ≠ |+⟩ = |τ_a(G)⟩` (issue LOCALCOMP-1).
-/

namespace QCertBench.LOCALCOMP

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

/-! ## The 3-vertex path -/

/-- The path `0 — 1 — 2` on `Fin 3`. -/
def pathG : SimpleGraph (Fin 3) where
  Adj i j := (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

instance : DecidableRel pathG.Adj := fun i j =>
  inferInstanceAs (Decidable ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i))

/-- `τ` at the middle vertex of the path gives the triangle (`N_1 = {0, 2}`, and `0, 2` become
adjacent). -/
lemma localComp_path_middle : localComp pathG 1 = ⊤ := by
  ext b c
  revert b c
  decide

/-- `τ` at a leaf leaves the path unchanged (`N_0 = {1}` has no pair of vertices). -/
lemma localComp_path_leaf : localComp pathG 0 = pathG := by
  ext b c
  revert b c
  decide

/-- `τ_1` applied twice gives the path back. -/
lemma localComp_path_twice : localComp (localComp pathG 1) 1 = pathG := by
  ext b c
  revert b c
  decide

/-- `τ_1` does not change `N_1`. -/
lemma neighborSet_path_middle : (localComp pathG 1).neighborSet 1 = pathG.neighborSet 1 := by
  ext c
  revert c
  decide

/-- The hypothesis of `LCSequence` can hold: one step at the middle vertex of the path gives the
triangle, a graph with its own decidable adjacency. -/
example : ([1] : List (Fin 3)).foldl localComp pathG = ⊤ :=
  localComp_path_middle

/-- **VDD04 Definition 1 on the path at the middle vertex.** With `θ` the adjacency matrix and
`Λ = diag(θ_{01}, θ_{11}, θ_{21}) = diag(1, 0, 1)`, `θ + θΛ_1θ + Λ` is the adjacency matrix of the
triangle, and its diagonal is zero. -/
lemma matrixForm_path :
    pathG.adjMatrix (ZMod 2) + pathG.adjMatrix (ZMod 2) * diagonal (Pi.single 1 1) *
        pathG.adjMatrix (ZMod 2) + diagonal ![1, 0, 1] =
      (⊤ : SimpleGraph (Fin 3)).adjMatrix (ZMod 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-! ## The `π/4` rotations in closed form -/

/-- `σ_z = diag(1, −1)`. -/
lemma pauliZ_eq_diagonal : pauliZMat = diagonal ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat]

/-- `e^{iθσ_z} = diag(e^{iθ}, e^{−iθ})`. -/
lemma expPauli_three_eq (θ : ℝ) :
    expPauli θ 3 =
      diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ))] := by
  have h3 : pauliMat 3 = pauliZMat := rfl
  rw [expPauli, h3, pauliZ_eq_diagonal, ← diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]

/-- `M = [[1, 1], [1, −1]]`, which conjugates `σ_z` to `σ_x`. -/
def hM : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

lemma hM_mul_self : hM * hM = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hM, Matrix.mul_apply, Fin.sum_univ_two]

lemma hM_inv : hM⁻¹ = (2 : ℂ)⁻¹ • hM :=
  Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, hM_mul_self, smul_smul]
    norm_num)

lemma hM_isUnit : IsUnit hM := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [hM, Matrix.det_fin_two_of]

lemma pauliX_eq_conj : pauliXMat = hM * pauliZMat * hM⁻¹ := by
  rw [hM_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hM, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `e^{iθσ_x} = M e^{iθσ_z} M⁻¹`. -/
lemma expPauli_one_eq (θ : ℝ) : expPauli θ 1 = hM * expPauli θ 3 * hM⁻¹ := by
  have h1 : pauliMat 1 = pauliXMat := rfl
  have h3 : pauliMat 3 = pauliZMat := rfl
  rw [expPauli, expPauli, h1, h3, ← Matrix.exp_conj _ _ hM_isUnit, pauliX_eq_conj,
    Matrix.mul_smul, Matrix.smul_mul]

/-- `√2/2`, the cosine and sine of `π/4`. -/
def c4 : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

lemma c4_sq : c4 ^ 2 = 1 / 2 := by
  rw [c4, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma conj_c4 : (starRingEnd ℂ) c4 = c4 := Complex.conj_ofReal _

lemma exp_pi_div_four : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = c4 + Complex.I * c4 := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four, c4]
  ring

lemma exp_neg_pi_div_four :
    Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = c4 - Complex.I * c4 := by
  rw [← mul_neg, ← Complex.ofReal_neg, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, c4]
  push_cast
  ring

/-- `e^{iπ/4 σ_z} = diag(e^{iπ/4}, e^{−iπ/4})`, with `e^{±iπ/4} = (1 ± i)√2/2`. -/
lemma expZ_closed :
    expPauli (Real.pi / 4) 3 = !![c4 + Complex.I * c4, 0; 0, c4 - Complex.I * c4] := by
  rw [expPauli_three_eq, exp_pi_div_four, exp_neg_pi_div_four]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `e^{−iπ/4 σ_x} = (√2/2)(1 − iσ_x)`. -/
lemma expX_closed :
    expPauli (-(Real.pi / 4)) 1 = !![c4, -(Complex.I * c4); -(Complex.I * c4), c4] := by
  have hz : expPauli (-(Real.pi / 4)) 3 = !![c4 - Complex.I * c4, 0; 0, c4 + Complex.I * c4] := by
    rw [expPauli_three_eq]
    have e1 : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = c4 - Complex.I * c4 := by
      rw [Complex.ofReal_neg, mul_neg, exp_neg_pi_div_four]
    have e2 : Complex.exp (-(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) = c4 + Complex.I * c4 := by
      rw [Complex.ofReal_neg, mul_neg, neg_neg, exp_pi_div_four]
    rw [e1, e2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [expPauli_one_eq, hz, hM_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Equal graphs have equal graph states, whatever the decidability instances. -/
lemma graphState_congr {V : Type*} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (h : G = G') : graphState G = graphState G' := by
  subst h
  congr

/-! ## The LC rule on two vertices -/

/-- One edge on two vertices. -/
abbrev edge2 : SimpleGraph (Fin 2) := ⊤

/-- `τ_0` leaves one edge unchanged (`N_0 = {1}`). -/
lemma localComp_edge2 : localComp edge2 0 = edge2 := by
  ext b c
  revert b c
  decide

lemma neighborFinset_edge2 : edge2.neighborFinset 0 = {1} := by
  ext v
  fin_cases v <;> simp

/-- `U^τ_0 = e^{−iπ/4 σ_x} ⊗ e^{iπ/4 σ_z}` on one edge. -/
lemma lcOp_edge2 :
    lcOp edge2 0 = siteProd ![expPauli (-(Real.pi / 4)) 1, expPauli (Real.pi / 4) 3] := by
  rw [lcOp, neighborFinset_edge2, onSite_eq_siteProd, onSet, siteProd_mul]
  apply siteProd_congr
  intro v
  fin_cases v <;> simp

lemma sum_qubits2 (f : (Fin 2 → Fin 2) → ℂ) :
    ∑ y, f y = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finTwoArrowEquiv, add_assoc]

/-- **The LC rule on one edge, exactly**: `U^τ_0 |G⟩ = |τ_0(G)⟩` (here with phase `1`; `|N_0| = 1`).
`|G⟩ = (|00⟩ + |01⟩ + |10⟩ − |11⟩)/2`. -/
lemma lcRule_edge2 : vact (lcOp edge2 0) (graphState edge2) = graphState (localComp edge2 0) := by
  rw [graphState_congr localComp_edge2, lcOp_edge2]
  ext x
  have hx : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [vact_apply, sum_qubits2, hx]
  simp only [siteProd_apply, Fin.prod_univ_two, GRAPHBASIS.graphState_top_fin2, expX_closed,
    expZ_closed]
  generalize x 0 = p
  generalize x 1 = q
  have h2 := c4_sq
  fin_cases p <;> fin_cases q <;> simp <;> ring_nf <;> (try simp only [Complex.I_sq, h2]) <;> ring

/-- `e^{−iπ/4 σ_x}` and `e^{iπ/4 σ_z}` are unitary (checked on their closed forms). -/
lemma expX_unitary : expPauli (-(Real.pi / 4)) 1 * (expPauli (-(Real.pi / 4)) 1)ᴴ = 1 := by
  rw [expX_closed]
  have h2 := c4_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conj_c4] <;> ring_nf <;>
      (try simp only [Complex.I_sq, h2]) <;> ring

lemma expZ_unitary : expPauli (Real.pi / 4) 3 * (expPauli (Real.pi / 4) 3)ᴴ = 1 := by
  rw [expZ_closed]
  have h2 := c4_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conj_c4] <;> ring_nf <;>
      (try simp only [Complex.I_sq, h2]) <;> ring

/-- On one edge `U^τ_0` is unitary, so for every bijection `e` there is a unitary with its matrix on
the wires: the hypothesis of `StabilizerMap` can hold. -/
lemma exists_unitary_edge2 {n : ℕ} (e : Fin 2 ≃ Fin n) :
    ∃ U : UOp n, (U : Op n) = relabelOp e (lcOp edge2 0) := by
  have hu : lcOp edge2 0 ∈ unitaryGroup (VQubits (Fin 2)) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, lcOp_edge2, siteProd_conjTranspose,
      siteProd_mul, ← siteProd_one]
    apply siteProd_congr
    intro v
    fin_cases v
    · exact expX_unitary
    · exact expZ_unitary
  exact ⟨⟨relabelOp e (lcOp edge2 0), relabelOp_mem_unitaryGroup e hu⟩, rfl⟩

/-! ## The printed Eq. (42) as an exact equality is false -/

/-- One vertex, no edge. -/
abbrev vertex1 : SimpleGraph (Fin 1) := ⊥

lemma localComp_vertex1 : localComp vertex1 0 = vertex1 := by
  ext b c
  revert b c
  decide

lemma lcOp_vertex1 : lcOp vertex1 0 = siteProd fun _ => expPauli (-(Real.pi / 4)) 1 := by
  have hN : vertex1.neighborFinset 0 = ∅ := by
    ext v
    simp
  rw [lcOp, hN, onSet_empty, mul_one, onSite_eq_siteProd]
  apply siteProd_congr
  intro v
  fin_cases v
  simp

lemma graphState_vertex1 (x : VQubits (Fin 1)) :
    graphState vertex1 x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [graphState_apply, Finset.prod_eq_one fun e he => by simp at he]
  simp

/-- **Issue LOCALCOMP-1.** HDERVB06 Eq. (42) prints `|τ_a(G)⟩ = U^τ_a(G)|G⟩` as an equality. On one
vertex, `N_a = ∅`, `U^τ_a = e^{−iπ/4 σ_x}` and `|G⟩ = |+⟩`, so `U^τ_a|G⟩ = e^{−iπ/4}|+⟩`, which is not
`|+⟩ = |τ_a(G)⟩`: at `|0⟩` it would force `e^{−iπ/4} = 1`, whose imaginary part is `−√2/2 ≠ 0`. -/
lemma printed_eq42_false :
    vact (lcOp vertex1 0) (graphState vertex1) ≠ graphState (localComp vertex1 0) := by
  rw [graphState_congr localComp_vertex1]
  intro h
  have h0 := congrArg (fun ψ : VState (Fin 1) => ψ (fun _ => 0)) h
  simp only at h0
  rw [lcOp_vertex1, vact_apply, sum_qubits_one, Fin.sum_univ_two] at h0
  simp only [graphState_vertex1, siteProd_apply, Fin.prod_univ_one, expX_closed] at h0
  simp at h0
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
  have h1 : (c4 - Complex.I * c4 - 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 0 := by
    linear_combination h0
  have h2 : c4 - Complex.I * c4 - 1 = 0 := (mul_eq_zero.1 h1).resolve_right hs
  have h3 := congrArg Complex.im h2
  norm_num [c4] at h3

end

end QCertBench.LOCALCOMP
