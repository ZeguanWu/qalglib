import QCertBench.PAULIYZ.Statement
import QCertBench.CIRCUIT.Basic

/-!
# PAULIYZ: sanity checks of the definitions and the hypotheses

* The kets are the eigenvectors the sources name: `σ_j |j,±⟩ = ±|j,±⟩`, unit norm, and
  `P_{j,±} = (1 ± σ_j)/2` maps `|j,±⟩` to itself and `|j,∓⟩` to `0`, so it is the projector onto
  `|j,±⟩` (HDERVB06 Eq. (7)); the two projectors sum to `1`.
* The hypotheses can hold: every claim quantifies over all finite graphs and vertices; the `σ_x`
  rule's only hypothesis `b_0 ∈ N_a` holds for the edge on two vertices, and the isolated-vertex
  hypothesis for the graph on one vertex. The claims elaborate on these concrete graphs.
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP

noncomputable section

/-- The coordinates `(⟨0|φ⟩, ⟨1|φ⟩)` of a one-qubit state. -/
def coords (φ : State 1) : Fin 2 → ℂ := fun i => φ (fun _ => i)

theorem sgn_sq (s : Fin 2) : sgn s * sgn s = 1 := by
  fin_cases s <;> simp [sgn]

theorem sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem coords_zKet (s : Fin 2) : coords (zKet s) = fun i => if i = s then 1 else 0 := by
  funext i
  simp only [coords, zKet, ket_apply]
  by_cases h : i = s
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h (congrFun h' 0)

theorem coords_xKet (s : Fin 2) :
    coords (xKet s) = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn s] := by
  funext i
  fin_cases i <;> simp [coords, xKet]

theorem coords_yKet (s : Fin 2) :
    coords (yKet s) =
      ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * sgn s)] := by
  funext i
  fin_cases i <;> simp [coords, yKet]

/-- `σ_z |z,±⟩ = ±|z,±⟩`. -/
theorem pauliZ_zKet (s : Fin 2) :
    pauliMat 3 *ᵥ coords (zKet s) = sgn s • coords (zKet s) := by
  rw [coords_zKet]
  funext i
  fin_cases s <;> fin_cases i <;>
    simp [pauliMat, pauliZMat, sgn, Matrix.mulVec, dotProduct]

/-- `σ_x |x,±⟩ = ±|x,±⟩`. -/
theorem pauliX_xKet (s : Fin 2) :
    pauliMat 1 *ᵥ coords (xKet s) = sgn s • coords (xKet s) := by
  rw [coords_xKet]
  funext i
  fin_cases s <;> fin_cases i <;>
    simp [pauliMat, pauliXMat, sgn, Matrix.mulVec, dotProduct]

/-- `σ_y |y,±⟩ = ±|y,±⟩`. -/
theorem pauliY_yKet (s : Fin 2) :
    pauliMat 2 *ᵥ coords (yKet s) = sgn s • coords (yKet s) := by
  rw [coords_yKet]
  funext i
  fin_cases s <;> fin_cases i <;>
    simp [pauliMat, pauliYMat, sgn, Matrix.mulVec, dotProduct] <;> ring_nf <;>
    simp [Complex.I_sq]

/-- The kets have norm `1`. -/
theorem norm_kets (s : Fin 2) : ‖zKet s‖ = 1 ∧ ‖xKet s‖ = 1 ∧ ‖yKet s‖ = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  refine ⟨by simp [zKet, ket], ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have : ∀ x : Qubits 1, ‖(xKet s) x‖ ^ 2 = 1 / 2 := by
      intro x
      have hs : ‖sgn s‖ = 1 := by fin_cases s <;> simp [sgn]
      simp only [xKet, PiLp.toLp_apply]
      split_ifs <;> simp [hs, Real.sq_sqrt h2]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have : ∀ x : Qubits 1, ‖(yKet s) x‖ ^ 2 = 1 / 2 := by
      intro x
      have hs : ‖sgn s‖ = 1 := by fin_cases s <;> simp [sgn]
      simp only [yKet, PiLp.toLp_apply]
      split_ifs <;> simp [hs, Real.sq_sqrt h2]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num

/-- `P_{j,+} + P_{j,−} = 1`. -/
theorem pauliProj_add (j : Fin 4) : pauliProj j 0 + pauliProj j 1 = 1 := by
  simp only [pauliProj, sgn]
  ext i k
  fin_cases i <;> fin_cases k <;> simp <;> ring

/-- `P_{z,±}` is the projector onto `|z,±⟩`: it fixes `|z,±⟩` and kills `|z,∓⟩`. -/
theorem pauliProj_zKet (s t : Fin 2) :
    pauliProj 3 s *ᵥ coords (zKet t) = if s = t then coords (zKet t) else 0 := by
  rw [coords_zKet]
  funext i
  fin_cases s <;> fin_cases t <;> fin_cases i <;>
    simp [pauliProj, pauliMat, pauliZMat, sgn, Matrix.mulVec, dotProduct] <;>
    norm_num

/-- `P_{x,±}` fixes `|x,±⟩` and kills `|x,∓⟩`. -/
theorem pauliProj_xKet (s t : Fin 2) :
    pauliProj 1 s *ᵥ coords (xKet t) = if s = t then coords (xKet t) else 0 := by
  rw [coords_xKet]
  funext i
  fin_cases s <;> fin_cases t <;> fin_cases i <;>
    simp [pauliProj, pauliMat, pauliXMat, sgn, Matrix.mulVec, dotProduct] <;>
    ring

/-- `P_{y,±}` fixes `|y,±⟩` and kills `|y,∓⟩`. -/
theorem pauliProj_yKet (s t : Fin 2) :
    pauliProj 2 s *ᵥ coords (yKet t) = if s = t then coords (yKet t) else 0 := by
  rw [coords_yKet]
  funext i
  fin_cases s <;> fin_cases t <;> fin_cases i <;>
    simp [pauliProj, pauliMat, pauliYMat, sgn, Matrix.mulVec, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ## The hypotheses hold on concrete graphs -/

/-- The edge on two vertices: `b_0 = 1 ∈ N_0`. -/
theorem edge_adj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by
  simp

/-- The graph on one vertex: `0` is isolated. -/
theorem single_isolated : ∀ b, ¬ (⊥ : SimpleGraph (Fin 1)).Adj 0 b := by
  simp

/-- The `σ_x` rule's conclusion elaborates on the edge (with `b_0 = 1`). -/
example (h : XRule.{0}) (s : Fin 2) :
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      pauliMeas (0 : Fin 2) 1 s (graphState (⊤ : SimpleGraph (Fin 2))) =
        c • withVertex 0 (xKet s) (vact (uX ⊤ edge_adj s) (graphState (xGraph ⊤ edge_adj))) :=
  (h (Fin 2) ⊤ 0 1 edge_adj s).1

/-- The isolated-vertex claim elaborates on the graph on one vertex. -/
example (h : XIsolated.{0}) :
    graphState (⊥ : SimpleGraph (Fin 1)) =
      withVertex 0 (xKet 0) (graphState (deleteVertex (⊥ : SimpleGraph (Fin 1)) 0)) :=
  (h (Fin 1) ⊥ 0 single_isolated).2.2

/-- The `σ_z` and `σ_y` rules elaborate on the edge. -/
example (hz : ZRule.{0}) (hy : YRule.{0}) (s : Fin 2) :
    pauliMeas (0 : Fin 2) 3 s (graphState (⊤ : SimpleGraph (Fin 2))) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • withVertex 0 (zKet s)
          (vact (uZ ⊤ 0 s) (graphState (deleteVertex (⊤ : SimpleGraph (Fin 2)) 0))) ∧
      ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
        pauliMeas (0 : Fin 2) 2 s (graphState (⊤ : SimpleGraph (Fin 2))) =
          c • withVertex 0 (yKet s)
            (vact (uY ⊤ 0 s) (graphState (deleteVertex (localComp (⊤ : SimpleGraph (Fin 2)) 0) 0))) :=
  ⟨hz (Fin 2) ⊤ 0 s, hy (Fin 2) ⊤ 0 s⟩

end

end QCertBench.PAULIYZ
