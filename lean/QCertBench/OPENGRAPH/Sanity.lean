import QCertBench.OPENGRAPH.Statement

/-!
# OPENGRAPH: sanity checks

The hypotheses of the claims in `QCertBench.OPENGRAPH.Statement` can hold, the definitions compute
what the sources say on small examples, and the usage patterns of the later items (`flow`,
`gflow`, `patternsem`) typecheck. Checks asked for in the brief:

* the one-edge open graph with one input (DK06's example: nodes `{1, 2}`, inputs and outputs `{1}`,
  `E_G = E_12`), as an open graph and as the underlying open graph of DK06's pattern
  `X_1^{s_2} M_2^0 E_12 N_2^0`;
* `Odd` on the path with three vertices;
* the three plane bases at `α = 0`.
-/

namespace QCertBench.OPENGRAPH.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI QCertBench.VREG
  QCertBench.GRAPHSTATE QCertBench.PATTERN QCertBench.OPENGRAPH

noncomputable section

/-! ## The one-edge open graph with one input -/

/-- DK06's open graph: vertices `0, 1` (DK06's qubits `1, 2`), the edge `{0, 1}`, inputs and
outputs `{0}`. -/
def oneEdge : OpenGraph (Fin 2) :=
  ⟨⊤, {0}, {0}⟩

instance : DecidableRel oneEdge.G.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

example : oneEdge.G.Adj 0 1 := by
  simp [oneEdge]

/-- The hypothesis `i ∉ I` of `StabilizerEq1` holds for the non-input `1`. -/
example : (1 : Fin 2) ∉ oneEdge.I := by
  decide

/-- `E_G N_{I^c}` of the one-edge open graph maps a one-qubit input state to a two-qubit state. -/
example (ψ : VState {a // a ∈ oneEdge.I}) : VState (Fin 2) :=
  entPrep oneEdge ψ

/-- The open graph has exactly one edge. -/
example : oneEdge.G.edgeFinset.card = 1 := by
  decide

/-- DK06's pattern `X_1^{s_2} M_2^0 E_12 N_2^0` (§II, p. 2), with `V = {1, 2}` and `I = O = {1}`,
in the printed order (last command first). -/
def dk06 : Pattern ℕ :=
  Pattern.ofPrinted {1, 2} {1} {1}
    [Cmd.X 1 (Signal.out 2), Cmd.M 2 Plane.XY 0 Signal.zero Signal.zero, Cmd.E 1 2 (by decide),
      Cmd.N 2]

/-- It is a pattern on its computation space. -/
example : dk06.OnSpace := by
  decide

/-- Its underlying open graph has the edge `{1, 2}` (DK06: "the graph `G` with nodes `{1, 2}` …
and `E_G = E_12`") … -/
example : (underlying dk06).G.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
  decide

/-- … and inputs and outputs `{1}`. -/
example : (⟨1, by decide⟩ : {x // x ∈ dk06.V}) ∈ (underlying dk06).I ∧
    (⟨1, by decide⟩ : {x // x ∈ dk06.V}) ∈ (underlying dk06).O ∧
    (⟨2, by decide⟩ : {x // x ∈ dk06.V}) ∉ (underlying dk06).I := by
  decide

/-! ## `Odd` on the path `0 – 1 – 2` -/

/-- The path with three vertices `0 – 1 – 2`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by omega⟩

instance : DecidableRel path3.Adj := fun a b =>
  inferInstanceAs (Decidable (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

/-- `Odd({0}) = N(0) = {1}`. -/
example : oddNbhd path3 {0} = {1} := by
  decide

/-- `Odd({1}) = N(1) = {0, 2}`. -/
example : oddNbhd path3 {1} = {0, 2} := by
  decide

/-- `Odd({0, 2}) = ∅`: the middle vertex has two neighbours in `{0, 2}`, so `Odd(K)` is not the
neighbourhood of `K`. -/
example : oddNbhd path3 {0, 2} = ∅ := by
  decide

/-- `Odd(V) = {0, 2}`: the end vertices have one neighbour, the middle vertex two. -/
example : oddNbhd path3 Finset.univ = {0, 2} := by
  decide

/-! ## The three plane bases at `α = 0` -/

/-- `(X, Z)` at `α = 0`: `|+_{0,0}⟩ = |0⟩` and `|−_{0,0}⟩ = -|1⟩`, the `Z` basis. -/
example : ketPlane Plane.XZ 0 0 = ket ![0] ∧ ketPlane Plane.XZ 0 1 = -ket ![1] := by
  simp [ketPlane, ketTP]

/-- `(Y, Z)` at `α = 0`: `|+_{0,π/2}⟩ = |0⟩` and `|−_{0,π/2}⟩ = -i|1⟩`, the `Z` basis again. -/
example : ketPlane Plane.YZ 0 0 = ket ![0] ∧ ketPlane Plane.YZ 0 1 = -(Complex.I • ket ![1]) := by
  simp [ketPlane, ketTP]

lemma sqrt_two_div_two : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linarith

/-- `(X, Y)` at `α = 0`: `|±_{π/2,0}⟩ = (|0⟩ ± |1⟩)/√2`, the `X` basis. -/
example : ketPlane Plane.XY 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1]) ∧
    ketPlane Plane.XY 0 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] - ket ![1]) := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hc : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [sqrt_two_div_two, Complex.ofReal_inv]
  simp only [ketPlane, ketTP, h4, Real.cos_pi_div_four, Real.sin_pi_div_four, hc]
  simp [smul_add, smul_sub]

/-! ## Usage patterns of the later items -/

section Usage

variable {V : Type} [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]

/-- Measuring a vertex `i` of `E_G N_{I^c} ψ` in the plane `λ(i)` at the angle `α` with outcome `b`
(blocks `flow`, `gflow`, `patternsem`): split `i` off with block `vreg`'s `vertexSplit` and apply
the bra `⟨b_{λ(i),α}|` with `braR`; the rest is a state of the other vertices. -/
example (lam : PlaneAssignment V) (i : V) (α : ℝ) (b : Fin 2) (ψ : VState {a // a ∈ og.I}) :
    VState {a // a ≠ i} :=
  braR (ketPlane (lam i) α b) ((relabel (vertexSplit i)).symm (entPrep og ψ))

/-- A correcting set `K` and its odd neighbourhood, as `gflow` uses them. -/
example (K : Finset V) : Finset V :=
  oddNbhd og.G K \ og.I

/-- The pattern `rest · E_G N_{I^c}` (blocks `flow`, `gflow`), with `rest` a list of measurements
and corrections, and its underlying open graph. -/
example (rest : List (Cmd V)) : OpenGraph {a // a ∈ (og.toPattern rest).V} :=
  underlying (og.toPattern rest)

/-- With no further commands, `rest = []` has no entangling command (the hypothesis of
`OpenGraphPatterns`). -/
example : edgesIn ([] : List (Cmd V)) = ∅ := by
  rfl

/-- An open graph without inputs (the hypothesis `og.I = ∅` of `EntanglingMap`). -/
example : (⟨⊥, ∅, Finset.univ⟩ : OpenGraph (Fin 2)).I = ∅ := by
  rfl

end Usage

end

end QCertBench.OPENGRAPH.Sanity
