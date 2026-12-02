import QCertBench.COMPACTIFY.Figure
import QCertBench.PAULIYZ.Main

/-!
# COMPACTIFY: the Pauli-measurement rules with the measured vertex kept

Item PAULIYZ's rules (HEB04 Proposition 1, the SM's (S25)–(S27)) remove the measured vertex `j`: the
result lives on `{b // b ≠ j}`. Here they are restated on the same vertex type, with `j` kept as an
isolated vertex (`isolate`, `xStep`, `zStep` of `Model.lean`), so that the seven steps of SM pp. 5–6
all live on the 12 sites of Fig. S1(a):

* `flat_x`: `P^j_{x,e}|G⟩ = c ⊗_v (uXf G j k e)_v |xStep G j k⟩` with `|c| = 1/√2`, where `uXf` is
  PAULIYZ's `U^{(j)}_{x,e}` (the (S27) unitary) on the other vertices and `σ_z^e` at `j` (which turns
  the `|+⟩` of the isolated vertex into `|x, e⟩`);
* `flat_z`: `P^j_{z,e}|G⟩ = (1/√2) ⊗_v (uZf G j e)_v |zStep G j⟩`, with `U^{(j)}_{z,e}` on the other
  vertices and at `j` a matrix sending `|+⟩` to `|z, e⟩`;
* `step_x`, `step_z`: one step of the procedure applied to `c ⊗_v d_v |G⟩`, the projector first
  propagated through `d_j` (the local unitaries of the earlier steps).

The bridge to PAULIYZ is `deleteVertex (xStep G j k) j = xGraph G h` (and `deleteVertex (isolate G j) j =
deleteVertex G j`): deleting the isolated vertex gives PAULIYZ's graphs.
-/

namespace QCertBench.COMPACTIFY

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP QCertBench.PAULIYZ

noncomputable section

universe u

/-! ## Graphs -/

section Graph

variable {V : Type u}

theorem isolate_adj_self (G : SimpleGraph V) (j v : V) : ¬ (isolate G j).Adj j v :=
  fun h => h.2.1 rfl

theorem xStep_adj_self (G : SimpleGraph V) (j k v : V) : ¬ (xStep G j k).Adj j v := by
  intro h
  simp [xStep, localComp, isolate] at h

theorem deleteVertex_isolate [DecidableEq V] (G : SimpleGraph V) (j : V) :
    deleteVertex (isolate G j) j = deleteVertex G j := by
  ext u v
  simp only [deleteVertex, SimpleGraph.comap_adj, isolate]
  exact ⟨fun h => h.1, fun h => ⟨h, u.2, v.2⟩⟩

/-- Deleting `j` after a local complementation at `k ≠ j` of a graph where `j` is isolated is the local
complementation at `k` of the graph with `j` deleted. -/
theorem deleteVertex_localComp_isolate (K : SimpleGraph V) {j k : V} (hk : k ≠ j) :
    deleteVertex (localComp (isolate K j) k) j = localComp (deleteVertex K j) ⟨k, hk⟩ := by
  ext u v
  have hu := u.2
  have hv := v.2
  simp only [deleteVertex, SimpleGraph.comap_adj, localComp, isolate, ne_eq, hk, hu, hv,
    not_false_eq_true, and_true, Subtype.ext_iff]

theorem deleteVertex_xStep [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {j k : V}
    (h : G.Adj j k) : deleteVertex (xStep G j k) j = xGraph G h :=
  deleteVertex_localComp_isolate _ (G.ne_of_adj h).symm

end Graph

/-! ## One-qubit facts -/

lemma zPow_zero' : zPow 0 = 1 := by
  simp [zPow]

lemma zPow_one : zPow 1 = pauliZMat := by
  simp [zPow]

lemma act_zPow_xKet_zero (e : Fin 2) : act (op1 (zPow e)) (xKet 0) = xKet e := by
  fin_cases e <;>
    refine QCertBench.OPENGRAPH.state1_ext ?_ ?_ <;>
    simp [op1_apply_state, zPow, xKet, pauliZMat, PAULIYZ.sgn]

/-- A matrix sending `|+⟩` to `|z, e⟩`: the vertex of a `σ_z` step. -/
def zMk (e : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i _ => if i = e then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

lemma sqrt2_inv_mul_self : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma act_zMk_xKet_zero (e : Fin 2) : act (op1 (zMk e)) (xKet 0) = zKet e := by
  have h := sqrt2_inv_mul_self
  fin_cases e <;>
    refine QCertBench.OPENGRAPH.state1_ext ?_ ?_ <;>
    simp [op1_apply_state, zMk, xKet, zKet, ket_apply, PAULIYZ.sgn, h] <;> norm_num

/-! ## The rules on a fixed vertex type -/

section Rules

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **The factors of a `σ_x` step**: `σ_z^e` at the measured vertex `j`, and item PAULIYZ's
`U^{(j)}_{x,e}` ((S27)) elsewhere: `√(±iY)` at the special neighbour `k`, `σ_z` on
`N_j ∖ (N_k ∪ {k})` for `e = +` and on `N_k ∖ (N_j ∪ {j})` for `e = −`. -/
def uXf (G : SimpleGraph V) [DecidableRel G.Adj] (j k : V) (e : Fin 2) (v : V) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if v = j then zPow e
  else if v = k then qY e
  else if (e = 0 ∧ G.Adj j v ∧ ¬ G.Adj k v) ∨ (e = 1 ∧ G.Adj k v ∧ ¬ G.Adj j v) then pauliZMat
  else 1

/-- **The factors of a `σ_z` step**: `zMk e` at `j`, item PAULIYZ's `U^{(j)}_{z,e}` elsewhere. -/
def uZf (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) (e : Fin 2) (v : V) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if v = j then zMk e else if e = 1 ∧ G.Adj j v then pauliZMat else 1

theorem uX_eq_siteProd (G : SimpleGraph V) [DecidableRel G.Adj] {j k : V} (h : G.Adj j k)
    (e : Fin 2) : uX G h e = siteProd fun b : {b // b ≠ j} => uXf G j k e b.1 := by
  have hk : k ≠ j := (G.ne_of_adj h).symm
  rw [uX, onSite_eq_siteProd, onSet, siteProd_mul]
  refine siteProd_congr fun b => ?_
  by_cases hb : b = keptVertex G h
  · subst hb
    fin_cases e <;> simp [uXf, keptVertex, hk, qY]
  · have hb' : b.1 ≠ k := fun h' => hb (Subtype.ext h')
    rw [Function.update_of_ne hb, Matrix.one_mul]
    fin_cases e <;> simp [uXf, b.2, hb', pauliMat]

theorem uZ_eq_siteProd (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) (e : Fin 2) :
    uZ G j e = siteProd fun b : {b // b ≠ j} => uZf G j e b.1 := by
  rw [show (fun b : {b // b ≠ j} => uZf G j e b.1) =
      fun b => if e = 1 ∧ G.Adj j b.1 then pauliZMat else 1 from funext fun b => by simp [uZf, b.2]]
  fin_cases e
  · simp [uZ, siteProd_one]
  · simp [uZ, onSet, nbhdDel, pauliMat]

/-- **The `σ_x` rule with the measured vertex kept** (HEB04 Proposition 1, item PAULIYZ's `xRule`). -/
theorem flat_x (G : SimpleGraph V) [DecidableRel G.Adj] {j k : V} (h : G.Adj j k) (e : Fin 2) :
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      vact (onSite j (pauliProj 1 e)) (graphState G) =
        c • vact (siteProd (uXf G j k e)) (graphState (xStep G j k)) := by
  obtain ⟨c, hc, hr⟩ := xRule_apply G h e
  refine ⟨c, hc, ?_⟩
  have hiso : graphState (xStep G j k) = withVertex j (xKet 0) (graphState (xGraph G h)) := by
    rw [graphState_isolated (xStep G j k) j (xStep_adj_self G j k),
      graphState_congr' (deleteVertex_xStep G h)]
  rw [hiso, siteProd_withVertex, ← uX_eq_siteProd G h e,
    show uXf G j k e j = zPow e by simp [uXf], act_zPow_xKet_zero]
  exact hr

/-- **The `σ_z` rule with the measured vertex kept** (item PAULIYZ's `zRule`). -/
theorem flat_z (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) (e : Fin 2) :
    vact (onSite j (pauliProj 3 e)) (graphState G) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • vact (siteProd (uZf G j e)) (graphState (zStep G j)) := by
  have hiso : graphState (zStep G j) = withVertex j (xKet 0) (graphState (deleteVertex G j)) := by
    rw [graphState_congr' (show zStep G j = isolate G j from rfl),
      graphState_isolated (isolate G j) j (isolate_adj_self G j),
      graphState_congr' (deleteVertex_isolate G j)]
  rw [hiso, siteProd_withVertex, ← uZ_eq_siteProd G j e,
    show uZf G j e j = zMk e by simp [uZf], act_zMk_xKet_zero]
  exact zRule_apply G j e

/-! ## Steps on a state with local unitaries -/

/-- A projector at `j` passes a site product `⊗_v d_v` when `P d_j = d_j P'`. -/
lemma onSite_mul_siteProd (j : V) {P P' : Matrix (Fin 2) (Fin 2) ℂ} (d : V → Matrix (Fin 2) (Fin 2) ℂ)
    (h : P * d j = d j * P') : onSite j P * siteProd d = siteProd d * onSite j P' := by
  rw [onSite_eq_siteProd, onSite_eq_siteProd, siteProd_mul, siteProd_mul]
  refine siteProd_congr fun v => ?_
  by_cases hv : v = j
  · subst hv
    simp [h]
  · simp [Function.update_of_ne hv]

/-- **A `σ_x` step** on `c ⊗_v d_v |G⟩`: the projector `P_{x,m}` at `j` propagated through `d_j` to
`P_{x,e}`, then `flat_x`. -/
theorem step_x {G : SimpleGraph V} [DecidableRel G.Adj] {j k : V} (h : G.Adj j k)
    (d : V → Matrix (Fin 2) (Fin 2) ℂ) {m e : Fin 2} (hp : pauliProj 1 m * d j = d j * pauliProj 1 e)
    (c : ℂ) :
    ∃ c' : ℂ, ‖c'‖ = ‖c‖ * (Real.sqrt 2)⁻¹ ∧
      vact (onSite j (pauliProj 1 m)) (c • vact (siteProd d) (graphState G)) =
        c' • vact (siteProd fun v => d v * uXf G j k e v) (graphState (xStep G j k)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := flat_x G h e
  refine ⟨c * c₁, by rw [norm_mul, hc₁], ?_⟩
  rw [map_smul, ← vact_mul_apply, onSite_mul_siteProd j d hp, vact_mul_apply, h₁, map_smul,
    ← vact_mul_apply, siteProd_mul, smul_smul]

/-- **A `σ_z` step** on `c ⊗_v d_v |G⟩`: the projector `P_{x,m}` at `j` propagated through `d_j` to
`P_{z,e}`, then `flat_z`. -/
theorem step_z {G : SimpleGraph V} [DecidableRel G.Adj] (j : V)
    (d : V → Matrix (Fin 2) (Fin 2) ℂ) {m e : Fin 2} (hp : pauliProj 1 m * d j = d j * pauliProj 3 e)
    (c : ℂ) :
    vact (onSite j (pauliProj 1 m)) (c • vact (siteProd d) (graphState G)) =
      (c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        vact (siteProd fun v => d v * uZf G j e v) (graphState (zStep G j)) := by
  rw [map_smul, ← vact_mul_apply, onSite_mul_siteProd j d hp, vact_mul_apply, flat_z, map_smul,
    ← vact_mul_apply, siteProd_mul, smul_smul]

end Rules

end

end QCertBench.COMPACTIFY
