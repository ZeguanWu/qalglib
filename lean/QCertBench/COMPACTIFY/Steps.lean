import QCertBench.COMPACTIFY.Prop

/-!
# COMPACTIFY: the seven steps of SM pp. 5–6

The first-round projector `P_{round 1}` of Fig. S1(a) is the product of the seven `σ_x` projectors at
`j₁, …, j₇` (`measProj_round1`), applied in the SM's order. Each step is `step_x` or `step_z`
(`Rules.lean`) on the graph of the previous step (the drawn panels of Fig. S2, `Figure.lean`), with
the projector first propagated through the factors of the earlier steps (`Prop.lean`):

* steps 1, 2: `σ_x` at `j₁`, `j₂` (nothing acts there yet);
* steps 3, 4: `P_{x,m₃}` meets `√(m₁ iY)` at `j₃ = k₁` and becomes `P_{z,−m₁m₃}` (MBS-12), likewise at `j₄`;
* steps 5, 6, 7: `P_{x,m}` meets the `σ_z` of `U^{(j₁)}_{x,−}`, `U^{(j₂)}_{x,−}` and becomes `P_{x,m₁m₅}`,
  `P_{x,m₂m₆}`, `P_{x,m₁m₂m₇}`.

The result (`steps`): `P_{round 1}|G_SLCS⟩ = c ⊗_v (dAll s)_v |G_CCS on 12 sites⟩` with `|c| = (1/√2)^7`,
where `dAll s v = u₁ s v ⋯ u₇ s v` is the product of the factors of the seven steps.
-/

namespace QCertBench.COMPACTIFY

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP QCertBench.GADGETTHM QCertBench.PAULIYZ QCertBench.ZZPATTERN QCertBench.CLUSTER

noncomputable section

set_option maxRecDepth 100000

/-! ## Evaluating the factors -/

section Eval

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {j k v : V} (e : Fin 2)

lemma uXf_j : uXf G j k e j = zPow e := by
  simp [uXf]

lemma uXf_k (h : k ≠ j) : uXf G j k e k = qY e := by
  simp [uXf, h]

lemma uXf_plus (hj : v ≠ j) (hk : v ≠ k) (h1 : G.Adj j v) (h2 : ¬ G.Adj k v) :
    uXf G j k e v = zPow (1 + e) := by
  rw [uXf, ite_eq_right hj, ite_eq_right hk]
  fin_cases e <;> simp [h1, h2, zPow]

lemma uXf_minus (hj : v ≠ j) (hk : v ≠ k) (h1 : ¬ G.Adj j v) (h2 : G.Adj k v) :
    uXf G j k e v = zPow e := by
  rw [uXf, ite_eq_right hj, ite_eq_right hk]
  fin_cases e <;> simp [h1, h2, zPow]

lemma uXf_far (hj : v ≠ j) (hk : v ≠ k) (h1 : ¬ G.Adj j v) (h2 : ¬ G.Adj k v) :
    uXf G j k e v = 1 := by
  rw [uXf, ite_eq_right hj, ite_eq_right hk]
  simp [h1, h2]

lemma uZf_j : uZf G j e j = zMk e := by
  simp [uZf]

lemma uZf_nbr (hj : v ≠ j) (h : G.Adj j v) : uZf G j e v = zPow e := by
  rw [uZf, ite_eq_right hj]
  fin_cases e <;> simp [h, zPow]

lemma uZf_far (hj : v ≠ j) (h : ¬ G.Adj j v) : uZf G j e v = 1 := by
  rw [uZf, ite_eq_right hj]
  simp [h]

end Eval

/-! ## The factors of the seven steps -/

/-- Step 1: `U^{(j₁)}_{x,m₁}` on `G_SLCS` (special neighbour `k₁ = (3,1)`), `σ_z^{m₁}` at `j₁`. -/
abbrev u₁ (s : sites₂ → Fin 2) : sites₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  uXf fig0 (q2 2 1) (q2 3 1) (s (q2 2 1))

/-- Step 2: `U^{(j₂)}_{x,m₂}` on (1d) (special neighbour `k₂ = (3,3)`). -/
abbrev u₂ (s : sites₂ → Fin 2) : sites₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  uXf fig1 (q2 2 3) (q2 3 3) (s (q2 2 3))

/-- Step 3: `U^{(j₃)}_{z,−m₁m₃}` on (2d). -/
abbrev u₃ (s : sites₂ → Fin 2) : sites₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  uZf fig2 (q2 3 1) (eff₃ s)

/-- Step 4: `U^{(j₄)}_{z,−m₂m₄}` on (3). -/
abbrev u₄ (s : sites₂ → Fin 2) : sites₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  uZf fig3 (q2 3 3) (eff₄ s)

/-- Step 5: `U^{(j₅)}_{x,m₁m₅}` on (4) (special neighbour `k₅ = (5,1)`). -/
abbrev u₅ (s : sites₂ → Fin 2) : sites₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  uXf fig4 (q2 4 1) (q2 5 1) (eff₅ s)

/-- Step 6: `U^{(j₆)}_{x,m₂m₆}` on (5d) (special neighbour `k₆ = (5,3)`). -/
abbrev u₆ (s : sites₂ → Fin 2) : sites₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  uXf fig5 (q2 4 3) (q2 5 3) (eff₆ s)

/-- Step 7: `U^{(j₇)}_{x,m₁m₂m₇}` on (6d) (special neighbour `k₇ = (2,2)`). -/
abbrev u₇ (s : sites₂ → Fin 2) : sites₂ → Matrix (Fin 2) (Fin 2) ℂ :=
  uXf fig6 (q2 3 2) (q2 2 2) (eff₇ s)

/-- The factors left by all seven steps, `U^{(j₁)} ⋯ U^{(j₇)}`. -/
def dAll (s : sites₂ → Fin 2) (v : sites₂) : Matrix (Fin 2) (Fin 2) ℂ :=
  u₁ s v * u₂ s v * u₃ s v * u₄ s v * u₅ s v * u₆ s v * u₇ s v

/-- Evaluate the factors of the steps at a printed site. -/
macro "uev" : tactic =>
  `(tactic| simp (disch := decide) only [u₁, u₂, u₃, u₄, u₅, u₆, u₇, uXf_j, uXf_k, uXf_plus,
    uXf_minus, uXf_far, uZf_j, uZf_nbr, uZf_far, Matrix.mul_one, Matrix.one_mul])

/-! ## The graph steps on the drawn panels -/

lemma xStep01 : xStep fig0 (q2 2 1) (q2 3 1) = fig1 := by
  rw [← G₀_eq]; exact G₁_eq

lemma xStep12 : xStep fig1 (q2 2 3) (q2 3 3) = fig2 := by
  rw [← G₁_eq]; exact G₂_eq

lemma zStep23 : zStep fig2 (q2 3 1) = fig3 := by
  rw [← G₂_eq]; exact G₃_eq

lemma zStep34 : zStep fig3 (q2 3 3) = fig4 := by
  rw [← G₃_eq]; exact G₄_eq

lemma xStep45 : xStep fig4 (q2 4 1) (q2 5 1) = fig5 := by
  rw [← G₄_eq]; exact G₅_eq

lemma xStep56 : xStep fig5 (q2 4 3) (q2 5 3) = fig6 := by
  rw [← G₅_eq]; exact G₆_eq

lemma xStep67 : xStep fig6 (q2 3 2) (q2 2 2) = ccsLift := by
  rw [← G₆_eq]; exact G₇_eq

/-! ## The first-round projector, one site at a time -/

lemma blochProj_xDir (t : Fin 2) : blochProj xDir t = pauliProj 1 t := by
  fin_cases t <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [blochProj, blochOp, xDir, pauliProj, pauliMat, pauliXMat, pauliYMat, pauliZMat, PAULIYZ.sgn]

/-- `P_{round 1} = P^{j₇} P^{j₆} P^{j₅} P^{j₄} P^{j₃} P^{j₂} P^{j₁}` (all `σ_x`; `j₁` applied first). -/
lemma measProj_round1 (s : sites₂ → Fin 2) :
    measProj round1₂ (fun _ => xDir) s =
      onSite (q2 3 2) (pauliProj 1 (s (q2 3 2))) * (onSite (q2 4 3) (pauliProj 1 (s (q2 4 3))) *
        (onSite (q2 4 1) (pauliProj 1 (s (q2 4 1))) * (onSite (q2 3 3) (pauliProj 1 (s (q2 3 3))) *
          (onSite (q2 3 1) (pauliProj 1 (s (q2 3 1))) * (onSite (q2 2 3) (pauliProj 1 (s (q2 2 3))) *
            onSite (q2 2 1) (pauliProj 1 (s (q2 2 1)))))))) := by
  have hl : [q2 3 2, q2 4 3, q2 4 1, q2 3 3, q2 3 1, q2 2 3, q2 2 1].Nodup := by decide
  have h := list_prod_onSite (fun a => pauliProj 1 (s a)) _ hl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one] at h
  rw [h, GADGETTHM.measProj]
  have hm : ∀ b : sites₂, b ∈ round1₂ ↔ b ∈ [q2 3 2, q2 4 3, q2 4 1, q2 3 3, q2 3 1, q2 2 3, q2 2 1] := by
    decide
  refine siteProd_congr fun b => ?_
  by_cases hb : b ∈ round1₂
  · rw [ite_eq_left hb, ite_eq_left ((hm b).1 hb), blochProj_xDir]
  · rw [ite_eq_right hb, ite_eq_right (fun h' => hb ((hm b).2 h'))]

/-! ## The seven steps -/

lemma norm_sqrt2_inv : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ = (Real.sqrt 2)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- **The seven steps** (SM pp. 5–6): `P_{round 1}|G_SLCS⟩ = c ⊗_v (dAll s)_v |G_CCS⟩` (on the 12 sites),
`|c| = (1/√2)^7`. -/
theorem steps (s : sites₂ → Fin 2) :
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ^ 7 ∧
      vact (measProj round1₂ (fun _ => xDir) s) (clusterState sites₂) =
        c • vact (siteProd (dAll s)) (graphState ccsLift) := by
  rw [measProj_round1 s, clusterState, graphState_congr' G₀_eq]
  simp only [vact_mul_apply]
  -- Step 1: `σ_x` at `j₁ = (2,1)`, special neighbour `(3,1)`.
  obtain ⟨c₁, hc₁, e₁⟩ : ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      vact (onSite (q2 2 1) (pauliProj 1 (s (q2 2 1)))) (graphState fig0) =
        c • vact (siteProd (u₁ s)) (graphState fig1) := by
    obtain ⟨c, hc, h⟩ := flat_x fig0 (j := q2 2 1) (k := q2 3 1) (by decide) (s (q2 2 1))
    exact ⟨c, hc, by rw [h, graphState_congr' xStep01]⟩
  -- Step 2: `σ_x` at `j₂ = (2,3)`, special neighbour `(3,3)`; nothing acts at `j₂` yet.
  obtain ⟨c₂, hc₂, e₂⟩ : ∃ c : ℂ, ‖c‖ = ‖c₁‖ * (Real.sqrt 2)⁻¹ ∧
      vact (onSite (q2 2 3) (pauliProj 1 (s (q2 2 3)))) (c₁ • vact (siteProd (u₁ s)) (graphState fig1)) =
        c • vact (siteProd fun v => u₁ s v * u₂ s v) (graphState fig2) := by
    have hp : pauliProj 1 (s (q2 2 3)) * u₁ s (q2 2 3) = u₁ s (q2 2 3) * pauliProj 1 (s (q2 2 3)) := by
      uev
    obtain ⟨c, hc, h⟩ := step_x (G := fig1) (j := q2 2 3) (k := q2 3 3) (by decide) (u₁ s) hp c₁
    exact ⟨c, hc, by rw [h, graphState_congr' xStep12]⟩
  -- Step 3: `P_{x,m₃}` at `j₃ = k₁` through `√(m₁ iY)`: `σ_z` with outcome `−m₁m₃`.
  obtain ⟨c₃, hc₃, e₃⟩ : ∃ c : ℂ, ‖c‖ = ‖c₂‖ * (Real.sqrt 2)⁻¹ ∧
      vact (onSite (q2 3 1) (pauliProj 1 (s (q2 3 1))))
          (c₂ • vact (siteProd fun v => u₁ s v * u₂ s v) (graphState fig2)) =
        c • vact (siteProd fun v => u₁ s v * u₂ s v * u₃ s v) (graphState fig3) := by
    have hp : pauliProj 1 (s (q2 3 1)) * (u₁ s (q2 3 1) * u₂ s (q2 3 1)) =
        (u₁ s (q2 3 1) * u₂ s (q2 3 1)) * pauliProj 3 (eff₃ s) := by
      uev
      exact px_mul_qY _ _
    refine ⟨c₂ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, by rw [norm_mul, norm_sqrt2_inv], ?_⟩
    rw [step_z (G := fig2) (q2 3 1) (fun v => u₁ s v * u₂ s v) hp c₂, graphState_congr' zStep23]
  -- Step 4: `P_{x,m₄}` at `j₄ = k₂` through `√(m₂ iY)`: `σ_z` with outcome `−m₂m₄`.
  obtain ⟨c₄, hc₄, e₄⟩ : ∃ c : ℂ, ‖c‖ = ‖c₃‖ * (Real.sqrt 2)⁻¹ ∧
      vact (onSite (q2 3 3) (pauliProj 1 (s (q2 3 3))))
          (c₃ • vact (siteProd fun v => u₁ s v * u₂ s v * u₃ s v) (graphState fig3)) =
        c • vact (siteProd fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v) (graphState fig4) := by
    have hp : pauliProj 1 (s (q2 3 3)) * (u₁ s (q2 3 3) * u₂ s (q2 3 3) * u₃ s (q2 3 3)) =
        (u₁ s (q2 3 3) * u₂ s (q2 3 3) * u₃ s (q2 3 3)) * pauliProj 3 (eff₄ s) := by
      uev
      exact px_mul_qY _ _
    refine ⟨c₃ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, by rw [norm_mul, norm_sqrt2_inv], ?_⟩
    rw [step_z (G := fig3) (q2 3 3) (fun v => u₁ s v * u₂ s v * u₃ s v) hp c₃,
      graphState_congr' zStep34]
  -- Step 5: `P_{x,m₅}` at `j₅` through `σ_z^{m₁}`: outcome `m₁m₅`; special neighbour `(5,1)`.
  obtain ⟨c₅, hc₅, e₅⟩ : ∃ c : ℂ, ‖c‖ = ‖c₄‖ * (Real.sqrt 2)⁻¹ ∧
      vact (onSite (q2 4 1) (pauliProj 1 (s (q2 4 1))))
          (c₄ • vact (siteProd fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v) (graphState fig4)) =
        c • vact (siteProd fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v * u₅ s v) (graphState fig5) := by
    have hp : pauliProj 1 (s (q2 4 1)) *
          (u₁ s (q2 4 1) * u₂ s (q2 4 1) * u₃ s (q2 4 1) * u₄ s (q2 4 1)) =
        (u₁ s (q2 4 1) * u₂ s (q2 4 1) * u₃ s (q2 4 1) * u₄ s (q2 4 1)) * pauliProj 1 (eff₅ s) := by
      uev
      rw [px_mul_zPow, eff₅, add_comm]
    obtain ⟨c, hc, h⟩ := step_x (G := fig4) (j := q2 4 1) (k := q2 5 1) (by decide)
      (fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v) hp c₄
    exact ⟨c, hc, by rw [h, graphState_congr' xStep45]⟩
  -- Step 6: `P_{x,m₆}` at `j₆` through `σ_z^{m₂}`: outcome `m₂m₆`; special neighbour `(5,3)`.
  obtain ⟨c₆, hc₆, e₆⟩ : ∃ c : ℂ, ‖c‖ = ‖c₅‖ * (Real.sqrt 2)⁻¹ ∧
      vact (onSite (q2 4 3) (pauliProj 1 (s (q2 4 3))))
          (c₅ • vact (siteProd fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v * u₅ s v) (graphState fig5)) =
        c • vact (siteProd fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v * u₅ s v * u₆ s v)
          (graphState fig6) := by
    have hp : pauliProj 1 (s (q2 4 3)) *
          (u₁ s (q2 4 3) * u₂ s (q2 4 3) * u₃ s (q2 4 3) * u₄ s (q2 4 3) * u₅ s (q2 4 3)) =
        (u₁ s (q2 4 3) * u₂ s (q2 4 3) * u₃ s (q2 4 3) * u₄ s (q2 4 3) * u₅ s (q2 4 3)) *
          pauliProj 1 (eff₆ s) := by
      uev
      rw [px_mul_zPow, eff₆, add_comm]
    obtain ⟨c, hc, h⟩ := step_x (G := fig5) (j := q2 4 3) (k := q2 5 3) (by decide)
      (fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v * u₅ s v) hp c₅
    exact ⟨c, hc, by rw [h, graphState_congr' xStep56]⟩
  -- Step 7: `P_{x,m₇}` at `j₇` through `σ_z^{m₁} σ_z^{m₂}`: outcome `m₁m₂m₇`; special neighbour `(2,2)`.
  obtain ⟨c₇, hc₇, e₇⟩ : ∃ c : ℂ, ‖c‖ = ‖c₆‖ * (Real.sqrt 2)⁻¹ ∧
      vact (onSite (q2 3 2) (pauliProj 1 (s (q2 3 2))))
          (c₆ • vact (siteProd fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v * u₅ s v * u₆ s v)
            (graphState fig6)) =
        c • vact (siteProd (dAll s)) (graphState ccsLift) := by
    have hp : pauliProj 1 (s (q2 3 2)) * (u₁ s (q2 3 2) * u₂ s (q2 3 2) * u₃ s (q2 3 2) *
          u₄ s (q2 3 2) * u₅ s (q2 3 2) * u₆ s (q2 3 2)) =
        (u₁ s (q2 3 2) * u₂ s (q2 3 2) * u₃ s (q2 3 2) * u₄ s (q2 3 2) * u₅ s (q2 3 2) *
          u₆ s (q2 3 2)) * pauliProj 1 (eff₇ s) := by
      uev
      rw [zPow_mul, px_mul_zPow, eff₇]
      congr 2
      generalize s (q2 2 1) = a
      generalize s (q2 2 3) = b
      generalize s (q2 3 2) = c
      revert a b c
      decide
    obtain ⟨c, hc, h⟩ := step_x (G := fig6) (j := q2 3 2) (k := q2 2 2) (by decide)
      (fun v => u₁ s v * u₂ s v * u₃ s v * u₄ s v * u₅ s v * u₆ s v) hp c₆
    exact ⟨c, hc, by rw [h, graphState_congr' xStep67]; rfl⟩
  refine ⟨c₇, ?_, ?_⟩
  · rw [hc₇, hc₆, hc₅, hc₄, hc₃, hc₂, hc₁]
    ring
  · rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇]

end

end QCertBench.COMPACTIFY
