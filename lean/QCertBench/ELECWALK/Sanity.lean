import QCertBench.ELECWALK.Basic

/-!
# ELECWALK: sanity checks

The hypotheses of `Statement` can hold together, for every parameter range the source covers, and the
definitions say what `Bel13` §3 says. Nothing here uses the main theorem.

* `exists_enc`: every network has an encoding in `q` qubits.
* `exists_walkBox`, `exists_checkBox`: for all data, the two boxes exist, for every `M`.
* `starState_inner`, `refl_projOff_apply`: `R_A` and `R_B` are the source's `⊕ D_u`: the star states of
  one part are orthogonal, and `R_T x = x - 2 ∑_{u ∈ T} ⟨ψ_u, x⟩/‖ψ_u‖² ψ_u`.
* `no_flow_empty`: no flow for `M = ∅`, so the positive and negative cases exclude each other.
* `twoVertex`: the path `a — b` of weight 1, in both cases, with `R = 1`, `W = 1`.
* `oneVertex`: one vertex, `W = 0`, `σ` on `M`: the edge case `RW = 0`, on a graph outside MARKOV's.
* `disconnected`: a graph outside MARKOV's, with a flow.
* `notMarked_norm`, `joint_eq`: the second term of `acceptProb` is the joint probability it says.
-/

namespace QCertBench.ELECWALK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE QCertBench.JORDANROT
open QCertBench.MARKOV Matrix

universe u

noncomputable section

namespace Sanity

variable {V : Type u} [Fintype V]

/-- Every finite set of sites has an encoding in `q` qubits, `q` its size. -/
theorem exists_enc (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V) :
    ∃ q, Nonempty (Site w σ partA ↪ Qubits q) := by
  refine ⟨Fintype.card (Site w σ partA), ?_⟩
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.lt_two_pow_self).le

variable (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V)

/-- For all data, a walk box exists: the walk step on the encoded space, the identity on unused codes
(`LinearIsometry.extend`). -/
theorem exists_walkBox (s : ℝ) (M : Finset V) {q : ℕ} (enc : Site w σ partA ↪ Qubits q) :
    ∃ U, IsWalkBox w σ partA s M enc U := by
  let J := encodeL enc
  let L : LinearMap.range J.toLinearMap →ₗᵢ[ℂ] State q :=
    J.comp ((walkL w σ partA s M).comp J.equivRange.symm.toLinearIsometry)
  obtain ⟨U, hU, hE⟩ := exists_unitary_of_isometry L.extend
  refine ⟨U, hU, fun v => ?_⟩
  rw [hE]
  have hmem : encode enc v ∈ LinearMap.range J.toLinearMap := ⟨v, rfl⟩
  have h := L.extend_apply ⟨encode enc v, hmem⟩
  refine h.trans ?_
  have hsym : J.equivRange.symm ⟨encode enc v, hmem⟩ = v := by
    apply J.equivRange.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  change J (walkL w σ partA s M (J.equivRange.symm ⟨encode enc v, hmem⟩)) = _
  rw [hsym]
  rfl

/-- The label map of a check box: `|b⟩|x⟩ ↦ |b + f x⟩|x⟩`. -/
def flipLabel {q : ℕ} (f : Qubits q → Fin 2) (z : Qubits (1 + q)) : Qubits (1 + q) :=
  Fin.append ![z (Fin.castAdd q 0) + f fun i => z (Fin.natAdd 1 i)] fun i => z (Fin.natAdd 1 i)

lemma flipLabel_append {q : ℕ} (f : Qubits q → Fin 2) (b : Fin 2) (x : Qubits q) :
    flipLabel f (Fin.append ![b] x) = Fin.append ![b + f x] x := by
  have h : (fun i => (Fin.append ![b] x : Qubits (1 + q)) (Fin.natAdd 1 i)) = x := by
    funext i; rw [Fin.append_right]
  have h0 : (Fin.append ![b] x : Qubits (1 + q)) (Fin.castAdd q 0) = b := by
    rw [Fin.append_left]; rfl
  rw [flipLabel, h, h0]

lemma flipLabel_involutive {q : ℕ} (f : Qubits q → Fin 2) :
    Function.Involutive (flipLabel f) := by
  intro z
  conv_lhs => rw [eq_append z]
  rw [flipLabel_append, flipLabel_append]
  conv_rhs => rw [eq_append z]
  have : ∀ a b : Fin 2, a + b + b = a := by decide
  rw [this]

/-- For all data, a check box exists. -/
theorem exists_checkBox (M : Finset V) {q : ℕ} (enc : Site w σ partA ↪ Qubits q) :
    ∃ Chk, IsCheckBox w σ partA M enc Chk := by
  let f : Qubits q → Fin 2 := fun x =>
    if ∃ y : {u : V // σ u ≠ 0}, enc (Sum.inl y) = x ∧ y.1 ∈ M then 1 else 0
  let g : Equiv.Perm (Qubits (1 + q)) := (flipLabel_involutive f).toPerm
  obtain ⟨U, hU, hE⟩ := exists_unitary_of_isometry
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ g).toLinearIsometry
  refine ⟨U, hU, fun y b => ?_⟩
  rw [tensor_ket, tensor_ket, hE]
  have hf : f (enc (Sum.inl y)) = if y.1 ∈ M then 1 else 0 := by
    by_cases hy : y.1 ∈ M
    · rw [if_pos hy]
      exact if_pos ⟨y, rfl, hy⟩
    · rw [if_neg hy]
      refine if_neg ?_
      rintro ⟨y', h', hm⟩
      have := enc.injective h'
      rw [Sum.inl.injEq] at this
      exact hy (this ▸ hm)
  rw [← hf, ← flipLabel_append]
  simp [ket, g, Function.Involutive.coe_toPerm]

/-! ## `R_A` and `R_B` are the direct sums of the diffusions -/

variable {w σ partA}

/-- The star states of two vertices of the same part are orthogonal, so that the `D_u` of one part
act on orthogonal spaces. -/
theorem starState_inner (hw : IsNetwork w partA) (s : ℝ) {u v : V} (huv : u ≠ v)
    (hside : u ∈ partA ↔ v ∈ partA) :
    ⟪starState w σ partA s u, starState w σ partA s v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases x with y | e
  · by_cases h : y.1 = u
    · have h' : y.1 ≠ v := fun h' => huv (h.symm.trans h')
      simp [starState, h']
    · simp [starState, h]
  · have he : e.1.1 ∈ partA := e.2.1
    have he' : e.1.2 ∉ partA := (hw.bipartite _ _ e.2.2).1 he
    by_cases hu : e.1.1 = u ∨ e.1.2 = u
    · have hv : ¬ (e.1.1 = v ∨ e.1.2 = v) := by
        rintro (h | h)
        · rcases hu with hu | hu
          · exact huv (hu.symm.trans h)
          · exact he' (hu ▸ hside.2 (h ▸ he))
        · rcases hu with hu | hu
          · exact he' (h ▸ hside.1 (hu ▸ he))
          · exact huv (hu.symm.trans h)
      simp [starState, hv]
    · simp [starState, hu]

/-- **`R_T = ⊕_{u ∈ T} D_u`**: for a set `T` of vertices with orthogonal star states,
`refl (projOff T)` is the product of the reflections about the complements of the star states of `T`,
`x ↦ x - 2 ∑_{u ∈ T} ⟨ψ_u, x⟩/‖ψ_u‖² ψ_u`; vertices outside `T` (the marked ones) are the identity. -/
theorem refl_projOff_apply (s : ℝ) (T : Finset V)
    (hT : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ⟪starState w σ partA s u, starState w σ partA s v⟫_ℂ = 0)
    (x : WalkSpace w σ partA) :
    refl (projOff w σ partA s (T : Set V)) x =
      x - (2 : ℂ) • ∑ u ∈ T, ((⟪starState w σ partA s u, x⟫_ℂ / (‖starState w σ partA s u‖ ^ 2 : ℝ)) •
        starState w σ partA s u) := by
  set K := Submodule.span ℂ (starState w σ partA s '' (T : Set V)) with hK
  set y := ∑ u ∈ T, ((⟪starState w σ partA s u, x⟫_ℂ / (‖starState w σ partA s u‖ ^ 2 : ℝ)) •
    starState w σ partA s u) with hy
  have hyK : y ∈ K := Submodule.sum_mem _ fun u hu =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hperp : x - y ∈ Kᗮ := by
    rw [hK, Submodule.mem_orthogonal]
    intro k hk
    induction hk using Submodule.span_induction with
    | mem k hk =>
      obtain ⟨v, hv, rfl⟩ := hk
      rw [inner_sub_right, hy, inner_sum, Finset.sum_eq_single v]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
        by_cases h0 : starState w σ partA s v = 0
        · simp [h0]
        · have hn : ((‖starState w σ partA s v‖ : ℝ) : ℂ) ≠ 0 := by
            simpa using h0
          push_cast
          field_simp
          simp
      · intro u hu huv
        rw [inner_smul_right, hT v hv u hu (Ne.symm huv), mul_zero]
      · intro h
        exact absurd hv h
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have hP : projOff w σ partA s (T : Set V) x = x - y := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hperp ?_
    rw [sub_sub_cancel]
    exact Submodule.le_orthogonal_orthogonal _ hyK
  rw [JORDANROT.refl, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hP,
    ContinuousLinearMap.one_apply, smul_sub, two_smul, two_smul]
  abel

/-! ## The two cases exclude each other -/

/-- **There is no flow for `M = ∅`**: the flow out of all vertices is `0`, not `1`. -/
theorem no_flow_empty {w : V → V → ℝ} {σ : V → ℝ} (hσ : ∑ u, σ u = 1) {p : V → V → ℝ} :
    ¬ IsFlow w σ ∅ p := by
  intro h
  have h1 : ∑ u, ∑ v, p u v = 1 := by
    rw [← hσ]
    exact Finset.sum_congr rfl fun u _ => (h.node u (by simp)).symm
  have h2 : ∑ u, ∑ v, p u v = -∑ u, ∑ v, p u v := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => h.antisymm v u
  linarith

/-! ## Explicit graphs -/

/-- The path `0 — 1` of weight 1. -/
def pathW : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 0 else 1

/-- The unit flow from `0` to `1`. -/
def pathFlow : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 0 else if a = 0 then 1 else -1

/-- The path, in both cases: `σ` on the vertex `0`, `R = 1`, `W = 1`, `M = {1}` or `∅`. All hypotheses
hold together. -/
theorem twoVertex :
    IsNetwork pathW {0} ∧ IsInitial ![1, 0] {0} ∧ totalWeight pathW = 1 ∧
    IsFlow pathW ![1, 0] {1} pathFlow ∧ energy pathW pathFlow = 1 ∧
    (∃ (q : ℕ) (enc : Site pathW ![1, 0] {0} ↪ Qubits q),
      (∃ U, IsWalkBox pathW ![1, 0] {0} (scale 1) {1} enc U) ∧
      (∃ Chk, IsCheckBox pathW ![1, 0] {0} {1} enc Chk) ∧
      (∃ U, IsWalkBox pathW ![1, 0] {0} (scale 1) ∅ enc U) ∧
      (∃ Chk, IsCheckBox pathW ![1, 0] {0} ∅ enc Chk)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> simp [pathW]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [pathW]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [pathW]
  · intro u; fin_cases u <;> simp
  · simp [Fin.sum_univ_two]
  · intro u; fin_cases u <;> simp
  · simp [totalWeight, pathW, Fin.sum_univ_two]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [pathFlow]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [pathW, pathFlow]
  · intro u; fin_cases u <;> simp [pathFlow, Fin.sum_univ_two]
  · simp [energy, pathW, pathFlow, Fin.sum_univ_two]
  · obtain ⟨q, ⟨enc⟩⟩ := exists_enc pathW ![1, 0] {0}
    exact ⟨q, enc, exists_walkBox _ _ _ _ _ enc, exists_checkBox _ _ _ _ enc,
      exists_walkBox _ _ _ _ _ enc, exists_checkBox _ _ _ _ enc⟩

/-- One vertex, no edge, `σ` on the marked vertex: `RW = 0`, with `R = 0`. Item MARKOV's graphs have at
least two vertices, so this is outside them. Steps 5–8 do not run. -/
theorem oneVertex :
    IsNetwork (fun _ _ : Unit => (0 : ℝ)) Finset.univ ∧
    IsInitial (fun _ : Unit => (1 : ℝ)) Finset.univ ∧
    totalWeight (fun _ _ : Unit => (0 : ℝ)) = 0 ∧
    IsFlow (fun _ _ : Unit => (0 : ℝ)) (fun _ : Unit => (1 : ℝ)) Finset.univ (fun _ _ => 0) ∧
    energy (fun _ _ : Unit => (0 : ℝ)) (fun _ _ => 0) = 0 ∧ ¬ useWalk 0 0 := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ h => absurd h (lt_irrefl _)⟩,
    ⟨fun _ => zero_le_one, by simp, fun _ _ => Finset.mem_univ _⟩, by simp [totalWeight],
    ⟨fun _ _ => by simp, fun _ _ _ => rfl, fun u hu => absurd (Finset.mem_univ u) hu⟩,
    by simp [energy], by simp [useWalk]⟩

/-- The edge `0 — 1` of weight 1 and the isolated vertex `2`. -/
def discW : Fin 3 → Fin 3 → ℝ := fun a b => if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

/-- The unit flow from `0` to `1` on `discW`. -/
def discFlow : Fin 3 → Fin 3 → ℝ := fun a b =>
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

/-- A disconnected network, outside item MARKOV's graphs, with a flow of energy 1. -/
theorem disconnected :
    IsNetwork discW {0} ∧ IsInitial ![1, 0, 0] {0} ∧ ¬ IsWeightedGraph discW ∧
    IsFlow discW ![1, 0, 0] {1} discFlow ∧ energy discW discFlow = 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> simp [discW]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [discW]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [discW]
  · intro u; fin_cases u <;> simp
  · simp [Fin.sum_univ_three]
  · intro u; fin_cases u <;> simp
  · intro h
    rcases Relation.ReflTransGen.cases_head (h.connected 2 0) with h0 | ⟨c, hc, _⟩
    · exact absurd h0 (by decide)
    · revert hc
      fin_cases c <;> simp [discW]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [discFlow]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [discW, discFlow]
  · intro u; fin_cases u <;> simp [discFlow, Fin.sum_univ_three]
  · simp [energy, discW, discFlow, Fin.sum_univ_three]

/-! ## The acceptance probability -/

/-- `notMarked ξ` has norm square the probability of the flag outcome `0`. -/
theorem notMarked_norm {q : ℕ} (ξ : State (1 + q)) :
    ‖notMarked ξ‖ ^ 2 = prob (measProj (Fin.castAddEmb q)) ξ ![0] := by
  rw [prob, measProj_flag_zero, norm_tensor, norm_ket, one_mul]

/-- The second term of `acceptProb` is the probability of flag `0` times the probability of the estimate
`0^m` on the normalized state after that outcome. -/
theorem joint_eq (m : ℕ) {q : ℕ} (U : Op q) {χ : State q} (hχ : χ ≠ 0) :
    prob (measProj (Fin.castAddEmb q)) ((phaseProgram m q).run (fun _ => U) (tensor (ket 0) χ)) 0 =
      ‖χ‖ ^ 2 * prob (measProj (Fin.castAddEmb q))
        ((phaseProgram m q).run (fun _ => U) (tensor (ket 0) (((‖χ‖ : ℝ) : ℂ)⁻¹ • χ))) 0 := by
  have hn : ((‖χ‖ : ℝ) : ℂ) ≠ 0 := by simpa using hχ
  rw [tensor_smul_right, AA.Program.run_eq, AA.Program.run_eq, map_smul, prob, prob, map_smul,
    norm_smul, mul_pow, norm_inv, Complex.norm_real, norm_norm]
  have : ‖χ‖ ≠ 0 := norm_ne_zero_iff.2 hχ
  field_simp

end Sanity



end

end QCertBench.ELECWALK
