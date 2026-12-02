import QCertBench.BACKTRACK.Basic
import QCertBench.JORDANGRAD.Sanity

/-!
# BACKTRACK: sanity checks

The hypotheses of `Statement` can hold together, for every parameter range the source covers, and the
definitions say what `Mon18` §2 says. Nothing here uses the main theorem.

**The definitions.**
* `psi_norm`, `psi_supp`: `ψ_x` is a unit vector in `H_x = span({x} ∪ children)`.
* `cover_A`, `cover_B`: each basis vector lies in exactly one `H_x` with `x ∈ A`; each one other than `|r⟩`
  in exactly one `H_x` with `x ∈ B`. So `H = ⊕_{x ∈ A} H_x = span{|r⟩} ⊕ ⊕_{x ∈ B} H_x`.
* `reflA_on`, `reflB_on`, `reflB_root`: on `H_x`, `x ∈ A`, `reflA` is `D_x` (the identity for marked `x`);
  likewise `reflB` on `H_x`, `x ∈ B`, and `reflB |r⟩ = |r⟩`. So `reflA = ⊕_{x ∈ A} D_x` and
  `reflB = |r⟩⟨r| + ⊕_{x ∈ B} D_x`.
* `precision_le`: `2^{−s} ≤ β/√(Tn)` for `s = precisionBits β T n`.
* `answersMarked_all`, `answersMarked_none`: Step 2 is not trivial: all rounds accepting answers
  "marked vertex exists", none accepting answers "no marked vertex".

**Non-vacuity.**
* `exists_enc`: every tree has an encoding in `q` qubits.
* `exists_boxA`, `exists_boxB`: for every tree, encoding and marked set, both boxes exist.
* `sum_roundProb`, `rounds_exist`: a round's outcome law is a probability law, and `K` independent
  rounds exist.
* `oneVertex`: one vertex (`n = 1`, `T = 1`); only `M = ∅` is allowed.
* `path`: the path `0 — 1 — ⋯ — k`, depth `k ≥ 1`, with the last vertex marked or with none marked.
* `cherry`: a root with two children, one of them marked (`n = 1`, `T = 3`).
-/

namespace QCertBench.BACKTRACK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.JORDANROT Matrix MeasureTheory

universe u

set_option linter.unusedSectionVars false

noncomputable section

namespace Sanity

variable {V : Type u} [Fintype V] {root : V} {parent : V → V} {depth : V → ℕ}

/-! ## The states `ψ_x` and the spaces `H_x` -/

theorem psi_norm (ht : IsRootedTree root parent depth) (n : ℕ) (x : V) :
    ‖psi root parent n x‖ = 1 := by
  have h2 : ‖psi root parent n x‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), psi_inner_self ht n x, RCLike.one_re]
  nlinarith [norm_nonneg (psi root parent n x)]

theorem psi_supp (n : ℕ) (x z : V) (h : psi root parent n x z ≠ 0) :
    z = x ∨ z ∈ children root parent x := by
  rw [psi_apply] at h
  exact psiCoef_ne_zero fun h0 => h (by rw [h0, Complex.ofReal_zero])

theorem cover_A (ht : IsRootedTree root parent depth) (z : V) :
    ∃! x, Even (depth x) ∧ (z = x ∨ z ∈ children root parent x) := by
  have hex : ∃ x, Even (depth x) ∧ (z = x ∨ z ∈ children root parent x) := by
    by_cases hz : Even (depth z)
    · exact ⟨z, hz, Or.inl rfl⟩
    · have hzr : z ≠ root := fun h => hz (by rw [h, ht.depth_root]; exact ⟨0, rfl⟩)
      have hc : z ∈ children root parent (parent z) := mem_children.2 ⟨hzr, rfl⟩
      exact ⟨parent z, by rw [ht.even_child hc] at hz; tauto, Or.inr hc⟩
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, hx, fun x' hx' => ?_⟩
  by_contra hne
  exact mem_H_disjoint ht hne (by unfold SameParity; tauto) hx'.2 hx.2

theorem cover_B (ht : IsRootedTree root parent depth) (z : V) (hz : z ≠ root) :
    ∃! x, ¬ Even (depth x) ∧ (z = x ∨ z ∈ children root parent x) := by
  have hex : ∃ x, ¬ Even (depth x) ∧ (z = x ∨ z ∈ children root parent x) := by
    by_cases hev : Even (depth z)
    · have hc : z ∈ children root parent (parent z) := mem_children.2 ⟨hz, rfl⟩
      exact ⟨parent z, by rw [ht.even_child hc] at hev; exact hev, Or.inr hc⟩
    · exact ⟨z, hev, Or.inl rfl⟩
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, hx, fun x' hx' => ?_⟩
  by_contra hne
  exact mem_H_disjoint ht hne (by unfold SameParity; tauto) hx'.2 hx.2

/-- `|r⟩` is in no `H_x` with `x ∈ B`. -/
theorem root_not_mem_B (ht : IsRootedTree root parent depth) {x : V} (hx : ¬ Even (depth x)) :
    ¬ (root = x ∨ root ∈ children root parent x) := by
  rintro (h | h)
  · exact hx (by rw [← h, ht.depth_root]; exact ⟨0, rfl⟩)
  · exact root_not_mem_children x h

/-- A vector of `H_x` is orthogonal to `ψ_y` for every other `y` of the same part. -/
lemma inner_psi_of_supp (ht : IsRootedTree root parent depth) (n : ℕ) {x y : V} (hne : y ≠ x)
    (hp : SameParity depth y x) {v : EuclideanSpace ℂ V}
    (hv : ∀ z, v z ≠ 0 → z = x ∨ z ∈ children root parent x) :
    ⟪psi root parent n y, v⟫_ℂ = 0 := by
  rw [inner_psi]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h1 : psiCoef root parent n y z = 0
  · simp [h1]
  by_cases h2 : v z = 0
  · simp [h2]
  exact (mem_H_disjoint ht hne hp (psiCoef_ne_zero h1) (hv z h2)).elim

lemma sum_single_term (ht : IsRootedTree root parent depth) (n : ℕ) {S : Finset V} {x : V}
    (hS : ∀ y ∈ S, SameParity depth y x) {v : EuclideanSpace ℂ V}
    (hv : ∀ z, v z ≠ 0 → z = x ∨ z ∈ children root parent x) :
    ∑ y ∈ S, ⟪psi root parent n y, v⟫_ℂ • psi root parent n y =
      if x ∈ S then ⟪psi root parent n x, v⟫_ℂ • psi root parent n x else 0 := by
  split_ifs with hx
  · refine Finset.sum_eq_single_of_mem x hx fun y hy hne => ?_
    rw [inner_psi_of_supp ht n hne (hS y hy) hv, zero_smul]
  · refine Finset.sum_eq_zero fun y hy => ?_
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    rw [inner_psi_of_supp ht n hne (hS y hy) hv, zero_smul]

/-- **On `H_x`, `x ∈ A`, `R_A` is `D_x`.** -/
theorem reflA_on (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) {x : V}
    (hx : Even (depth x)) (v : EuclideanSpace ℂ V)
    (hv : ∀ z, v z ≠ 0 → z = x ∨ z ∈ children root parent x) :
    reflA root parent depth n M v =
      if x ∈ M then v else v - (2 : ℂ) • (⟪psi root parent n x, v⟫_ℂ • psi root parent n x) := by
  rw [reflA, sum_single_term ht n (fun y hy => by
    simp only [Finset.mem_filter] at hy; unfold SameParity; tauto) hv]
  by_cases hM : x ∈ M <;> simp [hM, hx]

/-- **On `H_x`, `x ∈ B`, `R_B` is `D_x`.** -/
theorem reflB_on (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) {x : V}
    (hx : ¬ Even (depth x)) (v : EuclideanSpace ℂ V)
    (hv : ∀ z, v z ≠ 0 → z = x ∨ z ∈ children root parent x) :
    reflB root parent depth n M v =
      if x ∈ M then v else v - (2 : ℂ) • (⟪psi root parent n x, v⟫_ℂ • psi root parent n x) := by
  rw [reflB, sum_single_term ht n (fun y hy => by
    simp only [Finset.mem_filter] at hy; unfold SameParity; tauto) hv]
  by_cases hM : x ∈ M <;> simp [hM, hx]

/-- **`R_B |r⟩ = |r⟩`.** -/
theorem reflB_root (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) :
    reflB root parent depth n M (bvec root) = bvec root := by
  rw [reflB]
  have h0 : ∀ y ∈ Finset.univ.filter (fun x => ¬ Even (depth x) ∧ x ∉ M),
      ⟪psi root parent n y, bvec root⟫_ℂ • psi root parent n y = 0 := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    rw [bvec, EuclideanSpace.inner_single_right, psi_apply]
    by_cases h : psiCoef root parent n y root = 0
    · simp [h]
    · exact (root_not_mem_B ht hy.2.1 (psiCoef_ne_zero h)).elim
  rw [Finset.sum_eq_zero h0, smul_zero, sub_zero]

/-! ## Precision and Step 2 -/

/-- `2^{−s} ≤ β/√(Tn)` for `s = precisionBits β T n`, the precision of Step 1(a). -/
theorem precision_le {β : ℝ} (hβ : 0 < β) {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    ((2 : ℝ) ^ precisionBits β T n)⁻¹ ≤ β / Real.sqrt (T * n) := by
  have hTn : (0 : ℝ) < T * n := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hx : 0 < Real.sqrt (T * n) / β := div_pos (Real.sqrt_pos.2 hTn) hβ
  have hle : Real.sqrt (T * n) / β ≤ 2 ^ precisionBits β T n := by
    have h1 := Nat.le_ceil (Real.logb 2 (Real.sqrt (T * n) / β))
    have h2 : Real.sqrt (T * n) / β = 2 ^ Real.logb 2 (Real.sqrt (T * n) / β) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
    rw [h2, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [inv_le_comm₀ (by positivity) (div_pos hβ (Real.sqrt_pos.2 hTn)), inv_div]
  exact hle

theorem answersMarked_all {K s : ℕ} : answersMarked (fun _ : Fin K => (0 : Qubits s)) := by
  unfold answersMarked
  have : (Finset.univ.filter fun _ : Fin K => (0 : Qubits s) = 0) = Finset.univ := by
    ext; simp
  rw [this, Finset.card_univ, Fintype.card_fin]
  omega

theorem answersMarked_none {K s : ℕ} (hK : 1 ≤ K) {y : Fin K → Qubits s} (hy : ∀ i, y i ≠ 0) :
    ¬ answersMarked y := by
  unfold answersMarked
  have : (Finset.univ.filter fun i => y i = 0) = ∅ := by
    ext i; simp [hy i]
  rw [this, Finset.card_empty]
  omega

/-! ## Encodings and boxes exist -/

theorem exists_enc (V : Type u) [Fintype V] : ∃ q, Nonempty (V ↪ Qubits q) := by
  refine ⟨Fintype.card V, ?_⟩
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.lt_two_pow_self).le

/-- A box for any isometry `L` of `H`: `L` on the encoded space, the identity on unused codes
(`LinearIsometry.extend`). -/
lemma exists_box_of_isometry {q : ℕ} (enc : V ↪ Qubits q)
    (L : EuclideanSpace ℂ V →ₗᵢ[ℂ] EuclideanSpace ℂ V) :
    ∃ U ∈ unitaryGroup (Qubits q) ℂ, ∀ v, act U (encode enc v) = encode enc (L v) := by
  let J := encodeL enc
  let L' : LinearMap.range J.toLinearMap →ₗᵢ[ℂ] State q :=
    J.comp (L.comp J.equivRange.symm.toLinearIsometry)
  obtain ⟨U, hU, hE⟩ := ELECWALK.exists_unitary_of_isometry L'.extend
  refine ⟨U, hU, fun v => ?_⟩
  rw [hE]
  have hmem : encode enc v ∈ LinearMap.range J.toLinearMap := ⟨v, rfl⟩
  have h := L'.extend_apply ⟨encode enc v, hmem⟩
  refine h.trans ?_
  have hsym : J.equivRange.symm ⟨encode enc v, hmem⟩ = v := by
    apply J.equivRange.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  change J (L (J.equivRange.symm ⟨encode enc v, hmem⟩)) = _
  rw [hsym]
  rfl

theorem exists_boxA (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) {q : ℕ}
    (enc : V ↪ Qubits q) : ∃ U, IsReflBox (reflA root parent depth n M) enc U := by
  obtain ⟨U, hU, hE⟩ := exists_box_of_isometry enc (reflAL ht n M)
  exact ⟨U, hU, fun v => by rw [hE, reflAL_apply]⟩

theorem exists_boxB (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V) {q : ℕ}
    (enc : V ↪ Qubits q) : ∃ U, IsReflBox (reflB root parent depth n M) enc U := by
  obtain ⟨U, hU, hE⟩ := exists_box_of_isometry enc (reflBL ht n M)
  exact ⟨U, hU, fun v => by rw [hE, reflBL_apply]⟩

/-! ## Independent rounds exist -/

lemma interp_mem_unitaryGroup {q : ℕ} {UA UB : Op q} (hA : UA ∈ unitaryGroup (Qubits q) ℂ)
    (hB : UB ∈ unitaryGroup (Qubits q) ℂ) (k : ℕ)
    (g : QSym Refl (fun _ => q) (fun _ => ⟨false, true⟩) k) :
    interp (reflBoxes UA UB) k g ∈ unitaryGroup (Qubits k) ℂ := by
  have hbox : ∀ i, reflBoxes UA UB i ∈ unitaryGroup (Qubits q) ℂ := by
    intro i; cases i
    · exact hA
    · exact hB
  rcases g with g | ⟨i, s⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · cases s with
    | fwd => exact hbox i
    | inv h => exact absurd h (by simp)
    | ctrl _ => exact controlled_mem_unitaryGroup (hbox i)
    | ctrlInv h _ => exact absurd h (by simp)

lemma norm_round_input {q s : ℕ} (enc : V ↪ Qubits q) (root : V) :
    ‖tensor (ket (0 : Qubits s)) (encode enc (bvec root))‖ = 1 := by
  rw [norm_tensor, norm_ket, norm_encode, bvec, one_mul]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := V)).1 root

theorem roundProb_nonneg {q s : ℕ} (enc : V ↪ Qubits q) (root : V) (UA UB : Op q) (y : Qubits s) :
    0 ≤ roundProb s q enc root UA UB y :=
  sq_nonneg _

theorem sum_roundProb {q s : ℕ} (enc : V ↪ Qubits q) (root : V) {UA UB : Op q}
    (hA : UA ∈ unitaryGroup (Qubits q) ℂ) (hB : UB ∈ unitaryGroup (Qubits q) ℂ) :
    ∑ y : Qubits s, roundProb s q enc root UA UB y = 1 := by
  have hnorm : ‖(roundProgram s q).run (reflBoxes UA UB)
      (tensor (ket 0) (encode enc (bvec root)))‖ = 1 := by
    rw [Program.run, Program.eval, AA.norm_act_unitary
      (Circuit.eval_mem_unitaryGroup _ (interp_mem_unitaryGroup hA hB) _), norm_round_input]
  exact (born_rule.{0} _ _ _ _ (isProjMeas_measProj _) hnorm).2.1

theorem rounds_exist {q s : ℕ} (enc : V ↪ Qubits q) (root : V) {UA UB : Op q}
    (hA : UA ∈ unitaryGroup (Qubits q) ℂ) (hB : UB ∈ unitaryGroup (Qubits q) ℂ) (K : ℕ) :
    ∃ (P : Measure (Fin K → Qubits s)) (_ : IsProbabilityMeasure P)
      (Y : Fin K → (Fin K → Qubits s) → Qubits s),
      (∀ i, Measurable (Y i)) ∧ ProbabilityTheory.iIndepFun Y P ∧
      ∀ i y, P.real {ω | Y i ω = y} = roundProb s q enc root UA UB y := by
  have := JORDANGRAD.labelLaw_isProb (roundProb_nonneg (s := s) enc root UA UB)
    (sum_roundProb (s := s) enc root hA hB)
  refine ⟨Measure.pi fun _ => JORDANGRAD.labelLaw (roundProb s q enc root UA UB), inferInstance,
    fun i ω => ω i, fun i => measurable_pi_apply i, ?_, fun i y => ?_⟩
  · exact ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · have hpre : {ω : Fin K → Qubits s | ω i = y} =
        (Function.eval i : (Fin K → Qubits s) → Qubits s) ⁻¹' {y} := rfl
    rw [hpre, measureReal_def,
      (measurePreserving_eval (fun _ : Fin K => JORDANGRAD.labelLaw
        (roundProb s q enc root UA UB)) i).measure_preimage (measurableSet_singleton y).nullMeasurableSet,
      ← measureReal_def, JORDANGRAD.labelLaw_singleton (roundProb_nonneg enc root UA UB)]

/-! ## Examples -/

/-- One vertex: the root, `n = 1`, `T = 1`. The root is unmarked, so `M = ∅`. -/
theorem oneVertex :
    IsRootedTree () (fun _ => ()) (fun _ => 0) ∧ (∀ x : Unit, (fun _ => 0) x ≤ 1) ∧
      Fintype.card Unit ≤ 1 ∧ ∀ M : Finset Unit, () ∉ M → M = ∅ := by
  refine ⟨⟨rfl, fun x hx => (hx rfl).elim⟩, fun _ => Nat.zero_le _, by simp, fun M hM => ?_⟩
  ext x; cases x; simp [hM]

/-- The path `0 — 1 — ⋯ — k` with root `0`: depth `k`, `k + 1` vertices. -/
def pathParent (k : ℕ) (i : Fin (k + 1)) : Fin (k + 1) := ⟨i.1 - 1, by omega⟩

theorem path (k : ℕ) (hk : 1 ≤ k) :
    IsRootedTree (0 : Fin (k + 1)) (pathParent k) (fun i => i.1) ∧
      (∀ i : Fin (k + 1), i.1 ≤ k) ∧ Fintype.card (Fin (k + 1)) ≤ k + 1 ∧
      (0 : Fin (k + 1)) ∉ ({Fin.last k} : Finset (Fin (k + 1))) ∧
      ({Fin.last k} : Finset (Fin (k + 1))).Nonempty ∧ 1 ≤ k := by
  refine ⟨⟨rfl, fun i hi => ?_⟩, fun i => Nat.lt_succ_iff.1 i.2, by simp, ?_, by simp, hk⟩
  · have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp only [pathParent]
    omega
  · simp only [Finset.mem_singleton]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega

/-- A root `0` with two children `1`, `2`, the child `2` marked; `n = 1`, `T = 3`. -/
theorem cherry :
    IsRootedTree (0 : Fin 3) (fun _ => 0) (fun i => if i = 0 then 0 else 1) ∧
      (∀ i : Fin 3, (if i = 0 then 0 else 1) ≤ 1) ∧ Fintype.card (Fin 3) ≤ 3 ∧
      (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) ∧ ({2} : Finset (Fin 3)).Nonempty := by
  refine ⟨⟨rfl, fun i hi => by simp [hi]⟩, fun i => by split_ifs <;> omega, by simp, by decide,
    by simp⟩

end Sanity

end

end QCertBench.BACKTRACK
