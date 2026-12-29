import QAlgLib.LIUUSYN.Pieces4

/-!
# LIUUSYN, part 4: the cost of a stage and the accumulated phase (proof)

* `qsum`, `rsum`: the queries and rotations of Lemma 3's circuits for the segments of a stage
  at precision `δ`; `qsum_le` (Lemma 3: `O(α|t| + log(1/δ))` per segment), `qsum_short` (Lemma 3's
  short-time bound), `rsum_le` (Lemma 3: `O(1)` rotations per query), `ancilla_le` (Lemma 3's
  ancillas).
* `stage_bound`: one stage compiled (`stage_compile`) with its T-count in the form of App. E3
  (p. 25): `2c√N` for the changes of basis, then per query the query programs (`c·bnd`), the
  reflections (`O(a)` Clifford and Toffoli gates) and the rotations (`O(log(1/η))` each).
* `planProd_split`: the ideal product is `e^{iΦ}` times the phase-free products of the corrections
  and of the levels (p. 24: "Synthesize the accumulated phase `Φ = Σφ_l + Σχ_j`").
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Queries and rotations of a stage -/

/-- The queries of Lemma 3's circuits for the segments of a stage at precision `δ`. -/
def qsum {n : ℕ} (st : Stage n) (δ : ℝ) : ℝ :=
  ∑ u, (LIUQSVTSIM.queries (segC st δ u).2 : ℝ)

/-- The rotations of Lemma 3's circuits for the segments of a stage at precision `δ`. -/
def rsum {n : ℕ} (st : Stage n) (δ : ℝ) : ℝ :=
  ∑ u, (LIUQSVTSIM.rotations (segC st δ u).2 : ℝ)

lemma qsum_nonneg {n : ℕ} (st : Stage n) (δ : ℝ) : 0 ≤ qsum st δ :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma rsum_nonneg {n : ℕ} (st : Stage n) (δ : ℝ) : 0 ≤ rsum st δ :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma segC_good {n : ℕ} {c bnd δ : ℝ} {B : ℕ} {st : Stage n} (hst : StageGood c B bnd st)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (u : Fin st.Nq) :
    L3Good C3 st.a n st.α (st.t u) δ (segC st δ u).1 (segC st δ u).2 :=
  l3_good (hst.2.2 u).2.2.1.2.1 hδ0 hδ1

lemma log_inv_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : 0 < Real.log (1 / δ) :=
  Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)

/-- **A stage's queries** (Lemma 3: `O(α|t| + log(1/δ))` queries per segment). -/
lemma qsum_le {n : ℕ} {c bnd δ : ℝ} {B : ℕ} {st : Stage n} (hst : StageGood c B bnd st)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    qsum st δ ≤ |C3| * (∑ u, st.α * st.t u + st.Nq * Real.log (1 / δ)) := by
  have hlog := log_inv_pos hδ0 hδ1
  unfold qsum
  calc ∑ u, (LIUQSVTSIM.queries (segC st δ u).2 : ℝ) ≤
        ∑ u, |C3| * (st.α * st.t u + Real.log (1 / δ)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hg := (segC_good hst hδ0 hδ1 u).1
        have ht := (hst.2.2 u).2.1
        have hα := (hst.2.2 u).2.2.1.2.1
        rw [abs_of_nonneg ht] at hg
        have hx : 0 ≤ st.α * st.t u + Real.log (1 / δ) := by positivity
        exact hg.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx)
    _ = |C3| * (∑ u, st.α * st.t u + st.Nq * Real.log (1 / δ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- **A stage's short-time queries** (Lemma 3: `O(1 + log(1/δ)/log(1/θ))` queries per segment for
`θ = eα|t|/2 < 1`). -/
lemma qsum_short {n : ℕ} {c bnd δ θ : ℝ} {B : ℕ} {st : Stage n} (hst : StageGood c B bnd st)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (ht : ∀ u, st.t u = 1)
    (hθ : θ = Real.exp 1 * st.α * |(1 : ℝ)| / 2) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    qsum st δ ≤ |C3| * (st.Nq * (1 + Real.log (1 / δ) / Real.log (1 / θ))) := by
  have hlog := log_inv_pos hδ0 hδ1
  have hlθ : 0 < Real.log (1 / θ) := Real.log_pos (by rw [lt_div_iff₀ hθ0]; linarith)
  have hx : 0 ≤ 1 + Real.log (1 / δ) / Real.log (1 / θ) := by positivity
  unfold qsum
  calc ∑ u, (LIUQSVTSIM.queries (segC st δ u).2 : ℝ) ≤
        ∑ _u : Fin st.Nq, |C3| * (1 + Real.log (1 / δ) / Real.log (1 / θ)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hg := (segC_good hst hδ0 hδ1 u).2.1 θ (by rw [ht u]; exact hθ) hθ0 hθ1
        exact hg.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx)
    _ = |C3| * (st.Nq * (1 + Real.log (1 / δ) / Real.log (1 / θ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **A stage's rotations** (Lemma 3: `O(1)` rotations per query). -/
lemma rsum_le {n : ℕ} {c bnd δ : ℝ} {B : ℕ} {st : Stage n} (hst : StageGood c B bnd st)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : rsum st δ ≤ |C3| * qsum st δ := by
  unfold rsum qsum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hg := (segC_good hst hδ0 hδ1 u).2.2.2.1
  exact hg.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))

/-- **A segment's ancillas** (Lemma 3: `O(a)` ancillas). -/
lemma ancilla_le {n : ℕ} {c bnd δ : ℝ} {B : ℕ} {st : Stage n} (hst : StageGood c B bnd st)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (u : Fin st.Nq) :
    (segC st δ u).1 ≤ ⌊|C3| * ((st.a : ℝ) + 1)⌋₊ := by
  have hg := (segC_good hst hδ0 hδ1 u).2.2.2.2.1
  exact Nat.le_floor (hg.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))

/-! ## One stage with its cost -/

/-- The cost of one stage in the form of App. E3 (p. 25): `2c√N` for the changes of basis, and per
query of Lemma 3's circuits `c·bnd` for the query programs, `|c_S||C₃|(a + 1)` for the Clifford
and Toffoli gates and `|c_S||C₃| log₂(2/η)` for the rotations. -/
def stageCost (hSC : SegmentCompile) (c bnd : ℝ) {n : ℕ} (st : Stage n) (δ η : ℝ) : ℝ :=
  2 * (c * Real.sqrt (2 ^ n)) + (c * bnd + |cSeg hSC| * |C3| * ((st.a : ℝ) + 1) +
    |cSeg hSC| * |C3| * Real.logb 2 (2 / η)) * qsum st δ

/-- **One stage with its cost** (App. E2 "Error analysis", p. 24; App. E3, p. 25): the program of
`stage_compile`, error `N_rot η + N_q δ`, T-count at most `stageCost`. -/
theorem stage_bound (hSC : SegmentCompile) {n W B : ℕ} {c bnd δ η : ℝ} (st : Stage n)
    (hst : StageGood c B bnd st) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1)
    (hW : ∀ u, (segC st δ u).1 + ⌊c * bnd⌋₊ ≤ W) (hWb : ⌊c * Real.sqrt (2 ^ n)⌋₊ ≤ W) :
    ∃ P : Program ((n + W) + (B + 1)), (tCount P : ℝ) ≤ stageCost hSC c bnd st δ η ∧
      ApproxOp P (stageOp st) (rsum st δ * η + st.Nq * δ) := by
  obtain ⟨P, hPt, hPa⟩ := stage_compile hSC st hst hδ0 hδ1 hη0 hη1 hW hWb
  refine ⟨P, hPt.trans ?_, ?_⟩
  · have hlam : 0 ≤ Real.logb 2 (2 / η) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hη0]; linarith)
    unfold stageCost
    have hsum : ∑ u, (c * bnd * LIUQSVTSIM.queries (segC st δ u).2 +
        cSeg hSC * LIUQSVTSIM.cliffordToffoli (segC st δ u).2 +
        cSeg hSC * Real.logb 2 (2 / η) * LIUQSVTSIM.rotations (segC st δ u).2) ≤
        (c * bnd + |cSeg hSC| * |C3| * ((st.a : ℝ) + 1) +
          |cSeg hSC| * |C3| * Real.logb 2 (2 / η)) * qsum st δ := by
      unfold qsum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      obtain ⟨-, -, hct, hrot, -, -⟩ := segC_good hst hδ0 hδ1 u
      set Q : ℝ := (LIUQSVTSIM.queries (segC st δ u).2 : ℝ)
      set CT : ℝ := (LIUQSVTSIM.cliffordToffoli (segC st δ u).2 : ℝ)
      set R : ℝ := (LIUQSVTSIM.rotations (segC st δ u).2 : ℝ)
      have hQ : 0 ≤ Q := Nat.cast_nonneg _
      have hCT : 0 ≤ CT := Nat.cast_nonneg _
      have hR : 0 ≤ R := Nat.cast_nonneg _
      have ha : (0 : ℝ) ≤ (st.a : ℝ) + 1 := by positivity
      have h1 : cSeg hSC * CT ≤ |cSeg hSC| * |C3| * ((st.a : ℝ) + 1) * Q :=
        calc cSeg hSC * CT ≤ |cSeg hSC| * CT := mul_le_mul_of_nonneg_right (le_abs_self _) hCT
          _ ≤ |cSeg hSC| * (|C3| * (((st.a : ℝ) + 1) * Q)) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              exact hct.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          _ = |cSeg hSC| * |C3| * ((st.a : ℝ) + 1) * Q := by ring
      have h2 : cSeg hSC * Real.logb 2 (2 / η) * R ≤
          |cSeg hSC| * |C3| * Real.logb 2 (2 / η) * Q :=
        calc cSeg hSC * Real.logb 2 (2 / η) * R ≤ |cSeg hSC| * Real.logb 2 (2 / η) * R := by
              apply mul_le_mul_of_nonneg_right _ hR
              exact mul_le_mul_of_nonneg_right (le_abs_self _) hlam
          _ ≤ |cSeg hSC| * Real.logb 2 (2 / η) * (|C3| * Q) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hrot.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hQ)
          _ = |cSeg hSC| * |C3| * Real.logb 2 (2 / η) * Q := by ring
      have e : (c * bnd + |cSeg hSC| * |C3| * ((st.a : ℝ) + 1) +
          |cSeg hSC| * |C3| * Real.logb 2 (2 / η)) * Q = c * bnd * Q +
            |cSeg hSC| * |C3| * ((st.a : ℝ) + 1) * Q +
            |cSeg hSC| * |C3| * Real.logb 2 (2 / η) * Q := by ring
      rw [e]
      linarith
    linarith
  · have e : ∑ u, ((LIUQSVTSIM.rotations (segC st δ u).2 : ℝ) * η + δ) =
        rsum st δ * η + st.Nq * δ := by
      unfold rsum
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [← e]
    exact hPa

/-- A stage's phase-free update is unitary. -/
lemma stageOp_mem {n : ℕ} {c bnd : ℝ} {B : ℕ} {st : Stage n} (hst : StageGood c B bnd st) :
    stageOp st ∈ unitaryGroup (Qubits n) ℂ := by
  unfold stageOp segProd
  refine mul_mem (mul_mem (realOp_transpose_mem_unitaryGroup hst.1) ?_)
    (realOp_mem_unitaryGroup hst.1)
  exact orderedProd_mem (fun u => expI_mem (hst.2.2 u).1 _) id

/-! ## The accumulated phase -/

lemma eI_add (a b : ℝ) : eI (a + b) = eI a * eI b := by
  unfold eI
  push_cast
  rw [add_mul, Complex.exp_add]

lemma eI_zero : eI 0 = 1 := by
  unfold eI
  simp

lemma norm_eI (Φ : ℝ) : ‖eI Φ‖ = 1 := by
  unfold eI
  exact Complex.norm_exp_ofReal_mul_I Φ

lemma norm_eI_smul_one_le {n : ℕ} (Φ : ℝ) : ‖eI Φ • (1 : Op n)‖ ≤ 1 := by
  rw [norm_smul, norm_eI, one_mul]
  exact norm_le_one_of_unitary (one_mem _)

lemma update_eq {n : ℕ} (st : Stage n) (W : Op n) : st.update W = eI st.φ • (stageOp st * W) :=
  rfl

lemma foldl_stage_smul {n : ℕ} (sts : List (Stage n)) (c : ℂ) (W : Op n) :
    sts.foldl (fun X st => stageOp st * X) (c • W) =
      c • sts.foldl (fun X st => stageOp st * X) W := by
  induction sts generalizing W with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.foldl_cons]
    rw [Matrix.mul_smul, ih]

lemma foldl_update {n : ℕ} (sts : List (Stage n)) (W : Op n) :
    sts.foldl (fun X st => st.update X) W =
      eI (sts.map Stage.φ).sum • sts.foldl (fun X st => stageOp st * X) W := by
  induction sts generalizing W with
  | nil => simp [eI_zero]
  | cons st rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, update_eq, foldl_stage_smul, smul_smul, eI_add, mul_comm (eI st.φ)]

lemma foldl_stage_mul {n : ℕ} (sts : List (Stage n)) (W : Op n) :
    sts.foldl (fun X st => stageOp st * X) W = sts.foldl (fun X st => stageOp st * X) 1 * W := by
  induction sts generalizing W with
  | nil => simp
  | cons st rest ih =>
    simp only [List.foldl_cons]
    rw [ih (stageOp st * W), ih (stageOp st * 1), Matrix.mul_one, Matrix.mul_assoc]

/-- **The ideal product with the phase pulled out** (p. 24: "Synthesize the accumulated phase
`Φ = Σφ_l + Σχ_j`"): the levels, then the corrections. -/
lemma planProd_split {n : ℕ} (lv cr : ℕ → Stage n) (k J : ℕ) :
    planProd ((List.range k).map lv ++ (List.range J).map cr) =
      (eI (((List.range k).map lv ++ (List.range J).map cr).map Stage.φ).sum • (1 : Op n)) *
        ((List.range J).foldl (fun X i => stageOp (cr i) * X) 1 *
          (List.range k).foldl (fun X i => stageOp (lv i) * X) 1) := by
  unfold planProd
  rw [foldl_update, List.foldl_append, foldl_stage_mul ((List.range J).map cr)]
  simp only [List.foldl_map]
  rw [smul_mul_assoc, one_mul]

lemma approxOp_mono {N w B : ℕ} {V : Program ((N + w) + (B + 1))} {G : Op N} {e e' : ℝ}
    (h : ApproxOp V G e) (he : e ≤ e') : ApproxOp V G e' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end

end QAlgLib.LIUUSYN
