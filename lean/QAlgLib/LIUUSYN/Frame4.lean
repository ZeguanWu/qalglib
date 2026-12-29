import QAlgLib.LIUUSYN.MainPart3
import QAlgLib.LIUSELECT.Approx3
import QAlgLib.LIUQSVTSIM.Main

/-!
# LIUUSYN, part 4: the frame of the whole circuit (proof)

Tools for assembling Theorem 4's circuit given the catalyst (App. E2 "Error analysis", p. 24;
p. 11 for the catalyst; p. 3 for Definition 1). All pieces act on the common frame
`(n + W) + (B + 1)`: the `n` data wires, `W` clean work wires and the catalyst on `B + 1` wires.
* `norm_lift`, `lift_sub`: a state placed on some wires, the other wires holding a fixed label, keeps
  its norm, and placing commutes with differences.
* `rgE`: the wires `((n + m) + w) + (B + 1)` of a piece (data, its own `m` ancillas, its `w` work
  wires, the catalyst) in the common frame, `m + w ≤ W`. `approxOp_regroup`: if the piece implements
  `Y` on `n + m` wires given the catalyst to error `e`, and `Y` implements `G` with `m` clean
  ancillas to error `δ` (Definition 1), the placed piece implements `G` given the catalyst to error
  `e + δ`.
* `approxOp_range`, `approxOp_ordered`: errors and T-counts add along a sequence of pieces.
* `epsApprox_wrap`: the catalyst prepared before the pieces and unprepared after them (part 1's
  `catalystComparison`); with `‖G − U‖ ≤ e'`, the whole program implements `U` in the sense of
  Definition 1 to error `e + 2δ_c + e'`.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open QAlgLib.LIUSELECT (inSt inSt_ket inSt_sum lift lift_apply act_embed_lift lift_ket9
  lift_sum_smul9 eq_sum_ket tensor_sum_left')
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Placed states -/

lemma lift_sub {k N : ℕ} (e : Fin k ↪ Fin N) (b : Qubits N) (s s' : State k) :
    lift e b (s - s') = lift e b s - lift e b s' := by
  ext x
  by_cases hx : Agree e b x
  · simp [lift_apply, hx]
  · simp [lift_apply, hx]

/-- **A placed state has the norm of the state.** -/
lemma norm_lift {k N : ℕ} (e : Fin k ↪ Fin N) (b : Qubits N) (s : State k) :
    ‖lift e b s‖ = ‖s‖ := by
  have h : ‖lift e b s‖ ^ 2 = ‖s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => Agree e b x)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x => ¬ Agree e b x), ‖lift e b s x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Finset.mem_filter] at hx
        rw [lift_apply, ite_eq_right hx.2, norm_zero, sq, mul_zero]
    rw [h0, add_zero]
    exact Finset.sum_nbij' (fun x => x ∘ e) (fun v => fill e v b)
      (fun _ _ => Finset.mem_univ _)
      (fun v _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, agree_fill e v b⟩)
      (fun x hx => fill_of_agree (Finset.mem_filter.1 hx).2) (fun v _ => fill_comp e v b)
      (fun x hx => by rw [lift_apply, ite_eq_left (Finset.mem_filter.1 hx).2])
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-! ## A piece in the common frame -/

section Regroup

variable {n m w W B : ℕ}

/-- The wires of a piece on `((n + m) + w) + (B + 1)` wires in the common frame
`(n + W) + (B + 1)`, `m + w ≤ W`: the data and the catalyst in place, the piece's `m` ancillas and
`w` work wires as the first `m + w` work wires. -/
def rgF (h : m + w ≤ W) (B : ℕ) (i : Fin (((n + m) + w) + (B + 1))) : Fin ((n + W) + (B + 1)) :=
  ⟨if (i : ℕ) < n + m + w then i else i + (W - (m + w)), by
    have := i.isLt
    split_ifs <;> omega⟩

lemma rgF_inj (h : m + w ≤ W) (B : ℕ) : Function.Injective (rgF (n := n) h B) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  simp only [rgF] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

/-- The placement as an embedding. -/
def rgE (h : m + w ≤ W) (B : ℕ) : Fin (((n + m) + w) + (B + 1)) ↪ Fin ((n + W) + (B + 1)) :=
  ⟨rgF h B, rgF_inj h B⟩

lemma rgE_q (h : m + w ≤ W) (i : Fin n) :
    rgE h B (Fin.castAdd (B + 1) (Fin.castAdd w (Fin.castAdd m i))) =
      Fin.castAdd (B + 1) (Fin.castAdd W i) := by
  apply Fin.ext
  have := i.isLt
  simp only [rgE, Function.Embedding.coeFn_mk, rgF, Fin.val_castAdd]
  rw [ite_eq_left (by omega)]

lemma rgE_m (h : m + w ≤ W) (j : Fin m) :
    rgE h B (Fin.castAdd (B + 1) (Fin.castAdd w (Fin.natAdd n j))) =
      Fin.castAdd (B + 1) (Fin.natAdd n (Fin.castLE (by omega) j : Fin W)) := by
  apply Fin.ext
  have := j.isLt
  simp only [rgE, Function.Embedding.coeFn_mk, rgF, Fin.val_castAdd, Fin.val_natAdd,
    Fin.val_castLE]
  rw [ite_eq_left (by omega)]

lemma rgE_w (h : m + w ≤ W) (j : Fin w) :
    rgE h B (Fin.castAdd (B + 1) (Fin.natAdd (n + m) j)) =
      Fin.castAdd (B + 1) (Fin.natAdd n (Fin.castLE h (Fin.natAdd m j))) := by
  apply Fin.ext
  have := j.isLt
  simp only [rgE, Function.Embedding.coeFn_mk, rgF, Fin.val_castAdd, Fin.val_natAdd,
    Fin.val_castLE]
  rw [ite_eq_left (by omega)]
  omega

lemma rgE_c (h : m + w ≤ W) (l : Fin (B + 1)) :
    rgE h B (Fin.natAdd ((n + m) + w) l) = Fin.natAdd (n + W) l := by
  apply Fin.ext
  simp only [rgE, Function.Embedding.coeFn_mk, rgF, Fin.val_natAdd]
  rw [ite_eq_right (by omega)]
  omega

lemma fill_rg (h : m + w ≤ W) (z : Qubits n) (k : Qubits (B + 1)) :
    fill (rgE h B) (Fin.append (Fin.append (Fin.append z (0 : Qubits m)) (0 : Qubits w)) k) 0 =
      Fin.append (Fin.append z (0 : Qubits W)) k := by
  have hC : Fin.append (Fin.append z (0 : Qubits W)) k ∘ rgE h B =
      Fin.append (Fin.append (Fin.append z (0 : Qubits m)) (0 : Qubits w)) k := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [Function.comp_apply, rgE_q, Fin.append_left]
        · simp only [Function.comp_apply, rgE_m, Fin.append_left, Fin.append_right,
            Pi.zero_apply]
      · simp only [Function.comp_apply, rgE_w, Fin.append_left, Fin.append_right,
          Pi.zero_apply]
    · simp only [Function.comp_apply, rgE_c, Fin.append_right]
  have hA : Agree (rgE h B) 0 (Fin.append (Fin.append z (0 : Qubits W)) k) := by
    intro j hj
    revert hj
    refine Fin.addCases (fun j => ?_) (fun l => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun q => ?_) j
      · intro hj
        exact absurd (rgE_q h i) (hj _)
      · intro _
        simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
    · intro hj
      exact absurd (rgE_c h l) (hj _)
  rw [← hC, fill_of_agree hA]

/-- The input of the piece, placed in the common frame, is the input of the frame. -/
lemma lift_rg_inSt (h : m + w ≤ W) (x : State n) :
    lift (rgE h B) 0 (inSt w B (tensor x (ket (0 : Qubits m)))) = inSt W B x := by
  have hx := eq_sum_ket x
  have e1 : tensor x (ket (0 : Qubits m)) = ∑ z, x z • ket (Fin.append z (0 : Qubits m)) := by
    conv_lhs => rw [hx]
    rw [tensor_sum_left']
    simp only [tensor_smul_left, tensor_ket]
  rw [e1, inSt_sum, lift_sum_smul9]
  conv_rhs => rw [hx, inSt_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [inSt_ket, inSt_ket, lift_sum_smul9]
  simp only [lift_ket9, fill_rg]

/-- **A piece in the common frame** (App. E2 "Error analysis", p. 24): a piece that implements `Y`
on `n + m` wires given the catalyst to error `e`, where `Y` implements `G` with `m` clean ancillas
to error `δ`, implements `G` in the common frame to error `e + δ`. -/
theorem approxOp_regroup {X : Program (((n + m) + w) + (B + 1))} {Y : Op (n + m)} {G : Op n}
    {e δ : ℝ} (h : m + w ≤ W) (hX : ApproxOp X Y e) (hY : ImplementsWithin Y G δ) :
    ApproxOp (Circuit.mapWires (rgE h B) X) G (e + δ) := by
  intro x
  obtain ⟨-, hpt⟩ := (pointwiseForm_claim n m Y G δ).1 hY
  have e1 : act (progOp (Circuit.mapWires (rgE h B) X)) (inSt W B x) =
      lift (rgE h B) 0 (act (progOp X) (inSt w B (tensor x (ket (0 : Qubits m))))) := by
    rw [progOp_mapWires, ← lift_rg_inSt (B := B) h x, act_embed_lift]
  have e2 : inSt W B (act G x) =
      lift (rgE h B) 0 (inSt w B (tensor (act G x) (ket (0 : Qubits m)))) :=
    (lift_rg_inSt (B := B) h (act G x)).symm
  rw [e1, e2, ← lift_sub, norm_lift]
  have h1 := hX (tensor x (ket (0 : Qubits m)))
  rw [norm_tensor, norm_ket, mul_one] at h1
  have h2 : ‖inSt w B (act Y (tensor x (ket (0 : Qubits m)))) -
      inSt w B (tensor (act G x) (ket (0 : Qubits m)))‖ ≤ δ * ‖x‖ := by
    rw [inSt_sub, norm_inSt]
    exact hpt x
  calc _ = ‖(act (progOp X) (inSt w B (tensor x (ket (0 : Qubits m)))) -
          inSt w B (act Y (tensor x (ket (0 : Qubits m))))) +
        (inSt w B (act Y (tensor x (ket (0 : Qubits m)))) -
          inSt w B (tensor (act G x) (ket (0 : Qubits m))))‖ := by
        congr 1
        abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ e * ‖x‖ + δ * ‖x‖ := add_le_add h1 h2
    _ = (e + δ) * ‖x‖ := by ring

end Regroup

/-! ## Sequences of pieces -/

section Seq

variable {n W B : ℕ}

lemma tCount_flatMap_range (P : ℕ → Program ((n + W) + (B + 1))) :
    ∀ k : ℕ, tCount ((List.range k).flatMap P) = ∑ i ∈ Finset.range k, tCount (P i)
  | 0 => by simp [tCount_nil]
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, tCount_append, tCount_flatMap_range P k,
      Finset.sum_range_succ]
    simp

/-- **Pieces in sequence** (p. 3: errors add under composition): the pieces `P i`, `i < k`, run in
order, implement the ordered product of their targets to the sum of their errors. -/
theorem approxOp_range (P : ℕ → Program ((n + W) + (B + 1))) (M : ℕ → Op n) (e : ℕ → ℝ) :
    ∀ k : ℕ, (∀ i, i < k → ApproxOp (P i) (M i) (e i)) → (∀ i, i < k → ‖M i‖ ≤ 1) →
      (∀ i, i < k → 0 ≤ e i) →
      ApproxOp ((List.range k).flatMap P) ((List.range k).foldl (fun X i => M i * X) 1)
          (∑ i ∈ Finset.range k, e i) ∧
        ‖(List.range k).foldl (fun X i => M i * X) 1‖ ≤ 1
  | 0 => fun _ _ _ => by
    simp only [List.range_zero, List.flatMap_nil, List.foldl_nil, Finset.range_zero,
      Finset.sum_empty]
    exact ⟨approxOp_nil, norm_le_one_of_unitary (one_mem _)⟩
  | k + 1 => fun h hM he => by
    obtain ⟨ih, ihn⟩ := approxOp_range P M e k (fun i hi => h i (by omega))
      (fun i hi => hM i (by omega)) (fun i hi => he i (by omega))
    rw [List.range_succ, List.flatMap_append, List.foldl_append, Finset.sum_range_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons,
      List.foldl_nil]
    refine ⟨approxOp_append ih (h k (by omega)) ihn (he k (by omega)), ?_⟩
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have h1 := hM k (by omega)
    have h2 := norm_nonneg ((List.range k).foldl (fun X i => M i * X) (1 : Op n))
    nlinarith

/-- **The segments of a stage in sequence**: segment `0` first, as in the ordered product
`∏_u e^{it_uK_u}` (E4). -/
theorem approxOp_ordered {ι : Type*} (V : ι → Op n) :
    ∀ {N : ℕ} (g : Fin N → ι) (P : Fin N → Program ((n + W) + (B + 1))) (e : Fin N → ℝ),
      (∀ i, ApproxOp (P i) (V (g i)) (e i)) → (∀ i, ‖V (g i)‖ ≤ 1) → (∀ i, 0 ≤ e i) →
        ApproxOp (List.ofFn P).flatten (LIUQDRIFT.orderedProd V g) (∑ i, e i) ∧
          ‖LIUQDRIFT.orderedProd V g‖ ≤ 1 ∧
          tCount (List.ofFn P).flatten = ∑ i, tCount (P i)
  | 0, g, P, e, _, _, _ => by
    simp only [List.ofFn_zero, List.flatten_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨approxOp_nil, norm_le_one_of_unitary (one_mem _), tCount_nil⟩
  | N + 1, g, P, e, h, hV, he => by
    obtain ⟨ih, ihn, iht⟩ := approxOp_ordered V (Fin.init g) (fun i => P (Fin.castSucc i))
      (fun i => e (Fin.castSucc i)) (fun i => h _) (fun i => hV _) (fun i => he _)
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    refine ⟨approxOp_append ih (h (Fin.last N)) ihn (he _), ?_, ?_⟩
    · show ‖V (g (Fin.last N)) * LIUQDRIFT.orderedProd V (Fin.init g)‖ ≤ 1
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      have h1 := hV (Fin.last N)
      have h2 := norm_nonneg (LIUQDRIFT.orderedProd V (Fin.init g))
      nlinarith
    · rw [tCount_append, iht]

end Seq

/-! ## The catalyst prepared once -/

section Wrap

variable {n : ℕ}

lemma lift_assoc_tensor {W c : ℕ} (ψ : State n) :
    lift (LIUQSVTSIM.assocW n W c) 0
        (tensor (tensor ψ (ket (0 : Qubits W))) (ket (0 : Qubits c))) =
      tensor ψ (ket (0 : Qubits (W + c))) := by
  have hψ := eq_sum_ket ψ
  conv_lhs => rw [hψ]
  conv_rhs => rw [hψ]
  simp only [tensor_sum_left', tensor_smul_left, tensor_ket, lift_sum_smul9, lift_ket9,
    LIUSELECT.fill_assocW, LIUSELECT.append_zero9]

/-- **All extra wires clean** (Definition 1): a pointwise bound on `x ⊗ |0^W⟩ ⊗ |0^c⟩` is an
implementation with the `W + c` ancillas regrouped. -/
theorem implementsWithin_assoc {W c : ℕ} {M : Op ((n + W) + c)} {G : Op n} {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ x : State n,
      ‖act M (tensor (tensor x (ket (0 : Qubits W))) (ket (0 : Qubits c))) -
          tensor (tensor (act G x) (ket (0 : Qubits W))) (ket (0 : Qubits c))‖ ≤ e * ‖x‖) :
    ImplementsWithin (embed (LIUQSVTSIM.assocW n W c) M) G e := by
  refine (pointwiseForm_claim n (W + c) _ G e).2 ⟨he, fun ψ => ?_⟩
  rw [← lift_assoc_tensor (W := W) (c := c) ψ, act_embed_lift,
    ← lift_assoc_tensor (W := W) (c := c) (act G ψ), ← lift_sub, norm_lift]
  exact h ψ

/-- **The catalyst prepared once** (p. 11; App. E2 "Error analysis", p. 24): the preparation `P`
on the catalyst wires, the program `V`, then `P†`; if `V` implements `G` given the catalyst to
error `e`, `P` prepares the catalyst to error `δ_c` and `‖G − U‖ ≤ e'`, the whole program
implements `U` with all `W + (B + 1)` extra wires clean (Definition 1) to error `e + 2δ_c + e'`,
with `2ℓ_P + ℓ_V` T gates. -/
theorem epsApprox_wrap {W B : ℕ} {V : Program ((n + W) + (B + 1))} {G U : Op n} {e e' δc : ℝ}
    (hV : ApproxOp V G e) (hG : ‖G‖ ≤ 1) (hGU : ‖G - U‖ ≤ e') (he : 0 ≤ e) (he' : 0 ≤ e')
    (hδ : 0 ≤ δc) (P : Program (B + 1))
    (hP : ‖act (progOp P) (ket (0 : Qubits (B + 1))) - LIUSELECT.catalyst B‖ ≤ δc) :
    EpsApprox U (e + 2 * δc + e') (2 * tCount P + tCount V) (W + (B + 1)) := by
  set P' : Program ((n + W) + (B + 1)) := Circuit.mapWires (Fin.natAddEmb (n + W)) P with hP'
  set Pa : Program ((n + W) + (B + 1)) :=
    Circuit.mapWires (Fin.natAddEmb (n + W)) (LIUSELECT.adjProg P) with hPa
  refine ⟨Circuit.mapWires (LIUQSVTSIM.assocW n W (B + 1)) (P' ++ V ++ Pa), ?_, ?_⟩
  · rw [tCount_mapWires, tCount_append, tCount_append, hP', hPa, tCount_mapWires, tCount_mapWires,
      LIUSELECT.tCount_adjProg]
    ring
  · rw [progOp_mapWires]
    have hop : progOp (P' ++ V ++ Pa) =
        onLast (n + W) (progOp P)ᴴ * progOp V * onLast (n + W) (progOp P) := by
      rw [progOp_append, progOp_append, hP', hPa, progOp_mapWires, progOp_mapWires,
        LIUSELECT.progOp_adjProg, ← Matrix.mul_assoc]
      rfl
    have hcat := catalystComparison n W (B + 1) (progOp V) G (progOp P) (LIUSELECT.catalyst B) e
      δc (progOp_mem_unitaryGroup V) (progOp_mem_unitaryGroup P) hG (fun x => hV x) hP
    refine implementsWithin_assoc (by positivity) fun x => ?_
    rw [hop]
    have h1 := hcat x
    have h2 : ‖tensor (tensor (act G x) (ket (0 : Qubits W))) (ket (0 : Qubits (B + 1))) -
        tensor (tensor (act U x) (ket (0 : Qubits W))) (ket (0 : Qubits (B + 1)))‖ ≤ e' * ‖x‖ := by
      rw [← tensor_sub_left', ← tensor_sub_left', norm_tensor, norm_tensor, norm_ket, norm_ket,
        mul_one, mul_one, ← act_sub_apply]
      exact (norm_act_le' _ _).trans (mul_le_mul_of_nonneg_right hGU (norm_nonneg _))
    calc _ = ‖(act (onLast (n + W) (progOp P)ᴴ * progOp V * onLast (n + W) (progOp P))
              (tensor (tensor x (ket (0 : Qubits W))) (ket (0 : Qubits (B + 1)))) -
            tensor (tensor (act G x) (ket (0 : Qubits W))) (ket (0 : Qubits (B + 1)))) +
          (tensor (tensor (act G x) (ket (0 : Qubits W))) (ket (0 : Qubits (B + 1))) -
            tensor (tensor (act U x) (ket (0 : Qubits W))) (ket (0 : Qubits (B + 1))))‖ := by
          congr 1
          abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ (e + 2 * δc) * ‖x‖ + e' * ‖x‖ := add_le_add h1 h2
      _ = (e + 2 * δc + e') * ‖x‖ := by ring

end Wrap

end

end QAlgLib.LIUUSYN
