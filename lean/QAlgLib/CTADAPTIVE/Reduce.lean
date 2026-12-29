import QAlgLib.CTADAPTIVE.Average
import QAlgLib.CTADAPTIVE.Inject
import QAlgLib.CTADAPTIVE.Wires

/-!
# CTADAPTIVE: the reduction, for any pure input (the proof of Claim 4.5)

GKW24 p. 24. From the good branch `r` of `exists_good`:
* (65): `|φ⟩ ∝ (I ⊗ ⟨0^a|) v_r` has `|⟨φ|ψ⟩|² ≥ F_r ≥ 1 − 6ε`, so `½‖|ψ⟩⟨ψ| − |φ⟩⟨φ|‖₁ ≤ √(6ε)`
  (`traceDist_zeroPart`);
* the word of the postselected circuit (`fullWord`): dummy T gates on an ancilla in the state `|0⟩`
  up to exactly `t` T gates (footnote 29), then the branch `r`, then the projection of all ancillas
  to `|0⟩`. The ancilla of the dummy gates is a new one, so that there is one if `a = 0`;
* gate injection (`compile`) turns this word into the circuit `𝒞`.

`reduction` is the result for a circuit `ℬ` on `N` qubits and any pure input `χ`. Claim 4.5 is the
case `χ = |0^n⟩`, and Claim 4.11 uses `χ = |ι⟩`.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.DENSITY QAlgLib.TRACEDIST
open scoped ENNReal InnerProductSpace

noncomputable section

variable {N a t : ℕ}

/-! ### The part of a state with all ancillas in `|0⟩` -/

/-- `(I ⊗ ⟨0^a|) v`. -/
def zeroPart (v : State (N + a)) : State N :=
  WithLp.toLp 2 fun x => v (Fin.append x 0)

lemma zeroPart_apply (v : State (N + a)) (x : Qubits N) : zeroPart v x = v (Fin.append x 0) :=
  rfl

/-- `⟨v|ψ, 0^a⟩ = ⟨(I ⊗ ⟨0^a|) v|ψ⟩`. -/
lemma inner_tensor_zero (v : State (N + a)) (ψ : State N) :
    ⟪v, tensor ψ (ket 0)⟫_ℂ = ⟪zeroPart v, ψ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, sum_qubits_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single 0 (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [QPE.tensor_apply_append, ket_apply, ite_eq_left rfl, mul_one]
    rfl
  · rw [QPE.tensor_apply_append, ket_apply, ite_eq_right hy, mul_zero, inner_zero_right]

lemma norm_zeroPart_le (v : State (N + a)) : ‖zeroPart v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_qubits_add]
  exact Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (f := fun y => ‖v (Fin.append x y)‖ ^ 2) (fun y _ => sq_nonneg _)
      (Finset.mem_univ 0)

/-- **(65)**: if `|⟨v|ψ, 0^a⟩|² ≥ δ ‖v‖²` with `δ > 0`, the state `φ` along `(I ⊗ ⟨0^a|) v` has
`½‖|ψ⟩⟨ψ| − |φ⟩⟨φ|‖₁ ≤ √(1 − δ)`. A factor `c` does not matter. -/
lemma traceDist_zeroPart {v : State (N + a)} (hv : v ≠ 0) {ψ : State N} (hψ : ‖ψ‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (h : δ * ‖v‖ ^ 2 ≤ ‖⟪v, tensor ψ (ket 0)⟫_ℂ‖ ^ 2) {c : ℂ} (hc : c ≠ 0) :
    c • zeroPart v ≠ 0 ∧
      traceDist (ketbra ψ) (ketbra (unitOf (c • zeroPart v))) ≤ Real.sqrt (1 - δ) := by
  have hv0 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hz : zeroPart v ≠ 0 := fun h0 => by
    rw [inner_tensor_zero, h0, inner_zero_left, norm_zero] at h
    nlinarith [mul_pos hδ hv0]
  have hcz := smul_ne_zero hc hz
  refine ⟨hcz, ?_⟩
  rw [(TRACEDIST.pureStates_claim _ ψ (unitOf (c • zeroPart v)) hψ (norm_unitOf hcz)).2.2]
  refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
  have hn : 0 < ‖c • zeroPart v‖ ^ 2 := pow_pos (norm_pos_iff.2 hcz) 2
  have h1 : ‖⟪ψ, unitOf (c • zeroPart v)⟫_ℂ‖ ^ 2 * ‖c • zeroPart v‖ ^ 2 =
      ‖c‖ ^ 2 * ‖⟪zeroPart v, ψ⟫_ℂ‖ ^ 2 := by
    rw [unitOf, inner_smul_right, inner_smul_right, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      norm_norm, norm_inner_symm, mul_pow, inv_pow, mul_right_comm, inv_mul_cancel₀ hn.ne', one_mul,
      mul_pow]
  rw [inner_tensor_zero] at h
  have h2 := norm_zeroPart_le v
  have h3 : ‖c • zeroPart v‖ ^ 2 = ‖c‖ ^ 2 * ‖zeroPart v‖ ^ 2 := by rw [norm_smul, mul_pow]
  refine le_of_mul_le_mul_right ?_ hn
  rw [h1, h3, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 hδ.le).trans h) (sq_nonneg _)

/-! ### The word of the postselected circuit -/

/-- The wires of the branch inside the register with one more ancilla. -/
def up (N a : ℕ) : Fin (N + a) ↪ Fin (N + (a + 1)) :=
  Fin.castSuccEmb

/-- Dummy T gates on the new ancilla, the branch, the projection of all ancillas to `|0⟩`. -/
def fullWord (t : ℕ) (W : List (Step (N + a))) : List (Step (N + (a + 1))) :=
  List.replicate (t - stepsT W) (.gate ⟨.T, AA.wire (Fin.last (N + a))⟩) ++
    (W.map (Step.mapWires (up N a)) ++
      (List.finRange (a + 1)).map fun i => .meas (Fin.natAdd N i) 0)

/-- Footnote 29: the word has exactly `t` T gates. -/
lemma stepsT_fullWord {W : List (Step (N + a))} (h : stepsT W ≤ t) : stepsT (fullWord t W) = t := by
  have h1 : stepsT (List.replicate (t - stepsT W)
      (Step.gate ⟨CTGate.T, AA.wire (Fin.last (N + a))⟩)) = t - stepsT W := by
    rw [stepsT, List.countP_replicate]
    rfl
  have h2 : stepsT ((List.finRange (a + 1)).map fun i => Step.meas (Fin.natAdd N i) 0) = 0 := by
    rw [stepsT, List.countP_map, List.countP_eq_zero]
    intro i _
    simp [Step.isT]
  rw [fullWord, stepsT_append, stepsT_append, h1, h2, stepsT_mapWires]
  omega

/-- Dummy T gates do nothing: their qubit is in the state `|0⟩`. -/
lemma act_dummy (k : ℕ) {φ : State N} {p : Fin N} (h : ∀ z : Qubits N, z p ≠ 0 → φ z = 0) :
    act (stepsOp (List.replicate k (Step.gate ⟨CTGate.T, AA.wire p⟩))) φ = φ := by
  induction k with
  | zero =>
    rw [List.replicate_zero, stepsOp, act_one]
    rfl
  | succ k ih =>
    have h1 : act (Step.gate ⟨CTGate.T, AA.wire p⟩ : Step N).op φ = φ := by
      ext z
      refine (act_T (AA.wire p) φ z).trans ?_
      by_cases hz : z p = 0
      · rw [show z (AA.wire p 0) = 0 from hz]
        exact one_mul _
      · rw [h z hz, mul_zero]
    rw [List.replicate_succ, stepsOp, AA.act_mul_apply, h1, ih]

/-- Projections of the qubits `L` to `|0⟩`. -/
lemma act_projections (L : List (Fin N)) : ∀ (φ : State N) (z : Qubits N),
    act (stepsOp (L.map fun p => Step.meas p 0)) φ z = if ∀ p ∈ L, z p = 0 then φ z else 0 := by
  induction L with
  | nil =>
    intro φ z
    rw [List.map_nil, stepsOp, act_one, ite_eq_left (by simp)]
    rfl
  | cons p L ih =>
    intro φ z
    rw [List.map_cons, stepsOp, AA.act_mul_apply, ih]
    change (if ∀ p ∈ L, z p = 0 then act (embed (AA.wire p) (proj ![0])) φ z else 0) = _
    rw [act_meas]
    by_cases h1 : z p = 0 <;> by_cases h2 : ∀ p ∈ L, z p = 0 <;> simp [h1, h2]

/-- One more ancilla in the state `|0⟩`. -/
lemma tensor_zero_succ (χ : State N) : tensor χ (ket (0 : Qubits (a + 1))) =
    WithLp.toLp 2 fun z : Qubits (N + (a + 1)) =>
      tensor χ (ket (0 : Qubits a)) (z ∘ up N a) * if z (Fin.last (N + a)) = 0 then 1 else 0 := by
  ext z
  change χ (fun i => z (Fin.castAdd (a + 1) i)) * ket 0 (fun j => z (Fin.natAdd N j)) =
    χ (fun i => z (Fin.castAdd (a + 1) i)) * ket 0 (fun j : Fin a => z (Fin.natAdd N j).castSucc) *
      if z (Fin.last (N + a)) = 0 then 1 else 0
  have h : (fun j : Fin (a + 1) => z (Fin.natAdd N j)) = 0 ↔
      (fun j : Fin a => z (Fin.natAdd N j).castSucc) = 0 ∧ z (Fin.last (N + a)) = 0 := by
    rw [funext_iff, funext_iff]
    exact Fin.forall_fin_succ'
  rw [mul_assoc, ket_apply, ket_apply]
  by_cases h1 : (fun j : Fin a => z (Fin.natAdd N j).castSucc) = 0 <;>
    by_cases h2 : z (Fin.last (N + a)) = 0 <;> simp [h, h2]

/-- The word sends `χ ⊗ |0⟩` to `(I ⊗ ⟨0^a|) v ⊗ |0⟩`, where `v` is the state of the branch. -/
lemma act_fullWord (t : ℕ) (W : List (Step (N + a))) (χ : State N) :
    act (stepsOp (fullWord t W)) (tensor χ (ket 0)) =
      tensor (zeroPart (act (stepsOp W) (tensor χ (ket 0)))) (ket 0) := by
  have h1 : act (stepsOp (List.replicate (t - stepsT W)
      (Step.gate ⟨CTGate.T, AA.wire (Fin.last (N + a))⟩ : Step (N + (a + 1)))))
        (tensor χ (ket (0 : Qubits (a + 1)))) = tensor χ (ket 0) := by
    refine act_dummy _ fun z hz => ?_
    rw [tensor_apply, ket_apply, ite_eq_right fun h => hz ?_, mul_zero]
    exact congrFun h (Fin.last a)
  have h2 : (List.finRange (a + 1)).map (fun i => Step.meas (Fin.natAdd N i) 0) =
      ((List.finRange (a + 1)).map (Fin.natAdd N)).map fun p => Step.meas p 0 := by
    rw [List.map_map]
    rfl
  rw [fullWord, stepsOp_append, stepsOp_append, AA.act_mul_apply, AA.act_mul_apply, h1,
    stepsOp_mapWires, tensor_zero_succ, APPROXREFL.act_embed_factor _ _ _ _ fun w w' h => by
      rw [h (Fin.last (N + a)) fun i => (Fin.castSucc_lt_last i).ne], h2]
  ext z
  rw [act_projections]
  change (if _ then act (stepsOp W) (tensor χ (ket 0)) (z ∘ up N a) *
      (if z (Fin.last (N + a)) = 0 then 1 else 0) else 0) =
    act (stepsOp W) (tensor χ (ket 0)) (Fin.append (fun i => z (Fin.castAdd (a + 1) i)) 0) *
      ket 0 (fun j => z (Fin.natAdd N j))
  have h3 : (∀ p ∈ (List.finRange (a + 1)).map (Fin.natAdd N), z p = 0) ↔
      (fun j => z (Fin.natAdd N j)) = 0 := by
    rw [funext_iff]
    simp
  rw [ket_apply]
  simp only [h3]
  by_cases h4 : (fun j => z (Fin.natAdd N j)) = 0
  · have h5 : z ∘ up N a = Fin.append (fun i => z (Fin.castAdd (a + 1) i)) 0 := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        rfl
      · rw [Fin.append_right]
        exact congrFun h4 j.castSucc
    have h6 : z (Fin.last (N + a)) = 0 := congrFun h4 (Fin.last a)
    rw [ite_eq_left h4, ite_eq_left h4, h5, ite_eq_left h6]
  · rw [ite_eq_right h4, ite_eq_right h4, mul_zero]

/-! ### The register of the postselected circuit -/

/-- The input qubits and the ancillas in the register `n + t + b` of `𝒞`. -/
def dataWires (N t b : ℕ) : Fin (N + b) ↪ Fin (N + t + b) where
  toFun := Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd t i)) fun j => Fin.natAdd (N + t) j
  inj' x y := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) y <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd] <;> omega

/-- The magic states in the register `n + t + b` of `𝒞`. -/
def magicWires (N t b : ℕ) : Fin t ↪ Fin (N + t + b) :=
  (Fin.natAddEmb N).trans (Fin.castAddEmb b)

lemma dataWires_castAdd (N t b : ℕ) (i : Fin N) :
    dataWires N t b (Fin.castAdd b i) = Fin.castAdd b (Fin.castAdd t i) := by
  change Fin.addCases (motive := fun _ => Fin (N + t + b))
    (fun i => Fin.castAdd b (Fin.castAdd t i)) (fun j => Fin.natAdd (N + t) j) (Fin.castAdd b i) = _
  rw [Fin.addCases_left]

lemma dataWires_natAdd (N t b : ℕ) (j : Fin b) :
    dataWires N t b (Fin.natAdd N j) = Fin.natAdd (N + t) j := by
  change Fin.addCases (motive := fun _ => Fin (N + t + b))
    (fun i => Fin.castAdd b (Fin.castAdd t i)) (fun j => Fin.natAdd (N + t) j) (Fin.natAdd N j) = _
  rw [Fin.addCases_right]

lemma dataWires_ne_magicWires (N t b : ℕ) (i : Fin (N + b)) (j : Fin t) :
    dataWires N t b i ≠ magicWires N t b j := by
  have hj : (magicWires N t b j : ℕ) = N + j := rfl
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [dataWires_castAdd, Ne, Fin.ext_iff, hj, Fin.val_castAdd, Fin.val_castAdd]
    omega
  · rw [dataWires_natAdd, Ne, Fin.ext_iff, hj, Fin.val_natAdd]
    omega

/-- The input `χ ⊗ |T⟩^{⊗t} ⊗ |0^b⟩`. -/
lemma reg_univ (b : ℕ) (v : State N) :
    reg (dataWires N t b) (magicWires N t b) (tensor v (ket 0)) Finset.univ =
      tensor (tensor v (magic t)) (ket 0) := by
  ext z
  change v (fun i => z (dataWires N t b (Fin.castAdd b i))) *
      ket 0 (fun j => z (dataWires N t b (Fin.natAdd N j))) *
        ∏ j, magicAmp (j ∈ Finset.univ) (z (magicWires N t b j)) =
    v (fun i => z (Fin.castAdd b (Fin.castAdd t i))) *
      (∏ j, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ω ^ (z (magicWires N t b j) : ℕ)) *
        ket 0 (fun j => z (Fin.natAdd (N + t) j))
  simp only [dataWires_castAdd, dataWires_natAdd, magicAmp, Finset.mem_univ, ite_true]
  ring

/-- The output `v ⊗ |0^t⟩ ⊗ |0^b⟩`. -/
lemma reg_empty (b : ℕ) (v : State N) :
    reg (dataWires N t b) (magicWires N t b) (tensor v (ket 0)) ∅ =
      tensor (tensor v (ket 0)) (ket 0) := by
  ext z
  change v (fun i => z (dataWires N t b (Fin.castAdd b i))) *
      ket 0 (fun j => z (dataWires N t b (Fin.natAdd N j))) *
        ∏ j, magicAmp (j ∈ (∅ : Finset (Fin t))) (z (magicWires N t b j)) =
    v (fun i => z (Fin.castAdd b (Fin.castAdd t i))) *
      ket 0 (fun j => z (magicWires N t b j)) * ket 0 (fun j => z (Fin.natAdd (N + t) j))
  have h : ∏ j, magicAmp (j ∈ (∅ : Finset (Fin t))) (z (magicWires N t b j)) =
      ket 0 (fun j => z (magicWires N t b j)) := by
    simp only [magicAmp, Finset.notMem_empty, ite_false]
    rw [ket_apply, Finset.prod_ite_zero, Finset.prod_const_one]
    simp only [Finset.mem_univ, true_imp_iff, funext_iff]
    rfl
  simp only [dataWires_castAdd, dataWires_natAdd, h]
  ring

/-! ### The reduction -/

/-- **The reduction** (the proof of Claim 4.5), for a circuit `ℬ`, a pure input `χ` and a bound `x`
on the expected number of T gates on this input; `t` is the integer part of `2x`. -/
theorem reduction {ℬ : AdaptiveCircuit N a} {χ ψ : State N} {ε : ℝ} {x : ℝ≥0∞} (h : ℬ.Halts)
    (hχ : ‖χ‖ = 1) (hψ : ‖ψ‖ = 1) (hε : ε < 1 / 6)
    (hd : traceDist (ℬ.map (ketbra χ)) (kron (ketbra ψ) (proj 0)) ≤ ε)
    (hT : ℬ.expT (ketbra χ) ≤ x) (ht : IsFloor t (2 * x)) :
    ∃ (a' : ℕ) (𝒞 : PostCircuit (N + t + a')) (φ : State N), ‖φ‖ = 1 ∧ 𝒞.Maps χ φ ∧
      traceDist (ketbra ψ) (ketbra φ) ≤ Real.sqrt (6 * ε) := by
  have hx : x ≠ ⊤ := by
    rintro rfl
    have h1 := ht.2
    rw [ENNReal.mul_top two_ne_zero] at h1
    exact not_top_lt h1
  obtain ⟨r, hv, hTr, hF⟩ := AdaptiveCircuit.exists_good h hχ hψ (by linarith) hd hx hT
  obtain ⟨W, hW⟩ : ∃ W, ℬ.branch r = some W := by
    cases hb : ℬ.branch r with
    | none =>
      refine absurd ?_ hv
      rw [AdaptiveCircuit.out, ℬ.kraus_of_none hb, act_zero]
      rfl
    | some W => exact ⟨W, rfl⟩
  have hWt : stepsT W ≤ t := by
    have h1 := hTr.trans_lt ht.2
    rw [ℬ.branchT_of_branch hW] at h1
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h1)
  have hvW : ℬ.out χ r = act (stepsOp W) (tensor χ (ket 0)) := by
    rw [AdaptiveCircuit.out, ℬ.kraus_of_branch hW]
  obtain ⟨𝒞, c, hc, hC⟩ := compile (dataWires_ne_magicWires N t (a + 1)) (fullWord t W) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin, stepsT_fullWord hWt])
  obtain ⟨hz, hD⟩ := traceDist_zeroPart hv hψ (δ := 1 - 6 * ε) (by linarith) hF hc
  rw [sub_sub_cancel] at hD
  refine ⟨a + 1, 𝒞, unitOf (c • zeroPart (ℬ.out χ r)), norm_unitOf hz, ?_, hD⟩
  have hact := hC (tensor χ (ket 0))
  rw [reg_univ, act_fullWord, reg_empty, ← hvW, ← tensor_smul_left, ← tensor_smul_left] at hact
  have hin : ‖tensor (tensor χ (magic t)) (ket (0 : Qubits (a + 1)))‖ = 1 := by
    rw [norm_tensor, norm_tensor, hχ, norm_magic, norm_ket, one_mul, one_mul]
  have hout : ‖tensor (tensor (c • zeroPart (ℬ.out χ r)) (ket (0 : Qubits t)))
      (ket (0 : Qubits (a + 1)))‖ = ‖c • zeroPart (ℬ.out χ r)‖ := by
    rw [norm_tensor, norm_tensor, norm_ket, norm_ket, mul_one, mul_one]
  rw [PostCircuit.Maps, run_eq 𝒞 _ hin (by
    rw [hact, ← norm_ne_zero_iff, hout]
    exact norm_ne_zero_iff.2 hz), hact, unitOf, hout, unitOf]
  simp only [tensor_smul_left]

/-- **Claim 4.5**: the case `χ = |0^n⟩`. -/
theorem claim_4_5 : Claim_4_5 := fun n a 𝒜 ψ ε t h hψ hε hP ht => by
  rw [AdaptiveCircuit.Prepares, ← ketbra_ket] at hP
  obtain ⟨a', 𝒞, φ, hφ, hm, hd⟩ := reduction h (norm_ket 0) hψ hε hP
    (by rw [ketbra_ket]; exact le_refl 𝒜.T0) ht
  exact ⟨𝒞.numPost, a', 𝒞, φ, rfl, hφ, hm, hd⟩

end

end QAlgLib.CTADAPTIVE
