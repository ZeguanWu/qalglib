import QAlgLib.CTADAPTIVE.Channel
import QAlgLib.CTADAPTIVE.Wires
import QAlgLib.DIAMOND.Output
import QAlgLib.MCGATE.Basic

/-!
# CTADAPTIVE: the circuit `I ⊗ 𝒜` (Eq. (54) and Fact 4.10)

The branches of `I ⊗ 𝒜` are those of `𝒜` on the wires of its second register (`idTensor_branch`), so
the reduced Kraus operators are `1 ⊗ k_r` (`red_idTensor`), and a branch acts on each block of the
input, with respect to the first register, as in `𝒜` (`red_idTensor_conj`). From this:
* the probability of a branch on `ρ'` is the probability in `𝒜` on the reduced state of the second
  register (`prob_idTensor`), which gives `𝒯(I ⊗ 𝒜) = 𝒯(𝒜)` (`eq54`);
* the channel of `I ⊗ 𝒜` is item `CPTP`'s `𝒜 ⊗ 1` after a change of the order of the registers
  (`map_idTensor`), and Fact 4.10 is the definition of the diamond norm (`fact_4_10`).
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CPTP
open scoped ENNReal ComplexOrder

noncomputable section

variable {n a k : ℕ}

/-! ### The registers -/

/-- The label of the register `k + n + a` with `z` on the first `k` wires and `y` on the others. -/
def join (z : Qubits k) (y : Qubits (n + a)) : Qubits (k + n + a) :=
  Fin.append (Fin.append z fun i => y (Fin.castAdd a i)) fun j => y (Fin.natAdd n j)

lemma shift_castAdd (i : Fin n) : AdaptiveCircuit.shift k n a (Fin.castAdd a i) =
    Fin.castAdd a (Fin.natAdd k i) :=
  rfl

lemma shift_natAdd (j : Fin a) : AdaptiveCircuit.shift k n a (Fin.natAdd n j) =
    Fin.natAdd (k + n) j :=
  Fin.ext (Nat.add_assoc k n j).symm

lemma join_comp_shift (z : Qubits k) (y : Qubits (n + a)) :
    join z y ∘ AdaptiveCircuit.shift k n a = y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Function.comp_apply, shift_castAdd, join, Fin.append_left, Fin.append_right]
  · rw [Function.comp_apply, shift_natAdd, join, Fin.append_right]

lemma join_first (z : Qubits k) (y : Qubits (n + a)) (l : Fin k) :
    join z y (Fin.castAdd a (Fin.castAdd n l)) = z l := by
  rw [join, Fin.append_left, Fin.append_left]

/-- The labels `(y, z)` of `𝒜 ⊗ 1` as labels of the register of `I ⊗ 𝒜`. -/
def joinEquiv (k n a : ℕ) : Qubits (n + a) × Qubits k ≃ Qubits (k + n + a) where
  toFun p := join p.2 p.1
  invFun w := (w ∘ AdaptiveCircuit.shift k n a, fun l => w (Fin.castAdd a (Fin.castAdd n l)))
  left_inv p := Prod.ext (join_comp_shift p.2 p.1) (funext (join_first p.2 p.1))
  right_inv w := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) i
      · exact join_first _ _ l
      · change Fin.append (Fin.append _ _) _ (Fin.castAdd a (Fin.natAdd k i)) = _
        rw [Fin.append_left, Fin.append_right]
        rfl
    · change Fin.append (Fin.append _ _) _ (Fin.natAdd (k + n) j) = _
      rw [Fin.append_right]
      exact congrArg w (shift_natAdd j)

lemma append_zero_eq_join (z : Qubits k) (x : Qubits n) :
    Fin.append (Fin.append z x) (0 : Qubits a) = join z (Fin.append x 0) := by
  rw [join]
  simp only [Fin.append_left, Fin.append_right]

/-- Two labels agree off the wires of `𝒜` if and only if their first registers are equal. -/
lemma agree_join (z z' : Qubits k) (y y' : Qubits (n + a)) :
    Agree (AdaptiveCircuit.shift k n a) (join z y) (join z' y') ↔ z = z' := by
  constructor
  · intro h
    funext l
    have h1 := h (Fin.castAdd a (Fin.castAdd n l)) fun i hi => by
      have h2 : k + (i : ℕ) = l := congrArg Fin.val hi
      omega
    rwa [join_first, join_first] at h1
  · rintro rfl j
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) i
      · intro _
        rw [join_first, join_first]
      · exact fun hj => absurd (shift_castAdd i) (hj (Fin.castAdd a i))
    · exact fun hj => absurd (shift_natAdd j) (hj (Fin.natAdd n j))

/-! ### The branches of `I ⊗ 𝒜` -/

lemma map_gate_mapWires {N M : ℕ} (e : Fin N ↪ Fin M) (C : Program N) :
    (Circuit.mapWires e C).map Step.gate = (C.map Step.gate).map (Step.mapWires e) := by
  rw [Circuit.mapWires, List.map_map, List.map_map]
  rfl

namespace AdaptiveCircuit

/-- The branches of `I ⊗ 𝒜` are the branches of `𝒜` on the wires of the second register. -/
lemma idTensor_branch (k : ℕ) : ∀ (r : List (Fin 2)) (𝒜 : AdaptiveCircuit n a),
    (𝒜.idTensor k).branch r = (𝒜.branch r).map (List.map (Step.mapWires (shift k n a)))
  | [], 𝒜 => by
    cases h : 𝒜.next [] with
    | none =>
      have h' : (𝒜.idTensor k).next [] = none := by
        change (𝒜.next []).map (shift k n a) = none
        rw [h]
        rfl
      rw [branch_nil_of_none _ h', branch_nil_of_none _ h, Option.map_some, ← map_gate_mapWires]
      rfl
    | some q =>
      have h' : (𝒜.idTensor k).next [] = some (shift k n a q) := by
        change (𝒜.next []).map (shift k n a) = _
        rw [h]
        rfl
      rw [branch_nil_of_some _ h', branch_nil_of_some _ h, Option.map_none]
  | b :: r, 𝒜 => by
    cases h : 𝒜.next [] with
    | none =>
      have h' : (𝒜.idTensor k).next [] = none := by
        change (𝒜.next []).map (shift k n a) = none
        rw [h]
        rfl
      rw [branch_cons_of_none _ h', branch_cons_of_none _ h, Option.map_none]
    | some q =>
      have h' : (𝒜.idTensor k).next [] = some (shift k n a q) := by
        change (𝒜.next []).map (shift k n a) = _
        rw [h]
        rfl
      rw [branch_cons_of_some _ h', branch_cons_of_some _ h,
        show (𝒜.idTensor k).after b = (𝒜.after b).idTensor k from rfl, idTensor_branch k r,
        Option.map_map, Option.map_map]
      congr 1
      funext w
      change (Circuit.mapWires (shift k n a) (𝒜.gates [])).map Step.gate ++ _ = _
      rw [map_gate_mapWires]
      simp only [Function.comp_apply, List.map_append, List.map_cons]
      rfl

variable (𝒜 : AdaptiveCircuit n a)

lemma kraus_idTensor (r : List (Fin 2)) :
    (𝒜.idTensor k).kraus r = embed (shift k n a) (𝒜.kraus r) := by
  rw [kraus, idTensor_branch, kraus]
  cases 𝒜.branch r with
  | none => exact (embed_zero _).symm
  | some w => exact stepsOp_mapWires _ w

lemma branchT_idTensor (r : List (Fin 2)) : (𝒜.idTensor k).branchT r = 𝒜.branchT r := by
  rw [branchT, idTensor_branch, branchT]
  cases 𝒜.branch r with
  | none => rfl
  | some w => exact stepsT_mapWires _ w

/-- The reduced Kraus operator of `I ⊗ 𝒜` is `1 ⊗ k_r`. -/
lemma red_idTensor (r : List (Fin 2)) (z z' : Qubits k) (y : Qubits (n + a)) (x : Qubits n) :
    (𝒜.idTensor k).red r (join z y) (Fin.append z' x) = if z = z' then 𝒜.red r y x else 0 := by
  rw [red, MCGATE.mul_J_apply, kraus_idTensor, append_zero_eq_join, embed_apply, join_comp_shift,
    join_comp_shift, red, MCGATE.mul_J_apply]
  simp only [agree_join]

/-- The block of `M` at `(z, z')` with respect to the first register. -/
def block (M : Op (k + n)) (z z' : Qubits k) : Op n :=
  Matrix.of fun x x' => M (Fin.append z x) (Fin.append z' x')

/-- A branch of `I ⊗ 𝒜` acts on every block as in `𝒜`. -/
lemma red_idTensor_conj (r : List (Fin 2)) (M : Op (k + n)) (z z' : Qubits k)
    (y y' : Qubits (n + a)) :
    ((𝒜.idTensor k).red r * M * ((𝒜.idTensor k).red r)ᴴ) (join z y) (join z' y') =
      (𝒜.red r * block M z z' * (𝒜.red r)ᴴ) y y' := by
  have h1 : ∀ w, ((𝒜.idTensor k).red r * M) (join z y) w =
      ∑ x, 𝒜.red r y x * M (Fin.append z x) w := fun w => by
    rw [Matrix.mul_apply, sum_qubits_add, Finset.sum_eq_single z]
    · simp only [red_idTensor, ite_true]
    · intro z₁ _ hz
      simp only [red_idTensor, ite_eq_right hz.symm, zero_mul, Finset.sum_const_zero]
    · exact fun h => absurd (Finset.mem_univ z) h
  rw [Matrix.mul_apply, sum_qubits_add, Finset.sum_eq_single z', Matrix.mul_apply]
  · refine Finset.sum_congr rfl fun x' _ => ?_
    rw [h1, conjTranspose_apply, conjTranspose_apply, red_idTensor, ite_eq_left rfl,
      Matrix.mul_apply]
    rfl
  · intro z₁ _ hz
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [conjTranspose_apply, red_idTensor, ite_eq_right hz.symm, star_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ z') h

/-! ### Probabilities and T-counts: Eq. (54) -/

/-- The probability of a branch of `I ⊗ 𝒜` is the one in `𝒜` on the reduced state. -/
lemma prob_idTensor (r : List (Fin 2)) (ρ : Op (k + n)) :
    (𝒜.idTensor k).prob r ρ = 𝒜.prob r (trA ρ) := by
  have h1 : trA ρ = ∑ z : Qubits k, block ρ z z := by
    ext x x'
    rw [trA_apply, Matrix.sum_apply]
    rfl
  rw [prob_eq, prob_eq, h1, Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace,
    ← (joinEquiv k n a).sum_comp, Fintype.sum_prod_type_right]
  congr 1
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  exact 𝒜.red_idTensor_conj r ρ z z y y

lemma expT_idTensor (ρ : Op (k + n)) : (𝒜.idTensor k).expT ρ = 𝒜.expT (trA ρ) := by
  simp only [expT, prob_idTensor, branchT_idTensor]

variable {𝒜}

/-- `I ⊗ 𝒜` ends with probability one if `𝒜` does. -/
lemma halts_idTensor (k : ℕ) (h : 𝒜.Halts) : (𝒜.idTensor k).Halts := fun ρ hρ => by
  simp only [prob_idTensor]
  exact h _ hρ.trA

end AdaptiveCircuit

/-- **Claim `Eq54`**: `𝒯(I ⊗ 𝒜) = 𝒯(𝒜)`. The reduced states on the second register are all states. -/
theorem eq54 : Eq54 := fun n a k 𝒜 h => by
  refine ⟨AdaptiveCircuit.halts_idTensor k h, le_antisymm ?_ ?_⟩
  · refine iSup₂_le fun ρ hρ => ?_
    rw [AdaptiveCircuit.expT_idTensor]
    exact le_iSup₂ (f := fun (ρ : Op n) (_ : IsDensity ρ) => 𝒜.expT ρ) (trA ρ) hρ.trA
  · refine iSup₂_le fun ρ hρ => ?_
    have h1 : trA (kron (proj (0 : Qubits k)) ρ) = ρ := by
      rw [trA_kron, (isDensity_proj _).2, one_smul]
    have h2 := le_iSup₂ (f := fun (ρ : Op (k + n)) (_ : IsDensity ρ) => (𝒜.idTensor k).expT ρ)
      (kron (proj 0) ρ) (isDensity_kron (isDensity_proj 0) hρ)
    rwa [AdaptiveCircuit.expT_idTensor, h1] at h2

/-! ### The channel of `I ⊗ 𝒜`: Fact 4.10 -/

/-- The labels `(x, z)` of the input of `𝒜 ⊗ 1` as labels of the register `k + n`. -/
def inLabel (k n : ℕ) : Qubits n × Qubits k ≃ Qubits (k + n) :=
  (Equiv.prodComm _ _).trans (Fin.appendEquiv k n)

/-- The channel of `I ⊗ 𝒜` is `𝒜 ⊗ 1`, with the first register moved to the end. -/
lemma map_idTensor {𝒜 : AdaptiveCircuit n a} (h : 𝒜.Halts) (M : Op (k + n)) :
    ((𝒜.idTensor k).map M).submatrix (joinEquiv k n a) (joinEquiv k n a) =
      tensorId 𝒜.map (Qubits k) (M.submatrix (inLabel k n) (inLabel k n)) := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  have h1 := Pi.hasSum.1 (Pi.hasSum.1 (AdaptiveCircuit.hasSum_red
    (AdaptiveCircuit.halts_idTensor k h) M) (join z y)) (join z' y')
  have h2 := Pi.hasSum.1 (Pi.hasSum.1 (AdaptiveCircuit.hasSum_red h
    (AdaptiveCircuit.block M z z')) y) y'
  simp only [AdaptiveCircuit.red_idTensor_conj] at h1
  exact h1.unique h2

/-- The trace norm does not depend on the order of the labels. -/
lemma traceNorm_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (D : Matrix κ κ ℂ) : traceNorm (D.submatrix e e) = traceNorm D := by
  have hP : ((1 : Matrix κ κ ℂ).submatrix e id)ᴴ * (1 : Matrix κ κ ℂ).submatrix e id = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, one_mul, submatrix_id_id]
  have h : D.submatrix e e = (1 : Matrix κ κ ℂ).submatrix e id * D *
      ((1 : Matrix κ κ ℂ).submatrix e id)ᴴ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h, DIAMOND.traceNorm_isometry_mul_mul hP hP]

/-- The amplitudes of the Choi state: `⟨z, y|U⟩⟩ = 2^{−n/2} ⟨y|U|z⟩`. -/
lemma choiState_append (U : Op n) (z y : Qubits n) :
    choiState U (Fin.append z y) = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * U y z := by
  have h : (∑ x, tensor (ket x) (act U (ket x)) : State (n + n)) (Fin.append z y) = U y z := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single z]
    · rw [QPE.tensor_apply_append, act_ket, ket_apply, ite_eq_left rfl, one_mul]
    · intro x _ hx
      rw [QPE.tensor_apply_append, ket_apply, ite_eq_right hx.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ z) h
  rw [choiState, PiLp.smul_apply, h, smul_eq_mul]

lemma iota_eq_choiState (n : ℕ) : iota n = choiState (1 : Op n) := by
  rw [choiState, iota, act_one]
  rfl

/-- The Choi state of a unitary is a unit vector. -/
lemma norm_choiState {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) : ‖choiState U‖ = 1 := by
  have h1 : ‖choiState U‖ ^ 2 = 1 := by
    have h2 : ∀ z : Qubits n, ∑ y : Qubits n, ‖choiState U (Fin.append z y)‖ ^ 2 = (2 ^ n : ℝ)⁻¹ :=
      fun z => by
        have h3 : ∑ y : Qubits n, ‖U y z‖ ^ 2 = 1 := by
          have h4 := EuclideanSpace.norm_sq_eq (act U (ket z))
          rw [AA.norm_act_unitary hU, norm_ket, one_pow, act_ket] at h4
          exact h4.symm
        simp only [choiState_append, norm_mul, mul_pow]
        rw [← Finset.mul_sum, h3, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]
    rw [EuclideanSpace.norm_sq_eq, sum_qubits_add]
    simp only [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- The block of `|ι⟩⟨ι|` at `(z, z')`, conjugated by `U`, has the entries of the Choi state. -/
lemma unitary_block (U : Op n) (z z' y y' : Qubits n) :
    (U * AdaptiveCircuit.block (ketbra (iota n)) z z' * Uᴴ) y y' =
      ketbra (choiState U) (Fin.append z y) (Fin.append z' y') := by
  have h : ∀ z x : Qubits n, iota n (Fin.append z x) =
      ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * if x = z then 1 else 0 := fun z x => by
    rw [iota_eq_choiState, choiState_append, Matrix.one_apply]
  have h1 : ∀ x', (U * AdaptiveCircuit.block (ketbra (iota n)) z z') y x' =
      choiState U (Fin.append z y) * star (iota n (Fin.append z' x')) := fun x' => by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [choiState_append]
      change U y z * (iota n (Fin.append z z) * _) = _
      rw [h z z, ite_eq_left rfl]
      ring
    · intro x _ hx
      change U y x * (iota n (Fin.append z x) * _) = _
      rw [h z x, ite_eq_right hx, mul_zero, zero_mul, mul_zero]
    · exact fun h => absurd (Finset.mem_univ z) h
  rw [Matrix.mul_apply, Finset.sum_eq_single z', ketbra_apply]
  · rw [h1, h, ite_eq_left rfl, conjTranspose_apply, choiState_append U z' y', mul_assoc, ← star_mul',
      mul_one]
  · intro x _ hx
    rw [h1, h, ite_eq_right hx, mul_zero, star_zero, mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ z') h

/-- The channel `𝒰 ⊗ 1` on `|ι⟩⟨ι|`, with the first register moved to the end, gives the Choi state
of `U` and the ancillas `|0^a⟩`. -/
lemma unitaryMap_idTensor (U : Op n) (a : ℕ) :
    (kron (ketbra (choiState U)) (proj (0 : Qubits a))).submatrix (joinEquiv n n a)
        (joinEquiv n n a) =
      tensorId (unitaryMap U a) (Qubits n)
        ((ketbra (iota n)).submatrix (inLabel n n) (inLabel n n)) := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  obtain ⟨⟨x, w⟩, rfl⟩ := (Fin.appendEquiv n a).surjective y
  obtain ⟨⟨x', w'⟩, rfl⟩ := (Fin.appendEquiv n a).surjective y'
  have hj : ∀ (z x : Qubits n) (w : Qubits a),
      join z (Fin.append x w) = Fin.append (Fin.append z x) w := fun z x w => by
    rw [join]
    simp only [Fin.append_left, Fin.append_right]
  change kron (ketbra (choiState U)) (proj 0) (join z (Fin.append x w)) (join z' (Fin.append x' w')) =
    kron (U * AdaptiveCircuit.block (ketbra (iota n)) z z' * Uᴴ) (proj 0) (Fin.append x w)
      (Fin.append x' w')
  rw [hj, hj, kron_apply, kron_apply, unitary_block]

/-- **Fact 4.10**: the definition of the diamond norm, with the reference system in the state `|ι⟩`.
The trace distance is half the trace norm, so the proof gives `ε/2`. -/
theorem fact_4_10 : Fact_4_10 := fun n a 𝒜 U ε h hU hI => by
  have hι : ‖iota n‖ = 1 := by
    rw [iota_eq_choiState]
    exact norm_choiState (one_mem _)
  have hρ : IsDensity ((ketbra (iota n)).submatrix (inLabel n n) (inLabel n n)) :=
    ⟨(isDensity_ketbra hι).1.submatrix _, by
      rw [← (isDensity_ketbra hι).2]
      exact (inLabel n n).sum_comp fun w => ketbra (iota n) w w⟩
  have h0 : ∀ A B : Op (n + n + a), A.submatrix (joinEquiv n n a) (joinEquiv n n a) -
      B.submatrix (joinEquiv n n a) (joinEquiv n n a) =
        (A - B).submatrix (joinEquiv n n a) (joinEquiv n n a) := fun _ _ => rfl
  have h1 := DIAMOND.traceDist_tensorId_le 𝒜.map (unitaryMap U a) (Qubits n) hρ
  rw [← map_idTensor h, ← unitaryMap_idTensor, traceDist, h0, traceNorm_submatrix,
    DIAMOND.diamondDist] at h1
  have h2 := DIAMOND.diamondNorm_nonneg (𝒜.map - unitaryMap U a)
  have h3 : DIAMOND.diamondNorm (𝒜.map - unitaryMap U a) ≤ ε := hI
  rw [traceDist]
  linarith

end

end QAlgLib.CTADAPTIVE
