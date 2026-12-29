import QAlgLib.GKWCOUNT.Gather
import QAlgLib.CTADAPTIVE.Main

/-!
# GKWCOUNT, part 1: Fact A.6 for `C₀` (route P2: the proof that GKW24 cites)

GKW24 Fact A.6 (p. 37), cited from "[BCHK20, Proposition A.11 and Lemma A.13]": a Clifford `C` on `k + 1`
qubits that commutes with `Z` on the last qubit is `C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|` with `C₀` Clifford. The claim
that `C₁` is Clifford is not in the target (`items/GKWCOUNT/ITEM.md`, R4).

The proof follows BCHK20 pp. 50–51:
1. **Proposition A.11** (block form): a matrix commuting with `Z` on the last qubit is block diagonal
   (`eq_blockLast`), and the block `C₀` of a unitary is unitary (`blockOf_mem_unitaryGroup`).
2. **End of the proof of Lemma A.10**: `I ⊗ C` is Clifford (`kron_one_clifford`) and keeps the `|0⟩` of the
   last qubit, so `(I ⊗ C)(|ι⟩|0⟩) = |ι_{C₀}⟩|0⟩` has as many Pauli stabilizers as `|ι⟩|0⟩`, and the Choi
   state `|ι_{C₀}⟩` has `2^{2k}` (`card_stab_choi`): it is a stabilizer state.
3. **Lemma A.13**: the Pauli expectations of a stabilizer state are `0` or `±1` (`trace_string_ketbra`); for
   the Choi state, that of `W_s ⊗ W_q` is `2^{-k} Tr((C₀† W_q C₀) W_sᵀ)` (`trace_choi`).
4. **Proposition A.12**: an operator `M` with `M M† = I` and `Tr(M W_s) ∈ {0, ±2^k}` for every string is
   `±` a string (`prop_A12`). So `C₀† W_q C₀` is `±` a string for every `q`, and `C₀` is Clifford.

The reference register comes first, so the Choi state is item CTADAPTIVE's `choiState C₀` (GKW24
Definition 4.9, Eq. (71)) and `|ι⟩` is CTADAPTIVE's `iota`. BCHK20 p. 51 writes the Bell projector as
proportional to `Σ P ⊗ P` and `Tr(MQ) ∈ {0, 2ⁿ}`; the proof below uses `W_sᵀ` and `±2^k` (`ITEM.md`,
issue 2). "Stabilizer state" is "`2^N` Pauli stabilizers", item PAULI's AG04 Theorem 1 (iii).
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open QAlgLib.DENSITY (kron kron_apply kron_mul_kron kron_conjTranspose kron_one_one ketbra ketbra_apply
  sum_qubits_add op_ext_append)
open QAlgLib.CTADAPTIVE (iota choiState choiState_append norm_choiState iota_eq_choiState bellCircuit
  act_bellCircuit)
open scoped Kronecker

noncomputable section

variable {k : ℕ}

/-! ## Step 1: the block form (BCHK20 Proposition A.11) -/

lemma blockLast_eq_kron (C₀ C₁ : Op k) :
    blockLast C₀ C₁ = kron C₀ (proj ![0]) + kron C₁ (proj ![1]) := by
  ext x y
  rfl

lemma tensor_zero_right' {l : ℕ} (u : State k) : tensor u (0 : State l) = 0 := by
  ext z
  rw [tensor_apply]
  simp

lemma ketZero_one : ketZero 1 = ket ![0] := by
  rw [ketZero]
  congr 1
  funext j
  exact (Matrix.cons_val_fin_one 0 ![] j).symm

/-- `C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|` acts as `C₀` when the last qubit is `|0⟩`. -/
lemma act_blockLast_zero (C₀ C₁ : Op k) (u : State k) :
    act (blockLast C₀ C₁) (tensor u (ketZero 1)) = tensor (act C₀ u) (ketZero 1) := by
  rw [ketZero_one, blockLast_eq_kron, act_add, _root_.add_apply, act_kron, act_kron, act_proj_ket,
    act_proj_ket, ite_eq_left rfl, ite_eq_right vec1_zero_ne_one, tensor_zero_right', add_zero]

lemma kron_zero_right {p q : ℕ} (A : Op p) : kron A (0 : Op q) = 0 := by
  ext x y
  simp only [kron, reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.zero_apply, mul_zero]

lemma kron_add_right {p q : ℕ} (A : Op p) (B B' : Op q) : kron A (B + B') = kron A B + kron A B' := by
  ext x y
  simp only [kron, reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.add_apply]
  ring

lemma kron_smul_right {p q : ℕ} (c : ℂ) (A : Op p) (B : Op q) : kron A (c • B) = c • kron A B := by
  ext x y
  simp only [kron, reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma blockLast_mul (A₀ A₁ B₀ B₁ : Op k) :
    blockLast A₀ A₁ * blockLast B₀ B₁ = blockLast (A₀ * B₀) (A₁ * B₁) := by
  simp only [blockLast_eq_kron, add_mul, mul_add, kron_mul_kron, proj_mul_self,
    proj_mul_proj_of_ne vec1_zero_ne_one, proj_mul_proj_of_ne vec1_zero_ne_one.symm, kron_zero_right,
    add_zero, zero_add]

lemma blockLast_conjTranspose (A₀ A₁ : Op k) : (blockLast A₀ A₁)ᴴ = blockLast A₀ᴴ A₁ᴴ := by
  simp only [blockLast_eq_kron, conjTranspose_add, kron_conjTranspose, proj_conjTranspose]

lemma blockLast_one_one : blockLast (1 : Op k) 1 = 1 := by
  rw [blockLast_eq_kron, ← kron_add_right, proj_zero_add_proj_one, kron_one_one]

lemma blockLast_inj_zero {A₀ A₁ B₀ B₁ : Op k} (h : blockLast A₀ A₁ = blockLast B₀ B₁) : A₀ = B₀ := by
  apply act_ext
  intro v
  have h1 := congrArg (fun M => act M (tensor v (ketZero 1))) h
  simp only [act_blockLast_zero] at h1
  exact tensor_ketZero_cancel h1

/-- The block of `|c⟩` on the last qubit: entry `(x, y)` is `C (x c, y c)`. -/
def blockOf (C : Op (k + 1)) (c : Fin 2) : Op k :=
  Matrix.of fun x y => C (Fin.append x ![c]) (Fin.append y ![c])

lemma append_last (x : Qubits k) (a : Fin 2) : Fin.append x ![a] (Fin.last k) = a := by
  rw [show Fin.last k = Fin.natAdd k (0 : Fin 1) from rfl, Fin.append_right, Matrix.cons_val_zero]

lemma qubits_one_eq (y : Qubits 1) : y = ![y 0] :=
  funext fun j => by rw [Matrix.cons_val_fin_one, Fin.fin_one_eq_zero j]

lemma zLast_apply (z z' : Qubits (k + 1)) :
    zLast k z z' = if z = z' then (if z (Fin.last k) = 1 then -1 else 1) else 0 := by
  rw [show zLast k = pauliString (zAt (Fin.last k)) from rfl, pauliString_diag (zAt_ZI _)]
  by_cases h : z = z'
  · rw [ite_eq_left h, ite_eq_left h, Finset.prod_eq_single (Fin.last k)]
    · rw [show zAt (Fin.last k) (Fin.last k) = 3 from Function.update_self _ _ _]
      simp
    · intro j _ hj
      rw [show zAt (Fin.last k) j = 0 from Function.update_of_ne hj _ _]
      simp
    · simp
  · rw [ite_eq_right h, ite_eq_right h]

/-- **BCHK20 Proposition A.11**: a matrix that commutes with `Z` on the last qubit is
`C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|`. -/
lemma eq_blockLast {C : Op (k + 1)} (hC : C * zLast k = zLast k * C) :
    C = blockLast (blockOf C 0) (blockOf C 1) := by
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have hoff : ∀ z z' : Qubits (k + 1), z (Fin.last k) ≠ z' (Fin.last k) → C z z' = 0 := by
    intro z z' hne
    have e1 : (C * zLast k) z z' = C z z' * zLast k z' z' := by
      rw [mul_apply]
      exact Fintype.sum_eq_single z' fun y hy => by rw [zLast_apply, ite_eq_right hy, mul_zero]
    have e2 : (zLast k * C) z z' = zLast k z z * C z z' := by
      rw [mul_apply]
      exact Fintype.sum_eq_single z fun y hy => by
        rw [zLast_apply, ite_eq_right (Ne.symm hy), zero_mul]
    have h1 := congrFun (congrFun hC z) z'
    rw [e1, e2, zLast_apply, zLast_apply, ite_eq_left rfl, ite_eq_left rfl] at h1
    rcases fin2_cases (z (Fin.last k)) with h | h <;>
      rcases fin2_cases (z' (Fin.last k)) with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rw [h, h', ite_eq_left rfl, ite_eq_right h01] at h1
      linear_combination (-1 / 2 : ℂ) * h1
    · rw [h, h', ite_eq_left rfl, ite_eq_right h01] at h1
      linear_combination (1 / 2 : ℂ) * h1
    · exact absurd (h.trans h'.symm) hne
  refine op_ext_append fun x x' y y' => ?_
  obtain ⟨a, rfl⟩ : ∃ a, y = ![a] := ⟨y 0, qubits_one_eq y⟩
  obtain ⟨b, rfl⟩ : ∃ b, y' = ![b] := ⟨y' 0, qubits_one_eq y'⟩
  rw [blockLast_eq_kron, Matrix.add_apply, kron_apply, kron_apply]
  simp only [proj, single_apply, blockOf, Matrix.of_apply, vec1_inj]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · simp [h10]
  · rw [hoff (Fin.append x ![0]) (Fin.append x' ![1]) (by rw [append_last, append_last]; exact h01)]
    simp [h01, h10]
  · rw [hoff (Fin.append x ![1]) (Fin.append x' ![0]) (by rw [append_last, append_last]; exact h10)]
    simp [h01, h10]
  · simp [h01]

/-- The block `C₀` of a unitary that commutes with `Z` on the last qubit is unitary. -/
lemma blockOf_mem_unitaryGroup {C : Op (k + 1)} (hU : C ∈ unitaryGroup (Qubits (k + 1)) ℂ)
    (hC : C * zLast k = zLast k * C) : blockOf C 0 ∈ unitaryGroup (Qubits k) ℂ := by
  have h1 : C * Cᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 hU
  rw [eq_blockLast hC, blockLast_conjTranspose, blockLast_mul, ← blockLast_one_one] at h1
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact blockLast_inj_zero h1

/-! ## Step 2: `I ⊗ C` and the Choi state (end of the proof of BCHK20 Lemma A.10) -/

/-- `I ⊗ C` is Clifford when `C` is. -/
lemma kron_one_clifford {p q : ℕ} {V : UOp q} (hV : V ∈ cliffordGroup q) :
    (⟨kron (1 : Op p) (V : Op q), kron_mem_unitaryGroup (one_mem _) V.2⟩ : UOp (p + q)) ∈
      cliffordGroup (p + q) := by
  refine mem_cliffordGroup_of_strings fun w => ?_
  show IsPauliOp (kron (1 : Op p) (V : Op q) * pauliString w * (kron (1 : Op p) (V : Op q))ᴴ)
  obtain ⟨c, t, hc, ht⟩ := clifford_conj_string hV (fun j => w (Fin.natAdd p j))
  have hw : pauliString w = kron (pauliString fun j => w (Fin.castAdd q j))
      (pauliString fun j => w (Fin.natAdd p j)) := by
    rw [kron_pauliString, Fin.append_castAdd_natAdd]
  rw [hw, kron_conjTranspose, kron_mul_kron, kron_mul_kron, conjTranspose_one, one_mul, mul_one, ht,
    kron_smul_right, kron_pauliString]
  exact isPauliOp_sign_smul hc _

lemma tensor_sum_left {α : Type*} {p q : ℕ} (s : Finset α) (f : α → State p) (v : State q) :
    tensor (∑ x ∈ s, f x) v = ∑ x ∈ s, tensor (f x) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensor_add_left, ih]

/-- `(a ⊗ b) ⊗ c = a ⊗ (b ⊗ c)` for one last qubit. -/
lemma tensor_assoc_one {p q : ℕ} (a : State p) (b : State q) (c : State 1) :
    tensor (tensor a b) c = tensor a (tensor b c) := by
  ext z
  show a (fun i => z (Fin.castAdd 1 (Fin.castAdd q i))) * b (fun j => z (Fin.castAdd 1 (Fin.natAdd p j))) *
      c (fun j => z (Fin.natAdd (p + q) j)) =
    a (fun i => z (Fin.castAdd (q + 1) i)) *
      (b (fun i => z (Fin.natAdd p (Fin.castAdd 1 i))) * c (fun j => z (Fin.natAdd p (Fin.natAdd q j))))
  have e1 : (fun i : Fin p => z (Fin.castAdd 1 (Fin.castAdd q i))) = fun i => z (Fin.castAdd (q + 1) i) :=
    rfl
  have e2 : (fun j : Fin q => z (Fin.castAdd 1 (Fin.natAdd p j))) =
      fun j => z (Fin.natAdd p (Fin.castAdd 1 j)) := rfl
  have e3 : (fun j : Fin 1 => z (Fin.natAdd (p + q) j)) = fun j => z (Fin.natAdd p (Fin.natAdd q j)) :=
    funext fun j => congrArg z (Fin.ext (by simp))
  rw [e1, e2, e3, mul_assoc]

/-- `|ι⟩|0⟩ = 2^{-k/2} ∑_x |x⟩ (|x⟩|0⟩)`. -/
lemma tensor_iota_zero (k : ℕ) :
    tensor (iota k) (ketZero 1) =
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ • ∑ x : Qubits k, tensor (ket x) (tensor (ket x) (ketZero 1)) := by
  rw [iota, tensor_smul_left, tensor_sum_left]
  congr 1
  exact Finset.sum_congr rfl fun x _ => tensor_assoc_one _ _ _

/-- `|ι_U⟩|0⟩ = 2^{-k/2} ∑_x |x⟩ (U|x⟩|0⟩)`. -/
lemma tensor_choi_zero (U : Op k) :
    tensor (choiState U) (ketZero 1) =
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ •
        ∑ x : Qubits k, tensor (ket x) (tensor (act U (ket x)) (ketZero 1)) := by
  rw [choiState, tensor_smul_left, tensor_sum_left]
  congr 1
  exact Finset.sum_congr rfl fun x _ => tensor_assoc_one _ _ _

/-- `(I ⊗ C)(|ι⟩|0⟩) = |ι_{C₀}⟩|0⟩` for `C = C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|`, in the form of
`tensor_iota_zero` and `tensor_choi_zero`. -/
lemma act_kron_one_iota (C₀ C₁ : Op k) :
    act (kron (1 : Op k) (blockLast C₀ C₁))
      (((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ • ∑ x : Qubits k, tensor (ket x) (tensor (ket x) (ketZero 1))) =
    ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ •
      ∑ x : Qubits k, tensor (ket x) (tensor (act C₀ (ket x)) (ketZero 1)) := by
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [act_kron, act_one_apply, act_blockLast_zero]

lemma card_stab_iota (k : ℕ) : Nat.card (pauliStabilizer (iota k)) = 2 ^ (k + k) := by
  have h0 := (measRun_card (MeasRun.init (n := k + k))).2
  have hn : ‖iota k‖ = 1 := by
    rw [iota_eq_choiState]
    exact norm_choiState (one_mem _)
  refine le_antisymm (card_stab_le hn) ?_
  rw [← h0, ← act_bellCircuit]
  exact card_le_conj (uC_mem (bellCircuit k)) _

lemma card_stab_tensor_zero {N : ℕ} {φ : State N} (hφ : ‖φ‖ = 1) (l : ℕ) :
    Nat.card (pauliStabilizer (tensor φ (ketZero l))) = Nat.card (pauliStabilizer φ) * 2 ^ l := by
  have h := card_famStab_zeros (Φ := fun _ : Unit => φ) (i₀ := ()) (fun _ => hφ) l
  simp only [famStab_unit] at h
  exact h

/-- **The Choi state of `C₀` is a stabilizer state** (BCHK20 p. 50: "`C_{n−1} ⊗ I_d` maps stabilizer states
to stabilizer states", here for `|ι⟩`). -/
lemma card_stab_choi {C : UOp (k + 1)} (hC : C ∈ cliffordGroup (k + 1))
    (hZ : (C : Op (k + 1)) * zLast k = zLast k * (C : Op (k + 1))) :
    Nat.card (pauliStabilizer (choiState (blockOf (C : Op (k + 1)) 0))) = 2 ^ (k + k) := by
  have hU₀ : blockOf (C : Op (k + 1)) 0 ∈ unitaryGroup (Qubits k) ℂ := blockOf_mem_unitaryGroup C.2 hZ
  have hχ : ‖choiState (blockOf (C : Op (k + 1)) 0)‖ = 1 := norm_choiState hU₀
  have hι : ‖iota k‖ = 1 := by
    rw [iota_eq_choiState]
    exact norm_choiState (one_mem _)
  have hact : act (kron (1 : Op k) (C : Op (k + 1))) (tensor (iota k) (ketZero 1) : State (k + k + 1)) =
      tensor (choiState (blockOf (C : Op (k + 1)) 0)) (ketZero 1) := by
    rw [tensor_iota_zero, tensor_choi_zero]
    conv_lhs => rw [eq_blockLast hZ]
    exact act_kron_one_iota _ _
  have h1 : Nat.card (pauliStabilizer (tensor (iota k) (ketZero 1))) ≤
      Nat.card (pauliStabilizer (tensor (choiState (blockOf (C : Op (k + 1)) 0)) (ketZero 1))) := by
    have h2 := card_le_conj (kron_one_clifford (p := k) hC)
      (tensor (iota k) (ketZero 1) : State (k + k + 1))
    rw [← hact]
    exact h2
  rw [card_stab_tensor_zero hι, card_stab_tensor_zero hχ, card_stab_iota] at h1
  exact le_antisymm (card_stab_le hχ) (Nat.le_of_mul_le_mul_right h1 (by norm_num))

/-! ## Step 3: Pauli expectations (BCHK20 Lemma A.13) -/

/-- **The Pauli expectations of a stabilizer state are `0` or `±1`**: for a unit vector with `2^N` Pauli
stabilizers, `Tr(W_w |χ⟩⟨χ|)` is `0`, `1` or `−1`. -/
lemma trace_string_ketbra {N : ℕ} {χ : State N} (hχ : ‖χ‖ = 1)
    (hcard : Nat.card (pauliStabilizer χ) = 2 ^ N) (w : PauliIndex N) :
    (pauliString w * ketbra χ).trace = 0 ∨ (pauliString w * ketbra χ).trace = 1 ∨
      (pauliString w * ketbra χ).trace = -1 := by
  classical
  by_cases hex : ∃ U ∈ pauliStabilizer χ, ∃ b : Fin 2,
      (U : Op N) = ((-1 : ℂ) ^ (b : ℕ)) • pauliString w
  · obtain ⟨U, hU, b, hUb⟩ := hex
    have h1 : (U : Op N) * ketbra χ = ketbra χ := mul_ketbra_of_fixed (stab_fixed χ U hU)
    have h2 : ((U : Op N) * ketbra χ).trace = 1 := by rw [h1, ketbra_trace hχ]
    rw [hUb, smul_mul_assoc, trace_smul, smul_eq_mul] at h2
    right
    rcases neg_one_pow_eq_or ℂ (b : ℕ) with h | h
    · left
      rw [h, one_mul] at h2
      exact h2
    · right
      rw [h] at h2
      linear_combination -h2
  · left
    let := Fintype.ofFinite (pauliStabilizer χ)
    have hcard' : Fintype.card (pauliStabilizer χ) = 2 ^ N := by
      rw [← Nat.card_eq_fintype_card, hcard]
    have havg : avgOp (pauliStabilizer χ) = ketbra χ :=
      avgOp_eq_ketbra hχ (pauliStabilizer_le χ) (stab_neg hχ) (act_avgOp_of_fixed (stab_fixed χ)) hcard'
    rw [← havg, avgOp, mul_smul_comm, trace_smul, Finset.mul_sum, trace_sum, Finset.sum_eq_zero, smul_zero]
    intro g _
    obtain ⟨b, s, hs⟩ := stab_phase hχ g.2
    have hsw : w ≠ s := by
      rintro rfl
      exact hex ⟨g, g.2, b, hs⟩
    rw [hs, mul_smul_comm, trace_smul, pauliString_trace_mul, ite_eq_right hsw, smul_zero]

lemma pauliString_append_apply {a b : ℕ} (p : PauliIndex a) (q : PauliIndex b) (x x' : Qubits a)
    (y y' : Qubits b) :
    pauliString (Fin.append p q) (Fin.append x y) (Fin.append x' y') =
      pauliString p x x' * pauliString q y y' := by
  rw [← kron_pauliString, kron_apply]

lemma star_inv_sqrt (k : ℕ) :
    star (((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹) = ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, RCLike.star_def, Complex.conj_ofReal]

/-- The entries of `|ι_U⟩⟨ι_U|`: `2^{-k} U(y, x) conj(U(y', x'))`. -/
lemma ketbra_choi_apply (U : Op k) (x y x' y' : Qubits k) :
    ketbra (choiState U) (Fin.append x y) (Fin.append x' y') =
      ((2 : ℂ) ^ k)⁻¹ * (U y x * star (U y' x')) := by
  rw [ketbra_apply, choiState_append, choiState_append, star_mul', star_inv_sqrt,
    ← sqrt_two_pow_mul_self k, mul_inv]
  ring

/-- **The expectation of `W_p ⊗ W_q` on the Choi state** (BCHK20 p. 51, Lemma A.13, with the reference
register first): `2^{-k} ∑_{x,x'} W_p(x,x') (U† W_q U)(x,x')`. -/
lemma trace_choi (U : Op k) (p q : PauliIndex k) :
    (pauliString (Fin.append p q) * ketbra (choiState U)).trace =
      ((2 : ℂ) ^ k)⁻¹ * ∑ x, ∑ x', pauliString p x x' * (Uᴴ * pauliString q * U) x x' := by
  have hL : (pauliString (Fin.append p q) * ketbra (choiState U)).trace =
      ∑ x, ∑ y, ∑ x', ∑ y', pauliString p x x' * pauliString q y y' *
        (((2 : ℂ) ^ k)⁻¹ * (U y' x' * star (U y x))) := by
    rw [Matrix.trace, sum_qubits_add]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.diag_apply, mul_apply, sum_qubits_add]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [pauliString_append_apply, ketbra_choi_apply]
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_comm, mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_apply]
  ring

lemma sum_entries_eq_trace (P M : Op k) : ∑ x, ∑ x', P x x' * M x x' = (M * Pᵀ).trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [transpose_apply, mul_comm]

/-- The sign in `W_sᵀ = ε_s W_s`: `−1` for each `Y`. -/
def tSign (s : PauliIndex k) : ℂ :=
  ∏ j, (if s j = 2 then -1 else 1)

lemma pauliMat_transpose_apply (p : Fin 4) (a b : Fin 2) :
    pauliMat p b a = (if p = 2 then -1 else 1) * pauliMat p a b := by
  fin_cases p <;> fin_cases a <;> fin_cases b <;> simp [pauliMat, pauliXMat, pauliYMat, pauliZMat]

lemma pauliString_transpose (s : PauliIndex k) : (pauliString s)ᵀ = tSign s • pauliString s := by
  ext x y
  simp only [transpose_apply, pauliString, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, tSign]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => pauliMat_transpose_apply _ _ _

lemma tSign_sq (s : PauliIndex k) : tSign s * tSign s = 1 := by
  rw [tSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num

/-! ## Step 4: BCHK20 Proposition A.12 -/

lemma trace_conjTranspose_mul_string (M : Op k) (s : PauliIndex k) :
    (Mᴴ * pauliString s).trace = star ((M * pauliString s).trace) := by
  rw [← trace_conjTranspose, conjTranspose_mul, pauliString_conjTranspose, trace_mul_comm]

/-- **BCHK20 Proposition A.12**: an operator with `M M† = I` and `Tr(M W_s) ∈ {0, ±2^k}` for every string
`s` is `±` a string. -/
lemma prop_A12 {M : Op k} (hM : M * Mᴴ = 1)
    (htr : ∀ s : PauliIndex k, (M * pauliString s).trace = 0 ∨ (M * pauliString s).trace = 2 ^ k ∨
      (M * pauliString s).trace = -2 ^ k) :
    ∃ (c : ℂ) (s : PauliIndex k), (c = 1 ∨ c = -1) ∧ M = c • pauliString s := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : PauliIndex k → ℂ, ∀ s, (M * pauliString s).trace = t s := ⟨_, fun _ => rfl⟩
  simp only [ht] at htr
  have h2k : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
  -- Parseval: `∑ |Tr(M W_s)|² = 2^k Tr(M M†) = 4^k`
  have hsum : ∑ s, t s * star (t s) = (2 : ℂ) ^ k * 2 ^ k := by
    have h1 := trace_mul_eq_sum_chi M Mᴴ
    simp only [chi_mul_chi, trace_conjTranspose_mul_string, ht, hM, trace_one, div_eq_mul_inv] at h1
    rw [← Finset.sum_mul] at h1
    have hc : ((Fintype.card (Qubits k) : ℕ) : ℂ) = 2 ^ k := by simp
    rw [hc] at h1
    calc ∑ s, t s * star (t s) = (∑ s, t s * star (t s)) * ((2 : ℂ) ^ k)⁻¹ * 2 ^ k := by
          rw [mul_assoc, inv_mul_cancel₀ h2k, mul_one]
      _ = 2 ^ k * 2 ^ k := by rw [← h1]
  have h2s : star ((2 : ℂ) ^ k) = (2 : ℂ) ^ k := by simp
  have hval : ∀ s, t s * star (t s) = if t s = 0 then 0 else (2 : ℂ) ^ k * 2 ^ k := by
    intro s
    rcases htr s with h | h | h <;> rw [h]
    · simp
    · rw [ite_eq_right h2k, h2s]
    · rw [ite_eq_right (neg_ne_zero.2 h2k), star_neg, h2s, neg_mul_neg]
  rw [Finset.sum_congr rfl fun s _ => hval s, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have h4 : (2 : ℂ) ^ k * 2 ^ k ≠ 0 := mul_ne_zero h2k h2k
  have hcard : ((Finset.univ.filter fun s => ¬ t s = 0).card : ℂ) = 1 :=
    mul_right_cancel₀ h4 (hsum.trans (one_mul ((2 : ℂ) ^ k * 2 ^ k)).symm)
  have hcard' : (Finset.univ.filter fun s => ¬ t s = 0).card = 1 := by exact_mod_cast hcard
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 hcard'
  have hzero : ∀ s, s ≠ s₀ → t s = 0 := by
    intro s hs
    by_contra h
    have hmem : s ∈ Finset.univ.filter fun s => ¬ t s = 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [hs₀, Finset.mem_singleton] at hmem
    exact hs hmem
  have hexp := pauli_expansion M
  have hsum1 : ∑ s, (M * pauliString s).trace • pauliString s =
      (M * pauliString s₀).trace • pauliString s₀ := by
    refine Finset.sum_eq_single s₀ (fun s _ hs => ?_) (by simp)
    rw [ht, hzero s hs, zero_smul]
  rw [hsum1, ht] at hexp
  rcases htr s₀ with h | h | h
  · exfalso
    have hmem : s₀ ∈ Finset.univ.filter fun s => ¬ t s = 0 := by
      rw [hs₀]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.1 hmem).2 h
  · refine ⟨1, s₀, Or.inl rfl, ?_⟩
    rw [hexp, h, smul_smul, one_div, inv_mul_cancel₀ h2k]
  · refine ⟨-1, s₀, Or.inr rfl, ?_⟩
    rw [hexp, h, smul_smul, one_div, mul_neg, inv_mul_cancel₀ h2k]

/-! ## Fact A.6 -/

/-- **GKW24 Fact A.6 for `C₀`** (BCHK20 Proposition A.11, the end of the proof of Lemma A.10, Proposition
A.12 and Lemma A.13). -/
theorem factA6 : FactA6 := by
  intro k C hC hZ
  have hU₀ : blockOf (C : Op (k + 1)) 0 ∈ unitaryGroup (Qubits k) ℂ := blockOf_mem_unitaryGroup C.2 hZ
  let C₀ : UOp k := ⟨_, hU₀⟩
  refine ⟨C₀, ?_, blockOf (C : Op (k + 1)) 1, eq_blockLast hZ⟩
  have hcard := card_stab_choi hC hZ
  have hχ : ‖choiState (blockOf (C : Op (k + 1)) 0)‖ = 1 := norm_choiState hU₀
  suffices h : C₀⁻¹ ∈ cliffordGroup k by simpa using inv_mem h
  refine mem_cliffordGroup_of_strings fun q => ?_
  show IsPauliOp ((blockOf (C : Op (k + 1)) 0)ᴴ * pauliString q * ((blockOf (C : Op (k + 1)) 0)ᴴ)ᴴ)
  rw [conjTranspose_conjTranspose]
  obtain ⟨M, hMdef⟩ : ∃ M, M = (blockOf (C : Op (k + 1)) 0)ᴴ * pauliString q * blockOf (C : Op (k + 1)) 0 :=
    ⟨_, rfl⟩
  rw [← hMdef]
  have e1 : blockOf (C : Op (k + 1)) 0 * (blockOf (C : Op (k + 1)) 0)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 hU₀
  have e2 : (blockOf (C : Op (k + 1)) 0)ᴴ * blockOf (C : Op (k + 1)) 0 = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hU₀
  have hMM : M * Mᴴ = 1 := by
    rw [hMdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, pauliString_conjTranspose]
    simp only [mul_assoc]
    rw [← mul_assoc (blockOf (C : Op (k + 1)) 0) (blockOf (C : Op (k + 1)) 0)ᴴ, e1, one_mul,
      ← mul_assoc (pauliString q) (pauliString q), pauliString_mul_self, one_mul, e2]
  have h2k : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have htr : ∀ s : PauliIndex k, (M * pauliString s).trace = 0 ∨ (M * pauliString s).trace = 2 ^ k ∨
      (M * pauliString s).trace = -2 ^ k := by
    intro s
    have h := trace_string_ketbra hχ hcard (Fin.append s q)
    rw [trace_choi, ← hMdef, sum_entries_eq_trace, pauliString_transpose, mul_smul_comm, trace_smul,
      smul_eq_mul] at h
    have key : ∀ v : ℂ, ((2 : ℂ) ^ k)⁻¹ * (tSign s * (M * pauliString s).trace) = v →
        (M * pauliString s).trace = tSign s * 2 ^ k * v := by
      intro v hv
      rw [← hv]
      calc (M * pauliString s).trace
          = tSign s * tSign s * (M * pauliString s).trace * ((2 : ℂ) ^ k * ((2 : ℂ) ^ k)⁻¹) := by
            rw [tSign_sq, mul_inv_cancel₀ h2k]
            ring
        _ = _ := by ring
    rcases h with h | h | h
    · left
      rw [key 0 h, mul_zero]
    · rcases mul_self_eq_one_iff.1 (tSign_sq s) with hs | hs
      · right; left
        rw [key 1 h, hs]
        ring
      · right; right
        rw [key 1 h, hs]
        ring
    · rcases mul_self_eq_one_iff.1 (tSign_sq s) with hs | hs
      · right; right
        rw [key (-1) h, hs]
        ring
      · right; left
        rw [key (-1) h, hs]
        ring
  obtain ⟨c, s, hc, hMs⟩ := prop_A12 hMM htr
  rw [hMs]
  exact isPauliOp_sign_smul hc s

end

end QAlgLib.GKWCOUNT
