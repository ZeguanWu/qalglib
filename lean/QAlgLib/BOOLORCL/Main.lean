import QAlgLib.BOOLORCL.Lookup
import QAlgLib.BOOLORCL.Count
import QAlgLib.BOOLORCL.Sanity2
import QAlgLib.AE.Program

/-!
# BOOLORCL: the main theorem (second statement)

* `exactImpl_lookup`: the lookup circuit (`Lookup.lean`) as an exact implementation of `U_f` on
  `(n + r) + m` wires, `m` the number of its ancillas.
* `lookupSplit`: claim `LookupSplit`, with the constant `63`.
* `booleanOracleLe`: claim `BooleanOracleLe`, from `lookupSplit` at `k = lowBits n r`.
* `hasExactImpl_signOracle`: Liu26's kickback. From an exact implementation of `U_f` with
  `f(x) = (1 − σ_x)/2` (`ℓ` T gates, `m` ancillas), one of `S_σ` with `ℓ` T gates and `1 + m`
  ancillas: the output qubit is an ancilla, prepared in `|−⟩` by `X`, `H` and returned by `H`, `X`.
* `signOracle_claim`: claim `SignOracle`, from `booleanOracleLe` at `r = 1`.
* `statement2 : Statement2`.
-/

namespace QAlgLib.BOOLORCL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-! ## The Boolean-function oracle -/

/-- The wires of the lookup circuit: `x`, then `y`, then the ancillas. -/
def stdWires (n r : ℕ) (B : Type) [Fintype B] :
    Fin n ⊕ Fin r ⊕ B → Fin ((n + r) + Fintype.card B) :=
  Sum.elim (fun i => Fin.castAdd _ (Fin.castAdd r i))
    (Sum.elim (fun j => Fin.castAdd _ (Fin.natAdd n j))
      (fun b => Fin.natAdd (n + r) (Fintype.equivFin B b)))

lemma stdWires_injective (n r : ℕ) (B : Type) [Fintype B] :
    Function.Injective (stdWires n r B) := by
  rintro (i | i | i) (j | j | j) h <;>
    simp only [stdWires, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd] at h
  · rw [Fin.ext h]
  · omega
  · omega
  · omega
  · rw [Fin.ext (show i.val = j.val by omega)]
  · omega
  · omega
  · omega
  · have e : i = j := (Fintype.equivFin B).injective (Fin.ext (by omega))
    rw [e]

/-- **The lookup circuit implements `U_f` exactly**, with clean ancillas. -/
theorem exactImpl_lookup {h k r q₁ q₂ : ℕ} {A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (i₁ : IndicatorCircuit h A₁ q₁) (i₂ : IndicatorCircuit k A₂ q₂)
    (f : Qubits (h + k) → Qubits r) :
    HasExactImpl (boolOracle f) ((2 * q₁ + 2 * q₂ + 2 ^ k * r) * 7)
      (Fintype.card (LookupAnc h k r A₁ A₂)) := by
  obtain ⟨C, hC, hm⟩ := exists_lookup i₁ i₂ f (stdWires (h + k) r (LookupAnc h k r A₁ A₂))
    (stdWires_injective _ _ _)
  refine ⟨C, hC, ?_⟩
  apply MCGATE.cleanImpl_of_ket
  intro x
  refine (hm (Fin.append x 0) fun a => ?_).trans ?_
  · simp [stdWires]
  rw [act_boolOracle_ket', tensor_ket]
  have hx : (fun i : Fin (h + k) => Fin.append x (0 : Qubits _)
      (stdWires (h + k) r (LookupAnc h k r A₁ A₂) (.inl i))) = fun i => x (Fin.castAdd r i) := by
    funext i
    simp [stdWires]
  rw [hx]
  refine congrArg ket (funext fun u => ?_)
  rw [Pi.add_apply, Finset.sum_apply]
  refine Fin.addCases (fun v => ?_) (fun v => ?_) u
  · rw [Fin.append_left, Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) v
    · rw [oracleMap, Fin.append_left, Finset.sum_eq_zero, add_zero]
      intro j _
      refine Pi.single_eq_of_ne (fun e => ?_) _
      have := congrArg Fin.val e
      simp [stdWires] at this
      omega
    · rw [oracleMap, Fin.append_right, Pi.add_apply, Finset.sum_eq_single j]
      · exact congrArg _ (Pi.single_eq_same _ _)
      · intro j' _ hj
        refine Pi.single_eq_of_ne (fun e => hj ?_) _
        have := congrArg Fin.val e
        simp [stdWires] at this
        exact Fin.ext this.symm
      · simp
  · rw [Fin.append_right, Fin.append_right, Finset.sum_eq_zero, add_zero]
    intro j _
    refine Pi.single_eq_of_ne (fun e => ?_) _
    have := congrArg Fin.val e
    simp [stdWires] at this
    omega

/-- **LKS18's count before `k` is chosen**, with the constant `63`. -/
theorem lookupSplit_63 (n r k : ℕ) (hk : k ≤ n) (hr : 1 ≤ r) (f : Qubits n → Qubits r) :
    ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ 63 * (2 ^ (n - k) + (r : ℝ) * 2 ^ k) ∧
      (m : ℝ) ≤ 63 * (2 ^ (n - k) + (r : ℝ) * 2 ^ k) ∧ HasExactImpl (boolOracle f) ℓ m := by
  obtain ⟨h, rfl⟩ : ∃ h, n = h + k := ⟨n - k, by omega⟩
  obtain ⟨A₁, _, q₁, c₁, d₁, i₁⟩ := exists_indicator h
  obtain ⟨A₂, _, q₂, c₂, d₂, i₂⟩ := exists_indicator k
  have hkr : 2 ^ k ≤ r * 2 ^ k := Nat.le_mul_of_pos_left _ hr
  refine ⟨_, _, ?_, ?_, exactImpl_lookup i₁ i₂ f⟩
  · rw [Nat.add_sub_cancel]
    have : (2 * q₁ + 2 * q₂ + 2 ^ k * r) * 7 ≤ 63 * (2 ^ h + r * 2 ^ k) := by
      rw [mul_comm (2 ^ k) r]
      omega
    exact_mod_cast this
  · rw [Nat.add_sub_cancel]
    have hc : Fintype.card (LookupAnc h k r A₁ A₂) =
        2 ^ h + (2 ^ k + (r * 2 ^ k + (Fintype.card A₁ + Fintype.card A₂))) := by
      simp [LookupAnc, Qubits, mul_comm]
    have : Fintype.card (LookupAnc h k r A₁ A₂) ≤ 63 * (2 ^ h + r * 2 ^ k) := by
      rw [hc]
      omega
    exact_mod_cast this

/-- The claim `LookupSplit`. -/
theorem lookupSplit : LookupSplit :=
  ⟨63, lookupSplit_63⟩

/-- **Tan25 Lemma 2.3 for `1 ≤ r ≤ 2^n`** (the claim `BooleanOracleLe`): LKS18's choice of `k`. -/
theorem booleanOracleLe : BooleanOracleLe := by
  refine ⟨189, fun n r hr hrn f => ?_⟩
  have hs := split_le hr hrn
  obtain ⟨ℓ, m, hℓ, hm, hE⟩ := lookupSplit_63 n r (lowBits n r) (lowBits_le hr hrn) hr f
  exact ⟨ℓ, m, by linarith, by linarith, hE⟩

/-! ## The sign oracle: the kickback -/

lemma wire_last (n : ℕ) : AA.wire (Fin.natAdd n (0 : Fin 1)) = Fin.natAddEmb n := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

/-- A one-qubit matrix on the last wire of `n + 1` acts on the second factor. -/
lemma act_last {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : State n) (u : State 1) :
    act (embed (AA.wire (Fin.natAdd n (0 : Fin 1))) (op1 A)) (tensor φ u) =
      tensor φ (act (op1 A) u) := by
  rw [wire_last, AE.act_embed_natAdd]

lemma act_X_zero : act (op1 pauliXMat) (ket (0 : Qubits 1)) = ket ![1] := by
  rw [show (0 : Qubits 1) = ![0] from by decide, act_op1_ket]
  simp [pauliXMat]

lemma act_X_one : act (op1 pauliXMat) (ket ![1]) = ket (0 : Qubits 1) := by
  rw [show (0 : Qubits 1) = ![0] from by decide, act_op1_ket]
  simp [pauliXMat]

lemma act_H_minus : act (op1 hadamardMat) Query.ketMinus = ket ![1] := by
  rw [Query.ketMinus, show Gate.H.mat = op1 hadamardMat from rfl, ← AA.act_mul_apply, ← op1_mul,
    hadamardMat_mul_self, op1_one, act_one, one_apply_eq_self]

/-- `X` then `H` on the last wire: `|0⟩ ↦ |−⟩`. -/
def prepMinus (n : ℕ) : Program (n + 1) :=
  ctX (Fin.natAdd n 0) ++ ct1 .H (Fin.natAdd n 0)

/-- `H` then `X` on the last wire: `|−⟩ ↦ |0⟩`. -/
def unprepMinus (n : ℕ) : Program (n + 1) :=
  ct1 .H (Fin.natAdd n 0) ++ ctX (Fin.natAdd n 0)

lemma tCount_prepMinus (n : ℕ) : tCount (prepMinus n) = 0 := by
  rw [prepMinus, tCount_append, tCount_ctX, tCount_ct1]
  rfl

lemma tCount_unprepMinus (n : ℕ) : tCount (unprepMinus n) = 0 := by
  rw [unprepMinus, tCount_append, tCount_ctX, tCount_ct1]
  rfl

lemma act_prepMinus {n : ℕ} (φ : State n) :
    act (progOp (prepMinus n)) (tensor φ (ket 0)) = tensor φ Query.ketMinus := by
  rw [prepMinus, progOp_append, AA.act_mul_apply, progOp_ctX, progOp_H, act_last, act_last,
    act_X_zero]
  rfl

lemma act_unprepMinus {n : ℕ} (φ : State n) :
    act (progOp (unprepMinus n)) (tensor φ Query.ketMinus) = tensor φ (ket 0) := by
  rw [unprepMinus, progOp_append, AA.act_mul_apply, progOp_ctX, progOp_H, act_last, act_last,
    act_H_minus, act_X_one]

/-- The Boolean function `f(x) = (1 − σ_x)/2` of Liu26's kickback, with one output bit. -/
def signFun {n : ℕ} (σ : Qubits n → ℂ) : Qubits n → Qubits 1 := fun x =>
  ![if σ x = 1 then 0 else 1]

/-- **Phase kickback** (Liu26 Lemma 1, second paragraph): an exact implementation of `U_f`,
`f(x) = (1 − σ_x)/2`, with `ℓ` T gates and `m` ancillas gives one of `S_σ` with `ℓ` T gates and
`1 + m` ancillas. -/
theorem hasExactImpl_signOracle {n ℓ m : ℕ} (σ : Qubits n → ℂ) (hσ : ∀ x, σ x = 1 ∨ σ x = -1)
    (h : HasExactImpl (boolOracle (signFun σ)) ℓ m) : HasExactImpl (signOracle σ) ℓ (1 + m) := by
  set V : Op (n + 1) := progOp (unprepMinus n) * (boolOracle (signFun σ) * progOp (prepMinus n))
    with hV
  have hVu : V ∈ unitaryGroup (Qubits (n + 1)) ℂ :=
    mul_mem (progOp_mem_unitaryGroup _)
      (mul_mem (boolOracle_mem_unitaryGroup _) (progOp_mem_unitaryGroup _))
  have hVi : ImplementsWithin V (signOracle σ) 0 := by
    rw [pointwise_form]
    refine ⟨le_rfl, fun ψ => ?_⟩
    have e : act V (tensor ψ (ket 0)) = tensor (act (signOracle σ) ψ) (ket 0) := by
      rw [hV, AA.act_mul_apply, AA.act_mul_apply, act_prepMinus, boolOracle_eq_bitOracle,
        AA.act_bitOracle_tensor_ketMinus, act_unprepMinus, signOracle_eq_phaseOracle σ hσ]
      rfl
    rw [e, sub_self, norm_zero, zero_mul]
  have hVe : HasExactImpl V ℓ m := by
    have h3 := programComposition_exact (n + 1) m 3 ![0, m, 0] ![0, ℓ, 0]
      ![progOp (unprepMinus n), boolOracle (signFun σ), progOp (prepMinus n)]
      (by intro i; fin_cases i <;> simp)
      (by
        intro i
        fin_cases i
        · exact ⟨unprepMinus n, tCount_unprepMinus n, exactImpl_self (unprepMinus n)⟩
        · exact h
        · exact ⟨prepMinus n, tCount_prepMinus n, exactImpl_self (prepMinus n)⟩)
    simpa [List.ofFn_succ, Fin.sum_univ_succ, hV] using h3
  obtain ⟨C, hC, hCi⟩ := (ancillaCount_claim n (signOracle σ) 0 ℓ (1 + m)).2
    ⟨1, m, rfl, V, hVu, hVi, hVe⟩
  exact ⟨C, hC, (exactIsZeroError_claim n (1 + m) C (signOracle σ)).2 hCi⟩

/-- **The claim `SignOracle`**, from `booleanOracleLe` at `r = 1 ≤ 2^n`. -/
theorem signOracle_claim : SignOracle := by
  obtain ⟨c, hc⟩ := booleanOracleLe
  refine ⟨c + 1, fun n σ hσ => ?_⟩
  obtain ⟨ℓ, m, hℓ, hm, hE⟩ := hc n 1 le_rfl Nat.one_le_two_pow (signFun σ)
  have h1 := one_le_sqrt n (le_refl 1)
  rw [Nat.cast_one, one_mul] at hℓ hm h1
  refine ⟨ℓ, 1 + m, ?_, ?_, hasExactImpl_signOracle σ hσ hE⟩
  · linarith
  · rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- **The second statement of item `BOOLORCL`** (block `boolorcl`). -/
theorem statement2 : Statement2 :=
  ⟨lookupSplit, booleanOracleLe, signOracle_claim⟩

end

end QAlgLib.BOOLORCL
