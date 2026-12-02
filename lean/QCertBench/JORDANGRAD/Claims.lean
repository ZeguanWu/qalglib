import QCertBench.JORDANGRAD.Lemma20

/-!
# JORDANGRAD: the cost, the median and Jordan's kickback

* `cost`: claim `Cost`, counted from the program.
* `medianValue_isMedian`: claim `MedianValue`.
* `jordanKickback`: claim `JordanKickback`, from KICKBACK's family claim.
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix

noncomputable section

variable {d n : ℕ}

/-! ## The cost -/

lemma count_isLeft_ofCircuit (C : Circuit Gate (d * n)) :
    Circuit.count (fun _ s => s.isLeft) (Program.ofCircuit C : JProgram d n) = C.length := by
  unfold Circuit.count Program.ofCircuit
  rw [List.countP_map]
  exact List.countP_eq_length.2 fun i _ => rfl

lemma count_flatMap_const {G : ℕ → Type} {m : ℕ} (p : ∀ k, G k → Bool) {α : Type}
    (F : α → Circuit G m) (c : ℕ) (h : ∀ i, Circuit.count p (F i) = c) (l : List α) :
    Circuit.count p (l.flatMap F) = l.length * c := by
  induction l with
  | nil => simp [Circuit.count]
  | cons t l ih =>
    rw [List.flatMap_cons, AA.count_append, ih, h, List.length_cons]
    ring

lemma length_gridIQFT (n : ℕ) :
    (gridIQFT n).length = 2 * n + (n + n * (n - 1) / 2 + n / 2) := by
  obtain ⟨-, -, -, -, -, -, -, hsize, -⟩ := circuitClaim n
  obtain ⟨-, -, -, -, -, -, hinv⟩ := inverseCircuit n
  have h1 : ((qftCircuit n).inverse fun _ g => g.adjoint).length =
      n + n * (n - 1) / 2 + n / 2 := hinv.trans hsize
  have h2 : (gridPhases n).length = n := by simp [gridPhases]
  rw [gridIQFT, List.length_append, List.length_append, h1, h2]
  ring

lemma arity_of_mem_gridIQFT {i : Instr Gate n} (hi : i ∈ gridIQFT n) : i.arity ≤ 2 := by
  simp only [gridIQFT, List.mem_append] at hi
  have hphase : ∀ {i : Instr Gate n}, i ∈ gridPhases n → i.arity ≤ 2 := by
    intro i hi
    simp only [gridPhases, List.mem_map] at hi
    obtain ⟨t, -, rfl⟩ := hi
    simp [phaseInstr]
  rcases hi with (hi | hi) | hi
  · exact hphase hi
  · obtain ⟨-, -, hcls, -⟩ := inverseCircuit n
    rcases hcls i hi with h | h | ⟨s, -, -, hs⟩
    · exact QPE.arity_le_two i.gate (Or.inl h)
    · exact QPE.arity_le_two i.gate (Or.inr (Or.inl h))
    · exact QPE.arity_le_two i.gate (Or.inr (Or.inr (by rw [hs]; rfl)))
  · exact hphase hi

theorem cost : Cost := by
  intro d n
  have hcountZero : ∀ (p : ∀ k, QSym Unit (fun _ => d * n) oracleAccess k → Bool),
      (∀ k (g : Gate k), p k (Sum.inl g) = false) →
      Circuit.count p (iqftLayer d n) = 0 := by
    intro p hp
    rw [iqftLayer, count_flatMap_const p _ 0 fun i => AA.count_ofCircuit p hp _, mul_zero]
  have hleft : Circuit.count (fun _ s => s.isLeft) (jordanProgram d n) =
      d * n + d * (2 * n + (n + n * (n - 1) / 2 + n / 2)) := by
    rw [jordanProgram, AA.count_append, AA.count_append, hLayer, count_isLeft_ofCircuit, iqftLayer,
      count_flatMap_const _ _ (2 * n + (n + n * (n - 1) / 2 + n / 2)) fun i => by
        rw [count_isLeft_ofCircuit, Circuit.mapWires, List.length_map, length_gridIQFT]]
    simp [oracleCall, Circuit.count, QPE.hadamards]
  refine ⟨?_, ?_, fun i hi hl => ?_, hleft, ?_⟩
  · rw [Program.queries, jordanProgram, AA.count_append, AA.count_append, hLayer,
      AA.count_ofCircuit _ (fun _ _ => rfl), hcountZero _ (fun _ _ => rfl)]
    rfl
  · rw [Program.calls, jordanProgram, AA.count_append, AA.count_append, hLayer,
      AA.count_ofCircuit _ (fun _ _ => rfl), hcountZero _ (fun _ _ => rfl)]
    simp [oracleCall, Circuit.count, BoxSym.call]
  · simp only [jordanProgram, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · simp only [hLayer, Program.ofCircuit, QPE.hadamards, List.map_map, List.mem_map] at hi
      obtain ⟨t, -, rfl⟩ := hi
      simp [hInstr]
    · simp only [oracleCall, List.mem_singleton] at hi
      subst hi
      simp at hl
    · simp only [iqftLayer, List.mem_flatMap, Program.ofCircuit, Circuit.mapWires, List.map_map,
        List.mem_map] at hi
      obtain ⟨_, -, i', hi', rfl⟩ := hi
      exact arity_of_mem_gridIQFT hi'
  · rw [hleft]
    have hs := size_bound n
    nlinarith

/-! ## The median -/

theorem medianValue_isMedian : MedianValue := by
  intro t x ht
  obtain ⟨a, ha, hm⟩ : ∃ a : Fin t, (a : ℕ) = t / 2 ∧ medianValue x = x (Tuple.sort x a) := by
    refine ⟨⟨t / 2, Nat.div_lt_self ht (by norm_num)⟩, rfl, ?_⟩
    unfold medianValue
    split_ifs
    rfl
  have hmono := Tuple.monotone_sort x
  rw [hm]
  constructor
  · have hc : (Finset.Iic a).card ≤
        (Finset.univ.filter fun i => x i ≤ x (Tuple.sort x a)).card :=
      Finset.card_le_card_of_injOn (Tuple.sort x)
        (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono (Finset.mem_Iic.1 hj)⟩)
        (Tuple.sort x).injective.injOn
    rw [Fin.card_Iic, ha] at hc
    omega
  · have hc : (Finset.Ici a).card ≤
        (Finset.univ.filter fun i => x (Tuple.sort x a) ≤ x i).card :=
      Finset.card_le_card_of_injOn (Tuple.sort x)
        (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono (Finset.mem_Ici.1 hj)⟩)
        (Tuple.sort x).injective.injOn
    rw [Fin.card_Ici, ha] at hc
    omega

/-! ## Jordan's kickback -/

/-- The label of `(toNat y + b) mod 2^{n_o}`. -/
def addLabel (no b : ℕ) (y : Qubits no) : Qubits no :=
  (labelEquiv no).symm ⟨(toNat y + b) % 2 ^ no, Nat.mod_lt _ (by positivity)⟩

lemma toNat_addLabel (no b : ℕ) (y : Qubits no) :
    toNat (addLabel no b y) = (toNat y + b) % 2 ^ no := by
  rw [addLabel, ← labelEquiv_apply, Equiv.apply_symm_apply]

lemma addOp_apply (no b : ℕ) (x y : Qubits no) :
    addOp no b x y = if x = addLabel no b y then 1 else 0 := by
  have h : toNat x = (toNat y + b) % 2 ^ no ↔ x = addLabel no b y := by
    rw [← toNat_addLabel]
    exact ⟨fun h => QPE.toNat_injective h, fun h => by rw [h]⟩
  simp only [addOp, Matrix.of_apply, h]

lemma addLabel_injective (no b : ℕ) : Function.Injective (addLabel no b) := by
  intro y y' h
  have h1 := congrArg toNat h
  rw [toNat_addLabel, toNat_addLabel] at h1
  have h2 : toNat y + b ≡ toNat y' + b [MOD 2 ^ no] := h1
  have h3 := Nat.ModEq.add_right_cancel' b h2
  exact QPE.toNat_injective (Nat.ModEq.eq_of_lt_of_lt h3 (toNat_lt y) (toNat_lt y'))

lemma addLabel_bijective (no b : ℕ) : Function.Bijective (addLabel no b) :=
  Finite.injective_iff_bijective.1 (addLabel_injective no b)

lemma addOp_mem_unitaryGroup (no b : ℕ) : addOp no b ∈ unitaryGroup (Qubits no) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext y y'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [conjTranspose_apply, addOp_apply]
  rw [Finset.sum_eq_single (addLabel no b y)]
  · rw [if_pos rfl, star_one, one_mul]
    by_cases h : y = y'
    · subst h
      simp
    · rw [if_neg h, if_neg fun he => h (addLabel_injective no b he)]
  · intro x _ hx
    rw [if_neg hx]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Adding `b` modulo `2^{n_o}` multiplies the ancilla state by `e^{2πi b/2^{n_o}}`. -/
lemma act_addOp_ancilla (no b : ℕ) :
    act (addOp no b) (ancillaState no) =
      Complex.exp (2 * Real.pi * Complex.I * (((b : ℝ) / 2 ^ no : ℝ) : ℂ)) • ancillaState no := by
  have hanc : ∀ a : Qubits no, ancillaState no a = ((Real.sqrt (2 ^ no) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (((toNat a : ℝ) / 2 ^ no : ℝ) : ℂ))) := by
    intro a
    rw [ancillaState, PiLp.smul_apply, smul_eq_mul, QPE.sum_smul_ket_apply]
  have hneg : ∀ v : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (v : ℂ))) = QPE.ex (-v) := by
    intro v
    unfold QPE.ex
    congr 1
    push_cast
    ring
  -- `e^{-2πi y/N} = e^{2πi b/N} e^{-2πi ((y + b) mod N)/N}`
  have key : ∀ y : Qubits no,
      Complex.exp (-(2 * Real.pi * Complex.I * (((toNat y : ℝ) / 2 ^ no : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (((b : ℝ) / 2 ^ no : ℝ) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            (((toNat (addLabel no b y) : ℝ) / 2 ^ no : ℝ) : ℂ))) := by
    intro y
    rw [hneg, hneg, toNat_addLabel]
    show _ = QPE.ex ((b : ℝ) / 2 ^ no) * _
    rw [← QPE.ex_add]
    have h2 : (2 : ℝ) ^ no ≠ 0 := by positivity
    have hdm : (((toNat y + b) % 2 ^ no : ℕ) : ℝ) +
        2 ^ no * (((toNat y + b) / 2 ^ no : ℕ) : ℝ) = (toNat y : ℝ) + b := by
      exact_mod_cast Nat.mod_add_div (toNat y + b) (2 ^ no)
    have hv : (b : ℝ) / 2 ^ no + -((((toNat y + b) % 2 ^ no : ℕ) : ℝ) / 2 ^ no) =
        -((toNat y : ℝ) / 2 ^ no) + (((((toNat y + b) / 2 ^ no : ℕ) : ℤ)) : ℝ) := by
      have hb : (b : ℝ) = (((toNat y + b) % 2 ^ no : ℕ) : ℝ) +
          2 ^ no * (((toNat y + b) / 2 ^ no : ℕ) : ℝ) - toNat y := by
        linarith
      rw [hb, Int.cast_natCast]
      field_simp
      ring
    rw [hv, QPE.ex_add_int]
  ext x
  obtain ⟨y, rfl⟩ := (addLabel_bijective no b).2 x
  rw [act_apply, Finset.sum_eq_single y]
  · rw [addOp_apply, if_pos rfl, one_mul, PiLp.smul_apply, smul_eq_mul, hanc, hanc, key y]
    ring
  · intro z _ hz
    rw [addOp_apply, if_neg fun h => hz (addLabel_injective no b h).symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem jordanKickback : JordanKickback := by
  intro m no b c
  refine ⟨fun one hone => ?_, ?_⟩
  · rw [act_conjTranspose_qftOp_ket, ancillaState, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, hone]
    congr 2
    rw [DFT.root, ← Complex.exp_int_mul]
    congr 1
    have h2 : ((2 : ℂ) ^ no) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    field_simp
  · exact KICKBACK.kickback_family m no (fun x => addOp no (b x)) (ancillaState no)
      (fun x => (b x : ℝ) / 2 ^ no) (fun x => addOp_mem_unitaryGroup no (b x))
      (fun x => act_addOp_ancilla no (b x)) c

end

end QCertBench.JORDANGRAD
