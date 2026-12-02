import QCertBench.AMPTRANS.Comparator
import QCertBench.QPE.Run

/-!
# AMPTRANS: the Hadamards and the states of Eqs. (6)–(7)

* `act_refH_ket`: the Hadamards on `ref` send `|x⟩_ref` to `2^{-n/2} ∑_y (-1)^{x·y} |y⟩_ref`.
* `after_comparison`, `transduced`: for any operator with the action of Eq. (4), times a scalar,
  the states of Eqs. (6) and (7), on any input.
* The claims `AfterComparison` and `Output`.
-/

namespace QCertBench.AMPTRANS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS QCertBench.QFT

noncomputable section

variable {k n : ℕ}

/-! ## Labels -/

lemma append_inj {p q : ℕ} {x x' : Qubits p} {y y' : Qubits q} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  rw [eq_append_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← h1]
      funext i
      rw [Fin.append_left]
    · rw [← h2]
      funext i
      rw [Fin.append_right]
  · rintro ⟨rfl, rfl⟩
    constructor <;> funext i <;> simp [Fin.append_left, Fin.append_right]

lemma label_eq_iff {e e' : Qubits k} {b b' x x' c c' : Qubits n} {f f' : Fin 2} :
    label e b x f c = label e' b' x' f' c' ↔ e = e' ∧ b = b' ∧ x = x' ∧ f = f' ∧ c = c' := by
  simp only [label, append_inj]
  have hf : (![f] : Qubits 1) = ![f'] ↔ f = f' := by
    constructor
    · intro h
      simpa using congrFun h 0
    · rintro rfl
      rfl
  rw [hf]
  tauto

lemma exists_label (z : Qubits (Size k n)) :
    ∃ (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n), z = label e b x f c := by
  obtain ⟨u, c, rfl⟩ : ∃ u c, z = Fin.append u c := ⟨_, _, (eq_append_iff z _ _).2 ⟨rfl, rfl⟩⟩
  obtain ⟨v, g, rfl⟩ : ∃ v g, u = Fin.append v g := ⟨_, _, (eq_append_iff u _ _).2 ⟨rfl, rfl⟩⟩
  obtain ⟨w, x, rfl⟩ : ∃ w x, v = Fin.append w x := ⟨_, _, (eq_append_iff v _ _).2 ⟨rfl, rfl⟩⟩
  obtain ⟨e, b, rfl⟩ : ∃ e b, w = Fin.append e b := ⟨_, _, (eq_append_iff w _ _).2 ⟨rfl, rfl⟩⟩
  refine ⟨e, b, x, g 0, c, ?_⟩
  have hg : g = ![g 0] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  rw [label, ← hg]

/-! ## Scalars -/

lemma sqrt_two_pow' (n : ℕ) : ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ = branchScale n := by
  have h : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [h, branchScale]
  push_cast
  rw [inv_pow]

lemma branchScale_mul_self (n : ℕ) : branchScale n * branchScale n = ((2 : ℂ) ^ n)⁻¹ := by
  rw [branchScale, ← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
    inv_pow]
  norm_num

/-! ## The Hadamards on `ref` -/

lemma refW_injective : Function.Injective (refW k n) := wires_comparator.aa

lemma refH_eq : refH k n = ((List.finRange n).map (refW k n)).map hInstr := by
  rw [refH, List.map_map]
  rfl

lemma refH_nodup : ((List.finRange n).map (refW k n)).Nodup :=
  (List.nodup_finRange n).map refW_injective

/-- `H|a⟩` at `b`. -/
lemma hadamard_basisVec (a b : Fin 2) :
    (Matrix.mulVec hadamardMat (basisVec a)) b =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ ((a : ℕ) * (b : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, basisVec]
  revert a b
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
    simp [hadamardMat]

lemma prod_basisVec {p : ℕ} (u v : Qubits p) :
    ∏ i, basisVec (u i) (v i) = if v = u then 1 else 0 := by
  have h := congrArg (fun φ : State p => φ v) (ket_eq_prodState u)
  simp only [prodState_apply, ket_apply] at h
  exact h.symm

/-- The Hadamards on `ref`, on a basis state, as a product over all wires. -/
lemma act_refH_coord (y z : Qubits (Size k n)) :
    act (evalG (refH k n)) (ket y) z =
      ∏ t, if t ∈ (List.finRange n).map (refW k n)
        then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ ((y t : ℕ) * (z t : ℕ))
        else basisVec (y t) (z t) := by
  rw [ket_eq_prodState, refH_eq]
  show act (Circuit.eval (fun _ g => Gate.mat g) _) _ _ = _
  rw [QPE.act_hadamards_list _ refH_nodup, prodState_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · exact hadamard_basisVec _ _
  · rfl

/-- **The Hadamards on `ref`.** -/
lemma act_refH_ket (e : Qubits k) (b x : Qubits n) (f : Fin 2) (a : Qubits n) :
    act (evalG (refH k n)) (ket (label e b x f a)) =
      branchScale n • ∑ y : Qubits n, walsh x y • ket (label e b y f a) := by
  ext z
  obtain ⟨e', b', x', f', a', rfl⟩ := exists_label z
  rw [act_refH_coord, Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add]
  have hmem : ∀ t : Fin (Size k n), t ∈ (List.finRange n).map (refW k n) ↔ ∃ i, refW k n i = t := by
    intro t
    simp
  have henv : ∀ i : Fin k, Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.castAdd n i))) ∉
      (List.finRange n).map (refW k n) := by
    intro i
    rw [hmem]
    rintro ⟨j, hj⟩
    simp only [refW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hj
    omega
  have hdat : ∀ i : Fin n, Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.natAdd k i))) ∉
      (List.finRange n).map (refW k n) := by
    intro i
    rw [hmem]
    rintro ⟨j, hj⟩
    simp only [refW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hj
    omega
  have href : ∀ i : Fin n, Fin.castAdd n (Fin.castAdd 1 (Fin.natAdd (k + n) i)) ∈
      (List.finRange n).map (refW k n) := by
    intro i
    rw [hmem]
    exact ⟨i.rev, by simp [refW]⟩
  have hflg : ∀ i : Fin 1, Fin.castAdd n (Fin.natAdd (k + n + n) i) ∉
      (List.finRange n).map (refW k n) := by
    intro i
    rw [hmem]
    rintro ⟨j, hj⟩
    simp only [refW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hj
    omega
  have hanc : ∀ i : Fin n, Fin.natAdd (k + n + n + 1) i ∉ (List.finRange n).map (refW k n) := by
    intro i
    rw [hmem]
    rintro ⟨j, hj⟩
    simp only [refW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hj
    omega
  simp only [henv, hdat, href, hflg, hanc, ite_true, ite_false, label, Fin.append_left,
    Fin.append_right]
  rw [prod_basisVec, prod_basisVec, prod_basisVec, prod_basisVec, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply, ket_apply, append_inj]
  by_cases he : e' = e <;> by_cases hb : b' = b <;> by_cases hf : ![f'] = ![f] <;>
    by_cases ha : a' = a <;> simp [he, hb, hf, ha, branchScale, walsh]

/-! ## The input -/

/-- The amplitude of the input on a label. -/
lemma input_label (φ : State (k + n)) (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    input φ (label e b x f c) =
      φ (Fin.append e b) * (if x = 0 then 1 else 0) * (if ![f] = ![(0 : Fin 2)] then 1 else 0) *
        (if c = 0 then 1 else 0) := by
  simp only [input, tensor_apply, label, Fin.append_left, Fin.append_right, ket_apply]

/-- The input as a sum over `env` and `data`. -/
lemma input_eq (φ : State (k + n)) :
    input φ = ∑ e : Qubits k, ∑ b : Qubits n, φ (Fin.append e b) • ket (label e b 0 0 0) := by
  ext z
  obtain ⟨e', b', x', f', a', rfl⟩ := exists_label z
  rw [input_label]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply, ket_apply, label_eq_iff]
  rw [Finset.sum_eq_single e', Finset.sum_eq_single b']
  · by_cases hx : x' = 0 <;> by_cases hf : f' = 0 <;> by_cases ha : a' = 0 <;> simp [hx, hf, ha]
  · intro b _ hb
    simp [hb.symm]
  · simp
  · intro e _ he
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [he.symm]
  · simp

lemma norm_input (φ : State (k + n)) : ‖input φ‖ = ‖φ‖ := by
  simp only [input, norm_tensor, norm_ket, mul_one]

/-! ## Eqs. (6) and (7) for an operator with the action of Eq. (4) -/

lemma walsh_zero_left (y : Qubits n) : walsh 0 y = 1 := by
  simp [walsh]

/-- The Hadamards on the input: a uniform superposition in `ref`. -/
lemma act_refH_input (φ : State (k + n)) :
    act (evalG (refH k n)) (input φ) =
      ∑ e : Qubits k, ∑ b : Qubits n,
        φ (Fin.append e b) • branchScale n • ∑ x : Qubits n, ket (label e b x 0 0) := by
  rw [input_eq]
  simp only [map_sum, map_smul, act_refH_ket, walsh_zero_left, one_smul]

/-- **Eq. (6).** -/
lemma after_comparison {K : Op (Size k n)} {s : ℂ}
    (hK : ∀ (e : Qubits k) (b x : Qubits n) (f : Fin 2),
      act K (ket (label e b x f 0)) = s • ket (label e b x (f + flagBit x b) 0))
    (φ : State (k + n)) :
    act K (act (evalG (refH k n)) (input φ)) = s • compState φ := by
  rw [act_refH_input, compState, sqrt_two_pow']
  simp only [map_sum, map_smul, hK, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => ?_
  simp only [smul_smul]
  congr 1
  ring

/-- The Hadamards on the state of Eq. (6) give the state of Eq. (7). -/
lemma act_refH_compState (φ : State (k + n)) :
    act (evalG (refH k n)) (compState φ) = outState φ := by
  rw [compState, sqrt_two_pow', outState]
  simp only [map_smul, map_sum, act_refH_ket]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hP : ∑ x : Qubits n, ∑ y : Qubits n, walsh x y • ket (label e b y (flagBit x b) 0) =
      ∑ y : Qubits n, ∑ f : Fin 2,
        (∑ x : Qubits n, if flagBit x b = f then walsh x y else 0) • ket (label e b y f 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.sum_univ_two]
    rcases Fin.exists_fin_two.1 ⟨flagBit x b, rfl⟩ with h | h <;> simp [h]
  have hL : branchScale n • ∑ x : Qubits n, φ (Fin.append e b) •
        branchScale n • ∑ y : Qubits n, walsh x y • ket (label e b y (flagBit x b) 0) =
      (φ (Fin.append e b) * ((2 : ℂ) ^ n)⁻¹) •
        ∑ x : Qubits n, ∑ y : Qubits n, walsh x y • ket (label e b y (flagBit x b) 0) := by
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← branchScale_mul_self]
    congr 1
    ring
  rw [hL, hP, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_smul, ampl]
  congr 1
  ring

/-! ## The claims -/

/-- **Claim `AfterComparison`** (SLSB18 Eq. (6)). -/
theorem after_comparison_claim : AfterComparison := by
  intro k n φ m
  rw [act_evalM_append, evalM_lift]
  exact after_comparison (fun e b x f => (comparison k n e b x f).1 m) φ

/-- **Claim `Output`** (SLSB18 Eq. (7)). -/
theorem output_claim : Output := by
  intro k n φ
  have hU : act (evalG (runU k n)) (input φ) = outState φ := by
    rw [runU, act_evalG_append, act_evalG_append,
      after_comparison (s := 1) (fun e b x f => by rw [one_smul]; exact (comparison k n e b x f).2),
      one_smul, act_refH_compState]
  refine ⟨fun m => ?_, hU, ?_⟩
  · rw [run, act_evalM_append, act_evalM_append, evalM_lift,
      after_comparison (fun e b x f => (comparison k n e b x f).1 m), map_smul, act_refH_compState]
  · rw [← hU, norm_act_unitary, norm_input]
    exact Circuit.eval_mem_unitaryGroup _ (fun j s => (gates_unitary j s).1) _

end

end QCertBench.AMPTRANS
