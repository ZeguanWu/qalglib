import QCertBench.MODEXP.Exp

/-!
# MODEXP: the claims on the registers `x, r, s, T, W, t, c`

* The wires are distinct (`mult_distinct`), and a label is determined by its seven registers
  (`ext_wires`). With `act_ctrlMultOn`, `act_stageOn` and `act_expOn` these prove `CtrlMult`, `Stage`
  and `ModExp`.
* `ModExpZero` adds VBE's "setting initially the result register to `|1⟩`" and the load of `N`;
  `Superposition` follows by linearity.
* `InverseExists`, `GateSet`, `QubitCount`, `ExactSize`, and `CubicSize` with `C = 88`.
-/

namespace QCertBench.MODEXP

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS

noncomputable section

variable {m n : ℕ}

/-! ## The wires -/

set_option linter.unusedSimpArgs false in
/-- The wires are distinct, for each digit of `x` as the control. -/
lemma mult_distinct (m n : ℕ) (i : Fin m) :
    MultDistinct (workW m n) (xW m n i) (rW m n) (sW m n) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (intro j k h
     simp only [workW, xW, rW, sW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h ⊢
     omega)
  | (intro j h
     simp only [workW, xW, rW, sW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h ⊢
     omega)
  | (intro h
     simp only [workW, xW, rW, sW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h ⊢
     omega)

/-- Two labels with the same seven registers are equal. -/
lemma ext_wires {f g : Qubits (Wires m n)} (hx : ∀ i, f (xW m n i) = g (xW m n i))
    (hr : ∀ i, f (rW m n i) = g (rW m n i)) (hs : ∀ i, f (sW m n i) = g (sW m n i))
    (hT : ∀ i, f ((workW m n).T i) = g ((workW m n).T i))
    (hW : ∀ i, f ((workW m n).W i) = g ((workW m n).W i))
    (ht : f (workW m n).t = g (workW m n).t)
    (hc : ∀ i, f ((workW m n).c i) = g ((workW m n).c i)) : f = g := by
  funext w
  induction w using Fin.addCases with
  | right v => simpa [workW] using hc v.rev
  | left u =>
    induction u using Fin.addCases with
    | right v =>
      have hv : v = 0 := Subsingleton.elim _ _
      subst hv
      simpa [workW] using ht
    | left u =>
      induction u using Fin.addCases with
      | right v => simpa [workW] using hW v.rev
      | left u =>
        induction u using Fin.addCases with
        | right v => simpa [workW] using hT v.rev
        | left u =>
          induction u using Fin.addCases with
          | right v => simpa [sW] using hs v.rev
          | left u =>
            induction u using Fin.addCases with
            | right v => simpa [rW] using hr v.rev
            | left v => simpa [xW] using hx v.rev

section Label

variable (x : Qubits m) (r : Qubits n) (s : Qubits (n + 1)) (T W : Qubits n) (t : Qubits 1)
  (c : Qubits n)

@[simp] lemma label_x (i : Fin m) : label x r s T W t c (xW m n i) = x i.rev := by
  simp [label, xW]

@[simp] lemma label_r (i : Fin n) : label x r s T W t c (rW m n i) = r i.rev := by
  simp [label, rW]

@[simp] lemma label_s (i : Fin (n + 1)) : label x r s T W t c (sW m n i) = s i.rev := by
  simp [label, sW]

@[simp] lemma label_T (i : Fin n) : label x r s T W t c ((workW m n).T i) = T i.rev := by
  simp [label, workW]

@[simp] lemma label_W (i : Fin n) : label x r s T W t c ((workW m n).W i) = W i.rev := by
  simp [label, workW]

@[simp] lemma label_t : label x r s T W t c (workW m n).t = t 0 := by
  simp [label, workW]

@[simp] lemma label_c (i : Fin n) : label x r s T W t c ((workW m n).c i) = c i.rev := by
  simp [label, workW]

end Label

/-- The registers at rest, with `N` in `W`. -/
lemma atRest_label (x : Qubits m) (r : Qubits n) (s : Qubits (n + 1)) (N : Qubits n) :
    AtRest (workW m n) N (label x r s 0 N 0 0) :=
  ⟨fun j => by simp, fun j => by simp [lsb], by simp, fun j => by simp⟩

/-- A register read off a label by its digits has the value `regVal` of those digits. -/
lemma toNat_read {k : ℕ} (D : Fin k → Fin (Wires m n)) (y : Qubits (Wires m n)) :
    toNat (fun l : Fin k => y (D l.rev)) = regVal (y ∘ D) := by
  rw [toNat_eq_regVal]
  congr 1
  funext i
  simp

lemma regVal_rev {k : ℕ} (x : Qubits k) (D : Fin k → Fin (Wires m n)) (y : Qubits (Wires m n))
    (h : ∀ i, y (D i) = x i.rev) : regVal (y ∘ D) = toNat x := by
  rw [toNat_eq_regVal]
  congr 1
  funext i
  exact h i

/-! ## Correctness -/

/-- **The claim `CtrlMult`** (VBE Eq. (11), Fig. 5). -/
theorem ctrl_mult : CtrlMult := by
  intro n N A hN c x
  have hc : label c x 0 0 N 0 0 (xW 1 n 0) = c 0 := by simp
  obtain ⟨y', e, o, v⟩ := act_ctrlMultOn (mult_distinct 1 n 0) N hN A (label c x 0 0 N 0 0)
    (atRest_label _ _ _ _) (fun j => by simp)
  rw [regVal_rev x (rW 1 n) _ (by simp), hc] at v
  refine ⟨fun l => y' (sW 1 n l.rev), by rw [toNat_read, v], ?_⟩
  rw [ctrlMult, e]
  congr 1
  have hs : ∀ u, (∀ j, sW 1 n j ≠ u) → y' u = label c x 0 0 N 0 0 u := o
  have hne := mult_distinct 1 n 0
  refine ext_wires ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [hs _ fun j h => ?_]
    · simp
    · simp only [xW, sW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
  · intro i
    rw [hs _ fun j => (hne.XY i j).symm]
    simp
  · intro i
    simp
  · intro i
    rw [hs _ fun j => (hne.mod.dA.ab i j).symm]
    simp
  · intro i
    rw [hs _ fun j => (hne.mod.dW.ab i j).symm]
    simp
  · rw [hs _ hne.mod.bt]
    simp
  · intro i
    rw [hs _ fun j => hne.mod.dA.bc j i]
    simp

/-- The output label of a network that only changes `r`. -/
lemma eq_label_of_off_r {x : Qubits m} {r : Qubits n} {s : Qubits (n + 1)} {T W : Qubits n}
    {t : Qubits 1} {c : Qubits n} {y' : Qubits (Wires m n)}
    (o : ∀ u, (∀ j, rW m n j ≠ u) → y' u = label x r s T W t c u) :
    y' = label x (fun l => y' (rW m n l.rev)) s T W t c := by
  have hne : ∀ i, MultDistinct (workW m n) (xW m n i) (rW m n) (sW m n) := mult_distinct m n
  refine ext_wires (fun i => ?_) (fun i => by simp) (fun i => ?_) (fun i => ?_) (fun i => ?_) ?_
    (fun i => ?_)
  · rw [o _ fun j h => ?_]
    · simp
    · simp only [xW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
  · rw [o _ fun j h => ?_]
    · simp
    · simp only [sW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
  · rw [o _ fun j h => ?_]
    · simp
    · simp only [workW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
  · rw [o _ fun j h => ?_]
    · simp
    · simp only [workW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
  · rw [o _ fun j h => ?_]
    · simp
    · simp only [workW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
  · rw [o _ fun j h => ?_]
    · simp
    · simp only [workW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega

/-- **The claim `Stage`** (VBE Eqs. (12)–(14)). -/
theorem stage_claim : Stage := by
  intro n N A B hAB c v hv
  have hc : label c v 0 0 N 0 0 (xW 1 n 0) = c 0 := by simp
  have hval : regVal (label c v 0 0 N 0 0 ∘ rW 1 n) = toNat v :=
    regVal_rev v (rW 1 n) _ (by simp)
  obtain ⟨y', e, o, val⟩ := act_stageOn (mult_distinct 1 n 0) N hAB (label c v 0 0 N 0 0)
    (atRest_label _ _ _ _) (fun j => by simp) (by rw [hval]; exact hv)
  rw [hval, hc] at val
  refine ⟨fun l => y' (rW 1 n l.rev), by rw [toNat_read, val], ?_⟩
  rw [stage, e, ← eq_label_of_off_r o]

/-- **The claim `ModExp`** (VBE §III D, Fig. 6). -/
theorem mod_exp : ModExp := by
  intro n m N a b hN hab x one hone
  have hval : regVal (label x one 0 0 N 0 0 ∘ rW m n) = 1 := by
    rw [regVal_rev one (rW m n) _ (by simp), hone]
  obtain ⟨y', e, o, val⟩ := act_expOn (mult_distinct m n) N hab (label x one 0 0 N 0 0)
    (atRest_label _ _ _ _) (fun j => by simp) (by rw [hval]; omega)
  rw [hval, one_mul, regVal_rev x (xW m n) _ (by simp)] at val
  refine ⟨fun l => y' (rW m n l.rev), by rw [toNat_read, val], ?_⟩
  rw [modExp, e, ← eq_label_of_off_r o]

/-- **The claim `ModExpZero`** (block `modexp`). -/
theorem mod_exp_zero : ModExpZero := by
  intro n m N a b hN hab x
  have hne := mult_distinct m n
  have hNP := toNat_lt N
  have injR : Function.Injective (rW m n) := fun i j h => by
    by_cases hm : 0 < m
    · exact (hne ⟨0, hm⟩).injX h
    · simp only [rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h ⊢
      omega
  have injW : Function.Injective (workW m n).W := fun i j h => by
    simp only [workW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h ⊢
    omega
  have hRW : ∀ i j, rW m n i ≠ (workW m n).W j := fun i j h => by
    simp only [workW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
    omega
  -- `r` holds `1`
  obtain ⟨y1, e1, o1, v1⟩ := act_setC injR (digits n 1) (label x 0 0 0 0 0 0)
  -- `W` holds `N`
  obtain ⟨y2, e2, o2, v2⟩ := act_setC injW (lsb N) y1
  have o12 : ∀ u, (∀ j, rW m n j ≠ u) → (∀ j, (workW m n).W j ≠ u) →
      y2 u = label x 0 0 0 0 0 0 u := fun u h1 h2 => (o2 u h2).trans (o1 u h1)
  have hrest2 : AtRest (workW m n) N y2 := by
    refine ⟨fun j => ?_, fun j => ?_, ?_, fun j => ?_⟩
    · rw [o12 _ (fun i h => ?_) fun i h => ?_]
      · simp
      · simp only [workW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
        omega
      · simp only [workW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
        omega
    · rw [v2, o1 _ fun i h => hRW i j h]
      simp
    · rw [o12 _ (fun i h => ?_) fun i h => ?_]
      · simp
      · simp only [workW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
        omega
      · simp only [workW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
        omega
    · rw [o12 _ (fun i h => ?_) fun i h => ?_]
      · simp
      · simp only [workW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
        omega
      · simp only [workW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
        omega
  have hval : regVal (y2 ∘ rW m n) = 1 := by
    have hcomp : y2 ∘ rW m n = digits n 1 := by
      funext j
      rw [Function.comp_apply, o2 _ fun i h => hRW j i h.symm, v1]
      simp
    rw [hcomp, regVal_digits (by omega)]
  have hQ : ∀ j, y2 (sW m n j) = 0 := fun j => by
    rw [o12 _ (fun i h => ?_) fun i h => ?_]
    · simp
    · simp only [sW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
    · simp only [workW, sW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
  have hX : regVal (y2 ∘ xW m n) = toNat x := regVal_rev x (xW m n) _ fun i => by
    rw [o12 _ (fun k h => ?_) fun k h => ?_]
    · simp
    · simp only [xW, rW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
    · simp only [workW, xW, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at h
      omega
  -- the network of Fig. 6
  obtain ⟨y3, e3, o3, val3⟩ := act_expOn hne N hab y2 hrest2 hQ (by rw [hval]; omega)
  rw [hval, one_mul, hX] at val3
  -- clear `W`
  obtain ⟨y4, e4, o4, v4⟩ := act_setC injW (lsb N) y3
  have hR4 : y4 ∘ rW m n = y3 ∘ rW m n := funext fun j => o4 _ fun i h => hRW j i h.symm
  refine ⟨fun l => y4 (rW m n l.rev), by rw [toNat_read, hR4, val3], ?_⟩
  rw [modExpZero, act_append_ket, act_append_ket, act_append_ket, e1, e2, modExp, e3, e4]
  congr 1
  refine eq_label_of_off_r (r := 0) fun u hu => ?_
  by_cases huW : ∃ j, (workW m n).W j = u
  · obtain ⟨j, rfl⟩ := huW
    rw [v4, o3 _ fun i h => hRW i j h, v2, o1 _ fun i h => hRW i j h, label_W]
    simp only [Pi.zero_apply, zero_add]
    exact add_self_fin2 _
  · have hu' : ∀ j, (workW m n).W j ≠ u := fun j hj => huW ⟨j, hj⟩
    rw [o4 u hu', o3 u hu, o12 u hu hu']

/-- **The claim `Superposition`**: the operator is unitary, and linearity. -/
theorem superposition : Superposition := by
  intro n m N a b hN hab
  refine ⟨Circuit.eval_mem_unitaryGroup _ (fun k g => (gates_unitary k g).1) _, ?_⟩
  choose f hf he using mod_exp_zero n m N a b hN hab
  refine ⟨f, hf, fun ψ => ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, he]

/-! ## The inverse -/

/-- **The claim `InverseExists`**. -/
theorem inverse_exists : InverseExists := by
  intro a N
  constructor
  · rintro ⟨b, hb⟩
    have h1 : Nat.Coprime (a * b) N := by
      rw [Nat.Coprime, hb.gcd_eq]
      simp
    exact Nat.Coprime.coprime_dvd_left (Dvd.intro b rfl) h1
  · intro h
    rcases Nat.lt_or_ge 1 N with hN | hN
    · obtain ⟨b, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hN
      refine ⟨b, ?_⟩
      show a * b % N = 1 % N
      rw [hb.2, Nat.mod_eq_of_lt hN]
    · interval_cases N
      · refine ⟨1, ?_⟩
        rw [Nat.coprime_zero_right] at h
        subst h
        rfl
      · exact ⟨0, Nat.modEq_one⟩

/-! ## Gate set and counts -/

/-- **The claim `GateSet`** (VBE §III, Fig. 1). -/
theorem gate_set_claim : GateSet := by
  intro n m N a b A B
  refine ⟨fun _ hi => inGateSet_of_mem_ctrlMultOn hi, fun _ hi => inGateSet_of_mem_stageOn hi,
    fun _ hi => inGateSet_of_mem_expOn hi, fun i hi => ?_⟩
  simp only [modExpZero, List.mem_append] at hi
  rcases hi with ((hi | hi) | hi) | hi
  · exact inGateSet_of_mem_setC hi
  · exact inGateSet_of_mem_setC hi
  · exact inGateSet_of_mem_expOn hi
  · exact inGateSet_of_mem_setC hi

/-- **The claim `QubitCount`**. -/
theorem qubit_count : QubitCount :=
  ⟨fun m n => by simp only [Wires]; omega, fun n => by simp only [Wires]; omega⟩

lemma size_modExpZero (n m : ℕ) (N : Qubits n) (a b : ℕ) (hn : 1 ≤ n) :
    (modExpZero n m N a b).length = (modExp n m N a b).length + 1 + 2 * weight (lsb N) := by
  simp only [modExpZero, List.length_append, length_setC, weight_digits_one hn]
  omega

/-- **The claim `ExactSize`**. -/
theorem exact_size : ExactSize := by
  intro n m N a b A B hn
  have h := mult_distinct m n
  refine ⟨length_ctrlMultOn (mult_distinct 1 n 0) N A hn,
    length_stageOn (mult_distinct 1 n 0) N A B hn, length_expOn h N a b hn,
    size_modExpZero n m N a b hn⟩

/-- **The claim `CubicSize`** (VBE §IV), with `C = 88`. -/
theorem cubic_size : CubicSize := by
  refine ⟨88, fun n N A hn => ⟨?_, fun κ m a b hm => ?_⟩⟩
  · have h := multSize_le N A hn
    show (ctrlMult n N A).length ≤ 88 * n ^ 2
    rw [ctrlMult, length_ctrlMultOn (mult_distinct 1 n 0) N A hn]
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega
  · have hexp : (modExp n m N a b).length ≤ m * (88 * n ^ 2) := by
      rw [modExp, length_expOn (mult_distinct m n) N a b hn]
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m))
        (fun i : Fin m => multSize N (a ^ 2 ^ (i : ℕ)) + 3 * n + multSize N (b ^ 2 ^ (i : ℕ)))
        (88 * n ^ 2) (fun i _ => stage_le N _ _ hn)
      simpa using this
    have hle : m * (88 * n ^ 2) ≤ 88 * κ * n ^ 3 := by
      calc m * (88 * n ^ 2) ≤ κ * n * (88 * n ^ 2) := Nat.mul_le_mul_right _ hm
        _ = 88 * κ * n ^ 3 := by ring
    refine ⟨hexp.trans hle, ?_⟩
    show (modExpZero n m N a b).length ≤ 88 * (κ + 1) * n ^ 3
    rw [size_modExpZero n m N a b hn]
    have hw := weight_le (lsb N)
    have hn3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h88 : 88 * (κ + 1) * n ^ 3 = 88 * κ * n ^ 3 + 88 * n ^ 3 := by ring
    rw [h88]
    omega

end

end QCertBench.MODEXP
