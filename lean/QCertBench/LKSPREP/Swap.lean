import QCertBench.LKSPREP.Toffoli
import QCertBench.QFT.Basic

/-!
# LKSPREP: the controlled swap and the swap network (Eq. (7), App. B.2)

`act_cswapPair`: B.2.1's `CNOT`, Toffoli, `CNOT` swaps two wires when the control is on.
`act_cswapC`: the controlled swap of two registers. `act_swapNet`: the network moves the register
`netPos k r p` to position `p`, with `netPos k r 0 = r`. `swap_network` proves `SwapNetwork`.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix

noncomputable section

variable {n : ℕ}

lemma act_gateOp_nil (φ : State n) : act (gateOp ([] : Circuit Gate n)) φ = φ := by
  simp [gateOp, act_one]

/-! ## One pair of wires -/

lemma bit_lemma_u : ∀ a b c : Fin 2, (a + b) + (b + c * (a + b)) = if c = 1 then b else a := by
  decide

lemma bit_lemma_v : ∀ a b c : Fin 2, b + c * (a + b) = if c = 1 then a else b := by
  decide

/-- The label after a controlled swap of the wires `u`, `v` under `c`. -/
def pairLab (c u v : Fin n) (z : Qubits n) : Qubits n :=
  fun t => if z c = 1 then (if t = u then z v else if t = v then z u else z t) else z t

/-- **B.2.1, one pair**: `CNOT_{v→u}`, Toffoli `(c, u; v)`, `CNOT_{v→u}` swaps `u` and `v` if `c` is on. -/
lemma act_cswapPair {c u v : Fin n} (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (z : Qubits n) :
    act (gateOp (cnotC v u ++ toffT c u v ++ cnotC v u)) (ket z) = ket (pairLab c u v z) := by
  rw [act_app, act_app, act_cnotC (Ne.symm huv), act_toffT_ket hcu hcv huv, act_cnotC (Ne.symm huv)]
  congr 1
  funext t
  by_cases htu : t = u
  · subst htu
    simp only [pairLab, Function.update_apply, huv, hcu, Ne.symm hcu, Ne.symm huv, ite_true,
      ite_false, eq_self_iff_true]
    generalize z c = x
    generalize z t = y
    generalize z v = w
    revert x y w
    decide
  · by_cases htv : t = v
    · subst htv
      simp only [pairLab, Function.update_apply, htu, huv, hcv, Ne.symm hcv, Ne.symm huv, hcu,
        Ne.symm hcu, ite_true, ite_false, eq_self_iff_true]
      generalize z c = x
      generalize z t = y
      generalize z u = w
      revert x y w
      decide
    · simp only [pairLab, Function.update_apply, htu, htv, ite_false, ite_self]

/-! ## Two registers -/

lemma act_cswapList {m : ℕ} {c : Fin n} {u v : Fin m → Fin n} (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (hcu : ∀ j, c ≠ u j)
    (hcv : ∀ j, c ≠ v j) :
    ∀ l : List (Fin m), l.Nodup → ∀ z : Qubits n, ∃ z' : Qubits n,
      act (gateOp (l.flatMap fun j => cnotC (v j) (u j) ++ toffT c (u j) (v j) ++ cnotC (v j) (u j)))
          (ket z) = ket z' ∧
      (∀ j ∈ l, z' (u j) = if z c = 1 then z (v j) else z (u j)) ∧
      (∀ j ∈ l, z' (v j) = if z c = 1 then z (u j) else z (v j)) ∧
      (∀ t, (∀ j ∈ l, u j ≠ t ∧ v j ≠ t) → z' t = z t)
  | [], _, z => ⟨z, by simp only [List.flatMap_nil]; exact act_gateOp_nil _, by simp, by simp,
      fun _ _ => rfl⟩
  | j :: l, hl, z => by
    rw [List.nodup_cons] at hl
    have hnotin : ∀ i ∈ l, i ≠ j := fun i hi h => hl.1 (h ▸ hi)
    obtain ⟨z', h1, h2, h3, h4⟩ :=
      act_cswapList hu hv huv hcu hcv l hl.2 (pairLab c (u j) (v j) z)
    have hc : pairLab c (u j) (v j) z c = z c := by
      simp [pairLab, hcu j, hcv j]
    have hoffu : ∀ j' ∈ l, pairLab c (u j) (v j) z (u j') = z (u j') := by
      intro j' hj'
      have e1 : u j' ≠ u j := fun h => hnotin j' hj' (hu h)
      have e2 : u j' ≠ v j := huv j' j
      simp [pairLab, e1, e2]
    have hoffv : ∀ j' ∈ l, pairLab c (u j) (v j) z (v j') = z (v j') := by
      intro j' hj'
      have e1 : v j' ≠ u j := fun h => huv j j' h.symm
      have e2 : v j' ≠ v j := fun h => hnotin j' hj' (hv h)
      simp [pairLab, e1, e2]
    refine ⟨z', ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, act_app, act_cswapPair (hcu j) (hcv j) (huv j j), h1]
    · intro j' hj'
      rcases List.mem_cons.1 hj' with rfl | hj'
      · rw [h4 (u j') fun i hi => ⟨fun h => hnotin i hi (hu h), fun h => huv j' i h.symm⟩]
        simp [pairLab]
      · rw [h2 j' hj', hc, hoffu j' hj', hoffv j' hj']
    · intro j' hj'
      rcases List.mem_cons.1 hj' with rfl | hj'
      · rw [h4 (v j') fun i hi => ⟨fun h => huv i j' h, fun h => hnotin i hi (hv h)⟩]
        have e : v j' ≠ u j' := fun h => huv j' j' h.symm
        simp [pairLab, e]
      · rw [h3 j' hj', hc, hoffu j' hj', hoffv j' hj']
    · intro t ht
      rw [h4 t fun j' hj' => ht j' (List.mem_cons_of_mem _ hj')]
      have e := ht j (List.mem_cons_self ..)
      have e1 : t ≠ u j := fun h => e.1 h.symm
      have e2 : t ≠ v j := fun h => e.2 h.symm
      simp [pairLab, e1, e2]

/-- **Eq. (27)**: the controlled swap of two registers. -/
lemma act_cswapC {m : ℕ} {c : Fin n} {u v : Fin m → Fin n} (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (hcu : ∀ j, c ≠ u j)
    (hcv : ∀ j, c ≠ v j) (z : Qubits n) : ∃ z' : Qubits n,
      act (gateOp (cswapC c u v)) (ket z) = ket z' ∧
      (∀ j, z' (u j) = if z c = 1 then z (v j) else z (u j)) ∧
      (∀ j, z' (v j) = if z c = 1 then z (u j) else z (v j)) ∧
      (∀ t, (∀ j, u j ≠ t ∧ v j ≠ t) → z' t = z t) := by
  obtain ⟨z', h1, h2, h3, h4⟩ :=
    act_cswapList hu hv huv hcu hcv (List.finRange m) (List.nodup_finRange m) z
  exact ⟨z', h1, fun j => h2 j (List.mem_finRange j), fun j => h3 j (List.mem_finRange j),
    fun t ht => h4 t fun j _ => ht j⟩

/-! ## The position map of the network -/

/-- After the network, position `p` holds the old register `netPos k r p`, for the control value `r`:
level `0` exchanges `2i` and `2i + 1` when bit `x_0 = r % 2` is on, then the network on the even
positions runs with `r / 2`. -/
def netPos : ℕ → ℕ → ℕ → ℕ
  | 0, _, p => p
  | k + 1, r, p => if p % 2 = 0 then 2 * netPos k (r / 2) (p / 2) + r % 2 else p - r % 2

lemma netPos_lt : ∀ (k r p : ℕ), p < 2 ^ k → netPos k r p < 2 ^ k
  | 0, _, p, h => h
  | k + 1, r, p, h => by
    have hk := netPos_lt k (r / 2) (p / 2) (by rw [pow_succ] at h; omega)
    simp only [netPos]
    rw [pow_succ] at h ⊢
    split_ifs <;> omega

lemma netPos_zero : ∀ (k r : ℕ), r < 2 ^ k → netPos k r 0 = r
  | 0, r, h => by simp at h; simp [netPos, h]
  | k + 1, r, h => by
    simp only [netPos, Nat.zero_mod, ite_true, Nat.zero_div]
    rw [netPos_zero k (r / 2) (by rw [pow_succ] at h; omega)]
    omega

lemma netPos_mod_two : ∀ (k r p : ℕ), (0 < k) →
    netPos k r p % 2 = if p % 2 = 0 then r % 2 else (p - r % 2) % 2
  | 0, _, _, h => absurd h (lt_irrefl 0)
  | k + 1, r, p, _ => by
    simp only [netPos]
    split_ifs <;> omega

lemma netPos_inj : ∀ (k r p p' : ℕ), p < 2 ^ k → p' < 2 ^ k → netPos k r p = netPos k r p' → p = p'
  | 0, _, p, p', _, _, h => h
  | k + 1, r, p, p', hp, hp', h => by
    simp only [netPos] at h
    have h2 := Nat.mod_two_eq_zero_or_one r
    split_ifs at h with h1 h1' h1'
    · have := netPos_inj k (r / 2) (p / 2) (p' / 2) (by rw [pow_succ] at hp; omega)
        (by rw [pow_succ] at hp'; omega) (by omega)
      omega
    · omega
    · omega
    · omega

/-- The permutation of the registers for the control value `r`. -/
def netPerm (k : ℕ) (r : Fin (2 ^ k)) : Equiv.Perm (Fin (2 ^ k)) :=
  Equiv.ofBijective (fun p => ⟨netPos k r p, netPos_lt k r p p.isLt⟩)
    (Finite.injective_iff_bijective.1 fun p p' h =>
      Fin.ext (netPos_inj k r p p' p.isLt p'.isLt (by simpa using congrArg Fin.val h)))

lemma netPerm_zero (k : ℕ) (r : Fin (2 ^ k)) : netPerm k r (reg0 k) = r :=
  Fin.ext (netPos_zero k r r.isLt)

lemma netPerm_apply (k : ℕ) (r : Fin (2 ^ k)) (p : Fin (2 ^ k)) :
    (netPerm k r p : ℕ) = netPos k r p :=
  rfl

/-! ## The network on labels -/

lemma toNat_castSucc {k : ℕ} (x : Qubits (k + 1)) :
    toNat x = 2 * toNat (fun i : Fin k => x i.castSucc) + (x (Fin.last k) : ℕ) := by
  simp only [CIRCUIT.toNat]
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [Fin.coe_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [show k - (i : ℕ) = (k - 1 - i) + 1 by omega, pow_succ]
  ring

/-- Even and odd positions of `Fin (2^(k+1))`. -/
def evPos {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * (i : ℕ), by have := i.isLt; rw [Nat.pow_succ]; omega⟩

def odPos {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * (i : ℕ) + 1, by have := i.isLt; rw [Nat.pow_succ]; omega⟩

/-- The registers are distinct wires. -/
def RegInj {k b : ℕ} (reg : Fin (2 ^ k) → Fin b → Fin n) : Prop :=
  ∀ i j i' j', reg i j = reg i' j' → i = i' ∧ j = j'

/-- Level `0` of the network, on a list of pairs. -/
lemma act_level0 {k b : ℕ} {c : Fin n} {reg : Fin (2 ^ (k + 1)) → Fin b → Fin n}
    (hreg : RegInj reg) (hc : ∀ i j, c ≠ reg i j) :
    ∀ l : List (Fin (2 ^ k)), l.Nodup → ∀ z : Qubits n, ∃ z' : Qubits n,
      act (gateOp (l.flatMap fun i => cswapC c (reg (evPos i)) (reg (odPos i)))) (ket z) = ket z' ∧
      (∀ i ∈ l, ∀ j, z' (reg (evPos i) j) = if z c = 1 then z (reg (odPos i) j) else z (reg (evPos i) j)) ∧
      (∀ i ∈ l, ∀ j, z' (reg (odPos i) j) = if z c = 1 then z (reg (evPos i) j) else z (reg (odPos i) j)) ∧
      (∀ t, (∀ i ∈ l, ∀ j, reg (evPos i) j ≠ t ∧ reg (odPos i) j ≠ t) → z' t = z t)
  | [], _, z => ⟨z, by simp only [List.flatMap_nil]; exact act_gateOp_nil _, by simp, by simp,
      fun _ _ => rfl⟩
  | i :: l, hl, z => by
    rw [List.nodup_cons] at hl
    have hev_od : ∀ i i' : Fin (2 ^ k), evPos i ≠ odPos i' := by
      intro i i' h
      have := congrArg Fin.val h
      simp [evPos, odPos] at this
      omega
    have hev_inj : ∀ i i' : Fin (2 ^ k), evPos i = evPos i' → i = i' := by
      intro i i' h
      have := congrArg Fin.val h
      simp [evPos] at this
      exact Fin.ext this
    have hod_inj : ∀ i i' : Fin (2 ^ k), odPos i = odPos i' → i = i' := by
      intro i i' h
      have := congrArg Fin.val h
      simp [odPos] at this
      exact Fin.ext this
    obtain ⟨z1, g1, g2, g3, g4⟩ := act_cswapC (c := c) (u := reg (evPos i)) (v := reg (odPos i))
      (fun j j' h => (hreg _ _ _ _ h).2) (fun j j' h => (hreg _ _ _ _ h).2)
      (fun j j' h => hev_od i i (hreg _ _ _ _ h).1) (fun j => hc _ j) (fun j => hc _ j) z
    obtain ⟨z', h1, h2, h3, h4⟩ := act_level0 hreg hc l hl.2 z1
    have hc1 : z1 c = z c := g4 c fun j => ⟨fun h => hc _ j h.symm, fun h => hc _ j h.symm⟩
    -- registers of `l` are untouched by pair `i`
    have hoff : ∀ p : Fin (2 ^ (k + 1)), p ≠ evPos i → p ≠ odPos i → ∀ j, z1 (reg p j) = z (reg p j) :=
      fun p hpe hpo j => g4 _ fun j' => ⟨fun h => hpe (hreg _ _ _ _ h).1.symm,
        fun h => hpo (hreg _ _ _ _ h).1.symm⟩
    have hne : ∀ i' ∈ l, i' ≠ i := fun i' hi' h => hl.1 (h ▸ hi')
    refine ⟨z', ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, act_app, g1, h1]
    · intro i' hi' j
      rcases List.mem_cons.1 hi' with rfl | hi'
      · rw [h4 _ fun i'' hi'' j' => ⟨fun h => hne i'' hi'' (hev_inj _ _ (hreg _ _ _ _ h).1),
          fun h => hev_od _ _ (hreg _ _ _ _ h).1.symm⟩, g2]
      · rw [h2 i' hi' j, hc1, hoff _ (fun h => hne i' hi' (hev_inj _ _ h)) (hev_od _ _) j,
          hoff _ (fun h => hev_od _ _ h.symm) (fun h => hne i' hi' (hod_inj _ _ h)) j]
    · intro i' hi' j
      rcases List.mem_cons.1 hi' with rfl | hi'
      · rw [h4 _ fun i'' hi'' j' => ⟨fun h => hev_od _ _ (hreg _ _ _ _ h).1,
          fun h => hne i'' hi'' (hod_inj _ _ (hreg _ _ _ _ h).1)⟩, g3]
      · rw [h3 i' hi' j, hc1, hoff _ (fun h => hne i' hi' (hev_inj _ _ h)) (hev_od _ _) j,
          hoff _ (fun h => hev_od _ _ h.symm) (fun h => hne i' hi' (hod_inj _ _ h)) j]
    · intro t ht
      rw [h4 t fun i' hi' j => ht i' (List.mem_cons_of_mem _ hi') j]
      exact g4 t fun j => ht i (List.mem_cons_self ..) j

lemma reg_val_congr {N b : ℕ} (reg : Fin N → Fin b → Fin n) {p q : Fin N} (h : (p : ℕ) = q)
    (j : Fin b) : reg p j = reg q j := by
  rw [Fin.ext h]

lemma lt_two_pow_succ {k : ℕ} (p : Fin (2 ^ (k + 1))) : (p : ℕ) < 2 ^ k * 2 :=
  lt_of_lt_of_eq p.isLt (pow_succ 2 k)

/-- **Eq. (7), App. B.2: the network on labels.** For the control value `r`, register `p` ends up
holding the old register `netPos k r p`; the other wires are unchanged. -/
lemma act_swapNet {b : ℕ} : ∀ (k : ℕ) (rb : Fin k → Fin n) (reg : Fin (2 ^ k) → Fin b → Fin n),
    Function.Injective rb → RegInj reg → (∀ l i j, rb l ≠ reg i j) → ∀ (z : Qubits n) (r : ℕ),
      r = toNat (fun j => z (rb j)) →
      ∃ z' : Qubits n, act (gateOp (swapNet k rb reg)) (ket z) = ket z' ∧
        (∀ (p : Fin (2 ^ k)) j, z' (reg p j) = z (reg ⟨netPos k r p, netPos_lt _ _ _ p.isLt⟩ j)) ∧
        (∀ t, (∀ i j, reg i j ≠ t) → z' t = z t)
  | 0, rb, reg, _, _, _, z, r, _ => by
    refine ⟨z, act_gateOp_nil _, fun p j => ?_, fun _ _ => rfl⟩
    rfl
  | k + 1, rb, reg, hrb, hreg, hdis, z, r, hr => by
    have hc : ∀ i j, rb (Fin.last k) ≠ reg i j := fun i j => hdis _ i j
    obtain ⟨z1, g1, g2, g3, g4⟩ := act_level0 hreg hc (List.finRange (2 ^ k))
      (List.nodup_finRange _) z
    have hreg' : RegInj (fun i : Fin (2 ^ k) => reg (evPos i)) := by
      intro i j i' j' h
      obtain ⟨h1, h2⟩ := hreg _ _ _ _ h
      refine ⟨Fin.ext ?_, h2⟩
      have := congrArg Fin.val h1
      simp only [evPos] at this
      omega
    -- the control value of the rest of the network
    have hr1 : ∀ j : Fin k, z1 (rb j.castSucc) = z (rb j.castSucc) := fun j =>
      g4 _ fun i _ j' => ⟨fun h => hdis _ _ j' h.symm, fun h => hdis _ _ j' h.symm⟩
    have hrr : r = 2 * (toNat fun j : Fin k => z (rb j.castSucc)) + (z (rb (Fin.last k)) : ℕ) := by
      rw [hr]
      exact toNat_castSucc (fun j => z (rb j))
    have hzc : (z (rb (Fin.last k)) : ℕ) < 2 := (z (rb (Fin.last k))).isLt
    have hr2 : r / 2 = toNat fun j : Fin k => z1 (rb j.castSucc) := by
      simp only [hr1]
      omega
    obtain ⟨z2, f1, f2, f3⟩ := act_swapNet k (fun j => rb j.castSucc) (fun i => reg (evPos i))
      (fun i j h => Fin.castSucc_injective _ (hrb h)) hreg' (fun l i j => hdis _ _ j) z1 (r / 2) hr2
    refine ⟨z2, ?_, ?_, ?_⟩
    · rw [swapNet, act_app]
      exact (congrArg _ g1).trans f1
    · intro p j
      have hp := lt_two_pow_succ p
      by_cases hpe : (p : ℕ) % 2 = 0
      · -- even position `p = 2i`
        have hi : (p : ℕ) / 2 < 2 ^ k := by omega
        have hpi : p = evPos ⟨(p : ℕ) / 2, hi⟩ := Fin.ext (by simp only [evPos]; omega)
        rw [hpi, f2 ⟨(p : ℕ) / 2, hi⟩ j, g2 _ (List.mem_finRange _) j]
        rcases bit_cases (z (rb (Fin.last k))) with h0 | h0
        · rw [if_neg (by rw [h0]; decide)]
          refine congrArg z (reg_val_congr reg ?_ j)
          rw [h0] at hrr
          simp only [evPos, netPos, Fin.val_mk, Nat.mul_mod_right, ite_true,
            Nat.mul_div_cancel_left _ (by norm_num : (0 : ℕ) < 2)]
          simp only [Fin.isValue, Fin.val_zero] at hrr
          omega
        · rw [if_pos h0]
          refine congrArg z (reg_val_congr reg ?_ j)
          rw [h0] at hrr
          simp only [odPos, evPos, netPos, Fin.val_mk, Nat.mul_mod_right, ite_true,
            Nat.mul_div_cancel_left _ (by norm_num : (0 : ℕ) < 2)]
          simp only [Fin.isValue, Fin.val_one] at hrr
          omega
      · -- odd position `p = 2i + 1`: untouched by the rest
        have hi : (p : ℕ) / 2 < 2 ^ k := by omega
        have hpi : p = odPos ⟨(p : ℕ) / 2, hi⟩ := Fin.ext (by simp only [odPos]; omega)
        have hoff : ∀ i' j', reg (evPos i') j' ≠ reg p j := by
          intro i' j' h
          have := congrArg Fin.val (hreg _ _ _ _ h).1
          simp only [evPos] at this
          omega
        have hnp : netPos (k + 1) r p = (p : ℕ) - r % 2 := by simp only [netPos, if_neg hpe]
        have e2 : z1 (reg p j) = if z (rb (Fin.last k)) = 1 then z (reg (evPos ⟨(p : ℕ) / 2, hi⟩) j)
            else z (reg (odPos ⟨(p : ℕ) / 2, hi⟩) j) := by
          conv_lhs => rw [hpi]
          exact g3 _ (List.mem_finRange _) j
        rw [f3 _ hoff, e2]
        rcases bit_cases (z (rb (Fin.last k))) with h0 | h0
        · rw [if_neg (by rw [h0]; decide)]
          refine congrArg z (reg_val_congr reg ?_ j)
          rw [h0] at hrr
          simp only [Fin.isValue, Fin.val_zero] at hrr
          simp only [odPos, Fin.val_mk, hnp]
          omega
        · rw [if_pos h0]
          refine congrArg z (reg_val_congr reg ?_ j)
          rw [h0] at hrr
          simp only [Fin.isValue, Fin.val_one] at hrr
          simp only [evPos, Fin.val_mk, hnp]
          omega
    · intro t ht
      rw [f3 t fun i j => ht _ j, g4 t fun i _ j => ⟨ht _ j, ht _ j⟩]

/-! ## Counts -/

lemma tCount_toffT (a b t : Fin n) : tCount (toffT a b t) = 7 := by
  simp only [toffT, MBU.tCount_append, tCount_oneC, tCount_cnotC, isT_T, isT_Tdg]
  simp [isT]

lemma tCount_flatMap {α : Type*} (l : List α) (f : α → Circuit Gate n) :
    tCount (l.flatMap f) = (l.map fun x => tCount (f x)).sum := by
  simp only [tCount, Circuit.count, List.countP_flatMap]
  rfl

lemma tCount_cswapC {m : ℕ} (c : Fin n) (u v : Fin m → Fin n) : tCount (cswapC c u v) = 7 * m := by
  rw [cswapC, tCount_flatMap]
  simp only [MBU.tCount_append, tCount_cnotC, tCount_toffT, zero_add, add_zero, List.map_const',
    List.length_finRange, List.sum_replicate, smul_eq_mul]
  ring

lemma tCount_swapNet {b : ℕ} : ∀ (k : ℕ) (rb : Fin k → Fin n) (reg : Fin (2 ^ k) → Fin b → Fin n),
    tCount (swapNet k rb reg) = 7 * b * (2 ^ k - 1)
  | 0, _, _ => by simp [swapNet, tCount, Circuit.count]
  | k + 1, rb, reg => by
    rw [swapNet, MBU.tCount_append, tCount_flatMap, tCount_swapNet k]
    simp only [tCount_cswapC, List.map_const', List.length_finRange, List.sum_replicate,
      smul_eq_mul]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    zify [h1, show 1 ≤ 2 ^ k * 2 by omega]
    ring

/-- The symbol is `X`. -/
def isXg : {k : ℕ} → Gate k → Prop
  | _, .X => True
  | _, _ => False

/-- The gates of the network: `H`, `CNOT`, `T`, `T†`. -/
def isHCT : {k : ℕ} → Gate k → Prop
  | _, .H => True
  | _, .phase φ => φ = Real.pi / 4 ∨ φ = -(Real.pi / 4)
  | _, .ctrl g => isXg g
  | _, _ => False

lemma isXg_adjoint {k : ℕ} (g : Gate k) (h : isXg g) : isXg g.adjoint := by
  cases g <;> simp_all [isXg, Gate.adjoint]

lemma isHCT_adjoint {k : ℕ} (g : Gate k) (h : isHCT g) : isHCT g.adjoint := by
  cases g with
  | H => trivial
  | phase φ =>
    simp only [isHCT, Gate.adjoint] at h ⊢
    rcases h with h | h
    · right; linarith
    · left; linarith
  | ctrl g => exact isXg_adjoint g h
  | X => exact h.elim
  | Ry _ => exact h.elim
  | SWAP => exact h.elim

lemma isHCT_TC {k : ℕ} (g : Gate k) (h : isHCT g) : isT g = true ∨ isClifford g = true := by
  cases g with
  | H => exact Or.inr rfl
  | phase φ => exact Or.inl (by simp only [isT]; exact decide_eq_true h)
  | ctrl g =>
    cases g with
    | X => exact Or.inr rfl
    | H => exact h.elim
    | phase _ => exact h.elim
    | Ry _ => exact h.elim
    | SWAP => exact h.elim
    | ctrl _ => exact h.elim
  | X => exact h.elim
  | Ry _ => exact h.elim
  | SWAP => exact h.elim

lemma mem_cnotC_HCT {s t : Fin n} {i : Instr Gate n} (hi : i ∈ cnotC s t) : isHCT i.gate := by
  unfold cnotC at hi
  split at hi
  · simp at hi
  · rw [List.mem_singleton] at hi
    subst hi
    trivial

lemma mem_toffT_HCT {a b t : Fin n} {i : Instr Gate n} (hi : i ∈ toffT a b t) : isHCT i.gate := by
  simp only [toffT, List.mem_append, oneC, List.mem_singleton] at hi
  rcases hi with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
      | exact mem_cnotC_HCT h
      | (subst h; first | exact trivial | exact Or.inl rfl | exact Or.inr rfl)

lemma mem_cswapC_HCT {m : ℕ} {c : Fin n} {u v : Fin m → Fin n} {i : Instr Gate n}
    (hi : i ∈ cswapC c u v) : isHCT i.gate := by
  simp only [cswapC, List.mem_flatMap, List.mem_append] at hi
  obtain ⟨j, _, (h | h) | h⟩ := hi
  · exact mem_cnotC_HCT h
  · exact mem_toffT_HCT h
  · exact mem_cnotC_HCT h

lemma mem_swapNet_HCT {b : ℕ} : ∀ (k : ℕ) (rb : Fin k → Fin n) (reg : Fin (2 ^ k) → Fin b → Fin n)
    (i : Instr Gate n), i ∈ swapNet k rb reg → isHCT i.gate
  | 0, _, _, i, hi => by simp [swapNet] at hi
  | k + 1, rb, reg, i, hi => by
    rw [swapNet, List.mem_append, List.mem_flatMap] at hi
    rcases hi with ⟨j, _, h⟩ | h
    · exact mem_cswapC_HCT h
    · exact mem_swapNet_HCT k _ _ i h

lemma mem_inverse_HCT {C : Circuit Gate n} (hC : ∀ i ∈ C, isHCT i.gate) :
    ∀ i ∈ Circuit.inverse (fun _ g => g.adjoint) C, isHCT i.gate := by
  intro i hi
  simp only [Circuit.inverse, List.mem_reverse, List.mem_map] at hi
  obtain ⟨i', hi', rfl⟩ := hi
  exact isHCT_adjoint _ (hC i' hi')

/-- **`SwapNetwork`** (Eq. (7), Fig. 1b, App. B.2). -/
theorem swap_network : SwapNetwork := by
  intro n k b rb reg hrb hreg hdis
  refine ⟨⟨netPerm k, netPerm_zero k, fun z => ?_⟩, tCount_swapNet k rb reg, fun i hi =>
    isHCT_TC _ (mem_swapNet_HCT k rb reg i hi)⟩
  obtain ⟨z', h1, h2, h3⟩ := act_swapNet k rb reg hrb hreg hdis z _ rfl
  refine ⟨z', h1, fun i j => ?_, fun t ht => h3 t ht⟩
  rw [h2 i j]
  congr 2
  apply Fin.ext
  rw [netPerm_apply, rval, QFT.labelEquiv_apply]

end

end QCertBench.LKSPREP
