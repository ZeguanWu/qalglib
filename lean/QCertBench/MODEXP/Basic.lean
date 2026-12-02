import QCertBench.MODEXP.Statement
import QCertBench.ADDERS.Claims

/-!
# MODEXP: digits, and the gate arrays of Figs. 5 and 6 on basis states

* `regVal_digits`: `digits n v` are the digits of `v < 2^n`.
* `act_each`: a list of per-digit circuits, each XORing a fixed bit into one wire of a register.
  It gives the load (`act_loadC`), the conditional copy (`act_copyC`) and `setC` (`act_setC`).
* `act_swapOn`: three CNOTs per digit exchange two registers.
-/

namespace QCertBench.MODEXP

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS

noncomputable section

variable {M n m : ℕ}

/-! ## Digits -/

lemma regVal_digits : ∀ {n v : ℕ}, v < 2 ^ n → regVal (digits n v) = v
  | 0, v, h => by
    rw [regVal_zero_length]
    simp only [pow_zero] at h
    omega
  | n + 1, v, h => by
    have h0 : ((digits (n + 1) v 0 : Fin 2) : ℕ) = v % 2 := by simp [digits]
    have h1 : digits (n + 1) v ∘ Fin.succ = digits n (v / 2) := by
      funext i
      apply Fin.ext
      simp [digits, pow_succ', Nat.div_div_eq_div_mul]
    have h2 : v / 2 < 2 ^ n := by
      rw [pow_succ'] at h
      omega
    rw [regVal_succ, h0, h1, regVal_digits h2]
    omega

lemma toNat_eq_lsb (N : Qubits n) : regVal (lsb N) = toNat N :=
  (toNat_eq_regVal N).symm

lemma fin2_cases (x : Fin 2) : x = 1 ∨ x = 0 := by
  revert x
  decide

lemma regVal_scaled (κ : Fin 2) (d : Fin n → Fin 2) :
    regVal (fun j => κ * d j) = (κ : ℕ) * regVal d := by
  rcases fin2_cases κ with rfl | rfl
  · simp
  · simp [regVal]

lemma weight_le (d : Fin n → Fin 2) : weight d ≤ n := by
  have h : weight d ≤ ∑ _i : Fin n, 1 :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (d i).isLt
  simpa using h

/-! ## Arrays of gates, one per digit -/

lemma act_each_list {W : Fin n → Fin M} (hW : Function.Injective W) (E : Fin n → Circuit Gate M)
    (κ : Fin n → Fin 2) (y : Qubits M)
    (hE : ∀ i (z : Qubits M), (∀ w, (∀ j, W j ≠ w) → z w = y w) →
      act (Circuit.eval (fun _ s => s.mat) (E i)) (ket z) =
        ket (Function.update z (W i) (z (W i) + κ i))) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ z : Qubits M, (∀ w, (∀ j, W j ≠ w) → z w = y w) →
      ∃ z' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (l.flatMap E)) (ket z) = ket z' ∧
        (∀ w, (∀ j, W j ≠ w) → z' w = z w) ∧
        ∀ j, z' (W j) = z (W j) + if j ∈ l then κ j else 0
  | [], _, z, _ => by
    refine ⟨z, ?_, fun _ _ => rfl, fun j => by simp⟩
    rw [List.flatMap_nil, Circuit.eval_nil, act_one]
    rfl
  | i :: l, hl, z, hz => by
    rw [List.nodup_cons] at hl
    obtain ⟨z', e, o, v⟩ := act_each_list hW E κ y hE l hl.2
      (Function.update z (W i) (z (W i) + κ i))
      (fun w hw => by rw [Function.update_of_ne (hw i).symm]; exact hz w hw)
    refine ⟨z', ?_, fun w hw => ?_, fun j => ?_⟩
    · rw [List.flatMap_cons, act_append_ket, hE i z hz, e]
    · rw [o w hw, Function.update_of_ne (hw i).symm]
    · rw [v]
      by_cases hj : j = i
      · subst hj
        simp [hl.1]
      · simp [hj, Function.update_of_ne (hW.ne hj)]

/-- An array of circuits, the one for digit `i` XORing `κ i` into the wire `W i`, as long as the
wires off `W` keep their values. -/
lemma act_each {W : Fin n → Fin M} (hW : Function.Injective W) (E : Fin n → Circuit Gate M)
    (κ : Fin n → Fin 2) (y : Qubits M)
    (hE : ∀ i (z : Qubits M), (∀ w, (∀ j, W j ≠ w) → z w = y w) →
      act (Circuit.eval (fun _ s => s.mat) (E i)) (ket z) =
        ket (Function.update z (W i) (z (W i) + κ i))) :
    ∃ y' : Qubits M,
      act (Circuit.eval (fun _ s => s.mat) ((List.finRange n).flatMap E)) (ket y) = ket y' ∧
        (∀ w, (∀ j, W j ≠ w) → y' w = y w) ∧ ∀ j, y' (W j) = y (W j) + κ j := by
  obtain ⟨y', e, o, v⟩ := act_each_list hW E κ y hE _ (List.nodup_finRange n) y fun _ _ => rfl
  exact ⟨y', e, o, fun j => by rw [v]; simp⟩

/-- A gate placed only when a digit is `1` XORs that digit times `κ` into its wire. -/
lemma act_if_digit {t : Fin M} (G : Circuit Gate M) (δ κ : Fin 2) (z : Qubits M)
    (hG : δ = 1 → act (Circuit.eval (fun _ s => s.mat) G) (ket z) =
      ket (Function.update z t (z t + κ))) :
    act (Circuit.eval (fun _ s => s.mat) (if δ = 1 then G else [])) (ket z) =
      ket (Function.update z t (z t + κ * δ)) := by
  rcases fin2_cases δ with rfl | rfl
  · rw [ite_eq_left rfl, hG rfl, mul_one]
  · rw [ite_eq_right (by decide), Circuit.eval_nil, act_one, mul_zero, add_zero, Function.update_eq_self]
    rfl

/-- **The load** (VBE §III C): Toffoli gates with controls `c`, `x` on the digits of `d` that are
`1`. -/
lemma act_loadC {c x : Fin M} {T : Fin n → Fin M} (hT : Function.Injective T) (hcx : c ≠ x)
    (hcT : ∀ j, c ≠ T j) (hxT : ∀ j, x ≠ T j) (d : Fin n → Fin 2) (y : Qubits M) :
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (loadC c x T d)) (ket y) = ket y' ∧
      (∀ w, (∀ j, T j ≠ w) → y' w = y w) ∧ ∀ j, y' (T j) = y (T j) + y c * y x * d j := by
  refine act_each hT _ (fun j => y c * y x * d j) y fun j z hz => ?_
  refine act_if_digit (toffC c x (T j)) (d j) (y c * y x) z fun _ => ?_
  rw [act_toffC hcx (hcT j) (hxT j), hz c fun i => (hcT i).symm, hz x fun i => (hxT i).symm]

/-- `setC` flips the wires of the digits that are `1`. -/
lemma act_setC {R : Fin n → Fin M} (hR : Function.Injective R) (d : Fin n → Fin 2)
    (y : Qubits M) :
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (setC R d)) (ket y) = ket y' ∧
      (∀ w, (∀ j, R j ≠ w) → y' w = y w) ∧ ∀ j, y' (R j) = y (R j) + d j := by
  refine act_each hR _ d y fun j z _ => ?_
  have h := act_if_digit (t := R j) (xC (R j)) (d j) 1 z fun _ => by
    rw [act_xC]
    have h' : ∀ u : Fin 2, 1 - u = u + 1 := by decide
    rw [h']
  rwa [one_mul] at h

/-- **The conditional copy** (VBE Fig. 5): `y_j ← y_j ⊕ x_j` when `c = 0`. -/
lemma act_copyC {c : Fin M} {X : Fin n → Fin M} {Y : Fin (n + 1) → Fin M}
    (hY : Function.Injective Y) (hcX : ∀ i, c ≠ X i) (hcY : ∀ i, c ≠ Y i)
    (hXY : ∀ i j, X i ≠ Y j) (y : Qubits M) :
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (copyC c X Y)) (ket y) = ket y' ∧
      (∀ w, (∀ j : Fin n, Y j.castSucc ≠ w) → y' w = y w) ∧
      ∀ j : Fin n, y' (Y j.castSucc) = y (Y j.castSucc) + (1 - y c) * y (X j) := by
  have hY' : Function.Injective fun j : Fin n => Y j.castSucc :=
    hY.comp (Fin.castSucc_injective n)
  set y1 := Function.update y c (1 - y c) with hy1
  have y1_c : y1 c = 1 - y c := by rw [hy1, Function.update_self]
  have y1_ne : ∀ w, w ≠ c → y1 w = y w := fun w hw => by rw [hy1, Function.update_of_ne hw]
  obtain ⟨y2, e2, o2, v2⟩ := act_each hY' (fun i => toffC c (X i) (Y i.castSucc))
    (fun j => y1 c * y1 (X j)) y1 fun j z hz => by
      rw [act_toffC (hcX j) (hcY _) (hXY _ _), hz c fun i => (hcY _).symm,
        hz (X j) fun i => (hXY _ _).symm]
  have y2_c : y2 c = 1 - y c := (o2 c fun j => (hcY _).symm).trans y1_c
  refine ⟨Function.update y2 c (1 - y2 c), ?_, fun w hw => ?_, fun j => ?_⟩
  · rw [copyC, act_append_ket, act_append_ket, act_xC, e2, act_xC]
  · by_cases hwc : w = c
    · rw [hwc, Function.update_self, y2_c, one_sub_one_sub]
    · rw [Function.update_of_ne hwc, o2 w hw, y1_ne w hwc]
  · rw [Function.update_of_ne (hcY _).symm, v2, y1_ne _ (hcY _).symm, y1_c,
      y1_ne _ (hcX j).symm]

/-! ## The swap -/

lemma fin2_swap1 (p q : Fin 2) : p + (q + p) = q := by
  revert p q
  decide

lemma fin2_swap2 (p q : Fin 2) : q + p + q = p := by
  revert p q
  decide

/-- Three CNOTs exchange two wires. -/
lemma act_swap_one {p q : Fin M} (h : p ≠ q) (y : Qubits M) :
    act (Circuit.eval (fun _ s => s.mat) (cnotC p q ++ cnotC q p ++ cnotC p q)) (ket y) =
      ket (Function.update (Function.update y p (y q)) q (y p)) := by
  rw [act_append_ket, act_append_ket, act_cnotC h, act_cnotC h.symm, act_cnotC h]
  congr 1
  funext w
  by_cases hq : w = q
  · subst hq
    simp only [Function.update_self, Function.update_of_ne h, Function.update_of_ne h.symm,
      fin2_swap1, fin2_swap2]
  · by_cases hp : w = p
    · subst hp
      simp only [Function.update_self, Function.update_of_ne h, Function.update_of_ne h.symm,
        fin2_swap1]
    · simp only [Function.update_of_ne hq, Function.update_of_ne hp]

lemma act_swap_list {P Q : Fin n → Fin M} (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPQ : ∀ i j, P i ≠ Q j) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ y : Qubits M,
      ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat)
          (l.flatMap fun i => cnotC (P i) (Q i) ++ cnotC (Q i) (P i) ++ cnotC (P i) (Q i))) (ket y) =
          ket y' ∧
        (∀ w, (∀ j, P j ≠ w) → (∀ j, Q j ≠ w) → y' w = y w) ∧
        (∀ j, y' (P j) = if j ∈ l then y (Q j) else y (P j)) ∧
        ∀ j, y' (Q j) = if j ∈ l then y (P j) else y (Q j)
  | [], _, y => by
    refine ⟨y, ?_, fun _ _ _ => rfl, fun j => by simp, fun j => by simp⟩
    rw [List.flatMap_nil, Circuit.eval_nil, act_one]
    rfl
  | i :: l, hl, y => by
    rw [List.nodup_cons] at hl
    obtain ⟨y', e, o, vP, vQ⟩ := act_swap_list hP hQ hPQ l hl.2
      (Function.update (Function.update y (P i) (y (Q i))) (Q i) (y (P i)))
    have y1P : ∀ j, j ≠ i → Function.update (Function.update y (P i) (y (Q i))) (Q i) (y (P i))
        (P j) = y (P j) := fun j hj => by
      rw [Function.update_of_ne (hPQ j i), Function.update_of_ne (hP.ne hj)]
    have y1Q : ∀ j, j ≠ i → Function.update (Function.update y (P i) (y (Q i))) (Q i) (y (P i))
        (Q j) = y (Q j) := fun j hj => by
      rw [Function.update_of_ne (hQ.ne hj), Function.update_of_ne (hPQ i j).symm]
    refine ⟨y', ?_, fun w hP' hQ' => ?_, fun j => ?_, fun j => ?_⟩
    · rw [List.flatMap_cons, act_append_ket, act_swap_one (hPQ i i), e]
    · rw [o w hP' hQ', Function.update_of_ne (hQ' i).symm, Function.update_of_ne (hP' i).symm]
    · rw [vP]
      by_cases hj : j = i
      · subst hj
        simp only [hl.1, ite_false, List.mem_cons, true_or, ite_true]
        rw [Function.update_of_ne (hPQ j j), Function.update_self]
      · simp only [hj, false_or, List.mem_cons]
        split_ifs
        · rw [y1Q j hj]
        · rw [y1P j hj]
    · rw [vQ]
      by_cases hj : j = i
      · subst hj
        simp only [hl.1, ite_false, List.mem_cons, true_or, ite_true]
        rw [Function.update_self]
      · simp only [hj, false_or, List.mem_cons]
        split_ifs
        · rw [y1P j hj]
        · rw [y1Q j hj]

/-- **The swap** (VBE §II `S`; Eq. (14) "swapping"): the registers `P` and `Q` are exchanged and no
other wire changes. -/
lemma act_swapOn {P Q : Fin n → Fin M} (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPQ : ∀ i j, P i ≠ Q j) (y : Qubits M) :
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (swapOn P Q)) (ket y) = ket y' ∧
      (∀ w, (∀ j, P j ≠ w) → (∀ j, Q j ≠ w) → y' w = y w) ∧
      (∀ j, y' (P j) = y (Q j)) ∧ ∀ j, y' (Q j) = y (P j) := by
  obtain ⟨y', e, o, vP, vQ⟩ := act_swap_list hP hQ hPQ _ (List.nodup_finRange n) y
  exact ⟨y', e, o, fun j => by rw [vP]; simp, fun j => by rw [vQ]; simp⟩

end

end QCertBench.MODEXP
