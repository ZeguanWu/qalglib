import QCertBench.ADDERS.Plain

/-!
# ADDERS: the adder modulo `N` (VBE §III B, Fig. 4)

VBE's argument, step by step, on any distinct wires (`act_modAdderOn`), for `0 ≤ a, b < N`:
1. the plain adder gives `a + b` (no overflow, since `a + b < 2N < 2^{n+1}`);
2. subtracting `N` gives `(a + b - N) mod 2^{n+1}`, whose most significant qubit is `1` exactly
   when `a + b < N`;
3. NOT, CNOT, NOT write `τ = 1 - (that qubit)` into `t`: `τ = 1` exactly when `N ≤ a + b`;
4. the reset clears the register holding `N` when `τ = 1`;
5. adding that register gives `a + b - N` or `a + b`, that is `(a + b) mod N`;
6. the reset restores `N`;
7. subtracting `a` gives `((a + b) mod N - a) mod 2^{n+1}`, whose most significant qubit is `1`
   exactly when `N ≤ a + b`, that is when `τ = 1`;
8. the CNOT returns `t` to `0`;
9. adding `a` gives `(a + b) mod N` back.
-/

namespace QCertBench.ADDERS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA

noncomputable section

variable {M n : ℕ}

/-! ## The conditional reset -/

lemma act_flatMap_reset {t : Fin M} {W : Fin n → Fin M} (hW : Function.Injective W)
    (hWt : ∀ i, W i ≠ t) (d : Fin n → Fin 2) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ y : Qubits M,
      act (Circuit.eval (fun _ s => s.mat)
          (l.flatMap fun i => if d i = 1 then cnotC t (W i) else [])) (ket y) =
        ket (fill ⟨W, hW⟩ (fun i => y (W i) + if i ∈ l then y t * d i else 0) y)
  | [], _, y => by
    rw [List.flatMap_nil, Circuit.eval_nil, act_one]
    have h : (fun i => y (W i) + if i ∈ ([] : List (Fin n)) then y t * d i else 0) =
        y ∘ (⟨W, hW⟩ : Fin n ↪ Fin M) := by
      funext i
      simp
    rw [h, fill_of_agree (Agree.refl _ y)]
    rfl
  | i :: l, hl, y => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, act_append_ket]
    have e1 : act (Circuit.eval (fun _ s => s.mat) (if d i = 1 then cnotC t (W i) else []))
        (ket y) = ket (Function.update y (W i) (y (W i) + y t * d i)) := by
      by_cases hd : d i = 1
      · rw [ite_eq_left hd, act_cnotC (hWt i).symm, hd, mul_one]
      · rw [ite_eq_right hd, Circuit.eval_nil, act_one]
        have h0 : d i = 0 := by
          revert hd
          generalize d i = x
          revert x
          decide
        rw [h0, mul_zero, add_zero, Function.update_eq_self]
        rfl
    rw [e1, act_flatMap_reset hW hWt d l hl.2]
    congr 1
    refine eq_of_agree_of_comp_eq (w := ⟨W, hW⟩) ?_ ?_
    · intro w hw
      have hwi : w ≠ W i := fun h' => hw i h'.symm
      rw [← agree_fill _ _ _ w hw, ← agree_fill _ _ _ w hw, Function.update_of_ne hwi]
    · rw [fill_comp, fill_comp]
      funext j
      rw [Function.update_of_ne (hWt i).symm]
      by_cases hj : j = i
      · subst hj
        simp [hl.1]
      · simp [hj, Function.update_of_ne (hW.ne hj)]

/-- **The conditional reset** (VBE Fig. 4): each wire `W i` with `d i = 1` is XORed with `t`. -/
lemma act_resetC {t : Fin M} {W : Fin n → Fin M} (hW : Function.Injective W) (hWt : ∀ i, W i ≠ t)
    (d : Fin n → Fin 2) (y : Qubits M) :
    act (Circuit.eval (fun _ s => s.mat) (resetC t W d)) (ket y) =
      ket (fill ⟨W, hW⟩ (fun i => y (W i) + y t * d i) y) := by
  rw [resetC, act_flatMap_reset hW hWt d _ (List.nodup_finRange n)]
  simp

lemma regVal_reset (d : Fin n → Fin 2) (τ : Fin 2) :
    regVal (fun i => d i + τ * d i) = if τ = 1 then 0 else regVal d := by
  by_cases hτ : τ = 1
  · subst hτ
    rw [ite_eq_left rfl, ← regVal_zero (m := n)]
    congr 1
    funext i
    show d i + 1 * d i = 0
    generalize d i = x
    revert x
    decide
  · have h0 : τ = 0 := by
      revert hτ
      revert τ
      decide
    subst h0
    rw [ite_eq_right hτ]
    congr 1
    funext i
    generalize d i = x
    revert x
    decide

lemma reset_twice (x τ : Fin 2) : x + τ * x + τ * x = x := by
  revert x τ
  decide

lemma add_self_fin2 (x : Fin 2) : x + x = 0 := by
  revert x
  decide

lemma one_sub_one_sub (x : Fin 2) : 1 - (1 - x) = x := by
  revert x
  decide

/-! ## Arithmetic of the nine steps -/

lemma num_step2 {a b N Q : ℕ} (ha : a < N) (hb : b < N) (hN : N < Q) :
    Q ≤ (a + b + (2 * Q - N)) % (2 * Q) ↔ a + b < N := by
  by_cases h : N ≤ a + b
  · have h1 : 2 * Q ≤ a + b + (2 * Q - N) := by omega
    have h2 : a + b + (2 * Q - N) - 2 * Q < 2 * Q := by omega
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]
    omega
  · have h1 : a + b + (2 * Q - N) < 2 * Q := by omega
    rw [Nat.mod_eq_of_lt h1]
    omega

lemma num_step5 {a b N Q : ℕ} (ha : a < N) (hb : b < N) (hN : N < Q) :
    ((if N ≤ a + b then 0 else N) + (a + b + (2 * Q - N)) % (2 * Q)) % (2 * Q) =
      (a + b) % N := by
  by_cases h : N ≤ a + b
  · have h1 : 2 * Q ≤ a + b + (2 * Q - N) := by omega
    have h2 : a + b + (2 * Q - N) - 2 * Q < 2 * Q := by omega
    have h3 : a + b - N < N := by omega
    rw [ite_eq_left h, Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt h3, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : a + b + (2 * Q - N) < 2 * Q := by omega
    have h2 : a + b < N := by omega
    rw [ite_eq_right h, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      show N + (a + b + (2 * Q - N)) = a + b + 2 * Q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

lemma num_step7 {a b N Q : ℕ} (ha : a < N) (hb : b < N) (hN : N < Q) :
    Q ≤ ((a + b) % N + (2 * Q - a)) % (2 * Q) ↔ N ≤ a + b := by
  by_cases h : N ≤ a + b
  · have h3 : a + b - N < N := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h3]
    have h1 : a + b - N + (2 * Q - a) < 2 * Q := by omega
    rw [Nat.mod_eq_of_lt h1]
    omega
  · have h2 : a + b < N := by omega
    rw [Nat.mod_eq_of_lt h2]
    have h1 : 2 * Q ≤ a + b + (2 * Q - a) := by omega
    have h4 : a + b + (2 * Q - a) - 2 * Q < 2 * Q := by omega
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h4]
    omega

lemma num_step9 {a b N Q : ℕ} (ha : a < N) (hb : b < N) (hN : N < Q) :
    (a + ((a + b) % N + (2 * Q - a)) % (2 * Q)) % (2 * Q) = (a + b) % N := by
  by_cases h : N ≤ a + b
  · have h3 : a + b - N < N := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h3]
    have h1 : a + b - N + (2 * Q - a) < 2 * Q := by omega
    rw [Nat.mod_eq_of_lt h1, show a + (a + b - N + (2 * Q - a)) = a + b - N + 2 * Q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have h2 : a + b < N := by omega
    rw [Nat.mod_eq_of_lt h2]
    have h1 : 2 * Q ≤ a + b + (2 * Q - a) := by omega
    have h4 : a + b + (2 * Q - a) - 2 * Q < 2 * Q := by omega
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h4,
      show a + (a + b + (2 * Q - a) - 2 * Q) = a + b by omega, Nat.mod_eq_of_lt (by omega)]

/-! ## The adder modulo `N` on any wires -/

/-- The wires of the adder modulo `N` are distinct. -/
structure ModDistinct (A : Fin n → Fin M) (B : Fin (n + 1) → Fin M) (W : Fin n → Fin M)
    (t : Fin M) (c : Fin n → Fin M) : Prop where
  dA : Distinct A B c
  dW : Distinct W B c
  aw : ∀ i j, A i ≠ W j
  at' : ∀ i, A i ≠ t
  bt : ∀ i, B i ≠ t
  wt : ∀ i, W i ≠ t
  ct : ∀ i, c i ≠ t

/-- **VBE Fig. 4 on any wires.** With the register `W` holding the digits `d` of `N`, `t` and the
carries in `|0⟩`, and `a, b < N`: the second register becomes `(a + b) mod N`, and every other wire
ends as it started. -/
theorem act_modAdderOn {A : Fin n → Fin M} {B : Fin (n + 1) → Fin M} {W : Fin n → Fin M}
    {t : Fin M} {c : Fin n → Fin M} (h : ModDistinct A B W t c) (d : Fin n → Fin 2)
    (y : Qubits M) (hc : ∀ j, y (c j) = 0) (ht : y t = 0) (hd : ∀ i, y (W i) = d i)
    (ha : regVal (y ∘ A) < regVal d) (hb : regVal (y ∘ B) < regVal d) :
    ∃ y' : Qubits M,
      act (Circuit.eval (fun _ s => s.mat) (modAdderOn A B W t c d)) (ket y) = ket y' ∧
      (∀ w, (∀ i, B i ≠ w) → y' w = y w) ∧
      regVal (y' ∘ B) = (regVal (y ∘ A) + regVal (y ∘ B)) % regVal d := by
  have hN := regVal_lt d
  have hP : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have nBA : ∀ i j, B j ≠ A i := fun i j => (h.dA.ab i j).symm
  have nBW : ∀ i j, B j ≠ W i := fun i j => (h.dW.ab i j).symm
  have nBc : ∀ i j, B j ≠ c i := fun i j => h.dA.bc j i
  have nWc : ∀ i j, W j ≠ c i := fun i j => h.dW.ac j i
  have nWA : ∀ i j, W j ≠ A i := fun i j => (h.aw i j).symm
  have nWt : ∀ j, W j ≠ t := h.wt
  -- 1. add `a`
  obtain ⟨y1, e1, o1, v1⟩ := act_adderOn n A B c h.dA y hc
  have hc1 : ∀ j, y1 (c j) = 0 := fun j => (o1 _ (nBc j)).trans (hc j)
  have hA1 : y1 ∘ A = y ∘ A := funext fun i => o1 _ (nBA i)
  have hW1 : y1 ∘ W = d := funext fun i => (o1 _ (nBW i)).trans (hd i)
  have hv1 : regVal (y1 ∘ B) = regVal (y ∘ A) + regVal (y ∘ B) := by
    rw [v1, Nat.mod_eq_of_lt]
    omega
  -- 2. subtract `N`
  obtain ⟨y2, e2, o2, v2⟩ := act_subOn n W B c h.dW y1 hc1
  have hc2 : ∀ j, y2 (c j) = 0 := fun j => (o2 _ (nBc j)).trans (hc1 j)
  have hv2 : regVal (y2 ∘ B) =
      (regVal (y ∘ A) + regVal (y ∘ B) + (2 * 2 ^ n - regVal d)) % (2 * 2 ^ n) := by
    rw [v2, hv1, hW1, hP]
  -- 3. the overflow bit, negated, into `t`
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 2,
      τ = if regVal d ≤ regVal (y ∘ A) + regVal (y ∘ B) then 1 else 0 := ⟨_, rfl⟩
  have hτ1 : τ = 1 ↔ regVal d ≤ regVal (y ∘ A) + regVal (y ∘ B) := by
    rw [hτ]
    split_ifs with hc' <;> simp [hc']
  have htop2 : y2 (B (Fin.last n)) = 1 ↔ regVal (y ∘ A) + regVal (y ∘ B) < regVal d := by
    rw [show y2 (B (Fin.last n)) = (y2 ∘ B) (Fin.last n) from rfl, last_eq_one_iff, hv2]
    exact num_step2 ha hb hN
  have hτ2 : 1 - y2 (B (Fin.last n)) = τ := by
    by_cases hcase : regVal d ≤ regVal (y ∘ A) + regVal (y ∘ B)
    · have h0 : y2 (B (Fin.last n)) ≠ 1 := fun h1 => absurd (htop2.1 h1) (by omega)
      have h0' : y2 (B (Fin.last n)) = 0 := by
        revert h0
        generalize y2 (B (Fin.last n)) = x
        revert x
        decide
      rw [h0', hτ1.2 hcase]
      decide
    · have h1 : y2 (B (Fin.last n)) = 1 := htop2.2 (by omega)
      have h0 : τ = 0 := by
        have : τ ≠ 1 := fun h' => hcase (hτ1.1 h')
        revert this
        generalize τ = x
        revert x
        decide
      rw [h1, h0]
      decide
  have ht2 : y2 t = 0 := (o2 _ h.bt).trans ((o1 _ h.bt).trans ht)
  have e3 : act (Circuit.eval (fun _ s => s.mat) (xC (B (Fin.last n))))
      (act (Circuit.eval (fun _ s => s.mat) (cnotC (B (Fin.last n)) t))
        (act (Circuit.eval (fun _ s => s.mat) (xC (B (Fin.last n)))) (ket y2))) =
      ket (Function.update y2 t τ) := by
    rw [act_xC, act_cnotC (h.bt _), act_xC]
    congr 1
    funext w
    by_cases hw1 : w = t
    · rw [hw1]
      simp only [Function.update_self, Function.update_of_ne (h.bt (Fin.last n)).symm,
        Function.update_of_ne (h.bt (Fin.last n)), ht2, zero_add, hτ2]
    · by_cases hw2 : w = B (Fin.last n)
      · rw [hw2]
        simp only [Function.update_self, Function.update_of_ne (h.bt (Fin.last n)),
          one_sub_one_sub]
      · simp only [Function.update_of_ne hw2, Function.update_of_ne hw1]
  set y5 := Function.update y2 t τ with hy5
  have y5_t : y5 t = τ := by rw [hy5, Function.update_self]
  have y5_ne : ∀ w, w ≠ t → y5 w = y2 w := fun w hw => by rw [hy5, Function.update_of_ne hw]
  have hc5 : ∀ j, y5 (c j) = 0 := fun j => (y5_ne _ (h.ct j)).trans (hc2 j)
  have hW5 : ∀ i, y5 (W i) = d i := fun i =>
    (y5_ne _ (nWt i)).trans ((o2 _ (nBW i)).trans (congrFun hW1 i))
  -- 4. reset the register holding `N` when `τ = 1`
  obtain ⟨y6, e6, hy6⟩ : ∃ y6, act (Circuit.eval (fun _ s => s.mat) (resetC t W d)) (ket y5) =
      ket y6 ∧ y6 = fill ⟨W, h.dW.injA⟩ (fun i => y5 (W i) + y5 t * d i) y5 :=
    ⟨_, act_resetC h.dW.injA nWt d y5, rfl⟩
  have o6 : ∀ w, (∀ i, W i ≠ w) → y6 w = y5 w := fun w hw => by
    rw [hy6]
    exact ((agree_fill _ _ _) w hw).symm
  have hW6 : y6 ∘ W = fun i => d i + τ * d i := by
    rw [hy6]
    refine (fill_comp _ _ _).trans ?_
    funext i
    simp only [hW5, y5_t]
  have hc6 : ∀ j, y6 (c j) = 0 := fun j => (o6 _ (nWc j)).trans (hc5 j)
  -- 5. add the register holding `N` or `0`
  obtain ⟨y7, e7, o7, v7⟩ := act_adderOn n W B c h.dW y6 hc6
  have hc7 : ∀ j, y7 (c j) = 0 := fun j => (o7 _ (nBc j)).trans (hc6 j)
  have hW7 : ∀ i, y7 (W i) = d i + τ * d i := fun i =>
    (o7 _ (nBW i)).trans (congrFun hW6 i)
  have ht7 : y7 t = τ := (o7 _ h.bt).trans ((o6 _ nWt).trans y5_t)
  have hv7 : regVal (y7 ∘ B) = (regVal (y ∘ A) + regVal (y ∘ B)) % regVal d := by
    have hB6 : y6 ∘ B = y2 ∘ B := funext fun i =>
      (o6 _ fun j => h.dW.ab j i).trans (y5_ne _ (h.bt i))
    rw [v7, hW6, hB6, regVal_reset, hv2, hP]
    have : (if τ = 1 then 0 else regVal d) =
        if regVal d ≤ regVal (y ∘ A) + regVal (y ∘ B) then 0 else regVal d := by
      by_cases hcase : regVal d ≤ regVal (y ∘ A) + regVal (y ∘ B)
      · rw [ite_eq_left (hτ1.2 hcase), ite_eq_left hcase]
      · rw [ite_eq_right (fun h' => hcase (hτ1.1 h')), ite_eq_right hcase]
    rw [this]
    exact num_step5 ha hb hN
  -- 6. restore the register holding `N`
  obtain ⟨y8, e8, hy8⟩ : ∃ y8, act (Circuit.eval (fun _ s => s.mat) (resetC t W d)) (ket y7) =
      ket y8 ∧ y8 = fill ⟨W, h.dW.injA⟩ (fun i => y7 (W i) + y7 t * d i) y7 :=
    ⟨_, act_resetC h.dW.injA nWt d y7, rfl⟩
  have o8 : ∀ w, (∀ i, W i ≠ w) → y8 w = y7 w := fun w hw => by
    rw [hy8]
    exact ((agree_fill _ _ _) w hw).symm
  have hW8 : ∀ i, y8 (W i) = d i := fun i => by
    rw [hy8]
    refine (congrFun (fill_comp _ _ _) i).trans ?_
    rw [hW7, ht7, reset_twice]
  have hc8 : ∀ j, y8 (c j) = 0 := fun j => (o8 _ (nWc j)).trans (hc7 j)
  have hA8 : y8 ∘ A = y ∘ A := funext fun i =>
    (o8 _ (nWA i)).trans ((o7 _ (nBA i)).trans ((o6 _ (nWA i)).trans
      ((y5_ne _ (h.at' i)).trans ((o2 _ (nBA i)).trans (o1 _ (nBA i))))))
  have hB8 : y8 ∘ B = y7 ∘ B := funext fun i => o8 _ fun j => h.dW.ab j i
  have ht8 : y8 t = τ := (o8 _ nWt).trans ht7
  -- 7. subtract `a`
  obtain ⟨y9, e9, o9, v9⟩ := act_subOn n A B c h.dA y8 hc8
  have hv9 : regVal (y9 ∘ B) = ((regVal (y ∘ A) + regVal (y ∘ B)) % regVal d +
      (2 * 2 ^ n - regVal (y ∘ A))) % (2 * 2 ^ n) := by
    rw [v9, hB8, hv7, hA8, hP]
  have htop9 : y9 (B (Fin.last n)) = τ := by
    refine fin2_eq_of_iff ?_
    rw [show y9 (B (Fin.last n)) = (y9 ∘ B) (Fin.last n) from rfl, last_eq_one_iff, hv9, hτ1]
    exact num_step7 ha hb hN
  have ht9 : y9 t = τ := (o9 _ h.bt).trans ht8
  -- 8. the overflow bit returns `t` to `0`
  have e10 := act_cnotC (h.bt (Fin.last n)) y9
  set y10 := Function.update y9 t (y9 t + y9 (B (Fin.last n))) with hy10
  have y10_t : y10 t = 0 := by
    rw [hy10, Function.update_self, ht9, htop9, add_self_fin2]
  have y10_ne : ∀ w, w ≠ t → y10 w = y9 w := fun w hw => by
    rw [hy10, Function.update_of_ne hw]
  have hc10 : ∀ j, y10 (c j) = 0 := fun j =>
    (y10_ne _ (h.ct j)).trans ((o9 _ (nBc j)).trans (hc8 j))
  -- 9. add `a`
  obtain ⟨y11, e11, o11, v11⟩ := act_adderOn n A B c h.dA y10 hc10
  refine ⟨y11, ?_, ?_, ?_⟩
  · rw [modAdderOn]
    simp only [act_append_ket]
    rw [e1, e2, e3, e6, e7, e8, e9, e10, e11]
  · intro w hw
    rw [o11 w hw]
    by_cases hwt : w = t
    · rw [hwt, y10_t, ht]
    · rw [y10_ne w hwt, o9 w hw]
      by_cases hwW : ∃ i, W i = w
      · obtain ⟨i, rfl⟩ := hwW
        rw [hW8, hd]
      · have hwW' : ∀ i, W i ≠ w := fun i hi => hwW ⟨i, hi⟩
        rw [o8 w hwW', o7 w hw, o6 w hwW', y5_ne w hwt, o2 w hw, o1 w hw]
  · have hA10 : y10 ∘ A = y ∘ A := funext fun i =>
      (y10_ne _ (h.at' i)).trans ((o9 _ (nBA i)).trans (congrFun hA8 i))
    have hB10 : y10 ∘ B = y9 ∘ B := funext fun i => y10_ne _ (h.bt i)
    rw [v11, hA10, hB10, hv9, hP]
    exact num_step9 ha hb hN

end

end QCertBench.ADDERS
