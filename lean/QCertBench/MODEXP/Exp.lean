import QCertBench.MODEXP.Mult

/-!
# MODEXP: one stage of exponentiation and the network of Fig. 6 (VBE §III D)

**One stage** (`act_stageOn`), VBE's Eq. (14) and §II Eqs. (4)–(7), on any distinct wires, for
`v < N` and `A B ≡ 1` modulo `N`:
1. the multiplier by `A` writes `f = A v mod N` (`c = 1`) or `f = v` (`c = 0`) into `Q`;
2. the swap exchanges `P` and `Q`, so `P` holds `f` and `Q` holds `v`; the top qubit of `Q` is `0`;
3. the multiplier by `B` on `|c; f, 0⟩` writes `B f mod N = v` (`c = 1`, since `v < N`) or `f = v`
   (`c = 0`), so run backwards it clears `Q` (`act_reversed_of_act`, from item `ADDERS`, which is
   item `UNCOMPUTE`'s `act_conjTranspose_act`: a reversed network undoes the network).

**The network** (`act_expOn`): the stages over the digits of `x`, with `a^{2^i}` and `b^{2^i}`.
-/

namespace QCertBench.MODEXP

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS

noncomputable section

variable {M n m : ℕ}

/-- `B (A v mod N) mod N = v`: VBE's reset, for `A B ≡ 1` and `v < N`. -/
lemma mul_reset {A B N v : ℕ} (hAB : A * B ≡ 1 [MOD N]) (hv : v < N) :
    B * (A * v % N) % N = v := by
  have h1 : B * (A * v % N) ≡ B * (A * v) [MOD N] := (Nat.mod_modEq _ _).mul_left B
  have h2 : B * (A * v) = A * B * v := by ring
  have h3 : A * B * v ≡ 1 * v [MOD N] := hAB.mul_right v
  rw [h2] at h1
  have h4 := h1.trans h3
  rw [one_mul] at h4
  rw [show B * (A * v % N) % N = v % N from h4, Nat.mod_eq_of_lt hv]

lemma lt_of_regVal_lt_top {f : Fin (n + 1) → Fin 2} (h : regVal f < 2 ^ n) :
    f (Fin.last n) = 0 := by
  rcases fin2_cases (f (Fin.last n)) with h1 | h0
  · exact absurd ((last_eq_one_iff f).1 h1) (by omega)
  · exact h0

/-- A label that agrees off the register `P` with one at rest is at rest. -/
lemma AtRest.of_agree_P {w : Work M n} {N : Qubits n} {y y' : Qubits M} {c : Fin M}
    {P : Fin n → Fin M} {Q : Fin (n + 1) → Fin M} (h : MultDistinct w c P Q) (hr : AtRest w N y)
    (o : ∀ u, (∀ j, P j ≠ u) → y' u = y u) : AtRest w N y' :=
  ⟨fun j => (o _ fun i => h.XT i j).trans (hr.T j),
    fun j => (o _ fun i => h.XW i j).trans (hr.W j),
    (o _ h.Xt).trans hr.t,
    fun j => (o _ fun i => h.Xc i j).trans (hr.c j)⟩

/-- **One stage of Fig. 6, VBE Eq. (14), on any wires.** With the workspace at rest, `Q` at `0`,
`P` holding `v < N` and `A B ≡ 1` modulo `N`: `P` becomes `A v mod N` if `c = 1` and stays `v` if
`c = 0`, and no other wire changes; in particular `Q` returns to `0`. -/
theorem act_stageOn {w : Work M n} {c : Fin M} {P : Fin n → Fin M} {Q : Fin (n + 1) → Fin M}
    (h : MultDistinct w c P Q) (N : Qubits n) {A B : ℕ} (hAB : A * B ≡ 1 [MOD toNat N])
    (y : Qubits M) (hr : AtRest w N y) (hQ : ∀ j, y (Q j) = 0) (hv : regVal (y ∘ P) < toNat N) :
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (stageOn w N c P Q A B)) (ket y) = ket y' ∧
      (∀ u, (∀ j, P j ≠ u) → y' u = y u) ∧
      regVal (y' ∘ P) =
        if y c = 1 then A * regVal (y ∘ P) % toNat N else regVal (y ∘ P) := by
  have hN : 0 < toNat N := by omega
  have hNP := toNat_lt N
  have injQ := h.mod.dA.injB
  have injQc : Function.Injective (Q ∘ Fin.castSucc) := injQ.comp (Fin.castSucc_injective n)
  obtain ⟨v, hvdef⟩ : ∃ v, v = regVal (y ∘ P) := ⟨_, rfl⟩
  rw [← hvdef] at hv ⊢
  obtain ⟨f, hfdef⟩ : ∃ f, f = if y c = 1 then A * v % toNat N else v := ⟨_, rfl⟩
  have hfN : f < toNat N := by
    rw [hfdef]
    split_ifs
    · exact Nat.mod_lt _ hN
    · exact hv
  -- 1. multiply by `A`
  obtain ⟨y1, e1, o1, v1⟩ := act_ctrlMultOn h N hN A y hr hQ
  rw [← hvdef, ← hfdef] at v1
  have hP1 : y1 ∘ P = y ∘ P := funext fun i => o1 _ fun j => (h.XY i j).symm
  have hc1 : y1 c = y c := o1 _ fun j => (h.cY j).symm
  have hr1 := AtRest.of_agree h.mod hr o1
  have htop1 : y1 (Q (Fin.last n)) = 0 := by
    have := lt_of_regVal_lt_top (f := y1 ∘ Q) (by rw [v1]; omega)
    exact this
  -- 2. swap
  obtain ⟨y2, e2, o2, p2, q2⟩ := act_swapOn h.injX injQc (fun i j => h.XY i j.castSucc) y1
  have hc2 : y2 c = y1 c := o2 _ (fun j => (h.cX j).symm) fun j => (h.cY _).symm
  have htop2 : y2 (Q (Fin.last n)) = 0 := by
    rw [o2 _ (fun j => h.XY j _) fun j => injQ.ne (Fin.castSucc_lt_last j).ne, htop1]
  have hP2 : regVal (y2 ∘ P) = f := by
    have h1 := regVal_castSucc (y1 ∘ Q)
    rw [v1, Function.comp_apply, htop1] at h1
    have h2 : y2 ∘ P = (y1 ∘ Q) ∘ Fin.castSucc := funext p2
    rw [h2, h1]
    simp
  have hQ2 : regVal (y2 ∘ Q) = v := by
    have h1 := regVal_castSucc (y2 ∘ Q)
    rw [Function.comp_apply, htop2] at h1
    have h2 : (y2 ∘ Q) ∘ Fin.castSucc = y ∘ P := by
      funext j
      exact (q2 j).trans (congrFun hP1 j)
    rw [h1, h2, hvdef]
    simp
  have hr2 : AtRest w N y2 :=
    ⟨fun j => (o2 _ (fun i => h.XT i j) fun i => h.mod.dA.ab j _ |>.symm).trans (hr1.T j),
      fun j => (o2 _ (fun i => h.XW i j) fun i => h.mod.dW.ab j _ |>.symm).trans (hr1.W j),
      (o2 _ h.Xt fun i => h.mod.bt _).trans hr1.t,
      fun j => (o2 _ (fun i => h.Xc i j) fun i => h.mod.dA.bc _ j).trans (hr1.c j)⟩
  -- the label to reach: `Q` cleared
  set z := fill ⟨Q, injQ⟩ 0 y2 with hz
  have zQ : ∀ j, z (Q j) = 0 := fun j => congrFun (fill_comp ⟨Q, injQ⟩ 0 y2) j
  have z_off : ∀ u, (∀ j, Q j ≠ u) → z u = y2 u := fun u hu =>
    ((agree_fill ⟨Q, injQ⟩ 0 y2) u hu).symm
  have hzr : AtRest w N z := AtRest.of_agree h.mod hr2 z_off
  have hzP : z ∘ P = y2 ∘ P := funext fun i => z_off _ fun j => (h.XY i j).symm
  have hzc : z c = y c := by
    rw [z_off _ fun j => (h.cY j).symm, hc2, hc1]
  -- 3. the multiplier by `B` on `|c; f, 0⟩` writes `v`, so backwards it clears `Q`
  obtain ⟨y3, e3, o3, v3⟩ := act_ctrlMultOn h N hN B z hzr zQ
  have hy3Q : regVal (y3 ∘ Q) = v := by
    rw [v3, hzP, hP2, hzc, hfdef]
    split_ifs
    · exact mul_reset hAB hv
    · rfl
  have hy3 : y3 = y2 := by
    have hQ3 : y3 ∘ Q = y2 ∘ Q := regVal_injective (hy3Q.trans hQ2.symm)
    funext u
    by_cases hu : ∃ j, Q j = u
    · obtain ⟨j, rfl⟩ := hu
      exact congrFun hQ3 j
    · have hu' : ∀ j, Q j ≠ u := fun j hj => hu ⟨j, hj⟩
      rw [o3 u hu', z_off u hu']
  rw [hy3] at e3
  refine ⟨z, ?_, fun u hu => ?_, ?_⟩
  · rw [stageOn, act_append_ket, act_append_ket, e1, e2, act_reversed_of_act e3]
  · by_cases huQ : ∃ j, Q j = u
    · obtain ⟨j, rfl⟩ := huQ
      rw [zQ, hQ]
    · have hu' : ∀ j, Q j ≠ u := fun j hj => huQ ⟨j, hj⟩
      rw [z_off u hu', o2 u hu fun j => hu' _, o1 u hu']
  · rw [hzP, hP2, hfdef]

/-- One factor of the running product: `v a^{x 2^i} mod N`, with the running value reduced. -/
lemma exp_step {N v a e S : ℕ} (x : Fin 2) :
    (if x = 1 then a ^ e * v % N else v) * a ^ S % N = v * a ^ ((x : ℕ) * e + S) % N := by
  rcases fin2_cases x with rfl | rfl
  · simp only [Fin.val_one, one_mul, ↓reduceIte]
    have h1 : a ^ e * v % N * a ^ S ≡ a ^ e * v * a ^ S [MOD N] := (Nat.mod_modEq _ _).mul_right _
    rw [show a ^ e * v % N * a ^ S % N = a ^ e * v * a ^ S % N from h1, pow_add]
    congr 1
    ring
  · simp

/-- The stages over a list of digits. -/
lemma act_exp_list {w : Work M n} {X : Fin m → Fin M} {P : Fin n → Fin M}
    {Q : Fin (n + 1) → Fin M} (h : ∀ i, MultDistinct w (X i) P Q) (N : Qubits n) {a b : ℕ}
    (hab : a * b ≡ 1 [MOD toNat N]) :
    ∀ (l : List (Fin m)) (y : Qubits M), AtRest w N y → (∀ j, y (Q j) = 0) →
      regVal (y ∘ P) < toNat N →
      ∃ y' : Qubits M,
        act (Circuit.eval (fun _ s => s.mat) (l.flatMap fun i =>
            stageOn w N (X i) P Q (a ^ 2 ^ (i : ℕ)) (b ^ 2 ^ (i : ℕ)))) (ket y) = ket y' ∧
          (∀ u, (∀ j, P j ≠ u) → y' u = y u) ∧
          regVal (y' ∘ P) = regVal (y ∘ P) *
            a ^ (l.map fun i => ((y (X i) : Fin 2) : ℕ) * 2 ^ (i : ℕ)).sum % toNat N
  | [], y, _, _, hv => by
    refine ⟨y, ?_, fun _ _ => rfl, ?_⟩
    · rw [List.flatMap_nil, Circuit.eval_nil, act_one]
      rfl
    · simp [Nat.mod_eq_of_lt hv]
  | i :: l, y, hr, hQ, hv => by
    have hAB : a ^ 2 ^ (i : ℕ) * b ^ 2 ^ (i : ℕ) ≡ 1 [MOD toNat N] := by
      rw [← mul_pow]
      simpa using hab.pow (2 ^ (i : ℕ))
    have hN : 0 < toNat N := by omega
    obtain ⟨y1, e1, o1, v1⟩ := act_stageOn (h i) N hAB y hr hQ hv
    have hd := h i
    obtain ⟨y2, e2, o2, v2⟩ := act_exp_list h N hab l y1 (AtRest.of_agree_P hd hr o1)
      (fun j => (o1 _ fun i' => hd.XY i' j).trans (hQ j))
      (by
        rw [v1]
        split_ifs
        · exact Nat.mod_lt _ hN
        · exact hv)
    have hx1 : ∀ i', y1 (X i') = y (X i') := fun i' => o1 _ fun j => ((h i').cX j).symm
    refine ⟨y2, ?_, fun u hu => ?_, ?_⟩
    · rw [List.flatMap_cons, act_append_ket, e1, e2]
    · rw [o2 u hu, o1 u hu]
    · rw [v2, v1, List.map_cons, List.sum_cons]
      simp only [hx1]
      exact exp_step _

/-- **VBE Fig. 6 on any wires.** With the workspace at rest, `Q` at `0`, `P` holding `v < N` and
`a b ≡ 1` modulo `N`: `P` becomes `v a^x mod N`, and no other wire changes. -/
theorem act_expOn {w : Work M n} {X : Fin m → Fin M} {P : Fin n → Fin M}
    {Q : Fin (n + 1) → Fin M} (h : ∀ i, MultDistinct w (X i) P Q) (N : Qubits n) {a b : ℕ}
    (hab : a * b ≡ 1 [MOD toNat N]) (y : Qubits M) (hr : AtRest w N y) (hQ : ∀ j, y (Q j) = 0)
    (hv : regVal (y ∘ P) < toNat N) :
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (expOn w N X P Q a b)) (ket y) = ket y' ∧
      (∀ u, (∀ j, P j ≠ u) → y' u = y u) ∧
      regVal (y' ∘ P) = regVal (y ∘ P) * a ^ regVal (y ∘ X) % toNat N := by
  obtain ⟨y', e, o, v⟩ := act_exp_list h N hab (List.finRange m) y hr hQ hv
  refine ⟨y', e, o, ?_⟩
  rw [v, ← Fin.sum_univ_def]
  rfl

/-! ## Gate counts on distinct wires -/

lemma length_toffC {a b t : Fin M} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (toffC a b t).length = 1 := by
  rw [toffC, dite_eq_left ⟨hab, hat, hbt⟩]
  rfl

lemma length_cnotC {s t : Fin M} (h : s ≠ t) : (cnotC s t).length = 1 := by
  rw [cnotC, dite_eq_right h]
  rfl

lemma length_carryC {c a b c' : Fin M} (hab : a ≠ b) (hac' : a ≠ c') (hbc' : b ≠ c') (hcb : c ≠ b)
    (hcc' : c ≠ c') : (carryC c a b c').length = 3 := by
  simp only [carryC, List.length_append, length_toffC hab hac' hbc', length_cnotC hab,
    length_toffC hcb hcc' hbc']

lemma length_sumC {c a b : Fin M} (hab : a ≠ b) (hcb : c ≠ b) : (sumC c a b).length = 2 := by
  simp only [sumC, List.length_append, length_cnotC hab, length_cnotC hcb]

lemma length_ripple : ∀ (k : ℕ) (A : Fin (k + 1) → Fin M) (B : Fin (k + 2) → Fin M)
    (c : Fin (k + 1) → Fin M), Distinct A B c → (ripple k A B c).length = 8 * k + 6
  | 0, A, B, c, h => by
    have hB : B 0 ≠ B 1 := h.injB.ne (by decide)
    simp only [ripple, List.length_append,
      length_carryC (h.ab 0 0) (h.ab 0 1) hB (h.bc 0 0).symm (h.bc 1 0).symm,
      length_cnotC (h.ab 0 0), length_sumC (h.ab 0 0) (h.bc 0 0).symm]
  | k + 1, A, B, c, h => by
    have hc01 : c 0 ≠ c 1 := h.injC.ne (by simp)
    simp only [ripple, List.length_append, length_reversed,
      length_carryC (h.ab 0 0) (h.ac 0 1) (h.bc 0 1) (h.bc 0 0).symm hc01,
      length_ripple k (A ∘ Fin.succ) (B ∘ Fin.succ) (c ∘ Fin.succ) h.succ,
      length_sumC (h.ab 0 0) (h.bc 0 0).symm]
    omega

lemma length_adderOn {A : Fin n → Fin M} {B : Fin (n + 1) → Fin M} {c : Fin n → Fin M}
    (h : Distinct A B c) (hn : 1 ≤ n) : (adderOn n A B c).length = 8 * n - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [adderOn, length_ripple k A B c h]
  omega

lemma length_flatMap_fin {α : Type*} (f : Fin n → List α) :
    ((List.finRange n).flatMap f).length = ∑ i, (f i).length := by
  rw [List.length_flatMap, Fin.sum_univ_def]

/-- An array with one gate on each digit that is `1` has `weight d` gates. -/
lemma length_array (G : Fin n → Circuit Gate M) (d : Fin n → Fin 2)
    (hG : ∀ i, (G i).length = 1) :
    ((List.finRange n).flatMap fun i => if d i = 1 then G i else []).length = weight d := by
  rw [length_flatMap_fin, weight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases fin2_cases (d i) with h | h <;> simp [h, hG]

lemma length_modAdderOn {A : Fin n → Fin M} {B : Fin (n + 1) → Fin M} {W : Fin n → Fin M}
    {t : Fin M} {c : Fin n → Fin M} (h : ModDistinct A B W t c) (N : Qubits n) (hn : 1 ≤ n) :
    (modAdderOn A B W t c (lsb N)).length = modAdderSize N := by
  have hreset : (resetC t W (lsb N)).length = weight (lsb N) :=
    length_array _ _ fun i => length_cnotC (h.wt i).symm
  simp only [modAdderOn, List.length_append, length_reversed, length_xC, length_adderOn h.dA hn,
    length_adderOn h.dW hn, hreset, length_cnotC (h.bt (Fin.last n)), modAdderSize]
  omega

lemma length_loadC {c x : Fin M} {T : Fin n → Fin M} (hcx : c ≠ x) (hcT : ∀ j, c ≠ T j)
    (hxT : ∀ j, x ≠ T j) (d : Fin n → Fin 2) : (loadC c x T d).length = weight d :=
  length_array _ _ fun j => length_toffC hcx (hcT j) (hxT j)

lemma length_setC (R : Fin n → Fin M) (d : Fin n → Fin 2) : (setC R d).length = weight d :=
  length_array _ _ fun _ => length_xC _

lemma length_copyC {c : Fin M} {X : Fin n → Fin M} {Y : Fin (n + 1) → Fin M} (hcX : ∀ i, c ≠ X i)
    (hcY : ∀ i, c ≠ Y i) (hXY : ∀ i j, X i ≠ Y j) : (copyC c X Y).length = n + 2 := by
  simp only [copyC, List.length_append, length_xC, length_flatMap_fin,
    fun i : Fin n => length_toffC (hcX i) (hcY i.castSucc) (hXY i i.castSucc)]
  simp
  omega

/-- The multiplier's exact gate count. -/
lemma length_ctrlMultOn {w : Work M n} {c : Fin M} {X : Fin n → Fin M} {Y : Fin (n + 1) → Fin M}
    (h : MultDistinct w c X Y) (N : Qubits n) (A : ℕ) (hn : 1 ≤ n) :
    (ctrlMultOn w N c X Y A).length = multSize N A := by
  rw [ctrlMultOn, List.length_append, length_flatMap_fin, length_copyC h.cX h.cY h.XY, multSize,
    add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.length_append, length_loadC (h.cX i) h.cT (h.XT i),
    length_modAdderOn h.mod N hn]
  omega

lemma length_swapOn {P Q : Fin n → Fin M} (hPQ : ∀ i j, P i ≠ Q j) :
    (swapOn P Q).length = 3 * n := by
  rw [swapOn, length_flatMap_fin]
  simp only [List.length_append, length_cnotC (hPQ _ _), length_cnotC (hPQ _ _).symm]
  simp
  omega

lemma length_stageOn {w : Work M n} {c : Fin M} {P : Fin n → Fin M} {Q : Fin (n + 1) → Fin M}
    (h : MultDistinct w c P Q) (N : Qubits n) (A B : ℕ) (hn : 1 ≤ n) :
    (stageOn w N c P Q A B).length = multSize N A + 3 * n + multSize N B := by
  have hs : (swapOn P (Q ∘ Fin.castSucc)).length = 3 * n :=
    length_swapOn fun i j => h.XY i (Fin.castSucc j)
  simp only [stageOn, List.length_append, length_reversed, length_ctrlMultOn h N _ hn, hs]

lemma length_expOn {w : Work M n} {X : Fin m → Fin M} {P : Fin n → Fin M}
    {Q : Fin (n + 1) → Fin M} (h : ∀ i, MultDistinct w (X i) P Q) (N : Qubits n) (a b : ℕ)
    (hn : 1 ≤ n) :
    (expOn w N X P Q a b).length =
      ∑ i : Fin m, (multSize N (a ^ 2 ^ (i : ℕ)) + 3 * n + multSize N (b ^ 2 ^ (i : ℕ))) := by
  rw [expOn, length_flatMap_fin]
  exact Finset.sum_congr rfl fun i _ => length_stageOn (h i) N _ _ hn

/-- The digits of `1`: one digit is `1`. -/
lemma weight_digits_one (hn : 1 ≤ n) : weight (digits n 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [weight, Fin.sum_univ_succ]
  have h0 : ((digits (k + 1) 1 0 : Fin 2) : ℕ) = 1 := by simp [digits]
  have h1 : ∀ i : Fin k, ((digits (k + 1) 1 i.succ : Fin 2) : ℕ) = 0 := fun i => by
    have : 1 / 2 ^ ((i : ℕ) + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
    simp [digits, this]
  simp [h0, h1]

/-! ## The bounds -/

/-- `multSize N A + 5 n ≤ 44 n² + 2`. -/
lemma multSize_le (N : Qubits n) (A : ℕ) (hn : 1 ≤ n) :
    multSize N A + 5 * n ≤ 44 * n ^ 2 + 2 := by
  have hM : modAdderSize N + 6 ≤ 42 * n := by
    have := weight_le (lsb N)
    rw [modAdderSize]
    omega
  have hsum : ∑ j : Fin n, (2 * weight (digits n (2 ^ (j : ℕ) * A % toNat N)) + modAdderSize N) ≤
      n * (2 * n + modAdderSize N) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
      (fun j : Fin n => 2 * weight (digits n (2 ^ (j : ℕ) * A % toNat N)) + modAdderSize N)
      (2 * n + modAdderSize N) (fun j _ => by
        have := weight_le (digits n (2 ^ (j : ℕ) * A % toNat N))
        show 2 * weight _ + modAdderSize N ≤ _
        omega)
    simpa using this
  have h1 : n * (2 * n + modAdderSize N) + n * 6 ≤ n * (44 * n) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : n * (44 * n) = 44 * n ^ 2 := by ring
  rw [multSize]
  omega

lemma stage_le (N : Qubits n) (A B : ℕ) (hn : 1 ≤ n) :
    multSize N A + 3 * n + multSize N B ≤ 88 * n ^ 2 := by
  have h1 := multSize_le N A hn
  have h2 := multSize_le N B hn
  omega

/-! ## The gate set -/

lemma inGateSet_of_mem_array {G : Fin n → Circuit Gate M} {d : Fin n → Fin 2}
    (hG : ∀ j, ∀ i ∈ G j, InGateSet i) {i : Instr Gate M}
    (hi : i ∈ (List.finRange n).flatMap fun j => if d j = 1 then G j else []) : InGateSet i := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hi
  split at hj
  · exact hG j i hj
  · simp at hj

lemma inGateSet_of_mem_loadC {c x : Fin M} {T : Fin n → Fin M} {d : Fin n → Fin 2}
    {i : Instr Gate M} (hi : i ∈ loadC c x T d) : InGateSet i :=
  inGateSet_of_mem_array (fun _ _ hj => inGateSet_of_mem_toffC hj) hi

lemma inGateSet_of_mem_setC {R : Fin n → Fin M} {d : Fin n → Fin 2} {i : Instr Gate M}
    (hi : i ∈ setC R d) : InGateSet i :=
  inGateSet_of_mem_array (fun _ _ hj => inGateSet_of_mem_xC hj) hi

lemma inGateSet_of_mem_ctrlMultOn {w : Work M n} {N : Qubits n} {c : Fin M} {X : Fin n → Fin M}
    {Y : Fin (n + 1) → Fin M} {A : ℕ} {i : Instr Gate M} (hi : i ∈ ctrlMultOn w N c X Y A) :
    InGateSet i := by
  rcases List.mem_append.1 hi with hi | hi
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hi
    simp only [List.mem_append] at hj
    rcases hj with (hj | hj) | hj
    · exact inGateSet_of_mem_loadC hj
    · exact inGateSet_of_mem_modAdderOn hj
    · exact inGateSet_of_mem_loadC hj
  · simp only [copyC, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact inGateSet_of_mem_xC hi
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hi
      exact inGateSet_of_mem_toffC hj
    · exact inGateSet_of_mem_xC hi

lemma inGateSet_of_mem_stageOn {w : Work M n} {N : Qubits n} {c : Fin M} {P : Fin n → Fin M}
    {Q : Fin (n + 1) → Fin M} {A B : ℕ} {i : Instr Gate M} (hi : i ∈ stageOn w N c P Q A B) :
    InGateSet i := by
  simp only [stageOn, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact inGateSet_of_mem_ctrlMultOn hi
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hi
    simp only [List.mem_append] at hj
    rcases hj with (hj | hj) | hj <;> exact inGateSet_of_mem_cnotC hj
  · exact inGateSet_of_mem_reversed (fun _ hj => inGateSet_of_mem_ctrlMultOn hj) hi

lemma inGateSet_of_mem_expOn {w : Work M n} {N : Qubits n} {X : Fin m → Fin M} {P : Fin n → Fin M}
    {Q : Fin (n + 1) → Fin M} {a b : ℕ} {i : Instr Gate M} (hi : i ∈ expOn w N X P Q a b) :
    InGateSet i := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hi
  exact inGateSet_of_mem_stageOn hj

end

end QCertBench.MODEXP
