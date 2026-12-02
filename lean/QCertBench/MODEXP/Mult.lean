import QCertBench.MODEXP.Basic

/-!
# MODEXP: the controlled multiplier modulo `N` (VBE §III C, Fig. 5)

VBE's argument on any distinct wires, for `N > 0` (`act_ctrlMultOn`). With the workspace at rest
and the output register `Y` at `0`:
1. at stage `i`, the temporary register is loaded with `2^i A mod N` if `c = x_i = 1` and with `0`
   otherwise, which is below `N`; since `Y` holds a value below `N`, the precondition of the adder
   modulo `N` (issue ARITH-2) holds; the adder adds it into `Y`, and the load is undone;
2. after all stages `Y` holds `A x mod N` if `c = 1` and `0` if `c = 0`;
3. the conditional copy writes `x` into `Y` when `c = 0`.
-/

namespace QCertBench.MODEXP

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS

noncomputable section

variable {M n : ℕ}

/-- The wires of a controlled multiplier are distinct. -/
structure MultDistinct (w : Work M n) (c : Fin M) (X : Fin n → Fin M) (Y : Fin (n + 1) → Fin M) :
    Prop where
  mod : ModDistinct w.T Y w.W w.t w.c
  injX : Function.Injective X
  cX : ∀ i, c ≠ X i
  cY : ∀ i, c ≠ Y i
  cT : ∀ i, c ≠ w.T i
  cW : ∀ i, c ≠ w.W i
  ct : c ≠ w.t
  cc : ∀ i, c ≠ w.c i
  XY : ∀ i j, X i ≠ Y j
  XT : ∀ i j, X i ≠ w.T j
  XW : ∀ i j, X i ≠ w.W j
  Xt : ∀ i, X i ≠ w.t
  Xc : ∀ i j, X i ≠ w.c j

/-- The workspace at rest: `T` at `0`, `W` holding `N`, `t` and the carries at `0`. -/
structure AtRest (w : Work M n) (N : Qubits n) (y : Qubits M) : Prop where
  T : ∀ j, y (w.T j) = 0
  W : ∀ j, y (w.W j) = lsb N j
  t : y w.t = 0
  c : ∀ j, y (w.c j) = 0

/-- A label that agrees off the register `Y` with one at rest is at rest. -/
lemma AtRest.of_agree {w : Work M n} {N : Qubits n} {y y' : Qubits M} {Y : Fin (n + 1) → Fin M}
    (hd : ModDistinct w.T Y w.W w.t w.c) (hr : AtRest w N y)
    (h : ∀ v, (∀ j, Y j ≠ v) → y' v = y v) : AtRest w N y' :=
  ⟨fun j => (h _ fun i => (hd.dA.ab j i).symm).trans (hr.T j),
    fun j => (h _ fun i => (hd.dW.ab j i).symm).trans (hr.W j),
    (h _ hd.bt).trans hr.t,
    fun j => (h _ fun i => hd.dA.bc i j).trans (hr.c j)⟩

/-- **One stage of Fig. 5**: load `v < N` under the controls `c`, `x_i`, add modulo `N`, unload. -/
lemma act_digit {w : Work M n} {c : Fin M} {X : Fin n → Fin M} {Y : Fin (n + 1) → Fin M}
    (h : MultDistinct w c X Y) (N : Qubits n) (i : Fin n) {v : ℕ} (hv : v < toNat N)
    (y : Qubits M) (hr : AtRest w N y) (hy : regVal (y ∘ Y) < toNat N) :
    ∃ y' : Qubits M,
      act (Circuit.eval (fun _ s => s.mat)
          (loadC c (X i) w.T (digits n v) ++ modAdderOn w.T Y w.W w.t w.c (lsb N) ++
            loadC c (X i) w.T (digits n v))) (ket y) = ket y' ∧
        (∀ u, (∀ j, Y j ≠ u) → y' u = y u) ∧
        regVal (y' ∘ Y) =
          (((y c * y (X i) : Fin 2) : ℕ) * v + regVal (y ∘ Y)) % toNat N := by
  have hd := h.mod
  have hT := hd.dA.injA
  have hvP : v < 2 ^ n := hv.trans (toNat_lt N)
  have hκ : (y c * y (X i) : Fin 2) * 1 = y c * y (X i) := mul_one _
  -- load
  obtain ⟨y1, e1, o1, v1⟩ := act_loadC hT (h.cX i) h.cT (h.XT i) (digits n v) y
  have hY1 : y1 ∘ Y = y ∘ Y := funext fun j => o1 _ fun i' => hd.dA.ab i' j
  have hc1 : y1 c = y c := o1 _ fun j => (h.cT j).symm
  have hx1 : y1 (X i) = y (X i) := o1 _ fun j => (h.XT i j).symm
  have hT1 : (y1 ∘ w.T) = fun j => (y c * y (X i)) * digits n v j := by
    funext j
    rw [Function.comp_apply, v1, hr.T, zero_add]
  have hv1 : regVal (y1 ∘ w.T) = ((y c * y (X i) : Fin 2) : ℕ) * v := by
    rw [hT1, regVal_scaled, regVal_digits hvP]
  have hlt : ((y c * y (X i) : Fin 2) : ℕ) * v < toNat N := by
    rcases fin2_cases (y c * y (X i)) with h1 | h0
    · simpa [h1] using hv
    · have : 0 < toNat N := by omega
      simpa [h0] using this
  -- add modulo `N`
  obtain ⟨y2, e2, o2, v2⟩ := act_modAdderOn hd (lsb N) y1
    (fun j => (o1 _ fun i' => hd.dA.ac i' j).trans (hr.c j))
    ((o1 _ fun i' => hd.at' i').trans hr.t)
    (fun j => (o1 _ fun i' => hd.aw i' j).trans (hr.W j))
    (by rw [hv1, toNat_eq_lsb]; exact hlt)
    (by rw [hY1, toNat_eq_lsb]; exact hy)
  have hc2 : y2 c = y c := (o2 _ fun j => (h.cY j).symm).trans hc1
  have hx2 : y2 (X i) = y (X i) := (o2 _ fun j => (h.XY i j).symm).trans hx1
  -- unload
  obtain ⟨y3, e3, o3, v3⟩ := act_loadC hT (h.cX i) h.cT (h.XT i) (digits n v) y2
  have hT2 : ∀ j, y2 (w.T j) = (y c * y (X i)) * digits n v j := fun j => by
    rw [o2 _ fun i' => (hd.dA.ab j i').symm]
    exact congrFun hT1 j
  have hT3 : ∀ j, y3 (w.T j) = 0 := fun j => by
    rw [v3, hT2, hc2, hx2]
    exact add_self_fin2 _
  refine ⟨y3, ?_, fun u hu => ?_, ?_⟩
  · rw [act_append_ket, act_append_ket, e1, e2, e3]
  · by_cases hT' : ∃ j, w.T j = u
    · obtain ⟨j, rfl⟩ := hT'
      rw [hT3, hr.T]
    · have hu' : ∀ j, w.T j ≠ u := fun j hj => hT' ⟨j, hj⟩
      rw [o3 u hu', o2 u hu, o1 u hu']
  · have hY3 : y3 ∘ Y = y2 ∘ Y := funext fun j => o3 _ fun i' => hd.dA.ab i' j
    rw [hY3, v2, hv1, hY1, toNat_eq_lsb]

/-- `((b + κ (u mod N)) mod N + S) mod N = (b + κ u + S) mod N`: the loaded value may be reduced. -/
lemma arith_step (b κ u S N : ℕ) :
    ((κ * (u % N) + b) % N + S) % N = (b + (κ * u + S)) % N := by
  have h1 : κ * (u % N) ≡ κ * u [MOD N] := (Nat.mod_modEq u N).mul_left κ
  have h2 : (κ * (u % N) + b) % N + S ≡ (κ * (u % N) + b) + S [MOD N] :=
    (Nat.mod_modEq _ N).add_right S
  have h3 : κ * (u % N) + b + S ≡ κ * u + b + S [MOD N] := (h1.add_right b).add_right S
  have h4 : κ * u + b + S = b + (κ * u + S) := by ring
  rw [← h4]
  exact h2.trans h3

/-- The stages of Fig. 5 over a list of digits. -/
lemma act_digits_list {w : Work M n} {c : Fin M} {X : Fin n → Fin M} {Y : Fin (n + 1) → Fin M}
    (h : MultDistinct w c X Y) (N : Qubits n) (hN : 0 < toNat N) (A : ℕ) :
    ∀ (l : List (Fin n)) (y : Qubits M), AtRest w N y → regVal (y ∘ Y) < toNat N →
      ∃ y' : Qubits M,
        act (Circuit.eval (fun _ s => s.mat) (l.flatMap fun i =>
            loadC c (X i) w.T (digits n (2 ^ (i : ℕ) * A % toNat N)) ++
              modAdderOn w.T Y w.W w.t w.c (lsb N) ++
              loadC c (X i) w.T (digits n (2 ^ (i : ℕ) * A % toNat N)))) (ket y) = ket y' ∧
          (∀ u, (∀ j, Y j ≠ u) → y' u = y u) ∧
          regVal (y' ∘ Y) = (regVal (y ∘ Y) +
            (l.map fun i => ((y c * y (X i) : Fin 2) : ℕ) * (2 ^ (i : ℕ) * A)).sum) % toNat N
  | [], y, _, hy => by
    refine ⟨y, ?_, fun _ _ => rfl, ?_⟩
    · rw [List.flatMap_nil, Circuit.eval_nil, act_one]
      rfl
    · simp [Nat.mod_eq_of_lt hy]
  | i :: l, y, hr, hy => by
    obtain ⟨y1, e1, o1, v1⟩ := act_digit h N i (Nat.mod_lt (2 ^ (i : ℕ) * A) hN) y hr hy
    obtain ⟨y2, e2, o2, v2⟩ := act_digits_list h N hN A l y1 (AtRest.of_agree h.mod hr o1)
      (by rw [v1]; exact Nat.mod_lt _ hN)
    have hc1 : y1 c = y c := o1 _ fun j => (h.cY j).symm
    have hx1 : ∀ i', y1 (X i') = y (X i') := fun i' => o1 _ fun j => (h.XY i' j).symm
    refine ⟨y2, ?_, fun u hu => ?_, ?_⟩
    · rw [List.flatMap_cons, act_append_ket, e1, e2]
    · rw [o2 u hu, o1 u hu]
    · rw [v2, v1, List.map_cons, List.sum_cons]
      simp only [hc1, hx1]
      exact arith_step _ _ _ _ _

/-- The sum over the digits is `A x` when `c = 1` and `0` when `c = 0`. -/
lemma sum_digits (A : ℕ) (κ : Fin 2) (f : Fin n → Fin 2) :
    ((List.finRange n).map fun i => ((κ * f i : Fin 2) : ℕ) * (2 ^ (i : ℕ) * A)).sum =
      (κ : ℕ) * (A * regVal f) := by
  rw [← Fin.sum_univ_def, regVal, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases fin2_cases κ with rfl | rfl
  · simp only [one_mul, Fin.val_one]
    ring
  · simp

/-- **VBE Eq. (11), Fig. 5, on any wires.** With the workspace at rest and `Y` at `0`, for `N > 0`:
`Y` becomes `A x mod N` if `c = 1` and `x` if `c = 0`, and no other wire changes. -/
theorem act_ctrlMultOn {w : Work M n} {c : Fin M} {X : Fin n → Fin M} {Y : Fin (n + 1) → Fin M}
    (h : MultDistinct w c X Y) (N : Qubits n) (hN : 0 < toNat N) (A : ℕ) (y : Qubits M)
    (hr : AtRest w N y) (hY : ∀ j, y (Y j) = 0) :
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (ctrlMultOn w N c X Y A)) (ket y) = ket y' ∧
      (∀ u, (∀ j, Y j ≠ u) → y' u = y u) ∧
      regVal (y' ∘ Y) =
        if y c = 1 then A * regVal (y ∘ X) % toNat N else regVal (y ∘ X) := by
  have hY0 : regVal (y ∘ Y) = 0 := by
    rw [← regVal_zero (m := n + 1)]
    congr 1
    funext j
    exact hY j
  obtain ⟨y1, e1, o1, v1⟩ := act_digits_list h N hN A (List.finRange n) y hr (by rw [hY0]; exact hN)
  rw [hY0, zero_add, sum_digits] at v1
  have hX1 : y1 ∘ X = y ∘ X := funext fun i => o1 _ fun j => (h.XY i j).symm
  obtain ⟨y2, e2, o2, v2⟩ := act_copyC h.mod.dA.injB h.cX h.cY h.XY y1
  have hc1 : y1 c = y c := o1 _ fun j => (h.cY j).symm
  refine ⟨y2, ?_, fun u hu => ?_, ?_⟩
  · rw [ctrlMultOn, act_append_ket, e1, e2]
  · rw [o2 u fun j => hu _, o1 u hu]
  · rcases fin2_cases (y c) with hc | hc
    · rw [ite_eq_left hc]
      have hsame : y2 ∘ Y = y1 ∘ Y := by
        funext j
        induction j using Fin.lastCases with
        | last =>
          exact o2 _ fun j' => h.mod.dA.injB.ne (Fin.castSucc_lt_last j').ne
        | cast j =>
          rw [Function.comp_apply, Function.comp_apply, v2, hc1, hc]
          simp
      rw [hsame, v1, hc]
      simp [Function.comp_def]
    · rw [ite_eq_right (by rw [hc]; decide)]
      have hv0 : regVal (y1 ∘ Y) = 0 := by
        rw [v1, hc]
        simp
      have hzero : ∀ j, y1 (Y j) = 0 := fun j => by
        have : y1 ∘ Y = 0 := regVal_injective (hv0.trans regVal_zero.symm)
        exact congrFun this j
      rw [regVal_castSucc]
      have hlast : y2 (Y (Fin.last n)) = 0 :=
        (o2 _ fun j' => h.mod.dA.injB.ne (Fin.castSucc_lt_last j').ne).trans (hzero _)
      have hlow : (y2 ∘ Y) ∘ Fin.castSucc = y ∘ X := by
        funext j
        simp only [Function.comp_apply]
        rw [v2, hzero, hc1, hc, show y1 (X j) = y (X j) from congrFun hX1 j]
        generalize y (X j) = u
        revert u
        decide
      rw [hlow, Function.comp_apply, hlast]
      simp

end

end QCertBench.MODEXP
