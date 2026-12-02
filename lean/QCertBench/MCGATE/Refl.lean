import QCertBench.MCGATE.Multi

/-!
# MCGATE: reflections (proof of claim (3))

* `exp_pi_proj`: `e^{iπ|0⟩⟨0|} = 1 − 2|0⟩⟨0|` (`|0⟩⟨0|` is diagonal; Mathlib's `Matrix.exp_diagonal`).
* `mcGate_fib`: `mcGate` on any wire lists with distinct wires is a `fib` whose condition, with the
  work bits `0`, is "all controls are `1`" (EXACTUNIV's `andQ_spec`).
* `act_reflNet`: on a basis state with the work bits `0`, `reflNet` multiplies by `−1` exactly when
  the controls are `1` and the reflected wires are `0` (the `X` gates are a basis permutation, and a
  `fib` of diagonal matrices acts diagonally, `act_fib_ket_diag`).
* `act_mctrlOn_ket`, `act_refl0_ket`: the target operators on basis states; `cleanImpl_of_ket`
  turns the basis-state identities into clean implementations.
-/

namespace QCertBench.MCGATE

open Matrix QCertBench.CIRCUIT QCertBench.EXACTUNIV
open scoped Kronecker

noncomputable section

variable {N : ℕ}

/-! ## `e^{iπP}` -/

/-- **`e^{iπ|0^m⟩⟨0^m|} = 1 − 2|0^m⟩⟨0^m|`.** -/
lemma exp_pi_proj (m : ℕ) :
    NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • proj (0 : Qubits m)) = AA.refl0 m := by
  have hd : ((Real.pi : ℂ) * Complex.I) • proj (0 : Qubits m) =
      diagonal fun z => if z = 0 then (Real.pi : ℂ) * Complex.I else 0 := by
    ext x y
    simp only [Matrix.smul_apply, proj, Matrix.single_apply, diagonal_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x = 0 <;> simp [hx, eq_comm]
    · simp [hxy]
      intro h1 h2
      exact absurd (h1.symm.trans h2) hxy
  rw [hd, Matrix.exp_diagonal, Pi.exp_def]
  ext x y
  simp only [diagonal_apply, AA.refl0, Matrix.sub_apply, one_apply, Matrix.smul_apply, proj,
    Matrix.single_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = 0
    · simp only [hx, ite_true, and_self, ← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I]
      norm_num
    · simp only [hx, ite_true, ite_false, NormedSpace.exp_zero, eq_comm, and_self]
      ring
  · simp only [hxy, ite_false]
    have : ¬(0 = x ∧ 0 = y) := fun h => hxy (h.1.symm.trans h.2)
    simp [this]

/-! ## Diagonal actions -/

/-- A `fib` of diagonal `2 × 2` matrices acts diagonally on basis states. -/
lemma act_fib_ket_diag {t : Fin N} {H : Qubits N → Matrix (Fin 2) (Fin 2) ℂ}
    (hH : ∀ y a b, a ≠ b → H y a b = 0) (y : Qubits N) :
    act (fib t H) (ket y) = H (Function.update y t 0) (y t) (y t) • ket y := by
  rw [act_ket]
  ext x
  simp only [fib_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp [AgreeOff]
  · rw [ite_eq_right hxy, mul_zero]
    by_cases hag : AgreeOff t x y
    · have hxt : x t ≠ y t := fun h => hxy (by rw [eq_update_of_agree hag, h]; simp)
      rw [ite_eq_left hag, hH _ _ _ hxt]
    · rw [ite_eq_right hag]

lemma m2_phase_offdiag (φ : ℝ) (a b : Fin 2) (h : a ≠ b) : m2 (Gate.phase φ) a b = 0 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

lemma m2_phase_pi (a : Fin 2) : m2 (Gate.phase Real.pi) a a = if a = 1 then -1 else 1 := by
  fin_cases a
  · rfl
  · show Complex.exp ((Real.pi : ℂ) * Complex.I) = _
    rw [Complex.exp_pi_mul_I]
    rfl


lemma act_sub' {n : ℕ} (U V : Op n) : act (U - V) = act U - act V :=
  map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) U V

/-- `U` controlled on `|b⟩` on a basis state. -/
lemma act_mctrlOn_ket {k m : ℕ} (b : Qubits k) (U : Op m) (p : Qubits k) (r : Qubits m) :
    act (mctrlOn b U) (ket (Fin.append p r)) =
      if p = b then tensor (ket p) (act U (ket r)) else ket (Fin.append p r) := by
  have hsplit : mctrlOn b U =
      reindex (Fin.appendEquiv k m) (Fin.appendEquiv k m) ((1 - proj b) ⊗ₖ (1 : Op m)) +
        reindex (Fin.appendEquiv k m) (Fin.appendEquiv k m) (proj b ⊗ₖ U) := by
    ext i j
    rfl
  rw [hsplit, act_add, _root_.add_apply, ← tensor_ket, act_reindex_kronecker,
    act_reindex_kronecker, act_sub', act_one, _root_.sub_apply, one_apply_eq_self, act_one,
    one_apply_eq_self, act_proj_ket]
  split_ifs with h
  · rw [sub_self, tensor_zero_left, zero_add]
  · rw [sub_zero, tensor_zero_left, add_zero]

/-- `1 − 2|0⟩⟨0|` on a basis state. -/
lemma act_refl0_ket {m : ℕ} (r : Qubits m) :
    act (AA.refl0 m) (ket r) = (if r = 0 then -1 else 1 : ℂ) • ket r := by
  rw [AA.refl0, act_sub', act_smul, act_one, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    act_proj_ket]
  split_ifs with h
  · module
  · rw [smul_zero, sub_zero, one_smul]

/-! ## Clean implementations from basis states -/

lemma cleanImpl_of_ket {G : ℕ → Type} (I : ∀ k, G k → Op k) {m w : ℕ} (C : Circuit G (m + w))
    (U : Op m)
    (h : ∀ x : Qubits m,
      act (Circuit.eval I C) (ket (Fin.append x 0)) = tensor (act U (ket x)) (ket 0)) :
    CleanImpl I C U := by
  rw [cleanImpl_iff_J]
  ext z x
  rw [mul_J_apply, J_mul_apply]
  have hz := congrArg (fun φ : State (m + w) => φ z) (h x)
  simp only [act_ket, tensor_apply, ket_apply] at hz
  rw [hz]
  by_cases hw : ∀ j, z (Fin.natAdd m j) = 0
  · rw [ite_eq_left (show (fun j => z (Fin.natAdd m j)) = 0 from funext hw), ite_eq_left hw,
      mul_one]
    rfl
  · rw [ite_eq_right (show ¬((fun j => z (Fin.natAdd m j)) = 0) from fun h => hw (congrFun h)),
      ite_eq_right hw, mul_zero]

/-! ## `mcGate` on any wires -/

/-- **`mcGate` is a `fib`**: with the work bits `0`, its condition is "all controls are `1`". -/
lemma mcGate_fib (t : Fin N) (g : Gate 1) (L ws : List (Fin N)) (hL : L.Nodup) (hws : ws.Nodup)
    (hLw : ∀ c ∈ L, c ∉ ws) (htL : t ∉ L) (htw : t ∉ ws)
    (hlen : L.length = ws.length + 1 ∨ L = []) :
    ∃ P : Qubits N → Bool,
      MBU.gateOp (mcGate t g L ws) = fib t (fun y => if P y then m2 g else 1) ∧
      ∀ y : Qubits N, (∀ w ∈ ws, y w = 0) → (P y = true ↔ ∀ c ∈ L, y c = 1) := by
  cases L with
  | nil =>
    refine ⟨fun _ => true, ?_, fun y _ => by simp⟩
    rw [mcGate, gateOp_oneC_fib]
    simp
  | cons c cs =>
    have hl : cs.length = ws.length := by
      rcases hlen with h | h
      · simpa using h
      · exact absurd h (List.cons_ne_nil _ _)
    have hg : Good t c cs ws := by
      refine ⟨(List.nodup_cons.1 hL).1, hLw c List.mem_cons_self,
        fun h => htL (h ▸ List.mem_cons_self), fun h => htL (List.mem_cons_of_mem _ h), htw,
        (List.nodup_cons.1 hL).2, hws, fun c' hc' => hLw c' (List.mem_cons_of_mem _ hc')⟩
    refine ⟨andQ c cs ws, gateOp_mcNet t g cs ws c hl hg, fun y hy => ?_⟩
    rw [andQ_spec t cs ws c y hl hg hy, List.forall_mem_cons]

lemma size_mcGate (t : Fin N) (g : Gate 1) (L ws : List (Fin N)) (hL : L.Nodup) (hws : ws.Nodup)
    (hLw : ∀ c ∈ L, c ∉ ws) (htL : t ∉ L) (htw : t ∉ ws)
    (hlen : L.length = ws.length + 1 ∨ L = []) :
    Circuit.size (mcGate t g L ws) = 32 * (L.length - 1) + 1 := by
  cases L with
  | nil => rfl
  | cons c cs =>
    have hl : cs.length = ws.length := by
      rcases hlen with h | h
      · simpa using h
      · exact absurd h (List.cons_ne_nil _ _)
    have hg : Good t c cs ws := by
      refine ⟨(List.nodup_cons.1 hL).1, hLw c List.mem_cons_self,
        fun h => htL (h ▸ List.mem_cons_self), fun h => htL (List.mem_cons_of_mem _ h), htw,
        (List.nodup_cons.1 hL).2, hws, fun c' hc' => hLw c' (List.mem_cons_of_mem _ hc')⟩
    rw [mcGate, size_mcNet t g cs ws c hl hg, List.length_cons, Nat.add_sub_cancel]

/-! ## `reflNet` on basis states -/

/-- The hypotheses on the wires of `reflNet`. -/
structure ReflWires (cs rs : List (Fin N)) (t : Fin N) (ws : List (Fin N)) : Prop where
  nodup : (cs ++ rs).Nodup
  nodup_ws : ws.Nodup
  disj : ∀ c ∈ cs ++ rs, c ∉ ws
  t_ctrl : t ∉ cs ++ rs
  t_work : t ∉ ws
  len : (cs ++ rs).length = ws.length + 1 ∨ cs ++ rs = []

/-- **The reflection network on a basis state with the work bits `0`.** -/
lemma act_reflNet {cs rs : List (Fin N)} {t : Fin N} {ws : List (Fin N)}
    (hW : ReflWires cs rs t ws) (y : Qubits N) (hy : ∀ w ∈ ws, y w = 0) :
    act (MBU.gateOp (reflNet cs rs t ws)) (ket y) =
      (if (∀ c ∈ cs, y c = 1) ∧ (∀ r ∈ rs, y r = 0) ∧ y t = 0 then -1 else 1 : ℂ) • ket y := by
  obtain ⟨P, hop, hP⟩ := mcGate_fib t (Gate.phase Real.pi) (cs ++ rs) ws hW.nodup hW.nodup_ws
    hW.disj hW.t_ctrl hW.t_work hW.len
  have hrs : rs.Nodup := (List.nodup_append.1 hW.nodup).2.1
  have hcr : ∀ c ∈ cs, c ∉ rs := fun c hc hr =>
    (List.nodup_append.1 hW.nodup).2.2 c hc c hr rfl
  have htr : t ∉ rs := fun h => hW.t_ctrl (List.mem_append_right _ h)
  have htc : t ∉ cs := fun h => hW.t_ctrl (List.mem_append_left _ h)
  have hz : (rs ++ [t]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hrs, List.nodup_singleton t, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact fun h => htr (h ▸ ha)
  have hmem : ∀ p, p ∈ rs ++ [t] ↔ p ∈ rs ∨ p = t := fun p => by simp
  have hσ : ∀ p, flipList (rs ++ [t]) y p = if p ∈ rs ∨ p = t then y p + 1 else y p := fun p => by
    rw [flipList_apply _ _ _ hz]
    simp only [hmem]
  -- the operator
  have hrefl : MBU.gateOp (reflNet cs rs t ws) =
      perm (flipList (rs ++ [t])) * fib t (fun y => if P y then m2 (Gate.phase Real.pi) else 1) *
        perm (flipList (rs ++ [t])) := by
    rw [reflNet, MBU.gateOp, Circuit.eval_append, Circuit.eval_append, ← MBU.gateOp, ← MBU.gateOp,
      hop, gateOp_xOn, Matrix.mul_assoc]
  have hdiag : ∀ (z : Qubits N) (a b : Fin 2), a ≠ b →
      (if P z then m2 (Gate.phase Real.pi) else 1) a b = 0 := by
    intro z a b hab
    split_ifs
    · exact m2_phase_offdiag _ a b hab
    · exact one_apply_ne hab
  rw [hrefl, AA.act_mul_apply, AA.act_mul_apply, act_perm_ket, act_fib_ket_diag hdiag, map_smul,
    act_perm_ket, flipList_invol hz]
  congr 1
  -- the scalar
  have hzw : ∀ w ∈ ws, Function.update (flipList (rs ++ [t]) y) t 0 w = 0 := by
    intro w hw
    have hwt : w ≠ t := fun h => hW.t_work (h ▸ hw)
    have hwr : w ∉ rs := fun h => hW.disj w (List.mem_append_right _ h) hw
    rw [Function.update_of_ne hwt, hσ, ite_eq_right (by tauto), hy w hw]
  have hPz := hP _ hzw
  have hcond : (∀ c ∈ cs ++ rs, Function.update (flipList (rs ++ [t]) y) t 0 c = 1) ↔
      (∀ c ∈ cs, y c = 1) ∧ ∀ r ∈ rs, y r = 0 := by
    rw [List.forall_mem_append]
    refine and_congr (forall₂_congr fun c hc => ?_) (forall₂_congr fun r hr => ?_)
    · have hct : c ≠ t := fun h => htc (h ▸ hc)
      rw [Function.update_of_ne hct, hσ, ite_eq_right (by have := hcr c hc; tauto)]
    · have hrt : r ≠ t := fun h => htr (h ▸ hr)
      rw [Function.update_of_ne hrt, hσ, ite_eq_left (Or.inl hr)]
      generalize y r = q
      fin_cases q <;> decide
  have hσt : flipList (rs ++ [t]) y t = y t + 1 := by rw [hσ, ite_eq_left (Or.inr rfl)]
  rw [hσt]
  by_cases hc : (∀ c ∈ cs, y c = 1) ∧ ∀ r ∈ rs, y r = 0
  · rw [ite_eq_left (hPz.2 (hcond.2 hc)), m2_phase_pi]
    rcases QROM.bit_cases (y t) with h | h
    · rw [h, ite_eq_left (show (0 : Fin 2) + 1 = 1 by decide), ite_eq_left ⟨hc.1, hc.2, rfl⟩]
    · rw [h, ite_eq_right (show ¬((1 : Fin 2) + 1 = 1) by decide),
        ite_eq_right (fun h' => absurd h'.2.2 (by decide))]
  · have hn : ¬ P (Function.update (flipList (rs ++ [t]) y) t 0) = true :=
      fun h => hc (hcond.1 (hPz.1 h))
    rw [ite_eq_right hn, one_apply_eq, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]

lemma size_reflNet {cs rs : List (Fin N)} {t : Fin N} {ws : List (Fin N)}
    (hW : ReflWires cs rs t ws) :
    Circuit.size (reflNet cs rs t ws) =
      2 * (rs.length + 1) + (32 * ((cs ++ rs).length - 1) + 1) := by
  rw [reflNet, size_append, size_append, size_xOn,
    size_mcGate t _ _ ws hW.nodup hW.nodup_ws hW.disj hW.t_ctrl hW.t_work hW.len]
  simp only [List.length_append, List.length_singleton]
  ring

lemma twoQubit_reflNet (cs rs : List (Fin N)) (t : Fin N) (ws : List (Fin N)) :
    TwoQubit (reflNet cs rs t ws) :=
  twoQubit_append.2 ⟨twoQubit_append.2 ⟨twoQubit_xOn _, twoQubit_mcGate _ _ _ _⟩, twoQubit_xOn _⟩

/-! ## The layouts -/

lemma append_val {a b : ℕ} (x : Qubits a) (y : Qubits b) (v : ℕ) (h : v < a + b) (hv : v < a) :
    Fin.append x y ⟨v, h⟩ = x ⟨v, hv⟩ := by
  rw [show (⟨v, h⟩ : Fin (a + b)) = Fin.castAdd b ⟨v, hv⟩ from Fin.ext rfl, Fin.append_left]

lemma append_val_ge {a b : ℕ} (x : Qubits a) (y : Qubits b) (v : ℕ) (h : v < a + b) (hv : a ≤ v) :
    Fin.append x y ⟨v, h⟩ = y ⟨v - a, by omega⟩ := by
  rw [show (⟨v, h⟩ : Fin (a + b)) = Fin.natAdd a ⟨v - a, by omega⟩ from Fin.ext (by simp; omega),
    Fin.append_right]

lemma reflWires_reflCirc (k m : ℕ) :
    ReflWires (N := (k + (m + 1)) + (k + (m + 1) - 2))
      ((List.finRange k).map fun i : Fin k => ⟨i, by have := i.isLt; omega⟩)
      ((List.finRange m).map fun j : Fin m => ⟨k + j, by have := j.isLt; omega⟩) ⟨k + m, by omega⟩
      ((List.finRange (k + (m + 1) - 2)).map fun j : Fin (k + (m + 1) - 2) =>
        ⟨k + (m + 1) + j, by have := j.isLt; omega⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨(List.nodup_finRange k).map fun i j h => Fin.ext (by simpa using congrArg Fin.val h),
      (List.nodup_finRange m).map fun i j h => Fin.ext (by simpa using congrArg Fin.val h), ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i j h
    have := congrArg Fin.val h
    simp at this
    omega
  · exact (List.nodup_finRange _).map fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
    rintro c (⟨i, rfl⟩ | ⟨i, rfl⟩) ⟨j, h⟩ <;> have := congrArg Fin.val h <;> simp at this <;> omega
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, not_or, not_exists]
    refine ⟨fun i h => ?_, fun i h => ?_⟩ <;> have := congrArg Fin.val h <;> simp at this <;> omega
  · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro j h
    have := congrArg Fin.val h
    simp at this
    omega
  · rcases Nat.eq_zero_or_pos (k + m) with h | h
    · right
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
      rfl
    · left
      simp only [List.length_append, List.length_map, List.length_finRange]
      omega

lemma reflWires_reflZeroCirc (m : ℕ) :
    ReflWires (N := (m + 1) + (m + 1 - 2)) []
      ((List.finRange m).map fun j : Fin m => ⟨j, by have := j.isLt; omega⟩) ⟨m, by omega⟩
      ((List.finRange (m + 1 - 2)).map fun j : Fin (m + 1 - 2) =>
        ⟨m + 1 + j, by have := j.isLt; omega⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nil_append]
    exact (List.nodup_finRange m).map fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
  · exact (List.nodup_finRange _).map fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
  · simp only [List.nil_append, List.mem_map, List.mem_finRange, true_and]
    rintro c ⟨i, rfl⟩ ⟨j, h⟩
    have := congrArg Fin.val h
    simp at this
    omega
  · simp only [List.nil_append, List.mem_map, List.mem_finRange, true_and, not_exists]
    intro i h
    have := congrArg Fin.val h
    simp at this
    omega
  · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro j h
    have := congrArg Fin.val h
    simp at this
    omega
  · rcases Nat.eq_zero_or_pos m with h | h
    · right
      subst h
      rfl
    · left
      simp only [List.nil_append, List.length_map, List.length_finRange]
      omega


/-! ## Claim (3) -/

lemma tensor_smul_ket {m w : ℕ} (c : ℂ) (x : Qubits m) :
    tensor (c • ket x) (ket (0 : Qubits w)) = c • ket (Fin.append x 0) := by
  rw [tensor_smul_left, tensor_ket]

lemma reflCirc_succ_clean (k m : ℕ) :
    CleanImpl gateI (reflCirc k (m + 1)) (mctrl k (AA.refl0 (m + 1))) := by
  refine cleanImpl_of_ket gateI _ _ fun x => ?_
  obtain ⟨p, r, rfl⟩ : ∃ (p : Qubits k) (r : Qubits (m + 1)), x = Fin.append p r :=
    ⟨_, _, (append_data_work x).symm⟩
  have hy1 : ∀ i : Fin k, Fin.append (Fin.append p r) (0 : Qubits (k + (m + 1) - 2))
      ⟨i, by have := i.isLt; omega⟩ = p i := fun i => by
    rw [append_val _ _ _ _ (by omega), append_val _ _ _ _ i.isLt]
  have hy2 : ∀ j : Fin m, Fin.append (Fin.append p r) (0 : Qubits (k + (m + 1) - 2))
      ⟨k + j, by have := j.isLt; omega⟩ = r (Fin.castSucc j) := fun j => by
    rw [append_val _ _ _ _ (by have := j.isLt; omega), append_val_ge _ _ _ _ (by omega)]
    congr 1
    exact Fin.ext (by simp)
  have hy3 : Fin.append (Fin.append p r) (0 : Qubits (k + (m + 1) - 2))
      ⟨k + m, by omega⟩ = r (Fin.last m) := by
    rw [append_val _ _ _ _ (by omega), append_val_ge _ _ _ _ (by omega)]
    congr 1
    exact Fin.ext (by simp)
  have hyw : ∀ w ∈ (List.finRange (k + (m + 1) - 2)).map fun j : Fin (k + (m + 1) - 2) =>
      (⟨k + (m + 1) + j, by have := j.isLt; omega⟩ : Fin ((k + (m + 1)) + (k + (m + 1) - 2))),
      Fin.append (Fin.append p r) (0 : Qubits (k + (m + 1) - 2)) w = 0 := by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro j
    rw [append_val_ge _ _ _ _ (by omega)]
    rfl
  show act (MBU.gateOp (reflCirc k (m + 1))) _ = _
  rw [reflCirc, act_reflNet (reflWires_reflCirc k m) _ hyw, mctrl, act_mctrlOn_ket]
  have hL : ((∀ c ∈ (List.finRange k).map fun i : Fin k =>
        (⟨i, by have := i.isLt; omega⟩ : Fin ((k + (m + 1)) + (k + (m + 1) - 2))),
        Fin.append (Fin.append p r) (0 : Qubits (k + (m + 1) - 2)) c = 1) ∧
      (∀ c ∈ (List.finRange m).map fun j : Fin m =>
        (⟨k + j, by have := j.isLt; omega⟩ : Fin ((k + (m + 1)) + (k + (m + 1) - 2))),
        Fin.append (Fin.append p r) (0 : Qubits (k + (m + 1) - 2)) c = 0) ∧
      Fin.append (Fin.append p r) (0 : Qubits (k + (m + 1) - 2)) ⟨k + m, by omega⟩ = 0) ↔
      (p = fun _ => 1) ∧ r = 0 := by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, hy1, hy2, hy3, funext_iff, Pi.zero_apply]
    rw [Fin.forall_fin_succ' (P := fun j => r j = 0)]
  by_cases hp : p = fun _ => 1
  · rw [ite_eq_left hp, act_refl0_ket, tensor_smul_right, tensor_ket, tensor_smul_ket]
    congr 1
    by_cases hr : r = 0
    · rw [ite_eq_left hr, ite_eq_left (hL.2 ⟨hp, hr⟩)]
    · rw [ite_eq_right hr, ite_eq_right (fun h => hr (hL.1 h).2)]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hL.1 h).1), one_smul, tensor_ket]

lemma reflZeroCirc_succ_clean (m : ℕ) :
    CleanImpl gateI (reflZeroCirc (m + 1)) (AA.refl0 (m + 1)) := by
  refine cleanImpl_of_ket gateI _ _ fun x => ?_
  have hy2 : ∀ j : Fin m, Fin.append x (0 : Qubits (m + 1 - 2))
      ⟨j, by have := j.isLt; omega⟩ = x (Fin.castSucc j) := fun j => by
    rw [append_val _ _ _ _ (by have := j.isLt; omega)]
    rfl
  have hy3 : Fin.append x (0 : Qubits (m + 1 - 2)) ⟨m, by omega⟩ = x (Fin.last m) := by
    rw [append_val _ _ _ _ (by omega)]
    rfl
  have hyw : ∀ w ∈ (List.finRange (m + 1 - 2)).map fun j : Fin (m + 1 - 2) =>
      (⟨m + 1 + j, by have := j.isLt; omega⟩ : Fin ((m + 1) + (m + 1 - 2))),
      Fin.append x (0 : Qubits (m + 1 - 2)) w = 0 := by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro j
    rw [append_val_ge _ _ _ _ (by omega)]
    rfl
  show act (MBU.gateOp (reflZeroCirc (m + 1))) _ = _
  rw [reflZeroCirc, act_reflNet (reflWires_reflZeroCirc m) _ hyw, act_refl0_ket, tensor_smul_ket]
  congr 1
  have hL : ((∀ c ∈ ([] : List (Fin ((m + 1) + (m + 1 - 2)))),
        Fin.append x (0 : Qubits (m + 1 - 2)) c = 1) ∧
      (∀ c ∈ (List.finRange m).map fun j : Fin m =>
        (⟨j, by have := j.isLt; omega⟩ : Fin ((m + 1) + (m + 1 - 2))),
        Fin.append x (0 : Qubits (m + 1 - 2)) c = 0) ∧
      Fin.append x (0 : Qubits (m + 1 - 2)) ⟨m, by omega⟩ = 0) ↔ x = 0 := by
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and,
      List.mem_map, List.mem_finRange, forall_exists_index, forall_apply_eq_imp_iff, hy2, hy3,
      funext_iff, Pi.zero_apply]
    rw [Fin.forall_fin_succ' (P := fun j => x j = 0)]
  by_cases hx : x = 0
  · rw [ite_eq_left hx, ite_eq_left (hL.2 hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hL.1 h))]

lemma size_reflCirc_succ (k m : ℕ) :
    Circuit.size (reflCirc k (m + 1)) ≤ 32 * (k + (m + 1)) + 2 * (m + 1) := by
  rw [reflCirc, size_reflNet (reflWires_reflCirc k m)]
  simp only [List.length_append, List.length_map, List.length_finRange]
  omega

lemma size_reflZeroCirc_succ (m : ℕ) :
    Circuit.size (reflZeroCirc (m + 1)) ≤ 32 * (m + 1) + 2 * (m + 1) := by
  rw [reflZeroCirc, size_reflNet (reflWires_reflZeroCirc m)]
  simp only [List.nil_append, List.length_map, List.length_finRange]
  omega

/-- **Claim (3)**: reflections. -/
theorem reflection_claim : Reflection := by
  refine ⟨exp_pi_proj, fun k m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ⟨reflCirc_succ_clean k m, size_reflCirc_succ k m, twoQubit_reflNet _ _ _ _⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ⟨reflZeroCirc_succ_clean m, size_reflZeroCirc_succ m, twoQubit_reflNet _ _ _ _⟩

end

end QCertBench.MCGATE
