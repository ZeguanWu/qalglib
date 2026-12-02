import QCertBench.EXACTUNIV.Ctrl

/-!
# EXACTUNIV: multiply controlled gates with work qubits (proof)

NC §4.3, Fig. 4.10 ("a small number (`n − 1`) of working qubits, which all start and end in the
state `|0⟩`") and Figs. 4.11–4.12 (conditioning on `0` by `X` gates).

* `mc_circ`: with controls `acc, c₁, …, c_k` and work wires `w₁, …, w_k`, the network
  Toffoli(`c₁, acc → w₁`), …, controlled-`U` (`w_k → t`), …, Toffoli(`c₁, acc → w₁`) is
  `fib t (y ↦ U if andQ y, else I)`, where `andQ` computes the network's last work bit
  (each Toffoli is a basis permutation that does not touch `t`, `perm_fib_perm`).
* `andQ_spec`: when the work bits are `0`, `andQ` is the conjunction of the controls.
* `flip_circ`: `X` gates before and after (Fig. 4.12) read the controls flipped.
* `J`: the isometry `|x⟩ ↦ |x⟩|0…0⟩` onto a register with `a` work wires; `fib_J` transfers a
  `fib` on a data wire whose condition is read with the work bits `0` to the data register.
* `mctl_circ`: the gate `fib t (x ↦ U if x agrees with g off t, else I)` on `n` data wires, by a
  circuit on `n + (n − 2)` wires `C` with `C J = J (…)`: the work qubits are returned to `|0…0⟩`
  jointly with the data.
-/

namespace QCertBench.EXACTUNIV

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {N : ℕ}

/-! ## Toffoli gates as basis permutations -/

/-- The basis map of a Toffoli gate with controls `a, b` and target `w`. -/
def toffMap (a b w : Fin N) (y : Qubits N) : Qubits N :=
  if y a = 1 ∧ y b = 1 then Function.update y w (y w + 1) else y

lemma toffMap_invol {a b w : Fin N} (ha : a ≠ w) (hb : b ≠ w) (y : Qubits N) :
    toffMap a b w (toffMap a b w y) = y := by
  unfold toffMap
  by_cases hy : y a = 1 ∧ y b = 1
  · rw [ite_eq_left hy, ite_eq_left (by rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hy),
      Function.update_idem, Function.update_self, fin2_add_one_add_one, Function.update_eq_self]
  · rw [ite_eq_right hy, ite_eq_right hy]

lemma toffMap_fixes {a b w t : Fin N} (ha : a ≠ t) (hb : b ≠ t) (hw : w ≠ t) :
    Fixes t (toffMap a b w) := by
  intro y c
  unfold toffMap
  rw [Function.update_of_ne ha, Function.update_of_ne hb]
  by_cases hy : y a = 1 ∧ y b = 1
  · rw [ite_eq_left hy, ite_eq_left hy, Function.update_of_ne hw, Function.update_comm hw]
  · rw [ite_eq_right hy, ite_eq_right hy]

lemma toffoli_perm {a b w : Fin N} (hab : a ≠ b) (ha : a ≠ w) (hb : b ≠ w) :
    ∃ C : Circuit UnivGate N, Circuit.eval univMat C = perm (toffMap a b w) := by
  obtain ⟨C, hC⟩ := toffoli_circ hab ha hb
  refine ⟨C, ?_⟩
  rw [hC, fib_X_eq_perm w (fun y => y a = 1 ∧ y b = 1) (fun y c => by
    rw [Function.update_of_ne ha, Function.update_of_ne hb])]
  rfl

/-! ## Fig. 4.10 -/

/-- The last work bit of Fig. 4.10's network: the Toffoli maps applied in order. -/
def andQ : Fin N → List (Fin N) → List (Fin N) → Qubits N → Bool
  | acc, c :: cs, w :: ws, y => andQ w cs ws (toffMap c acc w y)
  | acc, _, _, y => decide (y acc = 1)

/-- The wires of Fig. 4.10 are distinct. -/
def Good (t acc : Fin N) (cs ws : List (Fin N)) : Prop :=
  acc ∉ cs ∧ acc ∉ ws ∧ acc ≠ t ∧ t ∉ cs ∧ t ∉ ws ∧ cs.Nodup ∧ ws.Nodup ∧ ∀ c ∈ cs, c ∉ ws

/-- **NC Fig. 4.10.** -/
theorem mc_circ (t : Fin N) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∀ (cs ws : List (Fin N)) (acc : Fin N), cs.length = ws.length → Good t acc cs ws →
      ∃ C : Circuit UnivGate N,
        Circuit.eval univMat C = fib t (fun y => if andQ acc cs ws y then U else 1) := by
  intro cs
  induction cs with
  | nil =>
    intro ws acc hl hg
    obtain ⟨-, -, hat, -⟩ := hg
    obtain ⟨C, hC⟩ := ctrl_circ hat hU
    refine ⟨C, ?_⟩
    rw [hC]
    cases ws with
    | nil => simp [andQ]
    | cons w ws => simp at hl
  | cons c cs ih =>
    intro ws acc hl hg
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      obtain ⟨hacs, haws, hat, htcs, htws, hcs, hws, hcw⟩ := hg
      have hca : c ≠ acc := fun h => hacs (h ▸ List.mem_cons_self)
      have haw : acc ≠ w := fun h => haws (h ▸ List.mem_cons_self)
      have hcw' : c ≠ w := fun h => hcw c List.mem_cons_self (h ▸ List.mem_cons_self)
      have hct : c ≠ t := fun h => htcs (h ▸ List.mem_cons_self)
      have hwt : w ≠ t := fun h => htws (h ▸ List.mem_cons_self)
      have hg' : Good t w cs ws := by
        refine ⟨fun h => hcw _ (List.mem_cons_of_mem _ h) List.mem_cons_self,
          (List.nodup_cons.1 hws).1, hwt, fun h => htcs (List.mem_cons_of_mem _ h),
          fun h => htws (List.mem_cons_of_mem _ h), (List.nodup_cons.1 hcs).2,
          (List.nodup_cons.1 hws).2, fun c' hc' hw' => hcw c' (List.mem_cons_of_mem _ hc')
            (List.mem_cons_of_mem _ hw')⟩
      obtain ⟨Ci, hCi⟩ := ih ws w (by simpa using hl) hg'
      obtain ⟨T, hT⟩ := toffoli_perm hca hcw' haw
      refine ⟨T ++ Ci ++ T, ?_⟩
      rw [Circuit.eval_append, Circuit.eval_append, hT, hCi, ← Matrix.mul_assoc,
        perm_fib_perm (toffMap_invol hcw' haw) (toffMap_fixes hct hat hwt)]
      rfl

/-- **With the work bits `0`, the network computes the conjunction of its controls.** -/
theorem andQ_spec (t : Fin N) : ∀ (cs ws : List (Fin N)) (acc : Fin N) (y : Qubits N),
    cs.length = ws.length → Good t acc cs ws → (∀ w ∈ ws, y w = 0) →
      (andQ acc cs ws y = true ↔ y acc = 1 ∧ ∀ c ∈ cs, y c = 1) := by
  intro cs
  induction cs with
  | nil =>
    intro ws acc y hl _ _
    cases ws with
    | nil => simp [andQ]
    | cons w ws => simp at hl
  | cons c cs ih =>
    intro ws acc y hl hg hy
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      obtain ⟨hacs, haws, hat, htcs, htws, hcs, hws, hcw⟩ := hg
      have haw : acc ≠ w := fun h => haws (h ▸ List.mem_cons_self)
      have hcw' : c ≠ w := fun h => hcw c List.mem_cons_self (h ▸ List.mem_cons_self)
      have hwt : w ≠ t := fun h => htws (h ▸ List.mem_cons_self)
      have hg' : Good t w cs ws := by
        refine ⟨fun h => hcw _ (List.mem_cons_of_mem _ h) List.mem_cons_self,
          (List.nodup_cons.1 hws).1, hwt, fun h => htcs (List.mem_cons_of_mem _ h),
          fun h => htws (List.mem_cons_of_mem _ h), (List.nodup_cons.1 hcs).2,
          (List.nodup_cons.1 hws).2, fun c' hc' hw' => hcw c' (List.mem_cons_of_mem _ hc')
            (List.mem_cons_of_mem _ hw')⟩
      have hw0 : y w = 0 := hy w List.mem_cons_self
      have hσw : ∀ w' ∈ ws, toffMap c acc w y w' = 0 := by
        intro w' hw'
        have hne : w' ≠ w := fun h => (List.nodup_cons.1 hws).1 (h ▸ hw')
        unfold toffMap
        split_ifs
        · rw [Function.update_of_ne hne]
          exact hy w' (List.mem_cons_of_mem _ hw')
        · exact hy w' (List.mem_cons_of_mem _ hw')
      have hσc : ∀ c' ∈ cs, toffMap c acc w y c' = y c' := by
        intro c' hc'
        have hne : c' ≠ w := fun h => hcw c' (List.mem_cons_of_mem _ hc') (h ▸ List.mem_cons_self)
        unfold toffMap
        split_ifs
        · rw [Function.update_of_ne hne]
        · rfl
      show andQ w cs ws (toffMap c acc w y) = true ↔ _
      rw [ih ws w _ (by simpa using hl) hg' hσw]
      have hσ : toffMap c acc w y w = 1 ↔ y c = 1 ∧ y acc = 1 := by
        unfold toffMap
        split_ifs with h
        · simp [h, hw0]
        · rw [hw0]
          simp only [show (0 : Fin 2) ≠ 1 by decide, false_iff]
          exact h
      rw [hσ]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h2, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact h1
        · rw [← hσc c' hc']
          exact h3 c' hc'
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h2 c List.mem_cons_self, h1⟩, fun c' hc' => ?_⟩
        rw [hσc c' hc']
        exact h2 c' (List.mem_cons_of_mem _ hc')

/-! ## Conditioning on `0` (Figs. 4.11–4.12) -/

/-- Flip wire `j`. -/
def flipMap (j : Fin N) (y : Qubits N) : Qubits N := Function.update y j (y j + 1)

/-- Flip the wires of a list, head first. -/
def flipList : List (Fin N) → Qubits N → Qubits N
  | [], y => y
  | j :: zs, y => flipList zs (flipMap j y)

lemma eval_xCirc_perm (j : Fin N) : Circuit.eval univMat (xCirc j) = perm (flipMap j) := by
  rw [eval_xCirc, show (fun _ : Qubits N => pauliXMat) = fun y => if True then pauliXMat else 1 by
    simp, fib_X_eq_perm j (fun _ => True) (fun _ _ => Iff.rfl)]
  simp only [ite_true]
  rfl

/-- **`X` gates before and after** read the wires of `zs` flipped. -/
theorem flip_circ (t : Fin N) (F : Qubits N → Matrix (Fin 2) (Fin 2) ℂ)
    (h0 : ∃ C : Circuit UnivGate N, Circuit.eval univMat C = fib t F) :
    ∀ zs : List (Fin N), t ∉ zs →
      ∃ C : Circuit UnivGate N, Circuit.eval univMat C = fib t (fun y => F (flipList zs y)) := by
  intro zs
  induction zs with
  | nil => intro _; exact h0
  | cons j zs ih =>
    intro hz
    obtain ⟨C, hC⟩ := ih (fun h => hz (List.mem_cons_of_mem _ h))
    have hjt : j ≠ t := fun h => hz (h ▸ List.mem_cons_self)
    refine ⟨xCirc j ++ C ++ xCirc j, ?_⟩
    have hinv : ∀ y, flipMap j (flipMap j y) = y := fun y => by
      unfold flipMap
      rw [Function.update_idem, Function.update_self, fin2_add_one_add_one, Function.update_eq_self]
    have hfix : Fixes t (flipMap j) := fun y b => by
      unfold flipMap
      rw [Function.update_of_ne hjt, Function.update_comm hjt]
    rw [Circuit.eval_append, Circuit.eval_append, eval_xCirc_perm, hC, ← Matrix.mul_assoc,
      perm_fib_perm hinv hfix]
    rfl

lemma flipList_apply : ∀ (zs : List (Fin N)) (y : Qubits N) (i : Fin N), zs.Nodup →
    flipList zs y i = if i ∈ zs then y i + 1 else y i := by
  intro zs
  induction zs with
  | nil => intro y i _; simp [flipList]
  | cons j zs ih =>
    intro y i hnd
    rw [flipList, ih _ _ (List.nodup_cons.1 hnd).2, flipMap]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_right (List.nodup_cons.1 hnd).1, ite_eq_left List.mem_cons_self, Function.update_self]
    · rw [Function.update_of_ne hij]
      simp [List.mem_cons, hij]

/-! ## The data register with clean work wires -/

/-- **`|x⟩ ↦ |x⟩|0…0⟩`**: data on the first `n` wires, `a` work wires in `|0⟩`. -/
def J (n a : ℕ) : Matrix (Qubits (n + a)) (Qubits n) ℂ :=
  Matrix.of fun z x => if z = Fin.append x (fun _ => 0) then 1 else 0

/-- The data part of a label. -/
def dataOf {n a : ℕ} (z : Qubits (n + a)) : Qubits n := fun i => z (Fin.castAdd a i)

lemma append_ext_iff {n a : ℕ} (z : Qubits (n + a)) (x : Qubits n) :
    z = Fin.append x (fun _ => 0) ↔ dataOf z = x ∧ ∀ j, z (Fin.natAdd n j) = 0 := by
  constructor
  · rintro rfl
    exact ⟨funext fun i => Fin.append_left _ _ _, fun j => Fin.append_right _ _ _⟩
  · rintro ⟨rfl, h⟩
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right, h j]

/-- **The bridge to the data register**: a `fib` on the data wire `t` whose condition, read with
the work bits `0`, is `G` on the data acts on `|x⟩|0…0⟩` as `fib t G` on `|x⟩`. -/
theorem fib_J {n a : ℕ} (t : Fin n) (H : Qubits (n + a) → Matrix (Fin 2) (Fin 2) ℂ)
    (G : Qubits n → Matrix (Fin 2) (Fin 2) ℂ)
    (hHG : ∀ x : Qubits n, H (Fin.append x (fun _ => 0)) = G x) :
    fib (Fin.castAdd a t) H * J n a = J n a * fib t G := by
  ext z x
  rw [mul_apply, mul_apply]
  simp only [J, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (Fin.append x fun _ => 0), ite_eq_left (Finset.mem_univ _)]
  have hsum : (∑ x' : Qubits n, if z = Fin.append x' (fun _ => 0) then fib t G x' x else 0) =
      if ∀ j, z (Fin.natAdd n j) = 0 then fib t G (dataOf z) x else 0 := by
    split_ifs with hw
    · rw [Finset.sum_eq_single (dataOf z)]
      · rw [ite_eq_left ((append_ext_iff z _).2 ⟨rfl, hw⟩)]
      · intro x' _ hx'
        rw [ite_eq_right]
        intro h
        exact hx' ((append_ext_iff z x').1 h).1.symm
      · simp
    · refine Finset.sum_eq_zero fun x' _ => ?_
      rw [ite_eq_right]
      intro h
      exact hw ((append_ext_iff z x').1 h).2
  rw [hsum, fib_apply, fib_apply]
  have hupd : Function.update (Fin.append x (fun _ => (0 : Fin 2))) (Fin.castAdd a t) 0 =
      Fin.append (Function.update x t 0) (fun _ => 0) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · by_cases hi : i = t
      · subst hi
        rw [Function.update_self, Fin.append_left, Function.update_self]
      · rw [Function.update_of_ne (fun h => hi (Fin.castAdd_injective _ _ h)), Fin.append_left,
          Fin.append_left, Function.update_of_ne hi]
    · rw [Function.update_of_ne (castAdd_ne_natAdd t j).symm, Fin.append_right, Fin.append_right]
  have hag : AgreeOff (Fin.castAdd a t) z (Fin.append x fun _ => 0) ↔
      (∀ j, z (Fin.natAdd n j) = 0) ∧ AgreeOff t (dataOf z) x := by
    constructor
    · intro h
      refine ⟨fun j => ?_, fun i hi => ?_⟩
      · rw [h _ (castAdd_ne_natAdd t j).symm, Fin.append_right]
      · rw [dataOf, h _ (fun e => hi (Fin.castAdd_injective _ _ e)), Fin.append_left]
    · rintro ⟨hw, hd⟩ k hk
      refine Fin.addCases (fun i hk => ?_) (fun j _ => ?_) k hk
      · rw [Fin.append_left]
        exact hd i fun e => hk (by rw [e])
      · rw [Fin.append_right, hw j]
  by_cases hw : ∀ j, z (Fin.natAdd n j) = 0
  · rw [ite_eq_left hw]
    by_cases hd : AgreeOff t (dataOf z) x
    · rw [ite_eq_left (hag.2 ⟨hw, hd⟩), ite_eq_left hd, hupd, hHG, Fin.append_left]
      rfl
    · rw [ite_eq_right (fun h => hd (hag.1 h).2), ite_eq_right hd]
  · rw [ite_eq_right hw, ite_eq_right (fun h => hw (hag.1 h).1)]

end

end QCertBench.EXACTUNIV
