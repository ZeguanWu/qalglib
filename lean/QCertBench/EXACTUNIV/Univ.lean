import QCertBench.EXACTUNIV.Multi

/-!
# EXACTUNIV: single qubit and CNOT gates are universal (proof)

NC §4.5.2, book pp. 191–193. A two-level unitary `Ũ` on the basis states `|s⟩, |t⟩` is
implemented with a Gray code `s = g₁, …, g_m = t`: swaps of neighbouring code words (each a
multiply controlled `X` gate), a controlled-`Ũ` on the last step, and the swaps undone. Here the
Gray code is built one bit at a time (`gray_circ`, induction on the number of bits in which `s`
and `t` differ). With §4.5.1 (`twoLevel_any`) every unitary follows.

* `Impl C M`: the circuit `C` on `n + (n − 2)` wires acts on `|x⟩|0…0⟩` as `M` on `|x⟩`, with
  the work qubits returned to `|0…0⟩` (`C J = J M`).
* `mctl`: Figs. 4.10–4.12 on the data register: `A` on wire `t` when the other data wires read
  `g`, for every pattern `g`.
* `fib_eq_twoLev`: that gate is the two-level matrix on `g[t ↦ 0]` and `g[t ↦ 1]`.
* `twoLev_conj`: conjugating by a basis permutation moves a two-level matrix.
* `gray_circ`, `impl_prod`, `universality`.
-/

namespace QCertBench.EXACTUNIV

open Matrix QCertBench.CIRCUIT

noncomputable section

/-! ## Two-level matrices: orientation, permutations, and two-level unitaries -/

lemma xax_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    (pauliXMat * A * pauliXMat) a b = A (a + 1) (b + 1) := by
  simp only [mul_apply, Fin.sum_univ_two, pauliX_apply]
  fin_cases a <;> fin_cases b <;> simp

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma twoLev_swap {p q : ι} (hpq : p ≠ q) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLev p q A = twoLev q p (pauliXMat * A * pauliXMat) := by
  ext x y
  rw [twoLev_apply, twoLev_apply]
  by_cases h : (x = p ∨ x = q) ∧ (y = p ∨ y = q)
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
    obtain ⟨hx | hx, hy | hy⟩ := h <;> rw [hx, hy] <;>
      simp [pidx, hpq, hpq.symm, xax_apply]
  · rw [ite_eq_right h, ite_eq_right (show ¬((x = q ∨ x = p) ∧ (y = q ∨ y = p)) from
      fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]

omit [Fintype ι] in
lemma twoLev_comp {τ : ι → ι} (hτ : Function.Injective τ) (p q : ι)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) :
    twoLev (τ p) (τ q) A (τ x) (τ y) = twoLev p q A x y := by
  simp only [twoLev_apply, pidx, hτ.eq_iff]

omit [Fintype ι] in
lemma twoLev_sel {p q : ι} (hpq : p ≠ q) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    twoLev p q B (![p, q] a) (![p, q] b) = B a b := by
  fin_cases a <;> fin_cases b <;> simp [twoLev_apply, pidx, hpq, hpq.symm]

/-- **A two-level unitary is `twoLev p q A`** with `p ≠ q` and a unitary block `A`. -/
theorem twoLev_of_isTwoLevel (hι : ∀ i : ι, ∃ j, j ≠ i) {X : Matrix ι ι ℂ}
    (hX : X ∈ unitaryGroup ι ℂ) (h2 : IsTwoLevel X) :
    ∃ (p q : ι) (A : Matrix (Fin 2) (Fin 2) ℂ),
      p ≠ q ∧ A ∈ unitaryGroup (Fin 2) ℂ ∧ X = twoLev p q A := by
  obtain ⟨i, j, hij⟩ := h2
  obtain ⟨q, hqi, hq⟩ : ∃ q, q ≠ i ∧ ∀ k l : ι, (k ≠ i ∧ k ≠ q) ∨ (l ≠ i ∧ l ≠ q) →
      X k l = (1 : Matrix ι ι ℂ) k l := by
    by_cases hji : j = i
    · obtain ⟨q, hq⟩ := hι i
      refine ⟨q, hq, fun k l h => hij k l ?_⟩
      rw [hji]
      tauto
    · exact ⟨j, hji, hij⟩
  have hXA : X = twoLev i q (X.submatrix ![i, q] ![i, q]) := by
    ext x y
    rw [twoLev_apply]
    by_cases h : (x = i ∨ x = q) ∧ (y = i ∨ y = q)
    · rw [ite_eq_left h]
      obtain ⟨hx | hx, hy | hy⟩ := h <;> rw [hx, hy] <;> simp [pidx, hqi]
    · rw [ite_eq_right h, hq x y (by tauto), one_apply]
  refine ⟨i, q, _, hqi.symm, ?_, hXA⟩
  rw [mem_unitaryGroup_iff]
  have h1 : twoLev i q (X.submatrix ![i, q] ![i, q] * star (X.submatrix ![i, q] ![i, q])) = 1 := by
    rw [← twoLev_mul hqi.symm, star_eq_conjTranspose, ← twoLev_conjTranspose, ← hXA,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hX]
  ext a b
  rw [← twoLev_sel hqi.symm (X.submatrix ![i, q] ![i, q] * star (X.submatrix ![i, q] ![i, q])) a b,
    h1, one_apply, one_apply]
  fin_cases a <;> fin_cases b <;> simp [hqi, hqi.symm]

end General

variable {n : ℕ}

lemma fin2_ne {a b : Fin 2} (h : a ≠ b) : b = a + 1 := by
  revert a b
  decide

lemma twoLev_conj {τ : Qubits n → Qubits n} (hτ : ∀ y, τ (τ y) = y) (p q : Qubits n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : perm τ * twoLev p q A * perm τ = twoLev (τ p) (τ q) A := by
  ext x y
  rw [perm_mul_perm_apply hτ,
    ← twoLev_comp (Function.Involutive.injective hτ) (τ p) (τ q) A x y, hτ, hτ]

/-! ## The data register -/

/-- **`C` implements `M`**: `C (|x⟩|0…0⟩) = (M|x⟩)|0…0⟩` on `n` data and `n − 2` work wires. -/
def Impl (C : Circuit UnivGate (n + (n - 2))) (M : Op n) : Prop :=
  Circuit.eval univMat C * J n (n - 2) = J n (n - 2) * M

lemma impl_nil : Impl ([] : Circuit UnivGate (n + (n - 2))) 1 := by
  simp [Impl]

lemma impl_append {C₁ C₂ : Circuit UnivGate (n + (n - 2))} {M₁ M₂ : Op n} (h₁ : Impl C₁ M₁)
    (h₂ : Impl C₂ M₂) : Impl (C₁ ++ C₂) (M₂ * M₁) := by
  unfold Impl at *
  rw [Circuit.eval_append, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]

/-- **NC Figs. 4.10–4.12 on the data register**: `A` on the data wire `t` when the other data
wires read `g`. -/
theorem mctl (hn : 1 ≤ n) (t : Fin n) (g : Qubits n) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ C : Circuit UnivGate (n + (n - 2)),
      Impl C (fib t (fun x => if AgreeOff t x g then A else 1)) := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- one data wire: no controls
    obtain ⟨C, hC⟩ := one_circ (Fin.castAdd (n - 2) t) hA
    refine ⟨C, ?_⟩
    unfold Impl
    rw [hC]
    refine fib_J t _ _ fun x => ?_
    rw [ite_eq_left (show AgreeOff t x g from
      fun j hj => absurd (Fin.ext (by have := j.isLt; have := t.isLt; omega)) hj)]
  · obtain ⟨L, hLmem, hLnd, hLlen⟩ : ∃ L : List (Fin n), (∀ i, i ∈ L ↔ i ≠ t) ∧ L.Nodup ∧
        L.length = n - 1 :=
      ⟨(Finset.univ.erase t).toList, fun i => by simp, Finset.nodup_toList _,
        by simp [Finset.card_erase_of_mem]⟩
    obtain ⟨Z, hZmem, hZnd⟩ : ∃ Z : List (Fin n), (∀ i, i ∈ Z ↔ i ≠ t ∧ g i = 0) ∧ Z.Nodup :=
      ⟨((Finset.univ.erase t).filter fun i => g i = 0).toList, fun i => by simp,
        Finset.nodup_toList _⟩
    obtain ⟨i0, cs0, rfl⟩ := List.exists_cons_of_ne_nil (show L ≠ [] by
      rintro rfl
      simp only [List.length_nil] at hLlen
      omega)
    have hi0 : i0 ≠ t := (hLmem i0).1 List.mem_cons_self
    have hcs0 : ∀ i ∈ cs0, i ≠ t := fun i hi => (hLmem i).1 (List.mem_cons_of_mem _ hi)
    set T : Fin (n + (n - 2)) := Fin.castAdd (n - 2) t
    set acc : Fin (n + (n - 2)) := Fin.castAdd (n - 2) i0
    set cs := cs0.map (Fin.castAdd (n - 2))
    set ws := (List.finRange (n - 2)).map (Fin.natAdd n)
    set zs := Z.map (Fin.castAdd (n - 2))
    have hws : ∀ w ∈ ws, ∃ j, Fin.natAdd n j = w := fun w hw => by
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hw
      exact ⟨j, hj⟩
    have hcast : ∀ i, Fin.castAdd (n - 2) i ∉ ws := fun i hi => by
      obtain ⟨j, hj⟩ := hws _ hi
      exact castAdd_ne_natAdd i j hj.symm
    have hlen : cs.length = ws.length := by
      simp only [cs, ws, List.length_map, List.length_finRange]
      simp only [List.length_cons] at hLlen
      omega
    have hgood : Good T acc cs ws := by
      refine ⟨fun h => ?_, hcast i0, fun h => hi0 (Fin.castAdd_injective _ _ h), fun h => ?_,
        hcast t, (List.nodup_cons.1 hLnd).2.map (Fin.castAdd_injective _ _),
        (List.nodup_finRange _).map (Fin.natAdd_injective _ _), fun c hc => ?_⟩
      · obtain ⟨i, hi, he⟩ := List.mem_map.1 h
        exact (List.nodup_cons.1 hLnd).1 (Fin.castAdd_injective _ _ he ▸ hi)
      · obtain ⟨i, hi, he⟩ := List.mem_map.1 h
        exact hcs0 i hi (Fin.castAdd_injective _ _ he)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
        exact hcast i
    have hTz : T ∉ zs := fun h => by
      obtain ⟨i, hi, he⟩ := List.mem_map.1 h
      exact ((hZmem i).1 hi).1 (Fin.castAdd_injective _ _ he)
    obtain ⟨C0, hC0⟩ := mc_circ T hA cs ws acc hlen hgood
    obtain ⟨C, hC⟩ := flip_circ T _ ⟨C0, hC0⟩ zs hTz
    refine ⟨C, ?_⟩
    unfold Impl
    rw [hC]
    refine fib_J t _ _ fun x => ?_
    have hzs : zs.Nodup := hZnd.map (Fin.castAdd_injective _ _)
    have hz' : ∀ k, flipList zs (Fin.append x fun _ => 0) k =
        if k ∈ zs then (Fin.append x fun _ => (0 : Fin 2)) k + 1
        else (Fin.append x fun _ => (0 : Fin 2)) k := fun k => flipList_apply zs _ k hzs
    have hwork : ∀ w ∈ ws, flipList zs (Fin.append x fun _ => 0) w = 0 := by
      intro w hw
      obtain ⟨j, rfl⟩ := hws w hw
      rw [hz', ite_eq_right (show Fin.natAdd n j ∉ zs from fun h => by
        obtain ⟨i, -, he⟩ := List.mem_map.1 h
        exact castAdd_ne_natAdd i j he), Fin.append_right]
    have hdata : ∀ i, i ≠ t →
        (flipList zs (Fin.append x fun _ => 0) (Fin.castAdd (n - 2) i) = 1 ↔ x i = g i) := by
      intro i hi
      rw [hz', Fin.append_left]
      have hm : Fin.castAdd (n - 2) i ∈ zs ↔ g i = 0 := by
        constructor
        · intro h
          obtain ⟨i', hi', he⟩ := List.mem_map.1 h
          rw [← Fin.castAdd_injective _ _ he]
          exact ((hZmem i').1 hi').2
        · intro h
          exact List.mem_map.2 ⟨i, (hZmem i).2 ⟨hi, h⟩, rfl⟩
      by_cases hg : g i = 0
      · rw [ite_eq_left (hm.2 hg), hg]
        rcases fin2_cases (x i) with h | h <;> rw [h] <;> decide
      · have hg1 : g i = 1 := by rcases fin2_cases (g i) with h | h <;> simp_all
        rw [ite_eq_right (show Fin.castAdd (n - 2) i ∉ zs from fun h => hg (hm.1 h)), hg1]
    have hiff : andQ acc cs ws (flipList zs (Fin.append x fun _ => 0)) = true ↔ AgreeOff t x g := by
      rw [andQ_spec T cs ws acc _ hlen hgood hwork]
      constructor
      · rintro ⟨ha, hc⟩ i hi
        rcases List.mem_cons.1 ((hLmem i).2 hi) with rfl | hi'
        · exact (hdata _ hi).1 ha
        · exact (hdata i hi).1 (hc _ (List.mem_map.2 ⟨i, hi', rfl⟩))
      · intro h
        refine ⟨(hdata i0 hi0).2 (h i0 hi0), fun c hc => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        exact (hdata i (hcs0 i hi)).2 (h i (hcs0 i hi))
    by_cases hx : AgreeOff t x g
    · rw [ite_eq_left (hiff.2 hx), ite_eq_left hx]
    · rw [ite_eq_right (show ¬andQ acc cs ws (flipList zs (Fin.append x fun _ => 0)) = true from
        fun h => hx (hiff.1 h)), ite_eq_right hx]

/-! ## The gate of `mctl` is a two-level matrix -/

lemma agreeOff_iff {t : Fin n} {g x : Qubits n} :
    AgreeOff t x g ↔ x = Function.update g t 0 ∨ x = Function.update g t 1 := by
  constructor
  · intro h
    have hx := eq_update_of_agree h
    rcases fin2_cases (x t) with h0 | h0
    · left
      rw [hx, h0]
    · right
      rw [hx, h0]
  · rintro (rfl | rfl) <;> exact agreeOff_update t g _

lemma pidx_agree {t : Fin n} {g x : Qubits n} (h : AgreeOff t x g) :
    pidx (Function.update g t 0) x = x t := by
  unfold pidx
  rcases agreeOff_iff.1 h with rfl | rfl
  · simp
  · rw [ite_eq_right (show ¬Function.update g t 1 = Function.update g t 0 from
      fun h => by simpa using congrFun h t)]
    simp

theorem fib_eq_twoLev (t : Fin n) (g : Qubits n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    fib t (fun x => if AgreeOff t x g then A else 1) =
      twoLev (Function.update g t 0) (Function.update g t 1) A := by
  ext x y
  rw [fib_apply, twoLev_apply]
  have hupd : AgreeOff t (Function.update y t 0) g ↔ AgreeOff t y g :=
    ⟨fun h => agreeOff_trans (agreeOff_symm (agreeOff_update t y 0)) h,
      fun h => agreeOff_trans (agreeOff_update t y 0) h⟩
  by_cases hy : AgreeOff t y g
  · by_cases hx : AgreeOff t x g
    · rw [ite_eq_left (agreeOff_trans hx (agreeOff_symm hy)), ite_eq_left (hupd.2 hy),
        ite_eq_left ⟨agreeOff_iff.1 hx, agreeOff_iff.1 hy⟩, pidx_agree hx, pidx_agree hy]
    · rw [ite_eq_right (show ¬AgreeOff t x y from fun h => hx (agreeOff_trans h hy)),
        ite_eq_right (show ¬((x = Function.update g t 0 ∨ x = Function.update g t 1) ∧
          (y = Function.update g t 0 ∨ y = Function.update g t 1)) from
            fun h => hx (agreeOff_iff.2 h.1)),
        ite_eq_right (show ¬x = y from fun h => hx (by rw [h]; exact hy))]
  · rw [ite_eq_right (show ¬((x = Function.update g t 0 ∨ x = Function.update g t 1) ∧
        (y = Function.update g t 0 ∨ y = Function.update g t 1)) from
          fun h => hy (agreeOff_iff.2 h.2))]
    by_cases hxy : AgreeOff t x y
    · rw [ite_eq_left hxy, ite_eq_right (show ¬AgreeOff t (Function.update y t 0) g from
        fun h => hy (hupd.1 h)), one_apply]
      by_cases he : x = y
      · rw [ite_eq_left (congrFun he t), ite_eq_left he]
      · rw [ite_eq_right he, ite_eq_right (show ¬x t = y t from fun h => he (by
          rw [eq_update_of_agree hxy, h, Function.update_eq_self]))]
    · rw [ite_eq_right hxy, ite_eq_right (show ¬x = y from
        fun h => hxy (by rw [h]; exact fun _ _ => rfl))]

/-! ## Gray codes (NC §4.5.2) -/

/-- The bits in which `p` and `q` differ. -/
def dif (p q : Qubits n) : Finset (Fin n) := Finset.univ.filter fun i => p i ≠ q i

/-- Flip wire `j` when the other wires read `g`: the swap of `|g⟩` and its neighbour. -/
def nbrMap (j : Fin n) (g y : Qubits n) : Qubits n :=
  if AgreeOff j y g then Function.update y j (y j + 1) else y

lemma nbrMap_invol (j : Fin n) (g y : Qubits n) : nbrMap j g (nbrMap j g y) = y := by
  unfold nbrMap
  by_cases hy : AgreeOff j y g
  · rw [ite_eq_left hy, ite_eq_left (agreeOff_trans (agreeOff_update j y _) hy), Function.update_idem,
      Function.update_self, fin2_add_one_add_one, Function.update_eq_self]
  · rw [ite_eq_right hy, ite_eq_right hy]

lemma gray_base (hn : 1 ≤ n) {t : Fin n} {p q : Qubits n} (hoff : AgreeOff t q p) (hp : p t = 0)
    (hq : q t = 1) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ C : Circuit UnivGate (n + (n - 2)), Impl C (twoLev p q A) := by
  obtain ⟨C, hC⟩ := mctl hn t p hA
  refine ⟨C, ?_⟩
  have hp' : Function.update p t 0 = p := by rw [← hp, Function.update_eq_self]
  have hq' : Function.update p t 1 = q := by
    rw [← hq]
    exact (eq_update_of_agree hoff).symm
  rwa [fib_eq_twoLev, hp', hq'] at hC

/-- **NC §4.5.2**: a two-level unitary on basis states that differ in `k + 1` bits. -/
theorem gray_circ (hn : 1 ≤ n) : ∀ k : ℕ, ∀ (p q : Qubits n) (A : Matrix (Fin 2) (Fin 2) ℂ),
    A ∈ unitaryGroup (Fin 2) ℂ → (dif p q).card = k + 1 →
      ∃ C : Circuit UnivGate (n + (n - 2)), Impl C (twoLev p q A) := by
  intro k
  induction k with
  | zero =>
    intro p q A hA hk
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hk
    have hmem : ∀ i, p i ≠ q i ↔ i = t := fun i => by
      have := Finset.ext_iff.1 ht i
      simpa [dif] using this
    have hoff : AgreeOff t q p := fun i hi => by
      by_contra h
      exact hi ((hmem i).1 (Ne.symm h))
    have hpt : p t ≠ q t := (hmem t).2 rfl
    rcases fin2_cases (p t) with h0 | h0
    · exact gray_base hn hoff h0 (by rw [fin2_ne hpt, h0]; decide) hA
    · rw [twoLev_swap fun h => hpt (by rw [h])]
      exact gray_base hn (agreeOff_symm hoff) (by rw [fin2_ne hpt, h0]; decide) h0
        (mul_mem (mul_mem pauliX_mem hA) pauliX_mem)
  | succ k ih =>
    intro p q A hA hk
    obtain ⟨j, hj⟩ : (dif p q).Nonempty := Finset.card_pos.1 (by omega)
    have hjpq : p j ≠ q j := (Finset.mem_filter.1 hj).2
    have hdif : dif (Function.update p j (q j)) q = (dif p q).erase j := by
      ext i
      by_cases hij : i = j
      · rw [hij]
        simp [dif]
      · simp [dif, hij]
    obtain ⟨C', hC'⟩ := ih (Function.update p j (q j)) q A hA
      (by rw [hdif, Finset.card_erase_of_mem hj]; omega)
    have hp' : nbrMap j p p = Function.update p j (q j) := by
      rw [nbrMap, ite_eq_left (show AgreeOff j p p from fun _ _ => rfl), fin2_ne hjpq]
    obtain ⟨i, hi⟩ : ((dif p q).erase j).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hj]; omega)
    have hq' : nbrMap j p q = q := by
      rw [nbrMap, ite_eq_right]
      intro h
      obtain ⟨hij, hi'⟩ := Finset.mem_erase.1 hi
      exact (Finset.mem_filter.1 hi').2 (h i hij).symm
    obtain ⟨Cs, hCs⟩ := mctl hn j p pauliX_mem
    rw [fib_X_eq_perm j (fun y => AgreeOff j y p) fun y b =>
      ⟨fun h => agreeOff_trans (agreeOff_symm (agreeOff_update j y b)) h,
        fun h => agreeOff_trans (agreeOff_update j y b) h⟩] at hCs
    refine ⟨Cs ++ C' ++ Cs, ?_⟩
    have e : twoLev p q A = perm (nbrMap j p) *
        (twoLev (Function.update p j (q j)) q A * perm (nbrMap j p)) := by
      rw [← Matrix.mul_assoc, twoLev_conj (nbrMap_invol j p), ← hp', nbrMap_invol, hq']
    rw [e]
    exact impl_append (impl_append hCs hC') hCs

/-- **Every product of two-level unitaries is implemented.** -/
theorem impl_prod (hn : 1 ≤ n) : ∀ L : List (Op n),
    (∀ X ∈ L, X ∈ unitaryGroup (Qubits n) ℂ ∧ IsTwoLevel X) →
      ∃ C : Circuit UnivGate (n + (n - 2)), Impl C L.prod := by
  have hι : ∀ y : Qubits n, ∃ z, z ≠ y := fun y => ⟨fun k => y k + 1, fun h => by
    have := congrFun h ⟨0, hn⟩
    revert this
    generalize y ⟨0, hn⟩ = b
    revert b
    decide⟩
  intro L
  induction L with
  | nil => exact fun _ => ⟨[], impl_nil⟩
  | cons X L ih =>
    intro hL
    obtain ⟨CL, hCL⟩ := ih fun Y hY => hL Y (List.mem_cons_of_mem _ hY)
    obtain ⟨p, q, A, hpq, hA, hX⟩ :=
      twoLev_of_isTwoLevel hι (hL X List.mem_cons_self).1 (hL X List.mem_cons_self).2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hpq
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_ne_zero.2 ⟨i, by simp [dif, hi]⟩ : (dif p q).card ≠ 0)
    obtain ⟨CX, hCX⟩ := gray_circ hn k p q A hA hk
    refine ⟨CL ++ CX, ?_⟩
    rw [List.prod_cons, hX]
    exact impl_append hCL hCX

/-! ## Universality -/

lemma tensor_ket0 {a : ℕ} (φ : State n) :
    tensor φ (ket fun _ : Fin a => 0) = WithLp.toLp 2 (J n a *ᵥ WithLp.ofLp φ) := by
  ext z
  rw [tensor_apply, ket_apply]
  simp only [mulVec, dotProduct, J, of_apply, ite_mul, one_mul, zero_mul]
  by_cases hw : (fun j => z (Fin.natAdd n j)) = fun _ => 0
  · rw [ite_eq_left hw, mul_one, Finset.sum_eq_single (dataOf z)]
    · rw [ite_eq_left ((append_ext_iff z _).2 ⟨rfl, congrFun hw⟩)]
      rfl
    · intro x _ hx
      rw [ite_eq_right]
      intro h
      exact hx ((append_ext_iff z x).1 h).1.symm
    · simp
  · rw [ite_eq_right hw, mul_zero]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right]
    intro h
    exact hw (funext ((append_ext_iff z x).1 h).2)

/-- **NC §4.5.2: single qubit and CNOT gates are universal**, with the work qubits of
Fig. 4.10 returned to `|0…0⟩` jointly with the data. -/
theorem universality : Universality := by
  intro n hn U hU
  have hcard : 2 ≤ Fintype.card (Qubits n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨L, -, hL, rfl⟩ := twoLevel_any hcard U hU
  obtain ⟨C, hC⟩ := impl_prod hn L hL
  refine ⟨C, fun ψ => ?_⟩
  rw [tensor_ket0, tensor_ket0, act_eq, act_eq, WithLp.ofLp_toLp, WithLp.ofLp_toLp, mulVec_mulVec,
    mulVec_mulVec]
  unfold Impl at hC
  rw [hC]

end

end QCertBench.EXACTUNIV
