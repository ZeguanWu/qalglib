import QCertBench.GAPPEDPE.Subst

/-!
# GAPPEDPE: the state after the `R` runs

* `act_embed_prod`: an operator placed on the wires `e` acts on a state `G(z) h(z ∘ e)`, with `G` blind to the wires
  `e`, as `G(z) (A h)(z ∘ e)` (wires need not be adjacent).
* `act_run`: run `r` turns `|0⟩` in its estimate register into item QPE's `∑_x a_x|x⟩` (CEMM (5.2), item QPE's
  `run_qpe`), the other registers untouched (`Phi`).
* `run_runs`: after the `R` runs the state is `|0⟩_C ⊗ Γ ⊗ ψ`, with `Γ(w) = ∏_r a(block r w)`.
-/

namespace QCertBench.GAPPEDPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE Matrix

noncomputable section

/-! ## Operators on some wires, on product states -/

/-- An operator placed on the wires `e`, on a state `z ↦ G z · h (z ∘ e)` whose first factor does not see the
wires `e`. -/
lemma act_embed_prod {k n : ℕ} (e : Fin k ↪ Fin n) (A : Op k) {s : State n} (G : Qubits n → ℂ)
    (h : State k) (hG : ∀ z z', Agree e z z' → G z = G z') (hs : ∀ z, s z = G z * h (z ∘ e))
    (z : Qubits n) : act (embed e A) s z = G z * act A h (z ∘ e) := by
  rw [act_apply, sum_agree e z]
  · rw [act_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [embed_apply, ite_eq_left (agree_fill e v z), fill_comp, hs, fill_comp,
      ← hG z _ (agree_fill e v z)]
    ring
  · intro z' hz'
    rw [embed_apply, ite_eq_right hz', zero_mul]

/-! ## Coordinates -/

variable {R m q : ℕ}

/-- `C`'s bit. -/
def cPart (z : Qubits (1 + (R * m + q))) : Qubits 1 :=
  fun i => z (Fin.castAdd (R * m + q) i)

/-- `P`'s bits. -/
def pPart (z : Qubits (1 + (R * m + q))) : Qubits (R * m) :=
  fun i => z (Fin.natAdd 1 (Fin.castAdd q i))

/-- The system's bits. -/
def sysPart (z : Qubits (1 + (R * m + q))) : Qubits q :=
  fun j => z (Fin.natAdd 1 (Fin.natAdd (R * m) j))

lemma tensor3_apply (u : State 1) (Γ : State (R * m)) (ψ : State q) (z : Qubits (1 + (R * m + q))) :
    tensor u (tensor Γ ψ) z = u (cPart z) * (Γ (pPart z) * ψ (sysPart z)) :=
  rfl

lemma runWires_left (r : Fin R) (i : Fin m) :
    ((runWires R m q r (Fin.castAdd q i)) : ℕ) = 1 + ((r : ℕ) * m + i) :=
  congrArg Fin.val (Fin.addCases_left (motive := fun _ => Fin (1 + (R * m + q)))
    (left := fun i : Fin m => (⟨1 + ((r : ℕ) * m + i), by have := block_lt r i; omega⟩ : Fin (1 + (R * m + q))))
    (right := fun j : Fin q => ⟨1 + (R * m + j), by omega⟩) i)

lemma runWires_right (r : Fin R) (j : Fin q) :
    ((runWires R m q r (Fin.natAdd m j)) : ℕ) = 1 + (R * m + j) :=
  congrArg Fin.val (Fin.addCases_right (motive := fun _ => Fin (1 + (R * m + q)))
    (left := fun i : Fin m => (⟨1 + ((r : ℕ) * m + i), by have := block_lt r i; omega⟩ : Fin (1 + (R * m + q))))
    (right := fun j : Fin q => ⟨1 + (R * m + j), by omega⟩) j)

lemma comp_runWires (r : Fin R) (z : Qubits (1 + (R * m + q))) :
    z ∘ runWires R m q r = Fin.append (block r (pPart z)) (sysPart z) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Function.comp_apply, Fin.append_left]
    show z _ = z _
    congr 1
    exact Fin.ext (runWires_left r i)
  · rw [Function.comp_apply, Fin.append_right]
    show z _ = z _
    congr 1
    exact Fin.ext (runWires_right r j)

/-- Two different runs use different bits of `P`. -/
lemma block_ne {r r' : Fin R} (h : r ≠ r') (i i' : Fin m) :
    (r : ℕ) * m + i ≠ (r' : ℕ) * m + i' := by
  intro heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · have : ((r : ℕ) + 1) * m ≤ r' * m := Nat.mul_le_mul_right m hlt
    rw [Nat.succ_mul] at this
    omega
  · have : ((r' : ℕ) + 1) * m ≤ r * m := Nat.mul_le_mul_right m hlt
    rw [Nat.succ_mul] at this
    omega

/-- Labels that agree off run `r`'s wires have the same `C` and the same other estimates. -/
lemma agree_runWires {r : Fin R} {z z' : Qubits (1 + (R * m + q))}
    (h : Agree (runWires R m q r) z z') :
    cPart z = cPart z' ∧ ∀ r' : Fin R, r' ≠ r → block r' (pPart z) = block r' (pPart z') := by
  refine ⟨funext fun i => h _ fun a ha => ?_, fun r' hr' => funext fun i => h _ fun a ha => ?_⟩
  · have hi := i.2
    induction a using Fin.addCases with
    | left a =>
      have h3 : 1 + ((r : ℕ) * m + a) = (i : ℕ) := by
        have := congrArg Fin.val ha
        rw [runWires_left] at this
        exact this
      omega
    | right a =>
      have h3 : 1 + (R * m + (a : ℕ)) = (i : ℕ) := by
        have := congrArg Fin.val ha
        rw [runWires_right] at this
        exact this
      omega
  · induction a using Fin.addCases with
    | left a =>
      have h3 : 1 + ((r : ℕ) * m + a) = 1 + ((r' : ℕ) * m + i) := by
        have := congrArg Fin.val ha
        rw [runWires_left] at this
        exact this
      exact block_ne hr'.symm a i (by omega)
    | right a =>
      have h3 : 1 + (R * m + (a : ℕ)) = 1 + ((r' : ℕ) * m + i) := by
        have := congrArg Fin.val ha
        rw [runWires_right] at this
        exact this
      have := block_lt r' i
      omega

/-! ## The runs -/

/-- `P` is zero exactly when every estimate is. -/
lemma eq_zero_iff_blocks (w : Qubits (R * m)) : w = 0 ↔ ∀ r : Fin R, block r w = 0 := by
  constructor
  · rintro rfl r
    rfl
  · intro h
    funext i
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        exact absurd i.2 (by simp)
      · exact h0
    have hr : (i : ℕ) / m < R := (Nat.div_lt_iff_lt_mul hm).2 i.2
    have := congrFun (h ⟨i / m, hr⟩) ⟨i % m, Nat.mod_lt _ hm⟩
    simp only [block, Pi.zero_apply] at this
    rw [show (⟨(i : ℕ) / m * m + (i : ℕ) % m, _⟩ : Fin (R * m)) = i from
      Fin.ext (by simp only; rw [Nat.mul_comm, Nat.div_add_mod])] at this
    exact this

/-- The state after the runs in `S`: `C` in `|0⟩`, run `r ∈ S`'s estimate in `∑_x a_x|x⟩`, the other estimates in
`|0⟩`, the system in `ψ`. -/
def Phi (a : Qubits m → ℂ) (ψ : State q) (S : Finset (Fin R)) : State (1 + (R * m + q)) :=
  WithLp.toLp 2 fun z =>
    (if cPart z = 0 then 1 else 0) * (∏ r ∈ S, a (block r (pPart z))) *
      (∏ r ∈ Sᶜ, if block r (pPart z) = 0 then (1 : ℂ) else 0) * ψ (sysPart z)

lemma Phi_apply (a : Qubits m → ℂ) (ψ : State q) (S : Finset (Fin R)) (z : Qubits (1 + (R * m + q))) :
    Phi a ψ S z = (if cPart z = 0 then 1 else 0) * (∏ r ∈ S, a (block r (pPart z))) *
      (∏ r ∈ Sᶜ, if block r (pPart z) = 0 then (1 : ℂ) else 0) * ψ (sysPart z) :=
  rfl

/-- **One run**: run `r ∉ S` puts its estimate register into `∑_x a_x|x⟩`. -/
theorem act_run {U : Op q} (hU : U ∈ unitaryGroup (Qubits q) ℂ) {ψ : State q} {ϑ : ℝ}
    (hψ : act U ψ = Complex.exp (2 * Real.pi * Complex.I * ϑ) • ψ) (S : Finset (Fin R)) (r : Fin R)
    (hr : r ∉ S) :
    act (embed (runWires R m q r) ((qpeU m q).eval (fun _ => U))) (Phi (fun x => amp m ϑ (toNat x)) ψ S) =
      Phi (fun x => amp m ϑ (toNat x)) ψ (insert r S) := by
  set a : Qubits m → ℂ := fun x => amp m ϑ (toNat x)
  have hQ : act ((qpeU m q).eval (fun _ => U)) (tensor (ket 0) ψ) =
      tensor (∑ x : Qubits m, a x • ket x) ψ := by
    rw [eval_qpeU]
    exact run_qpe hU (fun _ => rfl) hψ
  let G : Qubits (1 + (R * m + q)) → ℂ := fun z =>
    (if cPart z = 0 then 1 else 0) * (∏ r' ∈ S, a (block r' (pPart z))) *
      ∏ r' ∈ (insert r S)ᶜ, if block r' (pPart z) = 0 then (1 : ℂ) else 0
  have hcompl : Sᶜ = insert r (insert r S)ᶜ := by
    ext x
    by_cases hx : x = r
    · subst hx
      simp [hr]
    · simp [hx]
  have hnot : r ∉ (insert r S)ᶜ := by simp
  have hG : ∀ z z', Agree (runWires R m q r) z z' → G z = G z' := by
    intro z z' hzz
    obtain ⟨hc, hb⟩ := agree_runWires hzz
    have h1 : ∏ r' ∈ S, a (block r' (pPart z)) = ∏ r' ∈ S, a (block r' (pPart z')) :=
      Finset.prod_congr rfl fun r' hr' => by rw [hb r' fun h => hr (h ▸ hr')]
    have h2 : (∏ r' ∈ (insert r S)ᶜ, if block r' (pPart z) = 0 then (1 : ℂ) else 0) =
        ∏ r' ∈ (insert r S)ᶜ, if block r' (pPart z') = 0 then (1 : ℂ) else 0 :=
      Finset.prod_congr rfl fun r' hr' => by rw [hb r' fun h => hnot (h ▸ hr')]
    simp only [G, hc, h1, h2]
  ext z
  rw [act_embed_prod (runWires R m q r) _ G (tensor (ket 0) ψ) hG]
  · rw [hQ, comp_runWires, QPE.tensor_apply_append, Phi_apply, Finset.prod_insert hr]
    simp only [G, QPE.sum_smul_ket_apply]
    rw [show (insert r S)ᶜ = (insert r S)ᶜ from rfl]
    ring
  · intro z'
    rw [comp_runWires, QPE.tensor_apply_append, Phi_apply, hcompl, Finset.prod_insert hnot, ket_apply]
    simp only [G]
    ring

lemma eval_runs_list (U : Op q) (l : List (Fin R)) :
    Program.eval (fun _ => U)
        (l.flatMap fun r => Circuit.mapWires (runWires R m q r) (qpeU m q) : UProgram q _) =
      (l.map fun r => embed (runWires R m q r) ((qpeU m q).eval (fun _ => U))).reverse.prod := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.flatMap_cons, AA.Program.eval_append]
    show Program.eval _ (l.flatMap _) * Circuit.eval _ (Circuit.mapWires _ _) = _
    rw [ih, eval_mapWires', List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    rfl

lemma act_runs_list {U : Op q} (hU : U ∈ unitaryGroup (Qubits q) ℂ) {ψ : State q} {ϑ : ℝ}
    (hψ : act U ψ = Complex.exp (2 * Real.pi * Complex.I * ϑ) • ψ) :
    ∀ (l : List (Fin R)) (S : Finset (Fin R)), l.Nodup → (∀ r ∈ l, r ∉ S) →
      act (l.map fun r => embed (runWires R m q r) ((qpeU m q).eval (fun _ => U))).reverse.prod
          (Phi (fun x => amp m ϑ (toNat x)) ψ S) =
        Phi (fun x => amp m ϑ (toNat x)) ψ (S ∪ l.toFinset)
  | [], S, _, _ => by
    rw [List.map_nil, List.reverse_nil, List.prod_nil, act_one, one_apply_eq_self]
    simp
  | r :: l, S, hnd, hS => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, act_mul,
      mul_apply_eq_comp, act_run hU hψ S r (hS r List.mem_cons_self)]
    rw [act_runs_list hU hψ l (insert r S) (List.nodup_cons.1 hnd).2]
    · congr 1
      ext x
      simp
    · intro r' hr' hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · exact (List.nodup_cons.1 hnd).1 (h ▸ hr')
      · exact hS r' (List.mem_cons_of_mem r hr') h

/-- The product state after the runs: `Γ(w) = ∏_r a(block r w)`. -/
def Gam (R m : ℕ) (ϑ : ℝ) : State (R * m) :=
  WithLp.toLp 2 fun w => ∏ r : Fin R, amp m ϑ (toNat (block r w))

/-- **After the `R` runs** the state is `|0⟩_C ⊗ Γ ⊗ ψ`. -/
theorem run_runs {U : Op q} (hU : U ∈ unitaryGroup (Qubits q) ℂ) {ψ : State q} {ϑ : ℝ}
    (hψ : act U ψ = Complex.exp (2 * Real.pi * Complex.I * ϑ) • ψ) :
    (runs R m q).run (fun _ => U) (tensor (ket 0) (tensor (ket 0) ψ)) =
      tensor (ket 0) (tensor (Gam R m ϑ) ψ) := by
  have h0 : tensor (ket (0 : Qubits 1)) (tensor (ket (0 : Qubits (R * m))) ψ) =
      Phi (fun x => amp m ϑ (toNat x)) ψ ∅ := by
    ext z
    rw [tensor3_apply, Phi_apply, ket_apply, ket_apply, Finset.prod_empty, Finset.compl_empty]
    rw [show (∏ r : Fin R, if block r (pPart z) = 0 then (1 : ℂ) else 0) =
        if pPart z = 0 then 1 else 0 by
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_imp_iff, Finset.prod_const_one]
      congr 1
      exact propext (eq_zero_iff_blocks _).symm]
    ring
  rw [AA.Program.run_eq, runs, eval_runs_list, h0, act_runs_list hU hψ _ ∅ (List.nodup_finRange R)
    (fun _ _ h => absurd h (Finset.notMem_empty _))]
  ext z
  rw [tensor3_apply, Phi_apply, ket_apply]
  simp only [Finset.empty_union, List.toFinset_finRange, Finset.compl_univ, Finset.prod_empty,
    mul_one, Gam]
  ring

end

end QCertBench.GAPPEDPE
