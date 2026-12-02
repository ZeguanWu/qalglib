import QCertBench.GAPPEDPE.Statement
import QCertBench.QPE.Main
import QCertBench.CIRCUIT.Main

/-!
# GAPPEDPE: phase estimation with controlled-`U` calls

* `eval_mapWires'`: a program placed on the wires `e` acts as its operator on those wires (any interpretation).
* `eval_substDev`, `eval_qpeU`: item QPE's program with device `j` replaced by `2^j` controlled-`U` calls has item QPE's
  operator for the devices `W j = (controlled U)^{2^j} = controlled (U^{2^j})`, CEMM's devices.
* `queries_qpeU`: it makes `2^m − 1` queries (device `j` is `2^j` of them; the gates none).
-/

namespace QCertBench.GAPPEDPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE Matrix

noncomputable section

variable {m q : ℕ}

/-! ## Programs on some of the wires -/

/-- An operator on the wires `w` of the wires `e` is the operator on the wires `e ∘ w`. -/
lemma embed_embed' {k j n : ℕ} (w : Fin k ↪ Fin j) (e : Fin j ↪ Fin n) (U : Op k) :
    embed e (embed w U) = embed (w.trans e) U := by
  ext x y
  rw [embed_apply, embed_apply, embed_apply]
  by_cases h1 : Agree e x y
  · rw [ite_eq_left h1]
    by_cases h2 : Agree w (x ∘ e) (y ∘ e)
    · have h3 : Agree (w.trans e) x y := by
        intro p hp
        by_cases hpe : ∃ i, e i = p
        · obtain ⟨i, rfl⟩ := hpe
          exact h2 i fun i' hi' => hp i' (by rw [Function.Embedding.trans_apply, hi'])
        · exact h1 p fun i hi => hpe ⟨i, hi⟩
      rw [ite_eq_left h2, ite_eq_left h3]
      rfl
    · have h3 : ¬ Agree (w.trans e) x y := fun h3 =>
        h2 fun i hi => h3 (e i) fun i' hi' => hi i' (e.injective (by simpa using hi'))
      rw [ite_eq_right h2, ite_eq_right h3]
  · have h3 : ¬ Agree (w.trans e) x y := fun h3 =>
      h1 fun p hp => h3 p fun i hi => hp (w i) (by simpa using hi)
    rw [ite_eq_right h1, ite_eq_right h3]

/-- A circuit placed on the wires `e` acts as its operator on those wires, for any interpretation. -/
lemma eval_mapWires' {G : ℕ → Type} (I : ∀ k, G k → Op k) {k n : ℕ} (e : Fin k ↪ Fin n)
    (C : Circuit G k) :
    Circuit.eval I (Circuit.mapWires e C) = embed e (Circuit.eval I C) := by
  induction C with
  | nil =>
    show (1 : Op n) = _
    rw [Circuit.eval_nil, embed_one]
  | cons i C ih =>
    show Circuit.eval I (Circuit.mapWires e C) * embed (i.wires.trans e) _ = _
    rw [ih, Circuit.eval_cons, embed_mul, Instr.eval, embed_embed']

/-! ## Controlled powers -/

lemma controlled_pow {k : ℕ} (U : Op k) : ∀ n : ℕ, controlled U ^ n = controlled (U ^ n)
  | 0 => by rw [pow_zero, pow_zero, controlled_one]
  | n + 1 => by rw [pow_succ, controlled_pow U n, controlled_mul, ← pow_succ]

/-- CEMM's devices made from controlled-`U`. -/
def devOps (m : ℕ) (U : Op q) : Fin m → Op (1 + q) :=
  fun j => controlled (U ^ 2 ^ (j : ℕ))

lemma eval_replicate_ctrl (U : Op q) (n : ℕ) :
    Circuit.eval (interp (fun _ : Unit => U))
        (List.replicate n (⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, Function.Embedding.refl _⟩ :
          Instr (QSym Unit (fun _ => q) uAccess) (1 + q))) =
      controlled (U ^ n) := by
  induction n with
  | zero => rw [List.replicate_zero, Circuit.eval_nil, pow_zero, controlled_one]
  | succ n ih =>
    rw [List.replicate_succ, Circuit.eval_cons, ih]
    show controlled (U ^ n) * embed (Function.Embedding.refl _) (controlled U) = _
    rw [embed_refl, controlled_mul, ← pow_succ]

/-- Each symbol of item QPE's program and its replacement have the same operator. -/
lemma eval_substDev (U : Op q) :
    ∀ k (s : QSym (Fin m) (devSize m q) (devAccess m) k),
      Circuit.eval (interp (fun _ : Unit => U)) (substDev m q k s) = interp (devOps m U) k s
  | _, Sum.inl g => by
    simp only [substDev, Circuit.eval_cons, Circuit.eval_nil, one_mul, Instr.eval, embed_refl]
    rfl
  | _, Sum.inr ⟨j, BoxSym.fwd⟩ => by
    simp only [substDev]
    rw [eval_replicate_ctrl]
    rfl
  | _, Sum.inr ⟨_, BoxSym.inv h⟩ => absurd h Bool.false_ne_true
  | _, Sum.inr ⟨_, BoxSym.ctrl h⟩ => absurd h Bool.false_ne_true
  | _, Sum.inr ⟨_, BoxSym.ctrlInv h _⟩ => absurd h Bool.false_ne_true

lemma eval_flatMap_subst (U : Op q) (C : Circuit (QSym (Fin m) (devSize m q) (devAccess m)) (m + q)) :
    Circuit.eval (interp (fun _ : Unit => U))
        (C.flatMap fun i => Circuit.mapWires i.wires (substDev m q _ i.gate)) =
      Circuit.eval (interp (devOps m U)) C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    rw [List.flatMap_cons, Circuit.eval_append, ih, Circuit.eval_cons, eval_mapWires',
      eval_substDev]
    rfl

/-- **Item QPE's program with controlled-`U` calls** has item QPE's operator for CEMM's devices
`controlled (U^{2^j})`. -/
theorem eval_qpeU (U : Op q) :
    (qpeU m q).eval (fun _ => U) = (qpeProgram m q).eval (devOps m U) :=
  eval_flatMap_subst U _

/-! ## Its queries -/

lemma queries_substDev :
    ∀ k (s : QSym (Fin m) (devSize m q) (devAccess m) k),
      Circuit.count (fun _ s => s.isRight) (substDev m q k s) =
        Sum.elim (fun _ => 0) (fun b : Σ j : Fin m, BoxSym (devSize m q j) (devAccess m j) k =>
          2 ^ (b.1 : ℕ)) s
  | _, Sum.inl g => rfl
  | _, Sum.inr ⟨j, BoxSym.fwd⟩ => by
    simp only [substDev, Circuit.count, List.countP_replicate]
    rfl
  | _, Sum.inr ⟨_, BoxSym.inv h⟩ => absurd h Bool.false_ne_true
  | _, Sum.inr ⟨_, BoxSym.ctrl h⟩ => absurd h Bool.false_ne_true
  | _, Sum.inr ⟨_, BoxSym.ctrlInv h _⟩ => absurd h Bool.false_ne_true

lemma count_mapWires {G : ℕ → Type} (p : ∀ k, G k → Bool) {k n : ℕ} (e : Fin k ↪ Fin n)
    (C : Circuit G k) : Circuit.count p (Circuit.mapWires e C) = Circuit.count p C := by
  unfold Circuit.count Circuit.mapWires
  rw [List.countP_map]
  rfl

lemma queries_flatMap_subst (C : Circuit (QSym (Fin m) (devSize m q) (devAccess m)) (m + q)) :
    Program.queries (C.flatMap fun i => Circuit.mapWires i.wires (substDev m q _ i.gate) :
        UProgram q (m + q)) =
      (C.map fun i => Sum.elim (fun _ => 0)
        (fun b : Σ j : Fin m, BoxSym (devSize m q j) (devAccess m j) i.arity => 2 ^ (b.1 : ℕ))
          i.gate).sum := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    simp only [Program.queries, Circuit.count] at ih ⊢
    rw [List.flatMap_cons, List.countP_append, ih, List.map_cons, List.sum_cons]
    congr 1
    have h1 := count_mapWires (fun _ s => s.isRight) i.wires (substDev m q _ i.gate)
    have h2 := queries_substDev (m := m) (q := q) _ i.gate
    simp only [Circuit.count] at h1 h2
    rw [h1, h2]

/-- **The queries of one run**: `2^m − 1` calls of controlled-`U`. -/
theorem queries_qpeU : (qpeU m q).queries = 2 ^ m - 1 := by
  rw [qpeU, queries_flatMap_subst, qpeProgram, List.map_append, List.map_append, List.sum_append,
    List.sum_append]
  have h1 : ((hLayer m q).map fun i => Sum.elim (fun _ => 0)
      (fun b : Σ j : Fin m, BoxSym (devSize m q j) (devAccess m j) i.arity => 2 ^ (b.1 : ℕ))
        i.gate).sum = 0 := by
    unfold hLayer Program.ofCircuit
    rw [List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rfl
  have h3 : ((iqft m q).map fun i => Sum.elim (fun _ => 0)
      (fun b : Σ j : Fin m, BoxSym (devSize m q j) (devAccess m j) i.arity => 2 ^ (b.1 : ℕ))
        i.gate).sum = 0 := by
    unfold iqft Program.ofCircuit
    rw [List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rfl
  have h2 : ((powers m q).map fun i => Sum.elim (fun _ => 0)
      (fun b : Σ j : Fin m, BoxSym (devSize m q j) (devAccess m j) i.arity => 2 ^ (b.1 : ℕ))
        i.gate).sum = ∑ j ∈ Finset.range m, 2 ^ j := by
    unfold powers
    rw [List.map_map]
    have : ((fun i : Instr (QSym (Fin m) (devSize m q) (devAccess m)) (m + q) =>
        Sum.elim (fun _ => 0)
          (fun b : Σ j : Fin m, BoxSym (devSize m q j) (devAccess m j) i.arity => 2 ^ (b.1 : ℕ))
            i.gate) ∘ devCall m q) = fun j : Fin m => 2 ^ (j : ℕ) := by
      funext j
      rfl
    rw [this, ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
    congr 1
    exact (List.ofFn_eq_map).symm
  rw [h1, h2, h3, zero_add, add_zero, Nat.geomSum_eq (le_refl 2), Nat.div_one]

end

end QCertBench.GAPPEDPE
