import QCertBench.SSOSIM.Channel

/-!
# SSOSIM: the segment programs over the oracles (proof module)

The calls of a TAYLORGATES segment replaced by block `ssooracle`'s programs (`repl`, item MCGATE's `substW`):
* `cleanImpl_substW_of_mem`: substitution with clean work needs clean replacements only for the symbols that occur
  (MCGATE's `cleanImpl_substW` asks it for every symbol); a segment makes no uncontrolled call (`noPlain_of_calls`),
  so `cleanImpl_seg`: the substituted segment implements the segment's operator for the box `select`;
* `count_substW_repl`: every count of a substituted segment is the count on its gates plus `CS`'s count per
  controlled call and `CSi`'s per controlled inverse call;
* `queries_eq_sum`: the queries of a program are its calls summed over the boxes and the ways;
* `gatesTwoQubit_substW_repl`: gates on at most two qubits stay so.
-/

namespace QCertBench.SSOSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.SSOORACLE (Box size access sys callCount gateCount GatesTwoQubit isGate)

noncomputable section

/-- **Substitution with clean work** where only the symbols that occur have clean replacements. -/
theorem cleanImpl_substW_of_mem {G G' : ℕ → Type} {I : ∀ k, G k → Op k} {I' : ∀ k, G' k → Op k} {w : ℕ}
    (f : ∀ k, G k → Circuit G' (k + w)) {N : ℕ} :
    ∀ C : Circuit G N, (∀ i ∈ C, MCGATE.CleanImpl I' (f i.arity i.gate) (I i.arity i.gate)) →
      MCGATE.CleanImpl I' (MCGATE.substW f C) (Circuit.eval I C)
  | [], _ => MCGATE.cleanImpl_nil' I'
  | i :: C, hf => by
    rw [MCGATE.substW_cons, Circuit.eval_cons]
    exact MCGATE.cleanImpl_append I' (MCGATE.cleanImpl_place I' i.wires _ (hf i List.mem_cons_self))
      (cleanImpl_substW_of_mem f C fun j hj => hf j (List.mem_cons_of_mem _ hj))

variable {n p wk : ℕ}

/-- The symbol is a gate, a controlled call or a controlled inverse call (no uncontrolled call). -/
def NoPlain {k : ℕ} (s : SegSym n k) : Prop :=
  Sum.elim (fun _ => True) (fun b => b.2.call = Call.ctrl ∨ b.2.call = Call.ctrlInv) s

/-- A segment program without uncontrolled calls of `select(H)` has only symbols `NoPlain`. -/
lemma noPlain_of_calls {N : ℕ} (C : Circuit (SegSym n) N)
    (h₁ : Program.calls TAYLORSIM.Box.selH Call.fwd C = 0)
    (h₂ : Program.calls TAYLORSIM.Box.selH Call.inv C = 0) : ∀ i ∈ C, NoPlain i.gate := by
  intro i hi
  have e₁ := (List.countP_eq_zero.1 h₁) i hi
  have e₂ := (List.countP_eq_zero.1 h₂) i hi
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨b, s⟩
  · trivial
  · cases b
    simp only [Sum.elim_inr, true_and, decide_eq_true_eq] at e₁ e₂
    show s.call = Call.ctrl ∨ s.call = Call.ctrlInv
    cases hs : s.call <;> simp_all

/-- A gate on the first wires of `k + wk` implements the gate with clean work. -/
lemma cleanImpl_gateProg (O : ∀ i, Op (size n p i)) {k : ℕ} (g : Gate k) :
    MCGATE.CleanImpl (interp O) ([⟨Sum.inl g, Fin.castAddEmb wk⟩] : OProg n p (k + wk)) g.mat := by
  intro ψ
  show act (Circuit.eval (interp O) [⟨Sum.inl g, Fin.castAddEmb wk⟩]) _ = _
  rw [Circuit.eval_cons, Circuit.eval, Matrix.one_mul, Instr.eval]
  show act (embed (Fin.castAddEmb wk) g.mat) _ = _
  rw [DENSITY.embed_castAddEmb_eq_kron, LTQLSP.act_kron, act_one]
  rfl

/-- One replaced symbol implements the symbol's operator for the box `Osel`. -/
lemma cleanImpl_repl (O : ∀ i, Op (size n p i)) {Osel : Op (5 + sys n)}
    {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)}
    (hCS : MCGATE.CleanImpl (interp O) CS (controlled Osel))
    (hCSi : MCGATE.CleanImpl (interp O) CSi (controlled Oselᴴ)) {k : ℕ} (s : SegSym n k)
    (hs : NoPlain s) :
    MCGATE.CleanImpl (interp O) (repl CS CSi k s) (interp (TAYLORSIM.boxes Osel) k s) := by
  rcases s with g | ⟨b, s⟩
  · exact cleanImpl_gateProg O g
  · cases b
    cases s with
    | fwd => simp [NoPlain, BoxSym.call] at hs
    | inv h => simp [NoPlain, BoxSym.call] at hs
    | ctrl h => exact hCS
    | ctrlInv h h' => exact hCSi

/-- **The substituted segment implements the segment** for the box `Osel`, with clean work. -/
theorem cleanImpl_seg (O : ∀ i, Op (size n p i)) {Osel : Op (5 + sys n)}
    {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)}
    (hCS : MCGATE.CleanImpl (interp O) CS (controlled Osel))
    (hCSi : MCGATE.CleanImpl (interp O) CSi (controlled Oselᴴ)) {N : ℕ} (C : Circuit (SegSym n) N)
    (hC : ∀ i ∈ C, NoPlain i.gate) :
    MCGATE.CleanImpl (interp O) (MCGATE.substW (repl CS CSi) C)
      (Program.eval (TAYLORSIM.boxes Osel) C) :=
  cleanImpl_substW_of_mem (repl CS CSi) C fun i hi => cleanImpl_repl O hCS hCSi i.gate (hC i hi)

/-! ## Counts -/

lemma count_cons {G : ℕ → Type} {N : ℕ} (q : ∀ k, G k → Bool) (i : Instr G N) (C : Circuit G N) :
    Circuit.count q (i :: C) = Circuit.count q C + if q i.arity i.gate then 1 else 0 :=
  List.countP_cons

lemma count_append' {G : ℕ → Type} {N : ℕ} (q : ∀ k, G k → Bool) (C₁ C₂ : Circuit G N) :
    Circuit.count q (C₁ ++ C₂) = Circuit.count q C₁ + Circuit.count q C₂ :=
  List.countP_append

/-- The predicate of TAYLORSIM's calls of `select(H)` in the way `c`. -/
def callP (c : Call) : ∀ k, SegSym n k → Bool :=
  fun _ s => Sum.elim (fun _ => false) (fun b => decide (b.1 = TAYLORSIM.Box.selH ∧ b.2.call = c)) s

/-- The count `q` on the gates of a segment program. -/
def gateP (q : ∀ k, QSym Box (size n p) access k → Bool) : ∀ k, SegSym n k → Bool :=
  fun k s => Sum.elim (fun g => q k (Sum.inl g)) (fun _ => false) s

lemma count_repl {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)} (q : ∀ k, QSym Box (size n p) access k → Bool)
    {k : ℕ} (s : SegSym n k) (hs : NoPlain s) :
    Circuit.count q (repl CS CSi k s) =
      (if gateP q k s then 1 else 0) + (if callP Call.ctrl k s then 1 else 0) * Circuit.count q CS +
        (if callP Call.ctrlInv k s then 1 else 0) * Circuit.count q CSi := by
  rcases s with g | ⟨b, s⟩
  · simp only [repl, gateP, callP, Sum.elim_inl, Circuit.count, List.countP_singleton]
    by_cases h : q k (Sum.inl g) = true <;> simp [h]
  · cases b
    cases s with
    | fwd => simp [NoPlain, BoxSym.call] at hs
    | inv h => simp [NoPlain, BoxSym.call] at hs
    | ctrl h =>
      simp [repl, gateP, callP, BoxSym.call]
      rfl
    | ctrlInv h h' =>
      simp [repl, gateP, callP, BoxSym.call]
      rfl

/-- **Counting in a substituted segment.** -/
theorem count_substW_repl {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)}
    (q : ∀ k, QSym Box (size n p) access k → Bool) {N : ℕ} :
    ∀ C : Circuit (SegSym n) N, (∀ i ∈ C, NoPlain i.gate) →
      Circuit.count q (MCGATE.substW (repl CS CSi) C) =
        Circuit.count (gateP q) C + Circuit.count (callP Call.ctrl) C * Circuit.count q CS +
          Circuit.count (callP Call.ctrlInv) C * Circuit.count q CSi
  | [], _ => by simp [MCGATE.substW, Circuit.count]
  | i :: C, hC => by
    rw [MCGATE.substW_cons, count_append', AE.count_mapWires, count_repl q i.gate (hC i List.mem_cons_self),
      count_substW_repl q C fun j hj => hC j (List.mem_cons_of_mem _ hj), count_cons, count_cons, count_cons]
    split_ifs <;> ring

lemma count_callP (c : Call) {N : ℕ} (C : Circuit (SegSym n) N) :
    Circuit.count (callP c) C = Program.calls TAYLORSIM.Box.selH c C := rfl

/-- **The queries of a program** are its calls summed over the boxes and the ways. -/
theorem queries_eq_sum {N : ℕ} :
    ∀ P : OProg n p N, Program.queries P =
      (Program.calls Box.val Call.fwd P + Program.calls Box.val Call.inv P +
          Program.calls Box.val Call.ctrl P + Program.calls Box.val Call.ctrlInv P) +
        (Program.calls Box.pos Call.fwd P + Program.calls Box.pos Call.inv P +
          Program.calls Box.pos Call.ctrl P + Program.calls Box.pos Call.ctrlInv P) +
        (Program.calls Box.ub Call.fwd P + Program.calls Box.ub Call.inv P +
          Program.calls Box.ub Call.ctrl P + Program.calls Box.ub Call.ctrlInv P)
  | [] => rfl
  | i :: P => by
    have ih := queries_eq_sum P
    unfold Program.queries Program.calls at ih ⊢
    simp only [count_cons]
    rw [ih]
    obtain ⟨g, w⟩ := i
    rcases g with g | ⟨b, s⟩
    · simp
    · cases b <;> cases s <;> simp [BoxSym.call] <;> ring

/-- **Gates on at most two qubits** stay so under the replacement. -/
theorem gatesTwoQubit_substW_repl {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)}
    (hCS : GatesTwoQubit CS) (hCSi : GatesTwoQubit CSi) {N : ℕ} (C : Circuit (SegSym n) N)
    (hC : TAYLORGATES.GateArity2 C) : GatesTwoQubit (MCGATE.substW (repl CS CSi) C) := by
  intro i hi hg
  obtain ⟨i₀, hi₀, hi'⟩ := List.mem_flatMap.1 hi
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.1 hi'
  obtain ⟨g, w⟩ := i₀
  rcases g with g | ⟨b, s⟩
  · simp only [repl, List.mem_singleton] at hi₁
    subst hi₁
    exact hC _ hi₀ rfl
  · cases b
    cases s with
    | fwd => simp [repl] at hi₁
    | inv h => simp [repl] at hi₁
    | ctrl h => exact hCS i₁ hi₁ hg
    | ctrlInv h h' => exact hCSi i₁ hi₁ hg

end

end QCertBench.SSOSIM
