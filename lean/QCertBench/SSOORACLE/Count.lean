import QCertBench.SSOORACLE.SelSwap

/-!
# SSOORACLE: counting calls and gates of programs

Calls of each box, the gate count and the two-qubit property under `++`, `mapWires`, `ofCircuit`,
single box instructions and inverse programs (`qadj` swaps forward and inverse calls of `O_pos` and
`U_b`, `calls_inverse`). Counts of `Y` (`calls_yProg`, `gateCount_yProg`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {n p N : ℕ}

lemma gD_injective {wk : ℕ} : Function.Injective (gD (n := n) (wk := wk)) := fun a b h =>
  Fin.ext (by simpa [gD] using congrArg Fin.val h)

/-! ## Calls -/

lemma calls_append (i : Box) (c : Call) (P Q : Program Box (size n p) access N) :
    Program.calls i c (P ++ Q) = Program.calls i c P + Program.calls i c Q := by
  unfold Program.calls Circuit.count
  exact List.countP_append ..

lemma calls_mapWires {M : ℕ} (i : Box) (c : Call) (f : Fin M ↪ Fin N)
    (P : Program Box (size n p) access M) :
    Program.calls i c (P.mapWires f) = Program.calls i c P :=
  AE.count_mapWires _ f P

lemma calls_ofCircuit (i : Box) (c : Call) (C : Circuit Gate N) :
    Program.calls i c (Program.ofCircuit C : Program Box (size n p) access N) = 0 := by
  unfold Program.calls Circuit.count Program.ofCircuit
  rw [List.countP_eq_zero]
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simp

/-- How `qadj` changes the kind of a call. -/
def cadj : Box → Call → Call
  | Box.val, c => c
  | _, Call.fwd => Call.inv
  | _, Call.inv => Call.fwd
  | _, c => c

lemma call_badj : ∀ (i : Box) {j : ℕ} (s : BoxSym (size n p i) (access i) j),
    (badj i s).call = cadj i s.call
  | Box.val, _, BoxSym.fwd => rfl
  | Box.val, _, BoxSym.inv _ => rfl
  | Box.val, _, BoxSym.ctrl _ => rfl
  | Box.val, _, BoxSym.ctrlInv _ _ => rfl
  | Box.pos, _, BoxSym.fwd => rfl
  | Box.pos, _, BoxSym.inv _ => rfl
  | Box.pos, _, BoxSym.ctrl _ => rfl
  | Box.pos, _, BoxSym.ctrlInv _ _ => rfl
  | Box.ub, _, BoxSym.fwd => rfl
  | Box.ub, _, BoxSym.inv _ => rfl
  | Box.ub, _, BoxSym.ctrl _ => rfl
  | Box.ub, _, BoxSym.ctrlInv _ _ => rfl

lemma cadj_eq_iff (i : Box) (x c : Call) : cadj i x = c ↔ x = cadj i c := by
  cases i <;> cases x <;> cases c <;> decide

/-- **Calls of an inverse program**: forward and inverse calls of `O_pos` and `U_b` swap. -/
lemma calls_inverse (i : Box) (c : Call) (P : Program Box (size n p) access N) :
    Program.calls i c (Circuit.inverse qadj P) = Program.calls i (cadj i c) P := by
  unfold Program.calls Circuit.count Circuit.inverse
  rw [List.countP_reverse, List.countP_map]
  apply List.countP_congr
  rintro ⟨g, e⟩ -
  rcases g with g | ⟨b, s⟩
  · simp [qadj]
  · simp only [Function.comp_apply, qadj, Sum.elim_inr, decide_eq_true_eq, call_badj]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, (cadj_eq_iff _ _ _).1 h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, (cadj_eq_iff _ _ _).2 h⟩

/-! ## Gates -/

lemma gateCount_append (P Q : Program Box (size n p) access N) :
    gateCount (P ++ Q) = gateCount P + gateCount Q := by
  unfold gateCount Circuit.count
  exact List.countP_append ..

lemma gateCount_mapWires {M : ℕ} (f : Fin M ↪ Fin N) (P : Program Box (size n p) access M) :
    gateCount (P.mapWires f) = gateCount P :=
  AE.count_mapWires _ f P

lemma gateCount_ofCircuit (C : Circuit Gate N) :
    gateCount (Program.ofCircuit C : Program Box (size n p) access N) = Circuit.size C := by
  unfold gateCount Circuit.count Program.ofCircuit Circuit.size
  rw [List.countP_map]
  exact List.countP_eq_length.2 fun _ _ => rfl

lemma gateCount_inverse (P : Program Box (size n p) access N) :
    gateCount (Circuit.inverse qadj P) = gateCount P := by
  unfold gateCount Circuit.count Circuit.inverse
  rw [List.countP_reverse, List.countP_map]
  apply List.countP_congr
  rintro ⟨g, e⟩ -
  rcases g with g | ⟨b, s⟩ <;> rfl

lemma gateCount_single (i : Instr (QSym Box (size n p) access) N) :
    gateCount [i] = if isGate i.gate = true then 1 else 0 := by
  simp [gateCount, Circuit.count]

/-! ## Two-qubit gates -/

lemma gatesTwoQubit_append {P Q : Program Box (size n p) access N} (hP : GatesTwoQubit P)
    (hQ : GatesTwoQubit Q) : GatesTwoQubit (P ++ Q) := by
  intro i hi
  rcases List.mem_append.1 hi with h | h
  · exact hP i h
  · exact hQ i h

lemma gatesTwoQubit_mapWires {M : ℕ} (f : Fin M ↪ Fin N) {P : Program Box (size n p) access M}
    (hP : GatesTwoQubit P) : GatesTwoQubit (P.mapWires f) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact hP j hj

lemma gatesTwoQubit_ofCircuit {C : Circuit Gate N} (hC : MCGATE.TwoQubit C) :
    GatesTwoQubit (Program.ofCircuit C : Program Box (size n p) access N) := by
  intro i hi _
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact hC j hj

lemma gatesTwoQubit_inverse {P : Program Box (size n p) access N} (hP : GatesTwoQubit P) :
    GatesTwoQubit (Circuit.inverse qadj P) := by
  intro i hi hg
  rw [Circuit.inverse, List.mem_reverse] at hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  refine hP j hj ?_
  rcases j with ⟨g, e⟩
  rcases g with g | ⟨b, s⟩
  · rfl
  · exact absurd hg (by simp [isGate, qadj])

lemma gatesTwoQubit_box {j : ℕ} (b : Σ i : Box, BoxSym (size n p i) (access i) j)
    (e : Fin j ↪ Fin N) : GatesTwoQubit ([⟨Sum.inr b, e⟩] : Program Box (size n p) access N) := by
  intro i hi hg
  rw [List.mem_singleton] at hi
  subst hi
  exact absurd hg (by simp [isGate])

/-! ## Gate circuits -/

lemma size_cnotC_le (s t : Fin N) : Circuit.size (ARITH.cnotC s t) ≤ 1 := by
  by_cases h : s = t
  · simp [ARITH.cnotC, h, Circuit.size]
  · rw [MCGATE.size_cnotC h]

lemma size_ctrlC_le (g : Gate 1) (s t : Fin N) : Circuit.size (MCGATE.ctrlC g s t) ≤ 1 := by
  by_cases h : s = t
  · simp [MCGATE.ctrlC, h, Circuit.size]
  · rw [MCGATE.size_ctrlC g h]

lemma size_ncToffoli_le (a b t : Fin N) : Circuit.size (MCGATE.ncToffoli a b t) ≤ 16 := by
  unfold MCGATE.ncToffoli
  simp only [MCGATE.size_append, MCGATE.size_oneC]
  have h1 := size_cnotC_le b t
  have h2 := size_cnotC_le a t
  have h3 := size_cnotC_le a b
  omega

lemma size_toffLayer_le {m : ℕ} (c : Fin N) (a b : Fin m → Fin N) (L : List (Fin m)) :
    Circuit.size (toffLayer c a b L) ≤ 16 * L.length := by
  induction L with
  | nil => simp [toffLayer, Circuit.size]
  | cons i L ih =>
    rw [toffLayer, List.flatMap_cons, MCGATE.size_append]
    have := size_ncToffoli_le c (a i) (b i)
    rw [show L.flatMap (fun i => MCGATE.ncToffoli c (a i) (b i)) = toffLayer c a b L from rfl]
    simp only [List.length_cons]
    omega

lemma twoQubit_toffLayer {m : ℕ} (c : Fin N) (a b : Fin m → Fin N) (L : List (Fin m)) :
    MCGATE.TwoQubit (toffLayer c a b L) :=
  MCGATE.twoQubit_flatMap L _ fun _ _ => MCGATE.twoQubit_ncToffoli _ _ _

lemma size_tailC_le : Circuit.size (tailC n) ≤ 16 * n + 2 := by
  rw [tailC, MCGATE.size_append, MCGATE.size_append, MCGATE.size_oneC]
  have h1 := size_toffLayer_le (yt n) yj yr (List.finRange n)
  have h2 := size_ctrlC_le Gate.X (yb n) (yt n)
  rw [List.length_finRange] at h1
  omega

lemma twoQubit_tailC : MCGATE.TwoQubit (tailC n) := by
  rw [tailC, MCGATE.twoQubit_append, MCGATE.twoQubit_append]
  exact ⟨⟨twoQubit_toffLayer _ _ _ _, MCGATE.twoQubit_oneC _ _⟩, MCGATE.twoQubit_ctrlC _ _ _⟩

/-! ## `Y` -/

lemma calls_gBlock (i : Box) (c : Call) :
    Program.calls i c (gBlock n p) = if i = Box.pos ∧ (c = Call.fwd ∨ c = Call.inv) then 1 else 0 := by
  rw [gBlock, calls_append, calls_append, calls_ofCircuit]
  cases i <;> cases c <;> rfl

lemma calls_yProg (d : ℕ) (i : Box) (c : Call) :
    Program.calls i c (yProg n p d) =
      if i = Box.pos ∧ c = Call.fwd then 2 else if i = Box.pos ∧ c = Call.inv then 1 else 0 := by
  rw [yProg, calls_append, calls_append, calls_append, calls_ofCircuit, calls_ofCircuit,
    calls_mapWires, calls_gBlock]
  cases i <;> cases c <;> rfl

lemma gateCount_gBlock : gateCount (gBlock n p) ≤ 16 * n := by
  rw [gBlock, gateCount_append, gateCount_append, gateCount_ofCircuit, gateCount_single,
    gateCount_single]
  simp only [isGate, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  have := size_toffLayer_le (gt n) gG gr (List.finRange n)
  rw [List.length_finRange] at this
  omega

lemma gatesTwoQubit_gBlock : GatesTwoQubit (gBlock n p) := by
  rw [gBlock]
  exact gatesTwoQubit_append (gatesTwoQubit_append (gatesTwoQubit_box _ _)
    (gatesTwoQubit_ofCircuit (twoQubit_toffLayer _ _ _ _))) (gatesTwoQubit_box _ _)

lemma gateCount_yProg {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) :
    gateCount (yProg n p d) ≤ 230 * n + 5 := by
  rw [yProg, gateCount_append, gateCount_append, gateCount_append, gateCount_ofCircuit,
    gateCount_ofCircuit, gateCount_single, gateCount_mapWires, MCGATE.size_mapWires,
    MCGATE.size_mapWires]
  simp only [isGate, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, add_zero]
  have h1 := size_prepCirc (n := n) hd hdn
  have h2 := gateCount_gBlock (n := n) (p := p)
  have h3 := size_tailC_le (n := n)
  omega

lemma gatesTwoQubit_yProg (d : ℕ) : GatesTwoQubit (yProg n p d) := by
  rw [yProg]
  exact gatesTwoQubit_append (gatesTwoQubit_append (gatesTwoQubit_append
    (gatesTwoQubit_ofCircuit (MCGATE.twoQubit_mapWires _ (twoQubit_prepCirc n d)))
    (gatesTwoQubit_box _ _)) (gatesTwoQubit_mapWires _ gatesTwoQubit_gBlock))
    (gatesTwoQubit_ofCircuit (MCGATE.twoQubit_mapWires _ twoQubit_tailC))

end

end QCertBench.SSOORACLE
