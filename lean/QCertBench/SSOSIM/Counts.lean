import QCertBench.SSOSIM.Subst

/-!
# SSOSIM: the counts of a run (proof module)

Claim (2) of block `ssosim` (exact calls, queries) and the first parts of block `ssogates` (two-qubit gates, the
exact-form gate bound): a segment program makes `2K` controlled and `K` controlled inverse calls of `select`
(block `taylorgates` (1)), each replaced by a program with block `ssooracle`'s 14 calls and at most
`4000(n + 1) + 70 C_M` gates; the segment's own gates are at most `480K + 80` (block `taylorgates` (2), `m = 5`).
-/

namespace QCertBench.SSOSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.SSOORACLE (Box size access sys callCount gateCount GatesTwoQubit isGate)

noncomputable section

variable {n p wk : ℕ}

/-- `K ≥ 1` (TAYLORGATES's `Order`). -/
lemma one_le_order (d : ℕ) (κ : ℝ) {ε : ℝ} (hε : 0 < ε) : 1 ≤ order d κ ε :=
  (TAYLORGATES.statement.2.2.2.2.2.1.1 _ _ (by linarith)).1

/-- A segment makes no uncontrolled call. -/
lemma noPlain_segT (K r : ℕ) (α t : ℝ) :
    ∀ i ∈ TAYLORGATES.segT 5 (sys n) K r α t, NoPlain i.gate :=
  noPlain_of_calls _ (TAYLORGATES.calls_segOf (n := sys n) _ TAYLORSIM.Box.selH Call.fwd)
    (TAYLORGATES.calls_segOf (n := sys n) _ TAYLORSIM.Box.selH Call.inv)

lemma calls_segT_ctrl (K r : ℕ) (α t : ℝ) :
    Circuit.count (callP Call.ctrl) (TAYLORGATES.segT 5 (sys n) K r α t) = 2 * K :=
  TAYLORGATES.calls_segOf (n := sys n) _ TAYLORSIM.Box.selH Call.ctrl

lemma calls_segT_ctrlInv (K r : ℕ) (α t : ℝ) :
    Circuit.count (callP Call.ctrlInv) (TAYLORGATES.segT 5 (sys n) K r α t) = K :=
  TAYLORGATES.calls_segOf (n := sys n) _ TAYLORSIM.Box.selH Call.ctrlInv

/-- **The calls of a substituted segment**: `3K` times those of one select program. -/
theorem calls_substW_segT {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)}
    (hc : ∀ i c, Program.calls i c CS = callCount i c) (hci : ∀ i c, Program.calls i c CSi = callCount i c)
    (K r : ℕ) (α t : ℝ) (i : Box) (c : Call) :
    Program.calls i c (MCGATE.substW (repl CS CSi) (TAYLORGATES.segT 5 (sys n) K r α t)) =
      3 * K * callCount i c := by
  set q : ∀ k, QSym Box (size n p) access k → Bool :=
    fun _ s => Sum.elim (fun _ => false) (fun b => decide (b.1 = i ∧ b.2.call = c)) s
  have h := count_substW_repl (CS := CS) (CSi := CSi) q _ (noPlain_segT K r α t)
  have h0 : Circuit.count (gateP q) (TAYLORGATES.segT 5 (sys n) K r α t) = 0 :=
    List.countP_eq_zero.2 fun x _ => by
      obtain ⟨g, w⟩ := x
      rcases g with g | b <;> simp [gateP, q]
  have hc' : Circuit.count q CS = callCount i c := hc i c
  have hci' : Circuit.count q CSi = callCount i c := hci i c
  change Circuit.count q _ = _
  rw [h, h0, calls_segT_ctrl, calls_segT_ctrlInv, hc', hci']
  ring

/-- A program with the calls `callCount` makes 14 queries. -/
lemma queries_of_calls {N : ℕ} {P : OProg n p N} (h : ∀ i c, Program.calls i c P = callCount i c) :
    Program.queries P = 14 := by
  rw [queries_eq_sum]
  simp only [h]
  rfl

/-- **The queries of a substituted segment**: `42K`. -/
theorem queries_substW_segT {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)}
    (hc : ∀ i c, Program.calls i c CS = callCount i c) (hci : ∀ i c, Program.calls i c CSi = callCount i c)
    (K r : ℕ) (α t : ℝ) :
    Program.queries (MCGATE.substW (repl CS CSi) (TAYLORGATES.segT 5 (sys n) K r α t)) = 42 * K := by
  set q : ∀ k, QSym Box (size n p) access k → Bool := fun _ s => s.isRight
  have h := count_substW_repl (CS := CS) (CSi := CSi) q _ (noPlain_segT K r α t)
  have h0 : Circuit.count (gateP q) (TAYLORGATES.segT 5 (sys n) K r α t) = 0 :=
    List.countP_eq_zero.2 fun x _ => by
      obtain ⟨g, w⟩ := x
      rcases g with g | b <;> simp [gateP, q]
  have hc' : Circuit.count q CS = 14 := queries_of_calls hc
  have hci' : Circuit.count q CSi = 14 := queries_of_calls hci
  change Circuit.count q _ = _
  rw [h, h0, calls_segT_ctrl, calls_segT_ctrlInv, hc', hci']
  ring

/-- **The gates of a substituted segment**: the segment's own gates, plus `CS`'s per controlled call and
`CSi`'s per controlled inverse call. -/
theorem gates_substW_segT (CS CSi : OProg n p ((1 + (5 + sys n)) + wk)) (K r : ℕ) (α t : ℝ) :
    gateCount (MCGATE.substW (repl CS CSi) (TAYLORGATES.segT 5 (sys n) K r α t)) =
      TAYLORGATES.gates (TAYLORGATES.segT 5 (sys n) K r α t) + 2 * K * gateCount CS + K * gateCount CSi := by
  set q : ∀ k, QSym Box (size n p) access k → Bool := fun _ s => isGate s
  have h := count_substW_repl (CS := CS) (CSi := CSi) q _ (noPlain_segT K r α t)
  have hg : gateP q = fun _ s => s.isLeft := by
    funext k s
    rcases s with g | b <;> rfl
  change Circuit.count q _ = _
  rw [h, hg, calls_segT_ctrl, calls_segT_ctrlInv]
  rfl

/-- **The gate bound of one segment program**, for `K ≥ 1`. -/
theorem gates_substW_segT_le {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)} {G : ℕ}
    (hc : gateCount CS ≤ G) (hci : gateCount CSi ≤ G) {K : ℕ} (hK : 1 ≤ K) (r : ℕ) (α t : ℝ) :
    gateCount (MCGATE.substW (repl CS CSi) (TAYLORGATES.segT 5 (sys n) K r α t)) ≤
      3 * K * G + (480 * K + 80) := by
  rw [gates_substW_segT]
  have hseg := ((TAYLORGATES.statement.2.2.2.1 K 5 (sys n)
    (TAYLORGATES.prepCirc (TAYLORGATES.xSeg 5 α t r) (TAYLORGATES.comp (TAYLORGATES.xSeg 5 α t r) K) K 5)).2
    hK (TAYLORGATES.size_prepCirc _ _ _ _) (TAYLORGATES.twoQubit_prepCirc _ _ _ _)).2.1
  have h1 : TAYLORGATES.gates (TAYLORGATES.segT 5 (sys n) K r α t) ≤ 480 * K + 80 := by
    have : 80 * (5 + 1) * K + 80 = 480 * K + 80 := by ring
    rw [← this]
    exact hseg
  have h2 : 2 * K * gateCount CS ≤ 2 * K * G := Nat.mul_le_mul_left _ hc
  have h3 : K * gateCount CSi ≤ K * G := Nat.mul_le_mul_left _ hci
  nlinarith

/-- **Every gate of a segment program acts on at most two qubits**, for `K ≥ 1`. -/
theorem gatesTwoQubit_substW_segT {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)}
    (hc : GatesTwoQubit CS) (hci : GatesTwoQubit CSi) {K : ℕ} (hK : 1 ≤ K) (r : ℕ) (α t : ℝ) :
    GatesTwoQubit (MCGATE.substW (repl CS CSi) (TAYLORGATES.segT 5 (sys n) K r α t)) :=
  gatesTwoQubit_substW_repl hc hci _
    ((TAYLORGATES.statement.2.2.2.1 K 5 (sys n)
      (TAYLORGATES.prepCirc (TAYLORGATES.xSeg 5 α t r) (TAYLORGATES.comp (TAYLORGATES.xSeg 5 α t r) K) K 5)).2
      hK (TAYLORGATES.size_prepCirc _ _ _ _) (TAYLORGATES.twoQubit_prepCirc _ _ _ _)).1

/-! ## A run -/

namespace Impl

variable (I : Impl n p) {d CM : ℕ} {code : Sparse.ValueCode p} {κ ε : ℝ}

/-- The calls of a run (claim (2) of block `ssosim`). -/
theorem calls_eq (hI : I.IsValid d CM code κ ε) (t : ℕ → ℝ) (i : Box) (c : Call) :
    I.calls d κ ε t i c = runCallCount (order d κ ε) (totalSegs d κ ε) i c := by
  have hseg : ∀ j ∈ Finset.Icc 1 (steps κ ε),
      segs d κ ε j * Program.calls i c (I.seg d κ ε j (t j)) =
        segs d κ ε j * (3 * order d κ ε * callCount i c) := fun j hj => by
    rw [Impl.seg, calls_substW_segT (hI.2 j hj).1 (hI.2 j hj).2.1]
  rw [Impl.calls, Finset.sum_congr rfl hseg, ← Finset.sum_mul, hI.1.1 i c]
  change _ + totalSegs d κ ε * _ = _
  cases i <;> cases c <;> simp [runCallCount, callCount] <;> ring

/-- The queries of a run: `42KR + 1`. -/
theorem queries_eq (hI : I.IsValid d CM code κ ε) (t : ℕ → ℝ) :
    I.queries d κ ε t = 42 * order d κ ε * totalSegs d κ ε + 1 := by
  have hseg : ∀ j ∈ Finset.Icc 1 (steps κ ε),
      segs d κ ε j * Program.queries (I.seg d κ ε j (t j)) = segs d κ ε j * (42 * order d κ ε) :=
    fun j hj => by rw [Impl.seg, queries_substW_segT (hI.2 j hj).1 (hI.2 j hj).2.1]
  have hs : Program.queries I.start = 1 := by
    rw [queries_eq_sum]
    simp only [hI.1.1]
    rfl
  rw [Impl.queries, Finset.sum_congr rfl hseg, ← Finset.sum_mul, hs]
  change 1 + totalSegs d κ ε * _ = _
  ring

/-- The gates of a run: at most `R(3K(4000(n + 1) + 70 C_M) + 480K + 80) + 2`. -/
theorem gates_le (hI : I.IsValid d CM code κ ε) (hε : 0 < ε) (t : ℕ → ℝ) :
    I.gates d κ ε t ≤
      totalSegs d κ ε * (3 * order d κ ε * (4000 * (n + 1) + 70 * CM) + (480 * order d κ ε + 80)) + 2 := by
  have hseg : ∀ j ∈ Finset.Icc 1 (steps κ ε),
      segs d κ ε j * gateCount (I.seg d κ ε j (t j)) ≤
        segs d κ ε j * (3 * order d κ ε * (4000 * (n + 1) + 70 * CM) + (480 * order d κ ε + 80)) :=
    fun j hj => Nat.mul_le_mul_left _
      (gates_substW_segT_le (hI.2 j hj).2.2.1 (hI.2 j hj).2.2.2.1 (one_le_order d κ hε) _ _ _)
  rw [Impl.gates, hI.1.2.1]
  have := Finset.sum_le_sum hseg
  rw [← Finset.sum_mul] at this
  change 2 + _ ≤ totalSegs d κ ε * _ + 2
  rw [show totalSegs d κ ε = ∑ j ∈ Finset.Icc 1 (steps κ ε), segs d κ ε j from rfl]
  omega

/-- Every gate of the start program and of every segment program acts on at most two qubits. -/
theorem gatesTwoQubit (hI : I.IsValid d CM code κ ε) (hε : 0 < ε) :
    GatesTwoQubit I.start ∧ ∀ j ∈ Finset.Icc 1 (steps κ ε), ∀ t : ℝ, GatesTwoQubit (I.seg d κ ε j t) :=
  ⟨hI.1.2.2.1, fun j hj _ =>
    gatesTwoQubit_substW_segT (hI.2 j hj).2.2.2.2.1 (hI.2 j hj).2.2.2.2.2.1 (one_le_order d κ hε) _ _ _⟩

end Impl

end

end QCertBench.SSOSIM
