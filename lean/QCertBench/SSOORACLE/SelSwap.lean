import QCertBench.SSOORACLE.SelE

/-!
# SSOORACLE: controlled swaps (factors F3 and F6)

The Fredkin gate `CNOT(b → a) · Toffoli(c, a → b) · CNOT(b → a)` swaps the wires `a`, `b` when the
wire `c` is `1` (`act_fred`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- **The Fredkin gate** with control `c` on the wires `a`, `b`. -/
def fred {N : ℕ} (c a b : Fin N) : Circuit Gate N :=
  cnot b a ++ MCGATE.ncToffoli c a b ++ cnot b a

/-- `y` with the bits on `a` and `b` exchanged. -/
def swapAt {N : ℕ} (a b : Fin N) (y : Qubits N) : Qubits N :=
  Function.update (Function.update y a (y b)) b (y a)

lemma act_fred {N : ℕ} {c a b : Fin N} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (y : Qubits N) :
    act (MBU.gateOp (fred c a b)) (ket y) = ket (if y c = 1 then swapAt a b y else y) := by
  rw [fred, MBU.gateOp, Circuit.eval_append, Circuit.eval_append, AA.act_mul_apply,
    AA.act_mul_apply]
  show act (MBU.gateOp (cnot b a)) (act (MBU.gateOp (MCGATE.ncToffoli c a b))
    (act (MBU.gateOp (cnot b a)) (ket y))) = _
  rw [act_cnot (Ne.symm hab), MCGATE.gateOp_ncToffoli_perm hca hcb hab, MCGATE.act_perm_ket,
    act_cnot (Ne.symm hab)]
  congr 1
  unfold EXACTUNIV.toffMap
  have hya : Function.update y a (y a + y b) c = y c := Function.update_of_ne hca _ _
  rw [hya]
  funext j
  rcases EXACTUNIV.fin2_cases (y c) with hc | hc
  · have h1 : ¬(y c = 1 ∧ Function.update y a (y a + y b) a = 1) := fun h => by
      rw [hc] at h
      exact absurd h.1 (by decide)
    have h2 : ¬(y c = 1) := by
      rw [hc]
      decide
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hj : j = a
    · subst hj
      simp only [Function.update_self, Function.update_of_ne hab.symm]
      rw [add_assoc, fin2_add_self, add_zero]
    · simp only [Function.update_of_ne hj]
  · rw [ite_eq_left hc]
    rcases EXACTUNIV.fin2_cases (y a) with ha | ha <;> rcases EXACTUNIV.fin2_cases (y b) with hb | hb
    all_goals
      by_cases hja : j = a
      · subst hja
        simp [swapAt, Function.update_of_ne hab, Function.update_of_ne hab.symm, ha, hb, hc]
      · by_cases hjb : j = b
        · subst hjb
          simp [swapAt, Function.update_of_ne hab, Function.update_of_ne hab.symm, ha, hb, hc]
        · simp [swapAt, Function.update_of_ne hja, Function.update_of_ne hjb, ha, hb, hc]


lemma fill_swapAt {k N : ℕ} (e : Fin k ↪ Fin N) (a b : Fin k) (z : Qubits N) :
    fill e (swapAt a b (z ∘ e)) z = swapAt (e a) (e b) z := by
  apply fill_eq_of
  · intro i
    simp only [swapAt, Function.update_apply, e.injective.eq_iff, Function.comp_apply]
  · intro j hj
    have ha : j ≠ e a := fun h => hj a h.symm
    have hb : j ≠ e b := fun h => hj b h.symm
    simp only [swapAt, Function.update_of_ne ha, Function.update_of_ne hb]

lemma swapAt_append_right {m k : ℕ} (x : Qubits m) (y : Qubits k) (a b : Fin k) :
    swapAt (Fin.natAdd m a) (Fin.natAdd m b) (Fin.append x y) = Fin.append x (swapAt a b y) := by
  simp only [swapAt, Fin.append_right, Sanity.update_append_right]

variable {n : ℕ}

/-- `q₃` in `R₂q₃q₄`. -/
def i3 (n : ℕ) : Fin (SSOLCU.L n) := Fin.natAdd (1 + n) (0 : Fin (1 + 1))

lemma swapQ_eq (y : Qubits (Rg n)) :
    swapQ y = swapAt (Fin.natAdd (1 + n) (i3 n)) (Fin.natAdd (1 + n) (i4 n)) y := by
  obtain ⟨a, b, c, rfl⟩ := split3 y
  rw [swapQ_append, i3, i4, swapAt_append_right, swapAt_append_right]
  congr 2
  funext k
  fin_cases k <;> simp [swapAt]

lemma act_uR_tSwap (z : Qubits (sys n)) :
    act (uR (tSwap n)) (ket z) = ket (swapAt (lw (i3 n)) (lw (i4 n)) z) := by
  rw [← embed_rgEmb, tSwap, AA.act_embed_ket_of_perm (rgEmb n) swapQ (fun y => MCGATE.act_perm_ket _ y),
    swapQ_eq, fill_swapAt, rgEmb_natAdd, rgEmb_natAdd]



/-! ## F3: `T` under `q` -/

/-- **F3**: the Fredkin gate from `q` on `q₃`, `q₄`. -/
def f3Circ (n : ℕ) : Circuit Gate (Dr n) := fred (dq n) (ds (lw (i3 n))) (ds (lw (i4 n)))

lemma f3_distinct : dq n ≠ ds (lw (i3 n)) ∧ dq n ≠ ds (lw (i4 n)) ∧
    ds (lw (i3 n)) ≠ ds (lw (i4 n)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := congrArg Fin.val h
    simp [dq, ds, lw, i3, i4] at this
    try omega

lemma gateOp_f3 : MBU.gateOp (f3Circ n) = EXACTUNIV.perm
    (fun y => if y (dq n) = 1 then swapAt (ds (lw (i3 n))) (ds (lw (i4 n))) y else y) :=
  AA.op_ext fun y => by
    rw [f3Circ, act_fred f3_distinct.1 f3_distinct.2.1 f3_distinct.2.2, MCGATE.act_perm_ket]

lemma blk_f3 : Blk (MBU.gateOp (f3Circ n)) (fun q _ => if q = 1 then uR (tSwap n) else 1) := by
  rw [gateOp_f3]
  refine blk_perm _ (fun q _ z => if q = 1 then swapAt (lw (i3 n)) (lw (i4 n)) z else z)
    (fun q l z => ?_) (fun q l z => ?_)
  · rw [app_dq]
    split_ifs
    · rw [ds, ds, swapAt_append_right, swapAt_append_right]
    · rfl
  · split_ifs
    · exact act_uR_tSwap z
    · exact act_one_apply _


end

end QCertBench.SSOORACLE
