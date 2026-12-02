import QCertBench.SSOORACLE.SelAlg

/-!
# SSOORACLE: inverse programs (issue SSO-20)

`qadj` maps each symbol to its adjoint symbol: gates to their adjoints, `O_pos` and `U_b` forward and
inverse to each other, and the value oracle to itself (its XOR form makes it an involution, so it is its
own adjoint: `val_selfAdjoint`). Hence the inverse program of a clean implementation of a unitary `U`
implements `U†` with clean work (`cleanImpl_inv`), with no call the source does not grant.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {n p : ℕ}

/-- The adjoint box symbol: forward and inverse swapped for `O_pos` and `U_b`; the value oracle kept. -/
def badj : ∀ (i : Box) {j : ℕ}, BoxSym (size n p i) (access i) j → BoxSym (size n p i) (access i) j
  | Box.val, _, s => s
  | Box.pos, _, BoxSym.fwd => BoxSym.inv rfl
  | Box.pos, _, BoxSym.inv _ => BoxSym.fwd
  | Box.pos, _, BoxSym.ctrl h => BoxSym.ctrl h
  | Box.pos, _, BoxSym.ctrlInv h h' => BoxSym.ctrlInv h h'
  | Box.ub, _, BoxSym.fwd => BoxSym.inv rfl
  | Box.ub, _, BoxSym.inv _ => BoxSym.fwd
  | Box.ub, _, BoxSym.ctrl h => BoxSym.ctrl h
  | Box.ub, _, BoxSym.ctrlInv h h' => BoxSym.ctrlInv h h'

/-- **The adjoint symbol.** -/
def qadj : ∀ k, QSym Box (size n p) access k → QSym Box (size n p) access k
  | _, Sum.inl g => Sum.inl g.adjoint
  | _, Sum.inr ⟨i, s⟩ => Sum.inr ⟨i, badj i s⟩

/-- **The value oracle is its own adjoint** (an involutive basis permutation). -/
lemma val_selfAdjoint {code : Sparse.ValueCode p} {A : Op n} {Ov : Op (n + n + p)}
    (hO : IsValXor code A Ov) : Ovᴴ = Ov := by
  obtain ⟨hU, c, -, hact⟩ := hO
  have hsq : Ov * Ov = 1 := by
    apply AA.op_ext
    intro y
    rw [← Fin.append_castAdd_natAdd (f := y), ← Fin.append_castAdd_natAdd
      (f := fun i => y (Fin.castAdd p i))]
    rw [AA.act_mul_apply, hact, hact, act_one_apply]
    congr 2
    funext k
    rw [add_assoc, fin2_add_self, add_zero]
  have hU' := hU
  rw [SSOLCU.IsU, mem_unitaryGroup_iff'] at hU'
  calc Ovᴴ = Ovᴴ * (Ov * Ov) := by rw [hsq, mul_one]
    _ = (star Ov * Ov) * Ov := by rw [star_eq_conjTranspose, mul_assoc]
    _ = Ov := by rw [hU', one_mul]

lemma mat_badj {O : ∀ i, Op (size n p i)} (hval : (O .val)ᴴ = O .val) :
    ∀ (i : Box) {j : ℕ} (s : BoxSym (size n p i) (access i) j),
      BoxSym.mat (O i) (badj i s) = (BoxSym.mat (O i) s)ᴴ
  | Box.val, _, BoxSym.fwd => hval.symm
  | Box.val, _, BoxSym.inv h => absurd h (by decide)
  | Box.val, _, BoxSym.ctrl h => absurd h (by decide)
  | Box.val, _, BoxSym.ctrlInv h _ => absurd h (by decide)
  | Box.pos, _, BoxSym.fwd => rfl
  | Box.pos, _, BoxSym.inv _ => (conjTranspose_conjTranspose _).symm
  | Box.pos, _, BoxSym.ctrl h => absurd h (by decide)
  | Box.pos, _, BoxSym.ctrlInv _ h => absurd h (by decide)
  | Box.ub, _, BoxSym.fwd => rfl
  | Box.ub, _, BoxSym.inv _ => (conjTranspose_conjTranspose _).symm
  | Box.ub, _, BoxSym.ctrl h => absurd h (by decide)
  | Box.ub, _, BoxSym.ctrlInv _ h => absurd h (by decide)

lemma interp_qadj {O : ∀ i, Op (size n p i)} (hval : (O .val)ᴴ = O .val) :
    ∀ (k : ℕ) (g : QSym Box (size n p) access k), interp O k (qadj k g) = (interp O k g)ᴴ
  | _, Sum.inl g => (gate_mat_mem_unitaryGroup_and_adjoint g).2
  | _, Sum.inr ⟨i, s⟩ => mat_badj hval i s

/-- **The inverse program** of a clean implementation of a unitary `U` cleanly implements `U†`. -/
theorem cleanImpl_inv {code : Sparse.ValueCode p} {A : Op n} {O : ∀ i, Op (size n p i)}
    (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ) (hO : IsValXor code A (O .val))
    {m w : ℕ} {C : Program Box (size n p) access (m + w)} {V : Op m}
    (hV : V ∈ unitaryGroup (Qubits m) ℂ) (h : MCGATE.CleanImpl (interp O) C V) :
    MCGATE.CleanImpl (interp O) (Circuit.inverse qadj C) Vᴴ :=
  MCGATE.cleanImpl_inverse (I := interp O) qadj (interp_mem_unitaryGroup hU)
    (interp_qadj (val_selfAdjoint hO)) hV h

end

end QCertBench.SSOORACLE
