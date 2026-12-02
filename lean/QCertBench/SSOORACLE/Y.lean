import QCertBench.SSOORACLE.GBlock

/-!
# SSOORACLE: the program `Y` (Eqs. (43)–(44); issue SSO-18)

On `R₁R₂q₃q₄` (`Rg n` qubits) with `n + 1` work qubits: Prep on `R₂`, `O_pos` on `(j, r)`, the `G` block
(`O_pos`, Toffoli gates, `O_pos†`), Toffoli `(t, j_i → r_i)`, `X` on `t`, `CNOT` from `β` to `t`. It is a
clean implementation of `yOp` (`cleanImpl_yProg`), with two forward calls and one inverse call of the
position oracle.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)

noncomputable section

variable {n p : ℕ}

/-- `R₁R₂q₃q₄`. -/
abbrev Rg (n : ℕ) : ℕ := (1 + n) + SSOLCU.L n

/-! ## Wires -/

/-- `R₂` in `R₁R₂q₃q₄`. -/
def eR2 (n : ℕ) : Fin (1 + n) ↪ Fin (Rg n) := (Fin.castAddEmb 2).trans (Fin.natAddEmb (1 + n))

/-- `(j, r)`: the low wires of `R₁` and of `R₂`. -/
def ejr (n : ℕ) : Fin (n + n) ↪ Fin (Rg n) :=
  MCGATE.sumEmb (Fin.natAddEmb 1) ((Fin.natAddEmb 1).trans (Fin.castAddEmb 2))

/-- `(j, t, r)`: the low wires of `R₁`, then `R₂`. -/
def eG (n : ℕ) : Fin (n + (1 + n)) ↪ Fin (Rg n) :=
  MCGATE.sumEmb (Fin.natAddEmb 1) (Fin.castAddEmb 2)

def yb (n : ℕ) : Fin (Rg n) := Fin.castAdd (SSOLCU.L n) (Fin.castAdd n 0)
def yj {n : ℕ} (i : Fin n) : Fin (Rg n) := Fin.castAdd (SSOLCU.L n) (Fin.natAdd 1 i)
def yt (n : ℕ) : Fin (Rg n) := Fin.natAdd (1 + n) (Fin.castAdd 2 (Fin.castAdd n 0))
def yr {n : ℕ} (i : Fin n) : Fin (Rg n) := Fin.natAdd (1 + n) (Fin.castAdd 2 (Fin.natAdd 1 i))

/-- The gates after the `G` block: Toffoli `(t, j_i → r_i)`, `X` on `t`, `CNOT` from `β` to `t`. -/
def tailC (n : ℕ) : Circuit Gate (Rg n) :=
  toffLayer (yt n) yj yr (List.finRange n) ++ MBU.oneC Gate.X (yt n) ++
    MCGATE.ctrlC Gate.X (yb n) (yt n)

/-! ## The program -/

/-- **`Y`**. -/
def yProg (n p d : ℕ) : Program Box (size n p) access (Rg n + (n + 1)) :=
  Program.ofCircuit ((prepCirc n d).mapWires (MCGATE.sumEmb (eR2 n) (Fin.natAddEmb n))) ++
    [(⟨Sum.inr ⟨Box.pos, BoxSym.fwd⟩, (ejr n).trans (Fin.castAddEmb (n + 1))⟩ :
      Instr (QSym Box (size n p) access) _)] ++
    (gBlock n p).mapWires (MCGATE.sumEmb (eG n) (Fin.castAddEmb 1)) ++
    Program.ofCircuit ((tailC n).mapWires (Fin.castAddEmb (n + 1)))

/-- **The operator of `Y`** on `R₁R₂q₃q₄`. -/
def yOp (d : ℕ) (pos : Qubits n → Qubits n → Qubits n) (P : Op (n + n)) : Op (Rg n) :=
  MBU.gateOp (tailC n) * (embed (eG n) (EXACTUNIV.perm (gmap pos)) *
    (embed (ejr n) P * embed (eR2 n) (prepOp n d)))

/-! ## Clean implementation -/

lemma cleanImpl_ofCircuit {m w : ℕ} {O : ∀ i, Op (size n p i)} {C : Circuit Gate (m + w)}
    {U : Op m} (h : MCGATE.CleanImpl MCGATE.gateI C U) :
    MCGATE.CleanImpl (interp O) (Program.ofCircuit C : Program Box (size n p) access _) U := by
  intro ψ
  rw [eval_ofCircuit']
  exact h ψ

lemma cleanImpl_dataGates {m w : ℕ} (C : Circuit Gate m) :
    MCGATE.CleanImpl MCGATE.gateI (C.mapWires (Fin.castAddEmb w)) (MBU.gateOp C) := by
  intro ψ
  rw [AE.eval_mapWires, DENSITY.embed_castAddEmb_eq_kron, LTQLSP.act_kron, act_one_apply]

theorem cleanImpl_yProg {d : ℕ} (hd : 1 ≤ d) {A : Op n} {pos : Qubits n → Qubits n → Qubits n}
    {O : ∀ i, Op (size n p i)} (hO : Sparse.IsPositionOracle (s := d) A pos (O .pos)) :
    MCGATE.CleanImpl (interp O) (yProg n p d) (yOp d pos (O .pos : Op (n + n))) := by
  have h1 : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit ((prepCirc n d).mapWires (MCGATE.sumEmb (eR2 n) (Fin.natAddEmb n))) :
        Program Box (size n p) access _) (embed (eR2 n) (prepOp n d)) :=
    cleanImpl_ofCircuit (MCGATE.cleanImpl_place MCGATE.gateI (eR2 n) (Fin.natAddEmb n) (cleanImpl_prep n d))
  have h2 : MCGATE.CleanImpl (interp O)
      [(⟨Sum.inr ⟨Box.pos, BoxSym.fwd⟩, (ejr n).trans (Fin.castAddEmb (n + 1))⟩ :
        Instr (QSym Box (size n p) access) (Rg n + (n + 1)))]
      (embed (ejr n) (O .pos : Op (n + n))) := by
    intro ψ
    have e : Circuit.eval (interp O)
        [(⟨Sum.inr ⟨Box.pos, BoxSym.fwd⟩, (ejr n).trans (Fin.castAddEmb (n + 1))⟩ :
          Instr (QSym Box (size n p) access) (Rg n + (n + 1)))] =
        kron (embed (ejr n) (O .pos : Op (n + n))) (1 : Op (n + 1)) := by
      show 1 * _ = _
      rw [one_mul]
      exact embed_trans_castAdd (ejr n) (O .pos : Op (n + n))
    rw [e, LTQLSP.act_kron, act_one_apply]
  have h3 : MCGATE.CleanImpl (interp O)
      ((gBlock n p).mapWires (MCGATE.sumEmb (eG n) (Fin.castAddEmb 1)))
      (embed (eG n) (EXACTUNIV.perm (gmap pos))) :=
    MCGATE.cleanImpl_place (interp O) (eG n) (Fin.castAddEmb 1) (cleanImpl_gBlock hd hO)
  have h4 : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit ((tailC n).mapWires (Fin.castAddEmb (n + 1))) :
        Program Box (size n p) access _) (MBU.gateOp (tailC n)) :=
    cleanImpl_ofCircuit (cleanImpl_dataGates (tailC n))
  exact MCGATE.cleanImpl_append (I := interp O)
    (MCGATE.cleanImpl_append (I := interp O) (MCGATE.cleanImpl_append (I := interp O) h1 h2) h3) h4

end

end QCertBench.SSOORACLE
