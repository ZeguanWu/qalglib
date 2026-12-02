import QCertBench.SSOORACLE.Adj

/-!
# SSOORACLE: the factors `Y` and `Y†` of the select

`R₁R₂q₃q₄` sits in the system `a₁R₁R₂q₃q₄` at the wires after `a₁` (`rgEmb`), and an operator there is
`uR` (`embed_rgEmb`). Placed in the data register of the select (`eRgD`), `Y` and its inverse program
are clean implementations with block forms `uR yOp` and `uR yOpᴴ` (`cleanImpl_Yfac`, `cleanImpl_YHfac`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)

noncomputable section

variable {n p : ℕ}

lemma agree_comp_equiv {k a b : ℕ} (w : Fin k ↪ Fin a) (h : a = b) (x y : Qubits b) :
    Agree (w.trans (finCongr h).toEmbedding) x y ↔ Agree w (x ∘ finCongr h) (y ∘ finCongr h) := by
  constructor
  · intro hA j hj
    exact hA (finCongr h j) fun i hi => hj i (by simpa using hi)
  · intro hA j hj
    have := hA ((finCongr h).symm j) fun i hi => hj i (by
      show finCongr h (w i) = j
      rw [hi]
      simp)
    simpa using this

lemma embed_trans_cast {k a b : ℕ} (w : Fin k ↪ Fin a) (h : a = b) (U : Op k) :
    embed (w.trans (finCongr h).toEmbedding) U =
      Matrix.reindex (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin 2)))
        (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin 2))) (embed w U) := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, embed_apply, embed_apply]
  have hx : (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin 2))).symm x = x ∘ finCongr h := rfl
  have hy : (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin 2))).symm y = y ∘ finCongr h := rfl
  rw [hx, hy]
  by_cases hA : Agree (w.trans (finCongr h).toEmbedding) x y
  · rw [ite_eq_left hA, ite_eq_left ((agree_comp_equiv w h x y).1 hA)]
    rfl
  · rw [ite_eq_right hA, ite_eq_right fun h' => hA ((agree_comp_equiv w h x y).2 h')]

/-- `R₁R₂q₃q₄` in the system: the wires after `a₁`. -/
def rgEmb (n : ℕ) : Fin (Rg n) ↪ Fin (sys n) :=
  (Fin.natAddEmb 1).trans (finCongr (Nat.add_assoc 1 (1 + n) (SSOLCU.L n)).symm).toEmbedding

lemma embed_rgEmb (X : Op (Rg n)) : embed (rgEmb n) X = uR X := by
  rw [rgEmb, embed_trans_cast, DENSITY.embed_natAddEmb_eq_kron]
  rfl

/-- `R₁R₂q₃q₄` in the data register of the select. -/
def eRgD (n : ℕ) : Fin (Rg n) ↪ Fin (Dr n) :=
  ((rgEmb n).trans (Fin.natAddEmb 5)).trans (Fin.natAddEmb 1)

lemma embed_eRgD (X : Op (Rg n)) :
    embed (eRgD n) X = DENSITY.kron (1 : Op 1) (DENSITY.kron (1 : Op 5) (uR X)) := by
  rw [eRgD, embed_trans_natAdd, embed_trans_natAdd, embed_rgEmb]
  rfl

lemma blk_eRgD (X : Op (Rg n)) : Blk (embed (eRgD n) X) (fun _ _ => uR X) := by
  rw [embed_eRgD]
  exact blk_sys _

/-! ## `Y` and `Y†` placed -/

/-- `Y` on `R₁R₂q₃q₄` inside the select's register, its work on the wires `f`. -/
def yFac {wk : ℕ} (n p d : ℕ) (f : Fin (n + 1) ↪ Fin wk) :
    Program Box (size n p) access (Dr n + wk) :=
  (yProg n p d).mapWires (MCGATE.sumEmb (eRgD n) f)

/-- `Y†`: the inverse program. -/
def yhFac {wk : ℕ} (n p d : ℕ) (f : Fin (n + 1) ↪ Fin wk) :
    Program Box (size n p) access (Dr n + wk) :=
  Circuit.inverse qadj (yFac n p d f)

theorem cleanImpl_Yfac {d : ℕ} (hd : 1 ≤ d) {wk : ℕ} (f : Fin (n + 1) ↪ Fin wk) {A : Op n}
    {pos : Qubits n → Qubits n → Qubits n} {O : ∀ i, Op (size n p i)}
    (hP : Sparse.IsPositionOracle (s := d) A pos (O .pos)) :
    MCGATE.CleanImpl (interp O) (yFac n p d f) (embed (eRgD n) (yOp d pos (O .pos : Op (n + n)))) :=
  MCGATE.cleanImpl_place (interp O) (eRgD n) f (cleanImpl_yProg hd hP)

theorem cleanImpl_YHfac {d : ℕ} (hd : 1 ≤ d) {wk : ℕ} (f : Fin (n + 1) ↪ Fin wk) {code : Sparse.ValueCode p}
    {A : Op n} {pos : Qubits n → Qubits n → Qubits n} {O : ∀ i, Op (size n p i)}
    (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ) (hO : IsValXor code A (O .val))
    (hP : Sparse.IsPositionOracle (s := d) A pos (O .pos)) :
    MCGATE.CleanImpl (interp O) (yhFac n p d f)
      (embed (eRgD n) (yOp d pos (O .pos : Op (n + n)))ᴴ) := by
  rw [embed_conjTranspose]
  exact cleanImpl_inv hU hO (embed_mem_unitaryGroup _ (isU_yOp hd hU hP)) (cleanImpl_Yfac hd f hP)

end

end QCertBench.SSOORACLE
