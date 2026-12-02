import QCertBench.HAMSIM.Compile
import QCertBench.HAMSIM.SuzukiOrder

/-!
# HAMSIM: simulating a `1`-sparse piece with one call of `U_g` and one of `U_g†`

BACS (proof of Theorem 2): "Using the method of Ref. [5], the Hamiltonian `H_(i,j,ν)` may be simulated
using a call to `U_g` and a call to `U_g†`." BACS cites this; the proof uses it, so it is proved here
(AGENTS.md rule 4), as a statement about query calls only.

`Ĥ` (`hatH`) is the fixed Hermitian operator `Ĥ|x, y, c⟩ = conj(dec c)|y, x, c̄⟩` on the row and the
output register, with `c̄` the label of `conj (dec c)`. It depends only on the code. For a `1`-sparse
piece `H_c` with black-box function `g`, the isometry `V : |x⟩ ↦ |x⟩|g(x)⟩` intertwines them:
`Ĥ V = V H_c` (`hatH_intertwine`). So `e^{−isĤ} V = V e^{−isH_c}`, and with `U_g|x⟩|0⟩ = V|x⟩`,
`U_g† e^{−isĤ} U_g |x⟩|0⟩ = (e^{−isH_c}|x⟩)|0⟩` exactly (`pieceL_action`). `e^{−isĤ}` is a free
operation of the query model; its gate cost is not claimed (`ITEM.md`, R10).
-/

namespace QCertBench.HAMSIM

open QCertBench.CIRCUIT QCertBench.Sparse Matrix QCertBench.TROTTER
open scoped ComplexConjugate

noncomputable section

namespace CodeOps

variable {b : ℕ} (code : ValueCode b)

/-- The label of the conjugate value (itself on labels that are not valid). -/
def cnj (c : Qubits b) : Qubits b :=
  by
    classical
    exact if h : code.Valid c then Classical.choose (code.conj_closed c h) else c

theorem valid_cnj {c : Qubits b} (h : code.Valid c) : code.Valid (cnj code c) := by
  have := (Classical.choose_spec (code.conj_closed c h)).1
  simpa [cnj, h] using this

theorem dec_cnj {c : Qubits b} (h : code.Valid c) : code.dec (cnj code c) = conj (code.dec c) := by
  have := (Classical.choose_spec (code.conj_closed c h)).2
  simpa [cnj, h] using this

theorem cnj_cnj (c : Qubits b) : cnj code (cnj code c) = c := by
  by_cases h : code.Valid c
  · apply code.inj _ _ (valid_cnj code (valid_cnj code h)) h
    rw [dec_cnj code (valid_cnj code h), dec_cnj code h]
    simp
  · simp [cnj, h]

theorem valid_cnj_iff (c : Qubits b) : code.Valid (cnj code c) ↔ code.Valid c := by
  constructor
  · intro h
    have := valid_cnj code h
    rwa [cnj_cnj] at this
  · exact valid_cnj code

/-- The amplitude of `Ĥ` on a label. -/
def val (c : Qubits b) : ℂ :=
  by
    classical
    exact if code.Valid c then conj (code.dec c) else 0

theorem val_of_valid {c : Qubits b} (h : code.Valid c) : val code c = conj (code.dec c) := by
  simp [val, h]

theorem val_cnj (c : Qubits b) : val code (cnj code c) = conj (val code c) := by
  by_cases h : code.Valid c
  · rw [val_of_valid code (valid_cnj code h), val_of_valid code h, dec_cnj code h]
  · have h' : ¬ code.Valid (cnj code c) := fun hc => h ((valid_cnj_iff code c).1 hc)
    simp [val, h, h']

end CodeOps

open CodeOps

variable {n l g b d T : ℕ}

/-- The involution `|x, s, h, y, c⟩ ↦ |y, s, h, x, c̄⟩`. -/
def swapFn (code : ValueCode b) (w : WW n l g b T) : WW n l g b T :=
  (w.2.2.2.1, w.2.1, w.2.2.1, w.1, cnj code w.2.2.2.2)

theorem swapFn_inv (code : ValueCode b) :
    Function.Involutive (swapFn (n := n) (l := l) (g := g) (T := T) code) := by
  rintro ⟨x, s, h, y, c⟩
  simp [swapFn, cnj_cnj]

/-- `Ĥ|x, s, h, y, c⟩ = conj(dec c)|y, s, h, x, c̄⟩`. -/
def hatH (code : ValueCode b) : Matrix (WW n l g b T) (WW n l g b T) ℂ :=
  Matrix.of fun a w => if a = swapFn code w then val code w.2.2.2.2 else 0

theorem hatH_isHermitian (code : ValueCode b) :
    (hatH (n := n) (l := l) (g := g) (T := T) code).IsHermitian := by
  ext a w
  simp only [conjTranspose_apply, hatH, of_apply]
  by_cases h : w = swapFn code a
  · have h' : a = swapFn code w := by rw [h, swapFn_inv code a]
    rw [if_pos h, if_pos h', h]
    simp only [swapFn, val_cnj]
    simp
  · have h' : ¬ a = swapFn code w := fun hc => h (by rw [hc, swapFn_inv code w])
    rw [if_neg h, if_neg h']
    simp

/-- The basis map `|x⟩ ↦ |x, 0, 0, o(x)⟩`. -/
def VV (o : Qubits n → Ans n b) : Matrix (WW n l g b T) (Qubits n) ℂ :=
  Vmat fun x => (x, 0, 0, o x)

/-- `Ĥ V = V H_c` for a `1`-sparse piece. -/
theorem hatH_intertwine (code : ValueCode b) {G : Qubits n → Ans n b}
    (hpart : ∀ x, (G (G x).1).1 = x ∧ code.dec (G (G x).1).2 = conj (code.dec (G x).2))
    (hvalid : ∀ x, code.Valid (G x).2) :
    mulR (hatH (l := l) (g := g) (T := T) code) (VV G) =
      mulL (VV G) (rowPiece code G) := by
  have hcode : ∀ x, (G (G x).1).2 = cnj code (G x).2 := fun x =>
    code.inj _ _ (hvalid _) (valid_cnj code (hvalid x))
      (by rw [dec_cnj code (hvalid x)]; exact (hpart x).2)
  ext w x
  rw [mulR_apply, mulL_apply]
  rw [Finset.sum_eq_single ((x, 0, 0, G x) : WW n l g b T)]
  · rw [Finset.sum_eq_single (G x).1]
    · simp only [hatH, of_apply, VV, Vmat, if_true, swapFn]
      simp only [rowPiece, of_apply, (hpart x).1, if_true, mul_one, one_mul]
      rw [(hpart x).2, val_of_valid code (hvalid x)]
      have e : G (G x).1 = (x, cnj code (G x).2) :=
        Prod.ext (hpart x).1 (hcode x)
      simp only [e]
      by_cases hw : w = ((G x).1, 0, 0, x, cnj code (G x).2)
      · simp [hw]
      · simp [hw]
    · intro y _ hy
      simp only [rowPiece, of_apply]
      rw [if_neg (fun h => hy ?_), mul_zero]
      have := (hpart y).1
      rw [h] at this
      exact this.symm
    · simp
  · intro a _ ha
    simp [VV, Vmat, ha]
  · simp

theorem mulR_smulC {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (c : ℂ)
    (A : Matrix W W ℂ) (V : Matrix W X ℂ) : mulR (c • A) V = c • mulR A V :=
  Matrix.smul_mul c A V

theorem mulR_smulR {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (c : ℝ)
    (A : Matrix W W ℂ) (V : Matrix W X ℂ) : mulR (c • A) V = c • mulR A V :=
  Matrix.smul_mul c A V

theorem mulL_smulC {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (c : ℂ)
    (V : Matrix W X ℂ) (B : Matrix X X ℂ) : mulL V (c • B) = c • mulL V B :=
  Matrix.mul_smul V c B

theorem mulL_smulR {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (c : ℝ)
    (V : Matrix W X ℂ) (B : Matrix X X ℂ) : mulL V (c • B) = c • mulL V B :=
  Matrix.mul_smul V c B

/-- The fixed unitary `e^{−isĤ}`. -/
def hatExp (code : ValueCode b) (s : ℝ) : Matrix (WW n l g b T) (WW n l g b T) ℂ :=
  expPath ((-Complex.I) • hatH code) s

theorem antiHermitian_I_smul' {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((-Complex.I) • A)ᴴ = -((-Complex.I) • A) := by
  rw [conjTranspose_smul, hA.eq, ← neg_smul]
  congr 1
  simp [Complex.star_def]

theorem hatExp_mem (code : ValueCode b) (s : ℝ) :
    hatExp (n := n) (l := l) (g := g) (T := T) code s ∈
      unitaryGroup (WW n l g b T) ℂ :=
  expPath_mem_unitaryGroup (antiHermitian_I_smul' (hatH_isHermitian code)) s

theorem hatExp_intertwine (code : ValueCode b) {G : Qubits n → Ans n b}
    (hpart : ∀ x, (G (G x).1).1 = x ∧ code.dec (G (G x).1).2 = conj (code.dec (G x).2))
    (hvalid : ∀ x, code.Valid (G x).2) (s : ℝ) :
    mulR (hatExp (l := l) (g := g) (T := T) code s) (VV G) =
      mulL (VV G) (expPath ((-Complex.I) • rowPiece code G) s) := by
  have h := hatH_intertwine (l := l) (g := g) (T := T) code hpart hvalid
  unfold hatExp expPath
  refine exp_mul_of_intertwine ?_
  rw [mulR_smulR, mulR_smulC, h, mulL_smulR, mulL_smulC]

variable (q : Qubits n → QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b))
  (idx : Fin d → Qubits l) (a0 : Qubits n × Fin d) (code : ValueCode b)

/-- The steps of one piece: `U_g`, `e^{−isĤ}`, `U_g†`. -/
def pieceL (s : ℝ) : List (WStep (WW n l g b T)) :=
  computeG q idx a0 ++ [.free _ (hatExp_mem code s)] ++ wAdj (computeG q idx a0)

theorem wCalls_pieceL (s : ℝ) : wCalls (pieceL (g := g) (T := T) q idx a0 code s) = 8 * T := by
  rw [pieceL, wCalls_append, wCalls_append, wCalls_wAdj, wCalls_computeG]
  simp [wCalls]
  ring

theorem stage_zero (f : Qubits n → Fin d → Ans n b) (o : Qubits n → Ans n b) :
    stageM (l := l) (g := g) (T := T) q a0 f 0 o = VV o := by
  have : stage (l := l) (g := g) (T := T) q a0 f 0 o = fun x => (x, 0, 0, o x) := by
    funext x
    simp only [stage, hAt_zero]
  rw [stageM, this]
  rfl

/-- **One piece.** `U_g† e^{−isĤ} U_g |x⟩|0⟩ = (e^{−isH_c}|x⟩)|0⟩`. -/
theorem pieceL_action {f : Qubits n → Fin d → Ans n b} {U : Op (RegS n l g b)}
    (hB : boxW (T := T) U ∈ unitaryGroup (WW n l g b T) ℂ) (hclean : OutClean idx f U)
    (hq : ∀ x, (q x).DepthLE T)
    (hpart : ∀ x, (((q (((q x).run (fA f)).1)).run (fA f)).1 = x) ∧
      code.dec ((q (((q x).run (fA f)).1)).run (fA f)).2 = conj (code.dec ((q x).run (fA f)).2))
    (hvalid : ∀ x, code.Valid ((q x).run (fA f)).2) (s : ℝ) :
    mulR (wEval (boxW (T := T) U) (pieceL q idx a0 code s)) (VV fun _ => 0) =
      mulL (VV fun _ => 0)
        (expPath ((-Complex.I) • rowPiece code fun x => (q x).run (fA f)) s) := by
  set G : Qubits n → Ans n b := fun x => (q x).run (fA f) with hG
  set Ug : Matrix (WW n l g b T) (WW n l g b T) ℂ := wEval (boxW (T := T) U) (computeG q idx a0) with hUg
  have hUgm : Ug ∈ unitaryGroup (WW n l g b T) ℂ := wEval_mem_unitaryGroup hB _
  have hinv : Ugᴴ * Ug = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hUgm
  have h1 : mulR Ug (VV (fun _ => 0)) = VV G := by
    have := computeG_action q idx a0 f hB hclean hq
    rwa [stage_zero, stage_zero] at this
  have h2 : mulR Ugᴴ (VV G) = VV fun _ => 0 := by
    rw [← h1, ← mulR_mul, hinv, mulR_one]
  have hev : wEval (boxW (T := T) U) (pieceL q idx a0 code s) = Ugᴴ * hatExp code s * Ug := by
    simp only [pieceL, wEval_append, wEval_wAdj, wEval, WStep.mat, Matrix.one_mul]
    rw [Matrix.mul_assoc]
  rw [hev, mulR_mul, mulR_mul, h1, hatExp_intertwine code hpart hvalid s, mulR_mulL, h2]

/-- A sequence of exponentials as steps: the first factor of the product acts last. -/
def wordL {m : ℕ} (ec : Fin m → Colour d)
    (Q : Colour d → Qubits n → QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b))
    (w : List (Fin m × ℝ)) : List (WStep (WW n l g b T)) :=
  (w.reverse.map fun e => pieceL (Q (ec e.1)) idx a0 code e.2).flatten

theorem wCalls_wordL {m : ℕ} (ec : Fin m → Colour d)
    (Q : Colour d → Qubits n → QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b))
    (w : List (Fin m × ℝ)) :
    wCalls (wordL (g := g) (T := T) idx a0 code ec Q w) = 8 * T * w.length := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have : wordL (g := g) (T := T) idx a0 code ec Q (e :: w) =
        wordL idx a0 code ec Q w ++ pieceL (Q (ec e.1)) idx a0 code e.2 := by
      simp [wordL]
    rw [this, wCalls_append, ih, wCalls_pieceL]
    simp only [List.length_cons]
    ring

theorem exp_eq_expPath (H : Matrix (Qubits n) (Qubits n) ℂ) (s : ℝ) :
    NormedSpace.exp ((-(Complex.I * (s : ℂ))) • H) = expPath ((-Complex.I) • H) s := by
  simp only [expPath]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- **The whole sequence.** The program of a sequence of exponentials of the pieces acts on
`|ψ⟩|0⟩` exactly as the product of the exponentials. -/
theorem wordL_action {m : ℕ} (ec : Fin m → Colour d)
    (Q : Colour d → Qubits n → QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b))
    {f : Qubits n → Fin d → Ans n b} {U : Op (RegS n l g b)}
    (hB : boxW (T := T) U ∈ unitaryGroup (WW n l g b T) ℂ) (hclean : OutClean idx f U)
    (hq : ∀ c x, (Q c x).DepthLE T)
    (hpart : ∀ c x, (((Q c (((Q c x).run (fA f)).1)).run (fA f)).1 = x) ∧
      code.dec ((Q c (((Q c x).run (fA f)).1)).run (fA f)).2 =
        conj (code.dec ((Q c x).run (fA f)).2))
    (hvalid : ∀ c x, code.Valid ((Q c x).run (fA f)).2) (w : List (Fin m × ℝ)) :
    mulR (wEval (boxW (T := T) U) (wordL idx a0 code ec Q w)) (VV fun _ => 0) =
      mulL (VV fun _ => 0)
        (wordOp (fun j => rowPiece code fun x => (Q (ec j) x).run (fA f)) w) := by
  induction w with
  | nil =>
    simp only [wordL, List.reverse_nil, List.map_nil, List.flatten_nil, wEval, mulR_one, wordOp,
      List.prod_nil, mulL_one]
  | cons e w ih =>
    have : wordL (g := g) (T := T) idx a0 code ec Q (e :: w) =
        wordL idx a0 code ec Q w ++ pieceL (Q (ec e.1)) idx a0 code e.2 := by
      simp [wordL]
    rw [this, wEval_append, mulR_mul, ih, mulR_mulL,
      pieceL_action (Q (ec e.1)) idx a0 code hB hclean (hq _) (hpart _) (hvalid _) e.2]
    have hop : wordOp (fun j => rowPiece code fun x => (Q (ec j) x).run (fA f)) (e :: w) =
        expPath ((-Complex.I) • rowPiece code fun x => (Q (ec e.1) x).run (fA f)) e.2 *
          wordOp (fun j => rowPiece code fun x => (Q (ec j) x).run (fA f)) w := by
      simp only [wordOp, List.map_cons, List.prod_cons, exp_eq_expPath]
    rw [hop, mulL_mul]

end

end QCertBench.HAMSIM
