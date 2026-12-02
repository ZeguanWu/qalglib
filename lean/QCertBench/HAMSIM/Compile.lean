import QCertBench.HAMSIM.Decomp
import QCertBench.CIRCUIT.Circuits

/-!
# HAMSIM: compiling a classical query algorithm to a query program

BACS (proof of Theorem 2): "using this unitary it is straightforward to obtain a unitary `Ũ_g` …",
"We may obtain the unitary `U_g` in the usual way by applying `Ũ_g`, copying the output, then
applying `Ũ_g†` [20]". These are the steps the proof only asserts or cites, so they are proved here
(AGENTS.md rule 4), for any adaptive classical query algorithm.

The workspace is `W = (x, s, h, o)`: the row `x`, the `S` qubits of the box, a history `h` of `T` answers,
and an output `o`.

* One classical query (`queryL`): load the address into the box's input (free permutation), call `U_f`,
  add the box's output to the slot of the history (free permutation), call `U_f†`, unload the address.
  On a state with the box's qubits at `0` this acts as `h_t ↦ h_t + f(a)`, whatever `|φ_{x,i}⟩` is
  (`queryL_action`).
* `computeL`: the `T` queries in order (`computeL_action`): `h` becomes the list of true answers.
* `computeG`: compute, add the result to `o`, uncompute (`computeG_action`):
  `|x, 0, 0, o⟩ ↦ |x, 0, 0, o + g(x)⟩`, with `4T` box calls.

Everything is first done on the product type `W`. `QCertBench.HAMSIM.Theorem2` carries the programs
over to qubit registers.
-/

namespace QCertBench.HAMSIM

open QCertBench.CIRCUIT QCertBench.Sparse QCertBench.Query Matrix QueryTree
open scoped Kronecker

noncomputable section

/-! ## Basis maps and involutions -/

section Generic

variable {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- The isometry-like matrix `|x⟩ ↦ |φ x⟩`. -/
def Vmat (φ : X → W) : Matrix W X ℂ :=
  Matrix.of fun w x => if w = φ x then 1 else 0

/-- The permutation matrix of an involution. -/
def invM (π : W → W) : Matrix W W ℂ :=
  Matrix.of fun a b => if a = π b then 1 else 0

/-- `A V` for a matrix `V` with other columns. A named product keeps the elaborator on Mathlib's
rectangular matrix product. -/
def mulR (A : Matrix W W ℂ) (V : Matrix W X ℂ) : Matrix W X ℂ := A * V

/-- `V B` for a matrix `V` with other rows. -/
def mulL (V : Matrix W X ℂ) (B : Matrix X X ℂ) : Matrix W X ℂ := V * B

theorem mulR_mul (A B : Matrix W W ℂ) (V : Matrix W X ℂ) : mulR (A * B) V = mulR A (mulR B V) :=
  Matrix.mul_assoc A B V

theorem mulR_one (V : Matrix W X ℂ) : mulR 1 V = V :=
  Matrix.one_mul V

theorem mulR_mulL (A : Matrix W W ℂ) (V : Matrix W X ℂ) (B : Matrix X X ℂ) :
    mulR A (mulL V B) = mulL (mulR A V) B :=
  (Matrix.mul_assoc A V B).symm

theorem mulL_mul (V : Matrix W X ℂ) (A B : Matrix X X ℂ) : mulL V (A * B) = mulL (mulL V A) B :=
  (Matrix.mul_assoc V A B).symm

theorem mulL_one (V : Matrix W X ℂ) : mulL V 1 = V :=
  Matrix.mul_one V

theorem mulR_apply (A : Matrix W W ℂ) (V : Matrix W X ℂ) (w : W) (x : X) :
    mulR A V w x = ∑ a, A w a * V a x :=
  Matrix.mul_apply

theorem mulL_apply (V : Matrix W X ℂ) (B : Matrix X X ℂ) (w : W) (x : X) :
    mulL V B w x = ∑ a, V w a * B a x :=
  Matrix.mul_apply

theorem invM_mul_Vmat (π : W → W) (φ : X → W) : mulR (invM π) (Vmat φ) = Vmat (π ∘ φ) := by
  ext w x
  rw [mulR_apply, Finset.sum_eq_single (φ x)]
  · simp [invM, Vmat]
  · intro a _ ha
    simp [Vmat, ha]
  · simp

theorem invM_conjTranspose {π : W → W} (hπ : Function.Involutive π) : (invM π)ᴴ = invM π := by
  ext a b
  simp only [conjTranspose_apply, invM, of_apply]
  by_cases h : a = π b
  · rw [if_pos h, if_pos (by rw [h, hπ b])]
    simp
  · have h' : ¬ b = π a := fun hb => h (by rw [hb, hπ a])
    rw [if_neg h, if_neg h']
    simp

theorem invM_mul_self {π : W → W} (hπ : Function.Involutive π) : invM π * invM π = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (π a)]
  · simp only [invM, of_apply, hπ a, if_true]
    by_cases h : a = b
    · subst h; simp
    · rw [Matrix.one_apply_ne h, if_neg (fun hb => h (hπ.injective hb))]
      simp
  · intro c _ hc
    simp only [invM, of_apply]
    rw [if_neg (fun h => hc (by rw [h, hπ c]))]
    simp
  · simp

theorem invM_mem_unitaryGroup {π : W → W} (hπ : Function.Involutive π) :
    invM π ∈ unitaryGroup W ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, invM_conjTranspose hπ, invM_mul_self hπ]

/-- `exp A · V = V · exp B` when `A V = V B`. -/
theorem exp_mul_of_intertwine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {V : Matrix ι κ ℂ} (h' : mulR A V = mulL V B) :
    mulR (NormedSpace.exp A) V = mulL V (NormedSpace.exp B) := by
  have h : A * V = V * B := h'
  show NormedSpace.exp A * V = V * NormedSpace.exp B
  open scoped Matrix.Norms.L2Operator in
  have hp : ∀ k : ℕ, A ^ k * V = V * B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  open scoped Matrix.Norms.L2Operator in
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  open scoped Matrix.Norms.L2Operator in
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  let L : Matrix ι ι ℂ →+ Matrix ι κ ℂ :=
    { toFun := fun X => X * V
      map_zero' := Matrix.zero_mul V
      map_add' := fun X Y => Matrix.add_mul X Y V }
  let R : Matrix κ κ ℂ →+ Matrix ι κ ℂ :=
    { toFun := fun X => V * X
      map_zero' := Matrix.mul_zero V
      map_add' := fun X Y => Matrix.mul_add V X Y }
  have hL : Continuous L := continuous_id.matrix_mul continuous_const
  have hR : Continuous R := continuous_const.matrix_mul continuous_id
  have h3 := h1.map L hL
  have h4 := h2.map R hR
  have heq : (L ∘ fun n : ℕ => (n.factorial : ℝ)⁻¹ • A ^ n) =
      R ∘ fun n : ℕ => (n.factorial : ℝ)⁻¹ • B ^ n := by
    funext k
    show ((k.factorial : ℝ)⁻¹ • A ^ k) * V = V * ((k.factorial : ℝ)⁻¹ • B ^ k)
    rw [Matrix.smul_mul, Matrix.mul_smul, hp]
  rw [heq] at h3
  exact h3.unique h4

end Generic

/-! ## Words of steps -/

section Steps

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A step of a program on `W`: a fixed unitary, the box, or its inverse. -/
inductive WStep (W : Type*) [Fintype W] [DecidableEq W]
  /-- A fixed unitary. -/
  | free (V : Matrix W W ℂ) (hV : V ∈ unitaryGroup W ℂ) : WStep W
  /-- The box. -/
  | fwd : WStep W
  /-- The inverse box. -/
  | inv : WStep W

/-- The operator of a step, when the box acts as `B`. -/
def WStep.mat (B : Matrix W W ℂ) : WStep W → Matrix W W ℂ
  | .free V _ => V
  | .fwd => B
  | .inv => Bᴴ

/-- The adjoint step. -/
def WStep.adj : WStep W → WStep W
  | .free V hV => .free Vᴴ (by
      rw [mem_unitaryGroup_iff'] at hV ⊢
      rw [star_eq_conjTranspose] at hV ⊢
      rw [conjTranspose_conjTranspose]
      exact mul_eq_one_comm.1 hV)
  | .fwd => .inv
  | .inv => .fwd

/-- The operator of a list of steps; the first step acts first. -/
def wEval (B : Matrix W W ℂ) : List (WStep W) → Matrix W W ℂ
  | [] => 1
  | s :: L => wEval B L * s.mat B

/-- The number of box calls. -/
def wCalls : List (WStep W) → ℕ
  | [] => 0
  | .free _ _ :: L => wCalls L
  | .fwd :: L => wCalls L + 1
  | .inv :: L => wCalls L + 1

/-- The inverse program. -/
def wAdj (L : List (WStep W)) : List (WStep W) :=
  (L.map WStep.adj).reverse

theorem wEval_append (B : Matrix W W ℂ) (L L' : List (WStep W)) :
    wEval B (L ++ L') = wEval B L' * wEval B L := by
  induction L with
  | nil => simp [wEval]
  | cons s L ih => simp [wEval, ih, Matrix.mul_assoc]

theorem wCalls_append (L L' : List (WStep W)) : wCalls (L ++ L') = wCalls L + wCalls L' := by
  induction L with
  | nil => simp [wCalls]
  | cons s L ih =>
    cases s <;> simp only [List.cons_append, wCalls, ih] <;> omega

theorem mat_adj (B : Matrix W W ℂ) (s : WStep W) : s.adj.mat B = (s.mat B)ᴴ := by
  cases s <;> simp [WStep.adj, WStep.mat]

theorem wEval_wAdj (B : Matrix W W ℂ) (L : List (WStep W)) : wEval B (wAdj L) = (wEval B L)ᴴ := by
  induction L with
  | nil => simp [wAdj, wEval]
  | cons s L ih =>
    have : wAdj (s :: L) = wAdj L ++ [s.adj] := by simp [wAdj]
    rw [this, wEval_append, ih]
    simp [wEval, mat_adj, conjTranspose_mul]

theorem wCalls_wAdj (L : List (WStep W)) : wCalls (wAdj L) = wCalls L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    have : wAdj (s :: L) = wAdj L ++ [s.adj] := by simp [wAdj]
    rw [this, wCalls_append, ih]
    cases s <;> simp [WStep.adj, wCalls]

theorem wEval_mem_unitaryGroup {B : Matrix W W ℂ} (hB : B ∈ unitaryGroup W ℂ)
    (L : List (WStep W)) : wEval B L ∈ unitaryGroup W ℂ := by
  have hBs : Bᴴ ∈ unitaryGroup W ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hB
  induction L with
  | nil => exact one_mem _
  | cons s L ih =>
    refine mul_mem ih ?_
    cases s with
    | free V hV => exact hV
    | fwd => exact hB
    | inv => exact hBs

end Steps

/-! ## The workspace -/

variable {n l g b d : ℕ}

/-- The qubits of the box: row, index and work, then the output. -/
abbrev RegS (n l g b : ℕ) : ℕ := n + l + g + (n + b)

/-- History and output. -/
abbrev Mem (n b T : ℕ) : Type := (Fin T → Ans n b) × Ans n b

/-- The workspace: row, box, memory. -/
abbrev WW (n l g b T : ℕ) : Type := Qubits n × Qubits (RegS n l g b) × Mem n b T

/-- The output `(y, c)` that the last `n + b` qubits of the box hold. -/
def outS (s : Qubits (RegS n l g b)) : Ans n b :=
  (fun i => s (Fin.natAdd (n + l + g) (Fin.castAdd b i)),
    fun i => s (Fin.natAdd (n + l + g) (Fin.natAdd n i)))

/-- The box acting on the middle factor of `W`. -/
def boxW {T : ℕ} (U : Op (RegS n l g b)) : Matrix (WW n l g b T) (WW n l g b T) ℂ :=
  Matrix.of fun w w' => if w.1 = w'.1 ∧ w.2.2 = w'.2.2 then U w.2.1 w'.2.1 else 0

theorem fin_two_add_self (a : Fin 2) : a + a = 0 := by
  revert a; decide

theorem qubits_add_self {k : ℕ} (a : Qubits k) : a + a = 0 := by
  ext i; simp [fin_two_add_self]

theorem ans_add_self (a : Ans n b) : a + a = 0 := by
  ext i <;> simp [fin_two_add_self]

section Tree

variable {A R O : Type}

/-- The address a tree asks next (`a0` if it has stopped). -/
def addrOf (a0 : A) : QueryTree A R O → A
  | .ask a _ => a
  | .ret _ => a0

/-- One step of a tree on the answer `r`. -/
def stepT (r : R) : QueryTree A R O → QueryTree A R O
  | .ask _ k => k r
  | .ret o => .ret o

/-- The tree after the answers `h 0, …, h (t−1)`. -/
def walk (q : QueryTree A R O) (h : ℕ → R) : ℕ → QueryTree A R O
  | 0 => q
  | t + 1 => stepT (h t) (walk q h t)

/-- The tree after `t` true answers of `f`. -/
def trueTree (f : A → R) (a0 : A) (q : QueryTree A R O) : ℕ → QueryTree A R O
  | 0 => q
  | t + 1 => stepT (f (addrOf a0 (trueTree f a0 q t))) (trueTree f a0 q t)

/-- The `t`-th true answer. -/
def trueAns (f : A → R) (a0 : A) (q : QueryTree A R O) (t : ℕ) : R :=
  f (addrOf a0 (trueTree f a0 q t))

theorem walk_congr (q : QueryTree A R O) {h h' : ℕ → R} {t : ℕ} (hh : ∀ s < t, h s = h' s) :
    walk q h t = walk q h' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [walk]
    rw [ih fun s hs => hh s (by omega), hh t (by omega)]

theorem trueTree_run_depth (f : A → R) (a0 : A) {q : QueryTree A R O} {T : ℕ} (hq : q.DepthLE T) :
    trueTree f a0 q T = .ret (q.run f) := by
  have key : ∀ t, t ≤ T → (trueTree f a0 q t).DepthLE (T - t) ∧
      (trueTree f a0 q t).run f = q.run f := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨hq, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (by omega)
      simp only [trueTree]
      cases hc : trueTree f a0 q t with
      | ret o =>
        rw [hc] at h2
        exact ⟨trivial, h2⟩
      | ask a k =>
        rw [hc] at h1 h2
        rw [show T - t = (T - (t + 1)) + 1 by omega] at h1
        exact ⟨h1 _, h2⟩
  obtain ⟨h1, h2⟩ := key T le_rfl
  rw [Nat.sub_self] at h1
  cases hc : trueTree f a0 q T with
  | ret o =>
    rw [hc] at h2
    exact congrArg _ h2
  | ask a k =>
    rw [hc] at h1
    exact absurd h1 (by simp [QueryTree.DepthLE])

end Tree

/-! ## The program of a classical algorithm -/

section Program

variable {T : ℕ} [NeZero (2 : ℕ)]

/-- The tree's history read from `Fin T → R`, with `0` after the end. -/
def hat (h : Fin T → Ans n b) (t : ℕ) : Ans n b :=
  if ht : t < T then h ⟨t, ht⟩ else 0

variable (q : Qubits n → QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b))
  (idx : Fin d → Qubits l) (a0 : Qubits n × Fin d)

/-- The address `|y, i, 0^g⟩|0^{n+b}⟩` of the box. -/
def enc (a : Qubits n × Fin d) : Qubits (RegS n l g b) :=
  oracleInput a.1 (idx a.2)

/-- Load the `t`-th address into the box's qubits: `s ↦ s + enc(a_t(x, h))`. -/
def loadFn (t : ℕ) (w : WW n l g b T) : WW n l g b T :=
  (w.1, w.2.1 + enc idx (addrOf a0 (walk (q w.1) (hat w.2.2.1) t)), w.2.2)

/-- Add the box's output to slot `t` of the history. -/
def copyFn (t : Fin T) (w : WW n l g b T) : WW n l g b T :=
  (w.1, w.2.1, Function.update w.2.2.1 t (w.2.2.1 t + outS w.2.1), w.2.2.2)

/-- The result of a tree that has stopped (`0` otherwise). -/
def resultOf : QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b) → Ans n b
  | .ret o => o
  | .ask _ _ => 0

/-- Add the result to the output. -/
def resFn (w : WW n l g b T) : WW n l g b T :=
  (w.1, w.2.1, w.2.2.1, w.2.2.2 + resultOf (walk (q w.1) (hat w.2.2.1) T))

theorem loadFn_inv (t : ℕ) : Function.Involutive (loadFn (g := g) (T := T) q idx a0 t) := by
  rintro ⟨x, s, h, o⟩
  simp only [loadFn]
  ext1
  · rfl
  · ext1
    · simp only [add_assoc, qubits_add_self, add_zero]
    · rfl

theorem copyFn_inv (t : Fin T) : Function.Involutive (copyFn (l := l) (g := g) (n := n) (b := b) t) := by
  rintro ⟨x, s, h, o⟩
  simp only [copyFn, Function.update_self, Function.update_idem, add_assoc, ans_add_self, add_zero,
    Function.update_eq_self]

theorem resFn_inv : Function.Involutive (resFn (l := l) (g := g) (T := T) q) := by
  rintro ⟨x, s, h, o⟩
  simp only [resFn, add_assoc, ans_add_self, add_zero]

/-- One classical query as steps: load, `U_f`, copy, `U_f†`, unload. -/
def queryL (t : Fin T) : List (WStep (WW n l g b T)) :=
  [.free _ (invM_mem_unitaryGroup (loadFn_inv q idx a0 t)), .fwd,
    .free _ (invM_mem_unitaryGroup (copyFn_inv t)), .inv,
    .free _ (invM_mem_unitaryGroup (loadFn_inv q idx a0 t))]

/-- The first `t` queries. -/
def computeUpTo : (t : ℕ) → t ≤ T → List (WStep (WW n l g b T))
  | 0, _ => []
  | t + 1, h => computeUpTo t (by omega) ++ queryL q idx a0 ⟨t, h⟩

/-- All `T` queries. -/
def computeL : List (WStep (WW n l g b T)) :=
  computeUpTo q idx a0 T le_rfl

/-- Compute, add the result to the output, uncompute: BACS's `U_g`. -/
def computeG : List (WStep (WW n l g b T)) :=
  computeL q idx a0 ++ [.free _ (invM_mem_unitaryGroup (resFn_inv q))] ++ wAdj (computeL q idx a0)

theorem wCalls_queryL (t : Fin T) : wCalls (queryL (g := g) q idx a0 t) = 2 := rfl

theorem wCalls_computeUpTo : ∀ (t : ℕ) (h : t ≤ T),
    wCalls (computeUpTo (g := g) q idx a0 t h) = 2 * t
  | 0, _ => rfl
  | t + 1, h => by
    rw [computeUpTo, wCalls_append, wCalls_computeUpTo t (by omega), wCalls_queryL]
    ring

theorem wCalls_computeG : wCalls (computeG (g := g) (T := T) q idx a0) = 4 * T := by
  rw [computeG, wCalls_append, wCalls_append, wCalls_wAdj, computeL, wCalls_computeUpTo]
  simp [wCalls]
  ring

/-! ### The action -/

variable (f : Qubits n → Fin d → Ans n b)

/-- The black box as a function of the address. -/
def fA (a : Qubits n × Fin d) : Ans n b :=
  f a.1 a.2

/-- The history after `t` true answers on row `x`. -/
def hAt (t : ℕ) (x : Qubits n) : Fin T → Ans n b :=
  fun j => if (j : ℕ) < t then trueAns (fA f) a0 (q x) j else 0

/-- The state after `t` true answers: box at `0`, output `o x`. -/
def stage (t : ℕ) (o : Qubits n → Ans n b) (x : Qubits n) : WW n l g b T :=
  (x, 0, hAt q a0 f t x, o x)

theorem walk_hat_hAt {t : ℕ} (ht : t ≤ T) (x : Qubits n) :
    ∀ s ≤ t, walk (q x) (hat (hAt (T := T) q a0 f t x)) s = trueTree (fA f) a0 (q x) s := by
  intro s
  induction s with
  | zero => exact fun _ => rfl
  | succ s ih =>
    intro hs
    simp only [walk, trueTree]
    rw [ih (by omega)]
    congr 1
    have hsT : s < T := by omega
    simp only [hat, hsT, dif_pos, hAt]
    rw [if_pos (by simpa using (by omega : s < t))]
    rfl

theorem hAt_zero (x : Qubits n) : hAt (T := T) q a0 f 0 x = 0 := by
  funext j
  simp [hAt]

/-- The oracle's property that the step needs: the box's output on an address is `f` of it. -/
def OutClean (U : Op (RegS n l g b)) : Prop :=
  ∀ (a : Qubits n × Fin d) (s : Qubits (RegS n l g b)),
    outS s ≠ fA f a → U s (enc idx a) = 0

/-- The basis map of a stage. -/
abbrev stageM (t : ℕ) (o : Qubits n → Ans n b) : Matrix (WW n l g b T) (Qubits n) ℂ :=
  Vmat (stage (l := l) (g := g) (T := T) q a0 f t o)

/-- **One classical query.** On the state with the box at `0`, `queryL` adds the answer to slot `t`. -/
theorem queryL_action {U : Op (RegS n l g b)} (hU : (boxW (T := T) U)ᴴ * boxW U = 1)
    (hclean : OutClean idx f U) (t : ℕ) (ht : t < T) (o : Qubits n → Ans n b) :
    mulR (wEval (boxW (T := T) U) (queryL q idx a0 ⟨t, ht⟩)) (stageM q a0 f t o) =
      stageM q a0 f (t + 1) o := by
  set addr : Qubits n → Qubits n × Fin d := fun x => addrOf a0 (trueTree (fA f) a0 (q x) t) with haddr
  -- the states with the address loaded
  set ψ : Qubits n → WW n l g b T := fun x => (x, enc idx (addr x), hAt q a0 f t x, o x) with hψ
  set θ : Qubits n → WW n l g b T := fun x => (x, enc idx (addr x), hAt q a0 f (t + 1) x, o x) with hθ
  have hload1 : loadFn q idx a0 t ∘ stage (T := T) q a0 f t o = ψ := by
    funext x
    simp only [Function.comp, loadFn, stage, zero_add, hψ, haddr]
    rw [walk_hat_hAt q a0 f ht.le x t le_rfl]
  have hhist : ∀ x, hAt (T := T) q a0 f (t + 1) x =
      Function.update (hAt q a0 f t x) ⟨t, ht⟩ (hAt q a0 f t x ⟨t, ht⟩ + fA f (addr x)) := by
    intro x
    funext j
    by_cases hj : j = ⟨t, ht⟩
    · subst hj
      simp [hAt, trueAns, haddr]
    · have hj' : (j : ℕ) ≠ t := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      simp only [hAt]
      by_cases hlt : (j : ℕ) < t
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  have hload2 : loadFn q idx a0 t ∘ θ = stage (T := T) q a0 f (t + 1) o := by
    funext x
    simp only [Function.comp, loadFn, stage, hθ]
    have hw : walk (q x) (hat (hAt (T := T) q a0 f (t + 1) x)) t =
        trueTree (fA f) a0 (q x) t := walk_hat_hAt q a0 f (by omega) x t (by omega)
    rw [hw]
    simp only [haddr, qubits_add_self]
  set Lm : Matrix (WW n l g b T) (WW n l g b T) ℂ := invM (loadFn q idx a0 t) with hLm
  set Cm : Matrix (WW n l g b T) (WW n l g b T) ℂ :=
    invM (copyFn (l := l) (g := g) (⟨t, ht⟩ : Fin T)) with hCm
  set Bm : Matrix (WW n l g b T) (WW n l g b T) ℂ := boxW U with hBm
  have hψM : mulR Lm (stageM q a0 f t o) = Vmat ψ := by
    rw [hLm, stageM, invM_mul_Vmat, hload1]
  have hθM : mulR Lm (Vmat θ) = stageM q a0 f (t + 1) o := by
    rw [hLm, stageM, invM_mul_Vmat, hload2]
  -- the box followed by the copy
  have hcopy : mulR Cm (mulR Bm (Vmat ψ)) = mulR Bm (Vmat θ) := by
    ext w x
    have e1 : mulR Cm (mulR Bm (Vmat ψ)) w x = mulR Bm (Vmat ψ) (copyFn ⟨t, ht⟩ w) x := by
      rw [mulR_apply, Finset.sum_eq_single (copyFn ⟨t, ht⟩ w)]
      · simp [hCm, invM, (copyFn_inv (l := l) (g := g) (⟨t, ht⟩ : Fin T)) w]
      · intro a _ ha
        simp only [hCm, invM, of_apply]
        rw [if_neg (fun h => ha (by rw [h, (copyFn_inv (l := l) (g := g) (⟨t, ht⟩ : Fin T)) a])), zero_mul]
      · simp
    have e2 : ∀ φ : Qubits n → WW n l g b T, ∀ w : WW n l g b T, mulR Bm (Vmat φ) w x =
        Bm w (φ x) := by
      intro φ w
      rw [mulR_apply, Finset.sum_eq_single (φ x)]
      · simp [Vmat]
      · intro a _ ha
        simp [Vmat, ha]
      · simp
    rw [e1, e2, e2]
    obtain ⟨x', s, h, oo⟩ := w
    simp only [hBm, boxW, of_apply, copyFn, hψ, hθ]
    by_cases hout : outS s = fA f (addr x)
    · -- the box's output is the answer
      have hcond : (x' = x ∧ (Function.update h ⟨t, ht⟩ (h ⟨t, ht⟩ + outS s), oo) =
            (hAt (T := T) q a0 f t x, o x)) ↔
          (x' = x ∧ (h, oo) = (hAt (T := T) q a0 f (t + 1) x, o x)) := by
        rw [hhist x, hout]
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h1, rfl⟩
          refine ⟨rfl, ?_, rfl⟩
          rw [← h1]
          simp [add_assoc, ans_add_self]
        · rintro ⟨rfl, h1, rfl⟩
          refine ⟨rfl, ?_, rfl⟩
          rw [h1]
          simp [add_assoc, ans_add_self]
      simp only [hcond]
    · rw [hclean _ s hout]
      simp
  have hev : wEval Bm (queryL q idx a0 ⟨t, ht⟩) = Lm * Bmᴴ * Cm * Bm * Lm := by
    simp only [queryL, wEval, WStep.mat, Matrix.one_mul, hLm, hCm]
  rw [hev]
  simp only [mulR_mul]
  rw [hψM, hcopy, ← mulR_mul Bmᴴ, hU, mulR_one, hθM]

theorem computeUpTo_action {U : Op (RegS n l g b)} (hU : (boxW (T := T) U)ᴴ * boxW U = 1)
    (hclean : OutClean idx f U) (o : Qubits n → Ans n b) :
    ∀ (t : ℕ) (ht : t ≤ T), mulR (wEval (boxW (T := T) U) (computeUpTo q idx a0 t ht))
        (stageM q a0 f 0 o) = stageM q a0 f t o
  | 0, _ => by simp only [computeUpTo, wEval, mulR_one]
  | t + 1, h => by
    rw [computeUpTo, wEval_append, mulR_mul, computeUpTo_action hU hclean o t (by omega)]
    exact queryL_action q idx a0 f hU hclean t h o

/-- **BACS's `U_g`**: `|x, 0, 0, o⟩ ↦ |x, 0, 0, o + g(x)⟩`, where `g(x)` is the output of `q x`, for
a tree of depth `≤ T`. -/
theorem computeG_action {U : Op (RegS n l g b)}
    (hB : boxW (T := T) U ∈ unitaryGroup (WW n l g b T) ℂ)
    (hclean : OutClean idx f U) (hq : ∀ x, (q x).DepthLE T) :
    mulR (wEval (boxW (T := T) U) (computeG q idx a0)) (stageM q a0 f 0 fun _ => 0) =
      stageM q a0 f 0 fun x => (q x).run (fA f) := by
  have hU : (boxW (T := T) U)ᴴ * boxW U = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hB
  set C : Matrix (WW n l g b T) (WW n l g b T) ℂ := wEval (boxW (T := T) U) (computeL q idx a0) with hC
  have hCu : C ∈ unitaryGroup (WW n l g b T) ℂ := wEval_mem_unitaryGroup hB _
  have hCinv : Cᴴ * C = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hCu
  have h1 : mulR C (stageM q a0 f 0 fun _ => 0) = stageM q a0 f T fun _ => 0 :=
    computeUpTo_action q idx a0 f hU hclean _ T le_rfl
  have h2 : mulR C (stageM q a0 f 0 fun x => (q x).run (fA f)) =
      stageM q a0 f T fun x => (q x).run (fA f) :=
    computeUpTo_action q idx a0 f hU hclean _ T le_rfl
  have h3 : mulR (invM (resFn (l := l) (g := g) (T := T) q)) (stageM q a0 f T fun _ => 0) =
      stageM q a0 f T fun x => (q x).run (fA f) := by
    rw [stageM, invM_mul_Vmat]
    congr 1
    funext x
    simp only [Function.comp, resFn, stage, zero_add]
    rw [walk_hat_hAt q a0 f le_rfl x T le_rfl, trueTree_run_depth _ _ (hq x)]
    rfl
  have hev : wEval (boxW (T := T) U) (computeG q idx a0) =
      Cᴴ * invM (resFn (l := l) (g := g) (T := T) q) * C := by
    simp only [computeG, wEval_append, wEval_wAdj, wEval, WStep.mat, Matrix.one_mul]
    rw [← hC, Matrix.mul_assoc]
  rw [hev]
  simp only [mulR_mul]
  rw [h1, h3, ← h2, ← mulR_mul, hCinv, mulR_one]

end Program

end

end QCertBench.HAMSIM
