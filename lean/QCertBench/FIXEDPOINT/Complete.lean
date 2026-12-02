import QCertBench.ARITH.Construction

/-!
# FIXEDPOINT: every function has a Boolean circuit

Functional completeness of AND, OR and NOT in item `ARITH`'s model: for `n ≥ 1`, every function
`F : {0,1}^n → {0,1}^m` is computed by some Boolean circuit (`exists_boolCircuit`). This is the
local derivation behind Lin Lin §1.8's "we can perform classical arithmetic operations … using
reversible quantum circuits" for every function; it says nothing about the size.

The circuit is built by extending one list of gates step by step (`Reach`): a literal, the
equality test `[x = a]` as an AND of literals, and every function as the OR of the tests of the
points where it is `1`. The constant `0` is `x₀ ∧ ¬x₀`, which needs an input (`n ≥ 1`).
-/

namespace QCertBench.FIXEDPOINT

open QCertBench.CIRCUIT QCertBench.ARITH

variable {n : ℕ}

/-! ## Extending a list of gates -/

lemma values_snoc_castSucc {g : ℕ} (gs : BoolGates n g) (G : BoolGate (n + g)) (x : Qubits n)
    (j : Fin (n + g)) : (gs.snoc G).values x (Fin.castSucc j) = gs.values x j := by
  show @Fin.snoc (n + g) (fun _ => Fin 2) (gs.values x) (G.eval (gs.values x)) (Fin.castSucc j) = _
  rw [Fin.snoc_castSucc]

lemma values_snoc_last {g : ℕ} (gs : BoolGates n g) (G : BoolGate (n + g)) (x : Qubits n) :
    (gs.snoc G).values x (Fin.last (n + g)) = G.eval (gs.values x) := by
  show @Fin.snoc (n + g) (fun _ => Fin 2) (gs.values x) (G.eval (gs.values x)) (Fin.last _) = _
  rw [Fin.snoc_last]

/-- `gs'` extends `gs`: its first `n + g` nodes have the same values. -/
def Extends {g g' : ℕ} (gs : BoolGates n g) (gs' : BoolGates n g') : Prop :=
  ∃ h : n + g ≤ n + g', ∀ (x : Qubits n) (j : Fin (n + g)), gs'.values x (Fin.castLE h j) = gs.values x j

lemma Extends.refl {g : ℕ} (gs : BoolGates n g) : Extends gs gs :=
  ⟨le_rfl, fun _ _ => rfl⟩

lemma Extends.trans {g g' g'' : ℕ} {gs : BoolGates n g} {gs' : BoolGates n g'}
    {gs'' : BoolGates n g''} (h₁ : Extends gs gs') (h₂ : Extends gs' gs'') : Extends gs gs'' := by
  obtain ⟨h, hv⟩ := h₁
  obtain ⟨h', hv'⟩ := h₂
  refine ⟨h.trans h', fun x j => ?_⟩
  rw [← hv x j, ← hv' x (Fin.castLE h j)]
  rfl

lemma Extends.snoc {g : ℕ} (gs : BoolGates n g) (G : BoolGate (n + g)) : Extends gs (gs.snoc G) :=
  ⟨Nat.le_succ _, fun x j => values_snoc_castSucc gs G x j⟩

/-- The function `h` is the value of a node of `gs`. -/
def Avail {g : ℕ} (gs : BoolGates n g) (h : Qubits n → Fin 2) : Prop :=
  ∃ j : Fin (n + g), ∀ x, gs.values x j = h x

lemma Avail.mono {g g' : ℕ} {gs : BoolGates n g} {gs' : BoolGates n g'} {h : Qubits n → Fin 2}
    (he : Extends gs gs') (ha : Avail gs h) : Avail gs' h := by
  obtain ⟨hle, hv⟩ := he
  obtain ⟨j, hj⟩ := ha
  exact ⟨Fin.castLE hle j, fun x => (hv x j).trans (hj x)⟩

/-- Every list of gates can be extended so that `h` is the value of a node. -/
def Reach (h : Qubits n → Fin 2) : Prop :=
  ∀ (g : ℕ) (gs : BoolGates n g), ∃ (g' : ℕ) (gs' : BoolGates n g'), Extends gs gs' ∧ Avail gs' h

lemma Reach.congr {h h' : Qubits n → Fin 2} (hh : ∀ x, h x = h' x) (hr : Reach h) : Reach h' := by
  intro g gs
  obtain ⟨g', gs', he, j, hj⟩ := hr g gs
  exact ⟨g', gs', he, j, fun x => (hj x).trans (hh x)⟩

lemma reach_input (i : Fin n) : Reach (fun x => x i) :=
  fun g gs => ⟨g, gs, Extends.refl gs, Fin.castAdd g i, fun x => BoolGates.values_castAdd gs x i⟩

lemma reach_not {h : Qubits n → Fin 2} (hr : Reach h) : Reach (fun x => 1 - h x) := by
  intro g gs
  obtain ⟨g', gs', he, j, hj⟩ := hr g gs
  refine ⟨g' + 1, gs'.snoc (.not j), he.trans (Extends.snoc _ _), Fin.last _, fun x => ?_⟩
  refine (values_snoc_last _ _ x).trans ?_
  simp only [BoolGate.eval, hj]

/-- Two reachable functions, both available in one extension. -/
lemma reach_two {h₁ h₂ : Qubits n → Fin 2} (hr₁ : Reach h₁) (hr₂ : Reach h₂) (g : ℕ)
    (gs : BoolGates n g) : ∃ (g' : ℕ) (gs' : BoolGates n g') (j₁ j₂ : Fin (n + g')),
      Extends gs gs' ∧ (∀ x, gs'.values x j₁ = h₁ x) ∧ ∀ x, gs'.values x j₂ = h₂ x := by
  obtain ⟨g₁, gs₁, he₁, ha₁⟩ := hr₁ g gs
  obtain ⟨g₂, gs₂, he₂, j₂, hj₂⟩ := hr₂ g₁ gs₁
  obtain ⟨j₁, hj₁⟩ := ha₁.mono he₂
  exact ⟨g₂, gs₂, j₁, j₂, he₁.trans he₂, hj₁, hj₂⟩

lemma reach_and {h₁ h₂ : Qubits n → Fin 2} (hr₁ : Reach h₁) (hr₂ : Reach h₂) :
    Reach (fun x => min (h₁ x) (h₂ x)) := by
  intro g gs
  obtain ⟨g', gs', j₁, j₂, he, hj₁, hj₂⟩ := reach_two hr₁ hr₂ g gs
  refine ⟨g' + 1, gs'.snoc (.and j₁ j₂), he.trans (Extends.snoc _ _), Fin.last _, fun x => ?_⟩
  refine (values_snoc_last _ _ x).trans ?_
  simp only [BoolGate.eval, hj₁, hj₂]

lemma reach_or {h₁ h₂ : Qubits n → Fin 2} (hr₁ : Reach h₁) (hr₂ : Reach h₂) :
    Reach (fun x => max (h₁ x) (h₂ x)) := by
  intro g gs
  obtain ⟨g', gs', j₁, j₂, he, hj₁, hj₂⟩ := reach_two hr₁ hr₂ g gs
  refine ⟨g' + 1, gs'.snoc (.or j₁ j₂), he.trans (Extends.snoc _ _), Fin.last _, fun x => ?_⟩
  refine (values_snoc_last _ _ x).trans ?_
  simp only [BoolGate.eval, hj₁, hj₂]

/-! ## Every function is reachable -/

lemma fin2_min_one_sub (a : Fin 2) : min a (1 - a) = 0 := by
  revert a; decide

lemma reach_zero (hn : 1 ≤ n) : Reach (fun _ : Qubits n => (0 : Fin 2)) :=
  Reach.congr (fun x => fin2_min_one_sub (x ⟨0, hn⟩))
    (reach_and (reach_input ⟨0, hn⟩) (reach_not (reach_input ⟨0, hn⟩)))

lemma reach_one (hn : 1 ≤ n) : Reach (fun _ : Qubits n => (1 : Fin 2)) :=
  Reach.congr (fun _ => by decide) (reach_not (reach_zero hn))

/-- The literal `[x_i = b]`. -/
lemma reach_literal (i : Fin n) (b : Fin 2) : Reach (fun x => if x i = b then (1 : Fin 2) else 0) := by
  have key : ∀ a : Fin 2, (if a = b then (1 : Fin 2) else 0) = (if b = 1 then a else 1 - a) := by
    revert b; decide
  by_cases hb : b = 1
  · exact Reach.congr (fun x => by rw [key]; simp [hb]) (reach_input i)
  · exact Reach.congr (fun x => by rw [key]; simp [hb]) (reach_not (reach_input i))

lemma fin2_min_ite (p q : Prop) [Decidable p] [Decidable q] :
    min (if p then (1 : Fin 2) else 0) (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma fin2_max_ite (p q : Prop) [Decidable p] [Decidable q] :
    max (if p then (1 : Fin 2) else 0) (if q then 1 else 0) = if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The test that `x` agrees with `a` on the wires of `L`. -/
lemma reach_agree (hn : 1 ≤ n) (a : Qubits n) :
    ∀ L : List (Fin n), Reach (fun x => if ∀ i ∈ L, x i = a i then (1 : Fin 2) else 0)
  | [] => Reach.congr (fun x => by simp) (reach_one hn)
  | i :: L => Reach.congr (fun x => by rw [fin2_min_ite]; simp)
      (reach_and (reach_literal i (a i)) (reach_agree hn a L))

/-- The test `[x = a]`. -/
lemma reach_eq (hn : 1 ≤ n) (a : Qubits n) : Reach (fun x => if x = a then (1 : Fin 2) else 0) :=
  Reach.congr (fun x => by
      have : (∀ i ∈ List.finRange n, x i = a i) ↔ x = a :=
        ⟨fun h => funext fun i => h i (List.mem_finRange i), fun h i _ => h ▸ rfl⟩
      simp only [this])
    (reach_agree hn a (List.finRange n))

/-- The test that `x` is one of the points of `P`. -/
lemma reach_mem (hn : 1 ≤ n) :
    ∀ P : List (Qubits n), Reach (fun x => if x ∈ P then (1 : Fin 2) else 0)
  | [] => Reach.congr (fun x => by simp) (reach_zero hn)
  | a :: P => Reach.congr (fun x => by rw [fin2_max_ite]; simp [List.mem_cons])
      (reach_or (reach_eq hn a) (reach_mem hn P))

/-- Every function of `n ≥ 1` bits is reachable. -/
lemma reach_all (hn : 1 ≤ n) (h : Qubits n → Fin 2) : Reach h := by
  refine Reach.congr (fun x => ?_)
    (reach_mem hn (Finset.univ.filter (fun a => h a = 1)).toList)
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  revert x; intro x
  generalize h x = b
  revert b; decide

/-- All outputs of a function of `n ≥ 1` bits available in one list of gates. -/
lemma exists_gates_all {m : ℕ} (hn : 1 ≤ n) (F : Qubits n → Qubits m) :
    ∀ L : List (Fin m), ∃ (g : ℕ) (gs : BoolGates n g), ∀ j ∈ L, Avail gs (fun x => F x j)
  | [] => ⟨0, .nil, fun _ h => absurd h List.not_mem_nil⟩
  | j :: L => by
    obtain ⟨g, gs, hL⟩ := exists_gates_all hn F L
    obtain ⟨g', gs', he, hj⟩ := reach_all hn (fun x => F x j) g gs
    refine ⟨g', gs', fun j' hj' => ?_⟩
    rcases List.mem_cons.1 hj' with rfl | h
    · exact hj
    · exact (hL j' h).mono he

/-- **Functional completeness**: every function of `n ≥ 1` bits is computed by a Boolean
circuit. -/
theorem exists_boolCircuit {m : ℕ} (hn : 1 ≤ n) (F : Qubits n → Qubits m) :
    ∃ (g : ℕ) (c : BoolCircuit n m g), c.eval = F := by
  obtain ⟨g, gs, hall⟩ := exists_gates_all hn F (List.finRange m)
  have h : ∀ j : Fin m, ∃ k : Fin (n + g), ∀ x, gs.values x k = F x j :=
    fun j => hall j (List.mem_finRange j)
  choose out hout using h
  exact ⟨g, ⟨gs, out⟩, funext fun x => funext fun j => hout j x⟩

end QCertBench.FIXEDPOINT
