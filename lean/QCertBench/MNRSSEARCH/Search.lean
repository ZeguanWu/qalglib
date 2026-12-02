import QCertBench.MNRSSEARCH.Inline
import QCertBench.MNRSSEARCH.Ideal

/-!
# MNRSSEARCH: the calls of steps 3–4, and the hybrid argument (MNRS p. 11)

* `calls_claim`: the claim `Calls`, from item APPROXREFL's `Calls` (`R(P)` makes `2k(2^s − 1)`
  walk calls) and `counts_inline`.
* `act_embed_encode_fill`, `tensor_zero_eq_place`: a program on the wires of block `i` and the walk
  register, with the other ancillas `0`, acts as on its own register.
* `hybrid`: the claim `Hybrid`, given item APPROXREFL's `Theorem6`: by induction on `j`,
  `‖ψ_j − φ_j‖ ≤ j·2^{1−k}`; each step adds `‖(R(P) + I)|0⟩|v⟩‖` for `v = −ref(M)|φ_j⟩ − ⟨π|…⟩|π⟩`,
  a vector of `A` orthogonal to `|π⟩` with `‖v‖ ≤ 1`.
-/

namespace QCertBench.MNRSSEARCH

open QCertBench.CIRCUIT QCertBench.Query Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB spanOf phaseGap)
open QCertBench.BACKTRACK (encode IsReflBox)
open scoped InnerProductSpace

noncomputable section

/-! ## Counting -/

section Count

variable {r n : ℕ}

lemma calls_flatMap {α : Type*} (b : Box) (c : Call) (l : List α) (f : α → MProgram r n) :
    Program.calls b c (l.flatMap f) = (l.map fun i => Program.calls b c (f i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, calls_append, ih, List.map_cons, List.sum_cons]

lemma queries_flatMap {α : Type*} (l : List α) (f : α → MProgram r n) :
    Program.queries (l.flatMap f) = (l.map fun i => Program.queries (f i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, queries_append, ih, List.map_cons, List.sum_cons]

lemma sum_map_const {α : Type*} (l : List α) (v : ℕ) : (l.map fun _ => v).sum = l.length * v := by
  rw [List.map_const', List.sum_replicate, smul_eq_mul]

lemma sum_map_eq_const {α : Type*} (l : List α) (g : α → ℕ) (v : ℕ) (h : ∀ i ∈ l, g i = v) :
    (l.map g).sum = l.length * v := by
  rw [List.map_congr_left h, sum_map_const]

lemma setups_append (C₁ C₂ : MProgram r n) : setups (C₁ ++ C₂) = setups C₁ + setups C₂ :=
  calls_append _ _ _ _

lemma checks_append (C₁ C₂ : MProgram r n) : checks (C₁ ++ C₂) = checks C₁ + checks C₂ :=
  calls_append _ _ _ _

lemma updates_append (C₁ C₂ : MProgram r n) :
    updates (C₁ ++ C₂) = updates C₁ + updates C₂ := by
  simp only [updates, calls_append]
  ring

lemma setups_flatMap {α : Type*} (l : List α) (f : α → MProgram r n) :
    setups (l.flatMap f) = (l.map fun i => setups (f i)).sum :=
  calls_flatMap _ _ l f

lemma checks_flatMap {α : Type*} (l : List α) (f : α → MProgram r n) :
    checks (l.flatMap f) = (l.map fun i => checks (f i)).sum :=
  calls_flatMap _ _ l f

lemma updates_flatMap {α : Type*} (l : List α) (f : α → MProgram r n) :
    updates (l.flatMap f) = (l.map fun i => updates (f i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, updates_append, ih, List.map_cons, List.sum_cons]

lemma counts_iteration (hC : APPROXREFL.Calls) (T k s r : ℕ) (i : Fin T) :
    setups (iteration T k s r i) = 0 ∧
      updates (iteration T k s r i) = 8 * (k * (2 ^ s - 1)) ∧
      checks (iteration T k s r i) = 1 ∧
      Program.queries (iteration T k s r i) = 1 + 8 * (k * (2 ^ s - 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := counts_inline (APPROXREFL.approxRefl k s (r + r))
  have hq : Program.queries (APPROXREFL.approxRefl k s (r + r)) = 2 * (k * (2 ^ s - 1)) := by
    rw [(hC k s (r + r)).2.2.2.2.1, mul_assoc]
  have e : iteration T k s r i = [call .check (Fin.natAddEmb (T * (k * s)))] ++
      Circuit.mapWires (APPROXREFL.copyWires T (k * s) (r + r) i)
        (inline (APPROXREFL.approxRefl k s (r + r))) := rfl
  rw [e, setups_append, updates_append, checks_append, queries_append]
  simp only [setups, checks, calls_mapWires, queries_mapWires, queries_singleton_call, calls_call]
  have hu : updates (Circuit.mapWires (APPROXREFL.copyWires T (k * s) (r + r) i)
      (inline (APPROXREFL.approxRefl k s (r + r)))) = updates (inline (APPROXREFL.approxRefl k s
        (r + r))) := by
    simp only [updates, calls_mapWires]
  have hu0 : updates [call (r := r) .check (Fin.natAddEmb (T * (k * s)))] = 0 := by
    simp only [updates, calls_call]
    simp
  rw [hu, hu0, h1, h4, hq]
  simp only [setups, checks] at h2 h3
  rw [h2, h3]
  generalize k * (2 ^ s - 1) = t
  simp
  omega

lemma counts_prepare (r a : ℕ) :
    setups (prepare r a) = 1 ∧ updates (prepare r a) = 1 ∧ checks (prepare r a) = 0 ∧
      Program.queries (prepare r a) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [prepare, updates, setups, checks, calls_pair, queries_pair, calls_call,
      queries_singleton_call] <;>
    simp

/-- **The claim `Calls`.** -/
theorem calls_claim (hC : APPROXREFL.Calls) : Calls := by
  intro T k s r
  obtain ⟨p1, p2, p3, p4⟩ := counts_prepare r (T * (k * s))
  have S : setups ((List.finRange T).flatMap (iteration T k s r)) = 0 := by
    rw [setups_flatMap, sum_map_eq_const _ _ 0 fun i _ => (counts_iteration hC T k s r i).1,
      mul_zero]
  have Uu : updates ((List.finRange T).flatMap (iteration T k s r)) =
      T * (8 * (k * (2 ^ s - 1))) := by
    rw [updates_flatMap, sum_map_eq_const _ _ _ fun i _ => (counts_iteration hC T k s r i).2.1,
      List.length_finRange]
  have Cc : checks ((List.finRange T).flatMap (iteration T k s r)) = T := by
    rw [checks_flatMap, sum_map_eq_const _ _ 1 fun i _ => (counts_iteration hC T k s r i).2.2.1,
      List.length_finRange, mul_one]
  have Qq : Program.queries ((List.finRange T).flatMap (iteration T k s r)) =
      T * (1 + 8 * (k * (2 ^ s - 1))) := by
    rw [queries_flatMap, sum_map_eq_const _ _ _ fun i _ =>
      (counts_iteration hC T k s r i).2.2.2, List.length_finRange]
  have hS : setups (searchProg T k s r) = 1 := by
    rw [searchProg, setups_append, p1, S]
  have hU' : updates (searchProg T k s r) = 1 + 8 * T * (k * (2 ^ s - 1)) := by
    rw [searchProg, updates_append, p2, Uu]
    ring
  have hC' : checks (searchProg T k s r) = T := by
    rw [searchProg, checks_append, p3, Cc, zero_add]
  refine ⟨hS, hU', hC', ?_⟩
  rw [hS, hU', hC', searchProg, queries_append, p4, Qq]
  generalize k * (2 ^ s - 1) = t
  ring

end Count

/-! ## A register state placed on some wires -/

section Place

variable {m n : ℕ}

/-- `y ↦` the label with `y` on the wires `w` and `c` on the others. -/
def fillEmb (w : Fin m ↪ Fin n) (c : Qubits n) : Qubits m ↪ Qubits n :=
  ⟨fun y => fill w y c, fun y y' h => by
    rw [← fill_comp w y c, ← fill_comp w y' c]
    exact congrArg (· ∘ w) h⟩

lemma encode_fill_apply (w : Fin m ↪ Fin n) (c : Qubits n) (φ : State m) (x : Qubits n) :
    encode (fillEmb w c) φ x = if Agree w c x then φ (x ∘ w) else 0 := by
  rw [encode, sum_apply']
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : Agree w c x
  · rw [ite_eq_left h, Finset.sum_eq_single (x ∘ w)]
    · rw [ite_eq_left]
      exact (fill_of_agree h).symm
    · intro y _ hy
      rw [ite_eq_right]
      intro hx
      apply hy
      rw [hx]
      exact (fill_comp w y c).symm
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_right]
    intro hx
    exact h (hx ▸ agree_fill w y c)

/-- An operator on the wires `w` acts on a state placed there as on its own register. -/
lemma act_embed_encode_fill (w : Fin m ↪ Fin n) (c : Qubits n) (A : Op m) (φ : State m) :
    act (embed w A) (encode (fillEmb w c) φ) = encode (fillEmb w c) (act A φ) := by
  ext x
  rw [act_apply, encode_fill_apply]
  simp_rw [encode_fill_apply, embed_apply]
  by_cases h : Agree w c x
  · rw [ite_eq_left h, act_apply]
    rw [sum_agree w c (fun x' => (if Agree w x x' then A (x ∘ w) (x' ∘ w) else 0) *
      (if Agree w c x' then φ (x' ∘ w) else 0)) (fun x' hx' => by rw [ite_eq_right hx', mul_zero])]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : Agree w c (fill w y c) := agree_fill w y c
    have h2 : Agree w x (fill w y c) := h.symm.trans h1
    rw [ite_eq_left h2, ite_eq_left h1, fill_comp]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x' _ => ?_
    by_cases h1 : Agree w c x'
    · rw [ite_eq_right (fun h2 => h (h1.trans h2.symm)), zero_mul]
    · rw [ite_eq_right h1, mul_zero]

lemma copyWires_castAdd (T s q : ℕ) (j : Fin T) (c : Fin s) :
    APPROXREFL.copyWires T s q j (Fin.castAdd q c) = Fin.castAdd q (finProdFinEquiv (j, c)) := by
  exact Fin.append_left (fun a : Fin s => Fin.castAdd q (finProdFinEquiv (j, a)))
    (Fin.natAdd (T * s)) c

lemma copyWires_natAdd (T s q : ℕ) (j : Fin T) (t : Fin q) :
    APPROXREFL.copyWires T s q j (Fin.natAdd s t) = Fin.natAdd (T * s) t := by
  exact Fin.append_right (fun a : Fin s => Fin.castAdd q (finProdFinEquiv (j, a)))
    (Fin.natAdd (T * s)) t

/-- **All ancillas `0`, placed through block `j`.** -/
lemma tensor_zero_eq_place (T s q : ℕ) (j : Fin T) (u : State q) :
    tensor (ket (0 : Qubits (T * s))) u =
      encode (fillEmb (APPROXREFL.copyWires T s q j) 0) (tensor (ket (0 : Qubits s)) u) := by
  ext x
  rw [encode_fill_apply, tensor_apply, ket_apply]
  set w := APPROXREFL.copyWires T s q j
  have hlast : (fun t => (x ∘ w) (Fin.natAdd s t)) = fun t => x (Fin.natAdd (T * s) t) := by
    funext t
    simp only [Function.comp_apply, w, copyWires_natAdd]
  by_cases h0 : (fun i => x (Fin.castAdd q i)) = 0
  · have hag : Agree w 0 x := by
      intro i hi
      induction i using Fin.addCases with
      | left m => exact (congrFun h0 m).symm
      | right t => exact absurd (copyWires_natAdd T s q j t) (hi (Fin.natAdd s t))
    have hfirst : (fun c => (x ∘ w) (Fin.castAdd q c)) = 0 := by
      funext c
      simp only [Function.comp_apply, w, copyWires_castAdd]
      exact congrFun h0 _
    rw [ite_eq_left h0, one_mul, ite_eq_left hag, tensor_apply, ket_apply, ite_eq_left hfirst,
      one_mul, hlast]
  · rw [ite_eq_right h0, zero_mul]
    obtain ⟨m, hm⟩ : ∃ m, x (Fin.castAdd q m) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (funext hc)
    split_ifs with hag
    · rw [tensor_apply, ket_apply, ite_eq_right, zero_mul]
      intro hz
      obtain ⟨⟨j', c⟩, rfl⟩ := finProdFinEquiv.surjective m
      by_cases hj : j' = j
      · subst hj
        apply hm
        have := congrFun hz c
        simpa [w, copyWires_castAdd] using this
      · apply hm
        refine (hag _ fun c' => ?_).symm
        induction c' using Fin.addCases with
        | left c'' =>
          rw [copyWires_castAdd]
          intro h
          have := finProdFinEquiv.injective (Fin.castAdd_injective _ _ h)
          exact hj (congrArg Prod.fst this).symm
        | right t =>
          rw [copyWires_natAdd]
          exact fun h => castAdd_ne_natAdd _ _ h.symm
    · rfl

end Place

/-! ## The hybrid argument -/

section Hybrid

variable {X : Type} [Fintype X] [DecidableEq X] {r : ℕ}

lemma zero_append_zero (a q : ℕ) : (Fin.append (0 : Qubits a) (0 : Qubits q)) = 0 := by
  funext i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i => rw [Fin.append_right]; rfl

lemma ket_zero_split (a q : ℕ) : (ket (0 : Qubits (a + q))) = tensor (ket 0) (ket 0) := by
  rw [tensor_ket, zero_append_zero]

/-- `w ↦ |0⟩|w⟩_d`, a linear map. -/
def ancPlace {X : Type} [Fintype X] {r : ℕ} (a : ℕ) (e : X ↪ Qubits r) :
    EuclideanSpace ℂ (X × X) →ₗ[ℂ] State (a + (r + r)) where
  toFun w := tensor (ket 0) (encode (pairEnc e) w)
  map_add' u w := by rw [BACKTRACK.encode_add, tensor_add_right]
  map_smul' c w := by rw [BACKTRACK.encode_smul, tensor_smul_right]; rfl

/-- The error of one step: `A(Φ(cπ + v)) − Φ(cπ − v) = (A + I)Φ(v)` when `AΦ(π) = Φ(π)`. -/
lemma tau_identity {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ} (A : Op n)
    (Φ : E →ₗ[ℂ] State n) (π v : E) (c : ℂ) (hfix : act A (Φ π) = Φ π) :
    act A (Φ (c • π + v)) - Φ (c • π - v) = act (A + 1) (Φ v) := by
  rw [map_add, map_sub, map_smul, map_add, map_smul, hfix, act_add, act_one,
    _root_.add_apply, one_apply_eq_self]
  abel

/-- The operator of the walk-box interpretation of a program is unitary. -/
lemma interp_unitary {W : Op (r + r)} (hW : W ∈ unitaryGroup (Qubits (r + r)) ℂ) :
    ∀ (k : ℕ) (g : APPROXREFL.WSym (r + r) k),
      interp (fun _ : Unit => W) k g ∈ unitaryGroup (Qubits k) ℂ
  | _, .inl g => (gates_unitary _ g).1
  | _, .inr ⟨_, .fwd⟩ => hW
  | _, .inr ⟨_, .inv _⟩ => by
    show Wᴴ ∈ _
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW
  | _, .inr ⟨_, .ctrl _⟩ => controlled_mem_unitaryGroup hW
  | _, .inr ⟨_, .ctrlInv _ _⟩ => by
    show controlled Wᴴ ∈ _
    refine controlled_mem_unitaryGroup ?_
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW

variable {P : Matrix X X ℝ} {π : X → ℝ} {M : Finset X} {e : X ↪ Qubits r} {x₀ : X}
  {U : ∀ b : Box, Op (size r b)}

lemma eval_iteration (hU : IsBoxes P π M e x₀ U) (T k s : ℕ) (i : Fin T) :
    Program.eval U (iteration T k s r i) =
      embed (APPROXREFL.copyWires T (k * s) (r + r) i)
          (Program.eval (fun _ : Unit => Program.eval U (walkProg r))
            (APPROXREFL.approxRefl k s (r + r))) *
        embed (Fin.natAddEmb (T * (k * s))) (opC U) := by
  rw [iteration, AA.Program.eval_cons, eval_mapWires_prog, eval_inline hU.updates,
    instrEval_callC]

lemma iteration_unitary (hU : IsBoxes P π M e x₀ U) (T k s : ℕ) (i : Fin T) :
    Program.eval U (iteration T k s r i) ∈ unitaryGroup (Qubits (T * (k * s) + (r + r))) ℂ := by
  rw [eval_iteration hU]
  refine Submonoid.mul_mem _ (embed_mem_unitaryGroup _ ?_) (embed_mem_unitaryGroup _
    (show opC U ∈ unitaryGroup (Qubits (r + r)) ℂ from hU.check.1))
  exact Circuit.eval_mem_unitaryGroup _ (interp_unitary (walkOp_unitary hU.updates)) _

/-- Steps 3: `|0⟩|0̄, 0̄⟩ ↦ |0⟩|π⟩`. -/
lemma act_prepare (he : e x₀ = 0) (hU : IsBoxes P π M e x₀ U) (a : ℕ) :
    act (Program.eval U (prepare r a)) (ket 0) =
      tensor (ket 0) (encode (pairEnc e) (APPROXREFL.statState P π)) := by
  have h0 : pairEnc e (x₀, x₀) = 0 := by
    show Fin.append (e x₀) (e x₀) = 0
    rw [he, zero_append_zero]
  have hS : act (opS U) (ket (pairEnc e (x₀, x₀))) = encode (pairEnc e) (setupState π x₀) :=
    hU.setupMaps
  have hA : ∀ x, act (opA U) (ket (pairEnc e (x, x₀))) = encode (pairEnc e) (walkA P x) :=
    hU.updates.mapsA
  rw [prepare, AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, one_mul,
    instrEval_callA, instrEval_callS, AA.act_mul_apply, ket_zero_split, AE.act_embed_natAdd,
    AE.act_embed_natAdd, ← h0, hS]
  congr 1
  rw [setupState, encode_sum, map_sum, APPROXREFL.statState, encode_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [BACKTRACK.encode_smul, map_smul, encode_single, hA, BACKTRACK.encode_smul]

/-- The first `j` iterations. -/
def preProg (T k s r j : ℕ) : MProgram r (T * (k * s) + (r + r)) :=
  prepare r (T * (k * s)) ++ ((List.finRange T).take j).flatMap (iteration T k s r)

lemma preProg_zero (T k s r : ℕ) : preProg T k s r 0 = prepare r (T * (k * s)) := by
  simp [preProg]

lemma preProg_succ (T k s r j : ℕ) (hj : j < T) :
    preProg T k s r (j + 1) = preProg T k s r j ++ iteration T k s r ⟨j, hj⟩ := by
  rw [preProg, preProg, List.take_add_one, List.flatMap_append, List.append_assoc]
  congr 2
  rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_finRange]
  simp

lemma preProg_T (T k s r : ℕ) : preProg T k s r T = searchProg T k s r := by
  rw [preProg, searchProg]
  congr 2
  exact List.take_of_length_le (by simp)

/-- **The hybrid argument**, given Theorem 6 and the uniqueness of `|π⟩`. -/
theorem hybrid_of (h6 : APPROXREFL.Theorem6) (hch : APPROXREFL.ChainHyps P π) (he : e x₀ = 0)
    (hU : IsBoxes P π M e x₀ U) (T k s : ℕ) (h2π : 2 * Real.pi ≤ 2 ^ s * phaseGap P) :
    ‖act (Program.eval U (searchProg T k s r)) (ket 0) -
        tensor (ket 0) (encode (pairEnc e) (idealState P π M T))‖ ≤ T * (2 / 2 ^ k) := by
  set W := Program.eval U (walkProg r) with hW
  have hbox : IsReflBox (SZEGEDYDETECT.mu P) (pairEnc e) W :=
    ⟨walkOp_unitary hU.updates, act_walkOp he hU.updates⟩
  obtain ⟨hfix, hrefl⟩ := h6 k s (r + r) X P π hch h2π (pairEnc e) W hbox
  set Rm := Program.eval (fun _ : Unit => W) (APPROXREFL.approxRefl k s (r + r)) with hRm
  have hπ1 : ‖APPROXREFL.statState P π‖ = 1 := by
    have := norm_ideal (M := M) hch.stochastic hch.stationary 0
    simpa [idealState] using this
  have hππ : ⟪APPROXREFL.statState P π, APPROXREFL.statState P π⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hπ1]
    simp
  -- the states after `j` iterations, and the ideal ones
  let ψ : ℕ → State (T * (k * s) + (r + r)) := fun j =>
    act (Program.eval U (preProg T k s r j)) (ket 0)
  let φ : ℕ → State (T * (k * s) + (r + r)) := fun j =>
    tensor (ket 0) (encode (pairEnc e) (idealState P π M j))
  have key : ∀ j ≤ T, ‖ψ j - φ j‖ ≤ j * (2 / 2 ^ k) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : ψ 0 = φ 0 := by
        simp only [ψ, φ, preProg_zero, idealState, Function.iterate_zero, id]
        exact act_prepare he hU _
      rw [this, sub_self, norm_zero]
      simp
    | succ j ih =>
      intro hj1
      have hj : j < T := hj1
      have ih' := ih hj.le
      have hGu := iteration_unitary hU T k s ⟨j, hj⟩
      set G := Program.eval U (iteration T k s r ⟨j, hj⟩) with hG
      have hψ : ψ (j + 1) = act G (ψ j) := by
        simp only [ψ, preProg_succ T k s r j hj, AA.Program.eval_append, AA.act_mul_apply]
        rw [hG]
      set g := idealState P π M j with hg
      set h := markFlip M g with hh
      set c := ⟪APPROXREFL.statState P π, h⟫_ℂ with hc
      set v := h - c • APPROXREFL.statState P π with hv
      have hφ : φ (j + 1) = tensor (ket 0) (encode (pairEnc e) (reflAbout
          (APPROXREFL.statState P π) h)) := by
        simp only [φ, idealState, Function.iterate_succ_apply']
        rfl
      -- the error of one iteration on the ideal state
      have hτ : act G (φ j) - φ (j + 1) =
          encode (fillEmb (APPROXREFL.copyWires T (k * s) (r + r) ⟨j, hj⟩) 0)
            (act (Rm + 1) (tensor (ket 0) (encode (pairEnc e) v))) := by
        rw [hG, eval_iteration hU, AA.act_mul_apply, hφ]
        simp only [φ]
        have hchk : ∀ w, act (opC U) (encode (pairEnc e) w) = encode (pairEnc e) (markFlip M w) :=
          hU.check.2
        rw [AE.act_embed_natAdd, hchk, ← hh, tensor_zero_eq_place T (k * s) (r + r) ⟨j, hj⟩,
          tensor_zero_eq_place T (k * s) (r + r) ⟨j, hj⟩, act_embed_encode_fill, ← hRm,
          ← encode_sub]
        congr 1
        have hhv : h = c • APPROXREFL.statState P π + v := by rw [hv]; abel
        have href : reflAbout (APPROXREFL.statState P π) h =
            c • APPROXREFL.statState P π - v := by
          rw [reflAbout, ← hc, hhv]
          rw [show (2 * c) • APPROXREFL.statState P π - (c • APPROXREFL.statState P π + v) =
            c • APPROXREFL.statState P π - v by rw [mul_smul, two_smul]; abel]
        rw [href]
        have key := tau_identity Rm (ancPlace (k * s) e) (APPROXREFL.statState P π) v c hfix
        rw [← hhv] at key
        exact key
      -- `v ∈ A`, `v ⊥ |π⟩`, `‖v‖ ≤ 1`
      have hmem := ideal_mem (M := M) hch.stochastic hch.stationary j
      have hvA : v ∈ spanOf (walkA P) :=
        Submodule.sub_mem _ hmem.2 (Submodule.smul_mem _ _ statState_mem)
      have hvπ : ⟪APPROXREFL.statState P π, v⟫_ℂ = 0 := by
        rw [hv, inner_sub_right, inner_smul_right, hππ, mul_one, hc, sub_self]
      have hv1 : ‖v‖ ≤ 1 := by
        have hh1 : ‖h‖ = 1 := norm_markFlip_ideal hch.stochastic hch.stationary j
        have horth : ⟪c • APPROXREFL.statState P π, v⟫_ℂ = 0 := by
          rw [inner_smul_left, hvπ, mul_zero]
        have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        have : c • APPROXREFL.statState P π + v = h := by rw [hv]; abel
        rw [this, hh1] at hsum
        nlinarith [norm_nonneg v, norm_nonneg (c • APPROXREFL.statState P π)]
      have hτb : ‖act G (φ j) - φ (j + 1)‖ ≤ 2 / 2 ^ k := by
        rw [hτ, BACKTRACK.norm_encode]
        calc ‖act (Rm + 1) (tensor (ket 0) (encode (pairEnc e) v))‖ ≤ 2 / 2 ^ k * ‖v‖ :=
              hrefl v (Submodule.mem_sup_left hvA) hvπ
          _ ≤ 2 / 2 ^ k * 1 := by gcongr
          _ = 2 / 2 ^ k := mul_one _
      calc ‖ψ (j + 1) - φ (j + 1)‖
          = ‖act G (ψ j - φ j) + (act G (φ j) - φ (j + 1))‖ := by
            rw [hψ, map_sub]; congr 1; abel
        _ ≤ ‖act G (ψ j - φ j)‖ + ‖act G (φ j) - φ (j + 1)‖ := norm_add_le _ _
        _ = ‖ψ j - φ j‖ + ‖act G (φ j) - φ (j + 1)‖ := by rw [norm_act hGu]
        _ ≤ j * (2 / 2 ^ k) + 2 / 2 ^ k := add_le_add ih' hτb
        _ = ((j + 1 : ℕ) : ℝ) * (2 / 2 ^ k) := by push_cast; ring
  have := key T le_rfl
  simpa only [ψ, φ, preProg_T] using this

/-- **The claim `Hybrid`**, given item APPROXREFL's `Theorem6`. -/
theorem hybrid (h6 : APPROXREFL.Theorem6) : Hybrid := by
  intro X _ _ P π M hch r e x₀ he U hU T k s h2π
  exact hybrid_of h6 hch he hU T k s h2π

end Hybrid

end

end QCertBench.MNRSSEARCH
