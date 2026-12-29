import QAlgLib.LIUQSVTSIM.Sanity
import QAlgLib.EXACTAMP.Rotations

/-!
# LIUQSVTSIM: the Toffoli ladder in the statement's letters

Item `MCGATE`'s network `mcCircOn k 0 X` (Nielsen–Chuang Fig. 4.10: an `X` controlled by `k` qubits in
`|0^k⟩`, with `k − 1` clean work qubits), with one letter `Tof` for each of its Toffoli gates (`toffL`).
* `cleanImpl_toffL`: it implements the same operator.
* `counts_toffL`: no query, no rotation, at most `4k + 1` Clifford and Toffoli gates.
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix QAlgLib.CIRCUIT
open QAlgLib.CTMODEL (gateOp_append)

noncomputable section

variable {a n N : ℕ}

theorem count_append {G : ℕ → Type} (p : ∀ k, G k → Bool) (C D : Circuit G N) :
    Circuit.count p (C ++ D) = Circuit.count p C + Circuit.count p D :=
  List.countP_append

/-! ### The circuit -/

/-- `X` on each wire of `zs`. -/
def xL (zs : List (Fin N)) : Circuit (Sym a n) N :=
  zs.map fun j => ⟨Sym.X, AA.wire j⟩

/-- `Tof` with controls `p`, `q` and target `t`; no instruction unless the wires are distinct. -/
def tofL (p q t : Fin N) : Circuit (Sym a n) N :=
  if h : p ≠ q ∧ p ≠ t ∧ q ≠ t then
    [⟨Sym.Tof, ⟨![p, q, t], ARITH.injective_vec3 h.1 h.2.1 h.2.2⟩⟩] else []

/-- `CNOT` with control `c` and target `t`; no instruction if `c = t`. -/
def cnotL (c t : Fin N) : Circuit (Sym a n) N :=
  if h : c = t then [] else [⟨Sym.CNOT, ⟨![c, t], ARITH.injective_vec2 h⟩⟩]

/-- Item `MCGATE`'s `mcNet t X`. -/
def netL (t : Fin N) : Fin N → List (Fin N) → List (Fin N) → Circuit (Sym a n) N
  | acc, c :: cs, w :: ws => tofL acc c w ++ netL t w cs ws ++ tofL acc c w
  | acc, _, _ => cnotL acc t

/-- Item `MCGATE`'s `mcGate t X`. -/
def gateL (t : Fin N) : List (Fin N) → List (Fin N) → Circuit (Sym a n) N
  | [], _ => xL [t]
  | c :: cs, ws => netL t c cs ws

/-- The controls on `0`: all of them. The list is written as in `mcCircOn k 0 X`. -/
def zerosL (k : ℕ) : List (Fin ((k + 1) + (k - 1))) :=
  ((List.finRange k).filter fun i => (0 : Qubits k) i = 0).map (MCGATE.mcCtrlW k)

/-- **The ladder**: item `MCGATE`'s `mcCircOn k 0 X`, on `k` controls, the target and `k − 1` work
qubits. -/
def toffL (a n k : ℕ) : Circuit (Sym a n) ((k + 1) + (k - 1)) :=
  xL (zerosL k) ++
      gateL (MCGATE.mcTgtW k) ((List.finRange k).map (MCGATE.mcCtrlW k))
        ((List.finRange (k - 1)).map (MCGATE.mcWorkW k)) ++
    xL (zerosL k)

/-! ### Its operator -/

theorem eval_xL (U : Op (a + n)) (zs : List (Fin N)) :
    Circuit.eval (Sym.mat U) (xL zs) = MBU.gateOp (MCGATE.xOn zs) := by
  induction zs with
  | nil => rfl
  | cons j zs ih =>
    rw [MCGATE.xOn, List.flatMap_cons, gateOp_append, xL, List.map_cons, Circuit.eval_cons,
      MBU.oneC, MBU.gateOp, MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
    exact congrArg (· * _) ih

theorem eval_cnotL (U : Op (a + n)) (c t : Fin N) :
    Circuit.eval (Sym.mat U) (cnotL c t) = MBU.gateOp (MCGATE.ctrlC Gate.X c t) := by
  unfold cnotL MCGATE.ctrlC MBU.gateOp
  split_ifs with h
  · rfl
  · rw [Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil, Circuit.eval_nil]
    rfl

theorem eval_tofL (U : Op (a + n)) {p q t : Fin N} (h1 : p ≠ q) (h2 : p ≠ t) (h3 : q ≠ t) :
    Circuit.eval (Sym.mat U) (tofL p q t) = MBU.gateOp (MCGATE.ncToffoli p q t) := by
  rw [(MCGATE.toffoli_claim N p q t h1 h2 h3).1, tofL, dite_eq_left ⟨h1, h2, h3⟩, Circuit.eval_cons,
    Circuit.eval_nil, Matrix.one_mul]
  rfl

theorem eval_netL (U : Op (a + n)) (t : Fin N) : ∀ (cs ws : List (Fin N)) (acc : Fin N),
    (acc :: (cs ++ ws)).Nodup →
      Circuit.eval (Sym.mat U) (netL t acc cs ws) = MBU.gateOp (MCGATE.mcNet t Gate.X acc cs ws)
  | [], _, acc, _ => by
    simp only [netL, MCGATE.mcNet]
    exact eval_cnotL U acc t
  | _ :: _, [], acc, _ => by
    simp only [netL, MCGATE.mcNet]
    exact eval_cnotL U acc t
  | c :: cs, w :: ws, acc, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 h2
    have e1 : acc ≠ c := fun e => h1 (by simp [e])
    have e2 : acc ≠ w := fun e => h1 (by simp [e])
    have e3 : c ≠ w := fun e => h3 (by simp [e])
    rw [netL, MCGATE.mcNet, Circuit.eval_append, Circuit.eval_append, gateOp_append, gateOp_append,
      eval_tofL U e1 e2 e3, eval_netL U t cs ws w (List.nodup_middle.1 h4)]

theorem nodup_wires (k : ℕ) : ((List.finRange k).map (MCGATE.mcCtrlW k) ++
    (List.finRange (k - 1)).map (MCGATE.mcWorkW k)).Nodup := by
  have hc : ∀ i : Fin k, (MCGATE.mcCtrlW k i : ℕ) = i := fun i => rfl
  have hw : ∀ j : Fin (k - 1), (MCGATE.mcWorkW k j : ℕ) = k + 1 + j := fun j => rfl
  refine List.Nodup.append ((List.nodup_finRange k).map fun i j h => ?_)
    ((List.nodup_finRange (k - 1)).map fun i j h => ?_) fun x h1 h2 => ?_
  · have := congrArg Fin.val h
    rw [hc, hc] at this
    exact Fin.ext this
  · have := congrArg Fin.val h
    rw [hw, hw] at this
    exact Fin.ext (by omega)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, -, hj⟩ := List.mem_map.1 h2
    have := congrArg Fin.val hj
    rw [hc, hw] at this
    have := i.isLt
    omega

theorem eval_gateL (U : Op (a + n)) (t : Fin N) : ∀ cs ws : List (Fin N), (cs ++ ws).Nodup →
    Circuit.eval (Sym.mat U) (gateL t cs ws) = MBU.gateOp (MCGATE.mcGate t Gate.X cs ws)
  | [], _, _ => by
    rw [gateL, eval_xL, MCGATE.xOn, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  | c :: cs, ws, h => eval_netL U t cs ws c h

/-- **The ladder implements `X` controlled by `|0^k⟩`.** -/
theorem cleanImpl_toffL (U : Op (a + n)) (k : ℕ) :
    MCGATE.CleanImpl (Sym.mat U) (toffL a n k) (MCGATE.mctrlOn (0 : Qubits k) (op1 pauliXMat)) := by
  have h : Circuit.eval (Sym.mat U) (toffL a n k) = MBU.gateOp (MCGATE.mcCircOn k 0 Gate.X) := by
    rw [toffL, MCGATE.mcCircOn, MCGATE.mcCirc, Circuit.eval_append, Circuit.eval_append,
      gateOp_append, gateOp_append, eval_xL, eval_gateL U _ _ _ (nodup_wires k)]
    rfl
  intro ψ
  rw [h]
  exact ((MCGATE.multiControlled_claim k Gate.X).2.2.2 0).1 ψ

/-! ### Its counts -/

theorem length_netL_le (t : Fin N) : ∀ (cs ws : List (Fin N)) (acc : Fin N),
    (netL (a := a) (n := n) t acc cs ws).length ≤ 2 * ws.length + 1
  | [], ws, acc => by
    simp only [netL, cnotL]
    split_ifs <;> simp
  | _ :: _, [], acc => by
    simp only [netL, cnotL]
    split_ifs <;> simp
  | c :: cs, w :: ws, acc => by
    have h := length_netL_le t cs ws w
    have h1 : (tofL (a := a) (n := n) acc c w).length ≤ 1 := by
      unfold tofL
      split_ifs <;> simp
    rw [netL, List.length_append, List.length_append, List.length_cons]
    omega

/-- The network has no query and no rotation. -/
theorem mem_netL (t : Fin N) : ∀ (cs ws : List (Fin N)) (acc : Fin N),
    ∀ i ∈ netL (a := a) (n := n) t acc cs ws,
      Sym.isQuery i.arity i.gate = false ∧ Sym.isRotation i.arity i.gate = false
  | [], _, acc => by
    simp only [netL, cnotL]
    split_ifs <;> simp [Sym.isQuery, Sym.isRotation]
  | _ :: _, [], acc => by
    simp only [netL, cnotL]
    split_ifs <;> simp [Sym.isQuery, Sym.isRotation]
  | c :: cs, w :: ws, acc => by
    have h1 : ∀ i ∈ tofL (a := a) (n := n) acc c w,
        Sym.isQuery i.arity i.gate = false ∧ Sym.isRotation i.arity i.gate = false := by
      unfold tofL
      split_ifs <;> simp [Sym.isQuery, Sym.isRotation]
    intro i hi
    rw [netL, List.mem_append, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact h1 i hi
    · exact mem_netL t cs ws w i hi
    · exact h1 i hi

/-- **The counts of the ladder.** -/
theorem counts_toffL (a n k : ℕ) : queries (toffL a n k) = 0 ∧
    cliffordToffoli (toffL a n k) ≤ 4 * k + 1 ∧ rotations (toffL a n k) = 0 := by
  have hx : ∀ {N : ℕ} (zs : List (Fin N)), ∀ i ∈ xL (a := a) (n := n) zs,
      Sym.isQuery i.arity i.gate = false ∧ Sym.isRotation i.arity i.gate = false := by
    intro N zs i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact ⟨rfl, rfl⟩
  have hg : ∀ {N : ℕ} (t : Fin N) (cs ws : List (Fin N)), ∀ i ∈ gateL (a := a) (n := n) t cs ws,
      Sym.isQuery i.arity i.gate = false ∧ Sym.isRotation i.arity i.gate = false
    | _, t, [], _ => hx [t]
    | _, t, c :: cs, ws => mem_netL t cs ws c
  have hl : ∀ {N : ℕ} (t : Fin N) (cs ws : List (Fin N)),
      (gateL (a := a) (n := n) t cs ws).length ≤ 2 * ws.length + 1
    | _, t, [], _ => by
      rw [gateL, xL, List.length_map, List.length_singleton]
      omega
    | _, t, c :: cs, ws => length_netL_le t cs ws c
  have hall : ∀ i ∈ toffL a n k,
      Sym.isQuery i.arity i.gate = false ∧ Sym.isRotation i.arity i.gate = false := by
    intro i hi
    rw [toffL, List.mem_append, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hx _ i hi
    · exact hg _ _ _ i hi
    · exact hx _ i hi
  refine ⟨List.countP_eq_zero.2 fun i hi => ?_, List.countP_le_length.trans ?_,
    List.countP_eq_zero.2 fun i hi => ?_⟩
  · rw [(hall i hi).1]
    decide
  · have h1 := hl (MCGATE.mcTgtW k) ((List.finRange k).map (MCGATE.mcCtrlW k))
      ((List.finRange (k - 1)).map (MCGATE.mcWorkW k))
    have h2 : (zerosL k).length ≤ k := by
      rw [zerosL, List.length_map]
      exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
    have h3 : (xL (a := a) (n := n) (zerosL k)).length = (zerosL k).length := List.length_map _
    rw [List.length_map, List.length_finRange] at h1
    rw [toffL, List.length_append, List.length_append, h3]
    rcases k with _ | k
    · have : (zerosL 0).length = 0 := rfl
      omega
    · omega
  · rw [(hall i hi).2]
    decide

end

end QAlgLib.LIUQSVTSIM
