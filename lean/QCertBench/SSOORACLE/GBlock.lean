import QCertBench.SSOORACLE.Prep

/-!
# SSOORACLE: the `G` block of `Y` (issue SSO-18)

On the register `(j, t, r)` (`n + (1 + n)` qubits) with `n` work qubits `G`: the position oracle on
`(j, G)` writes `f(j, 0)` into `G` (`0 < d`), Toffoli gates XOR `G` into `r` when `t = 1`, and the
inverse position oracle on `(j, G)` clears `G`. With `G` clean it is the basis permutation
`r ↦ r ⊕ t·f(j, 0)` (`cleanImpl_gBlock`). Basis-state lemmas for box calls and Toffoli layers.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-! ## Basis states -/

section Basis

variable {k N : ℕ}

/-- A box that maps the label on its wires to one basis state, on a basis state. -/
lemma act_embed_ket_of_eq (e : Fin k ↪ Fin N) {U : Op k} {y : Qubits N} {z : Qubits k}
    (h : act U (ket (y ∘ e)) = ket z) : act (embed e U) (ket y) = ket (fill e z y) := by
  have hent : ∀ a, U a (y ∘ e) = if a = z then 1 else 0 := by
    intro a
    have := congrArg (fun φ : State k => φ a) h
    simpa only [act_ket, ket_apply] using this
  ext x
  rw [act_ket, ket_apply]
  show embed e U x y = _
  rw [embed_apply]
  by_cases hA : Agree e x y
  · rw [ite_eq_left hA, hent]
    have hiff : x = fill e z y ↔ x ∘ e = z := by
      constructor
      · rintro rfl
        exact fill_comp e z y
      · intro h'
        rw [← h', fill_of_agree hA.symm]
    by_cases hx : x ∘ e = z
    · rw [ite_eq_left hx, ite_eq_left (hiff.2 hx)]
    · rw [ite_eq_right hx, ite_eq_right fun h' => hx (hiff.1 h')]
  · rw [ite_eq_right hA, ite_eq_right]
    rintro rfl
    exact hA (agree_fill e z y).symm

/-- `fill e z y` is the label that is `z` on the wires of `e` and `y` elsewhere. -/
lemma fill_eq_of {e : Fin k ↪ Fin N} {z : Qubits k} {y y' : Qubits N}
    (h1 : ∀ i, y' (e i) = z i) (h2 : ∀ j, (∀ i, e i ≠ j) → y' j = y j) : fill e z y = y' := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [h1]
    exact congrFun (fill_comp e z y) i
  · replace hj : ∀ i, e i ≠ j := fun i h => hj ⟨i, h⟩
    rw [h2 j hj]
    exact ((agree_fill e z y) j hj).symm

lemma eval_single {ι : Type} {sz : ι → ℕ} {acc : ι → Access} (U : ∀ i, Op (sz i)) {j : ℕ}
    (s : QSym ι sz acc j) (e : Fin j ↪ Fin N) :
    Circuit.eval (interp U) [(⟨s, e⟩ : Instr (QSym ι sz acc) N)] = embed e (interp U j s) := by
  show 1 * embed e (interp U j s) = _
  rw [one_mul]

lemma eval_ofCircuit' {ι : Type} {sz : ι → ℕ} {acc : ι → Access} (U : ∀ i, Op (sz i))
    (C : Circuit Gate N) :
    Circuit.eval (interp U) (Program.ofCircuit C : Program ι sz acc N) = MBU.gateOp C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    show Circuit.eval (interp U) (Program.ofCircuit C) * embed i.wires (interp U _ (Sum.inl i.gate)) =
      Circuit.eval (fun _ g => g.mat) C * embed i.wires i.gate.mat
    rw [ih]
    rfl

end Basis

/-! ## Toffoli layers on basis states -/

section Toff

variable {N : ℕ}

/-- Toffoli gates `(c, a i → b i)` for `i ∈ L`: `b i ⊕= c ∧ a i`. -/
def toffLayer {m : ℕ} (c : Fin N) (a b : Fin m → Fin N) (L : List (Fin m)) : Circuit Gate N :=
  L.flatMap fun i => MCGATE.ncToffoli c (a i) (b i)

lemma act_toffLayer {m : ℕ} (c : Fin N) (a b : Fin m → Fin N) (hb : Function.Injective b)
    (hca : ∀ i, c ≠ a i) (hcb : ∀ i, c ≠ b i) (hab : ∀ i i', a i ≠ b i') :
    ∀ (L : List (Fin m)), L.Nodup → ∀ y : Qubits N,
      act (MBU.gateOp (toffLayer c a b L)) (ket y) =
        ket (fun j => if ∃ i ∈ L, j = b i ∧ y c = 1 ∧ y (a i) = 1 then y j + 1 else y j)
  | [], _, y => by
    have h1 : MBU.gateOp (toffLayer c a b ([] : List (Fin m))) = 1 := rfl
    rw [h1, act_one_apply]
    congr 1
    funext j
    simp
  | i :: L, hnd, y => by
    rw [List.nodup_cons] at hnd
    rw [toffLayer, gateOp_flatMap_cons, AA.act_mul_apply, MCGATE.gateOp_ncToffoli_perm (hca i)
      (hcb i) (hab i i), MCGATE.act_perm_ket]
    rw [show L.flatMap (fun i => MCGATE.ncToffoli c (a i) (b i)) = toffLayer c a b L from rfl,
      act_toffLayer c a b hb hca hcb hab L hnd.2]
    congr 1
    funext j
    have hcy : EXACTUNIV.toffMap c (a i) (b i) y c = y c := by
      unfold EXACTUNIV.toffMap
      split_ifs
      · rw [Function.update_of_ne (hcb i)]
      · rfl
    have hay : ∀ i', EXACTUNIV.toffMap c (a i) (b i) y (a i') = y (a i') := by
      intro i'
      unfold EXACTUNIV.toffMap
      split_ifs
      · rw [Function.update_of_ne (hab i' i)]
      · rfl
    simp only [hcy, hay]
    unfold EXACTUNIV.toffMap
    by_cases hj : j = b i
    · subst hj
      have hnot : ¬∃ i' ∈ L, b i = b i' ∧ y c = 1 ∧ y (a i') = 1 := by
        rintro ⟨i', hi', he, _⟩
        exact hnd.1 (hb he ▸ hi')
      rw [ite_eq_right hnot]
      by_cases hc : y c = 1 ∧ y (a i) = 1
      · rw [ite_eq_left hc, Function.update_self,
          ite_eq_left ⟨i, List.mem_cons_self, rfl, hc⟩]
      · rw [ite_eq_right hc, ite_eq_right]
        rintro ⟨i', hi', he, hc'⟩
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact hc hc'
        · exact hnd.1 (hb he ▸ hi')
    · have hyj : (if y c = 1 ∧ y (a i) = 1 then Function.update y (b i) (y (b i) + 1) else y) j =
          y j := by
        split_ifs
        · rw [Function.update_of_ne hj]
        · rfl
      rw [hyj]
      congr 1
      apply propext
      constructor
      · rintro ⟨i', hi', he, hc'⟩
        exact ⟨i', List.mem_cons_of_mem _ hi', he, hc'⟩
      · rintro ⟨i', hi', he, hc'⟩
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact absurd he hj
        · exact ⟨i', hi', he, hc'⟩

end Toff

/-! ## The `G` block -/

section GB

variable {n p : ℕ}

lemma toNat_zero0 (m : ℕ) : toNat (0 : Qubits m) = 0 := by
  simp [CIRCUIT.toNat]

/-- The position oracle on `(j, G)`. -/
def gJG (n : ℕ) : Fin (n + n) ↪ Fin ((n + (1 + n)) + n) :=
  MCGATE.sumEmb (Fin.castAddEmb (1 + n)) (Function.Embedding.refl (Fin n))

/-- The positions of `t` and `r` in `(j, t, r)`. -/
def tpos (n : ℕ) : Fin (n + (1 + n)) := Fin.natAdd n (Fin.castAdd n 0)
def rpos {n : ℕ} (i : Fin n) : Fin (n + (1 + n)) := Fin.natAdd n (Fin.natAdd 1 i)

/-- The wires `t`, `r_i`, `G_i` of the block's register. -/
def gt (n : ℕ) : Fin ((n + (1 + n)) + n) := Fin.castAdd n (tpos n)
def gr {n : ℕ} (i : Fin n) : Fin ((n + (1 + n)) + n) := Fin.castAdd n (rpos i)
def gG {n : ℕ} (i : Fin n) : Fin ((n + (1 + n)) + n) := Fin.natAdd (n + (1 + n)) i

/-- **The `G` block**: `O_pos` on `(j, G)`, Toffoli `(t, G_i → r_i)`, `O_pos†` on `(j, G)`. -/
def gBlock (n p : ℕ) : Program Box (size n p) access ((n + (1 + n)) + n) :=
  [(⟨Sum.inr ⟨Box.pos, BoxSym.fwd⟩, gJG n⟩ : Instr (QSym Box (size n p) access) _)] ++
    Program.ofCircuit (toffLayer (gt n) gG gr (List.finRange n)) ++
    [(⟨Sum.inr ⟨Box.pos, BoxSym.inv rfl⟩, gJG n⟩ : Instr (QSym Box (size n p) access) _)]

/-- `r ↦ r ⊕ t·f(j, 0)` on `(j, t, r)`. -/
def gmap (pos : Qubits n → Qubits n → Qubits n) (x : Qubits (n + (1 + n))) : Qubits (n + (1 + n)) :=
  fun k => if ∃ i, k = rpos i ∧ x (tpos n) = 1 ∧ pos (fun i => x (Fin.castAdd (1 + n) i)) 0 i = 1
    then x k + 1 else x k

lemma gr_injective : Function.Injective (gr (n := n)) := by
  intro i i' h
  simpa [gr, rpos] using h

theorem cleanImpl_gBlock {d : ℕ} (hd : 1 ≤ d) {A : Op n} {pos : Qubits n → Qubits n → Qubits n}
    {O : ∀ i, Op (size n p i)} (hO : Sparse.IsPositionOracle (s := d) A pos (O .pos)) :
    MCGATE.CleanImpl (interp O) (gBlock n p) (EXACTUNIV.perm (gmap pos)) := by
  apply MCGATE.cleanImpl_of_ket
  intro x
  set j : Qubits n := fun i => x (Fin.castAdd (1 + n) i) with hj
  have hOj : act (O .pos) (ket (Fin.append j 0)) = ket (Fin.append j (pos j 0)) :=
    hO.2.1 j 0 (by rw [toNat_zero0]; omega)
  have hOjH : act (n := n + n) (O .pos)ᴴ (ket (Fin.append j (pos j 0))) = ket (Fin.append j 0) := by
    have h : star (O .pos : Op (n + n)) * (O .pos : Op (n + n)) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hO.1
    calc act (n := n + n) (O .pos)ᴴ (ket (Fin.append j (pos j 0)))
        = act (n := n + n) (O .pos)ᴴ (act (n := n + n) (O .pos) (ket (Fin.append j 0))) :=
          congrArg (act (n := n + n) (O .pos)ᴴ) hOj.symm
      _ = act (n := n + n) ((O .pos)ᴴ * O .pos) (ket (Fin.append j 0)) :=
          (AA.act_mul_apply _ _ _).symm
      _ = ket (Fin.append j 0) := by
          rw [show ((O .pos)ᴴ * O .pos : Op (n + n)) = 1 from h]
          exact act_one_apply _
  have hcomp0 : (Fin.append x (0 : Qubits n)) ∘ gJG n = Fin.append j 0 := by
    rw [gJG, MCGATE.append_comp_sumEmb]
    rfl
  set y : Qubits ((n + (1 + n)) + n) := Fin.append x (pos j 0) with hy
  have hfill1 : fill (gJG n) (Fin.append j (pos j 0)) (Fin.append x 0) = y := by
    apply fill_eq_of
    · intro i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [gJG, MCGATE.sumEmb_castAdd, hy, Fin.append_left, Fin.append_left]
        rfl
      · rw [gJG, MCGATE.sumEmb_natAdd, hy, Fin.append_right, Fin.append_right]
        rfl
    · intro k hk
      induction k using Fin.addCases with
      | left a =>
        rw [hy, Fin.append_left, Fin.append_left]
      | right b => exact absurd (by rw [gJG, MCGATE.sumEmb_natAdd]; rfl) (hk (Fin.natAdd n b))
  set y2 : Qubits ((n + (1 + n)) + n) := fun k =>
    if ∃ i ∈ List.finRange n, k = gr i ∧ y (gt n) = 1 ∧ y (gG i) = 1 then y k + 1 else y k
    with hy2
  have hcomp2 : y2 ∘ gJG n = Fin.append j (pos j 0) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Function.comp_apply, gJG, MCGATE.sumEmb_castAdd, hy2, Fin.append_left]
      rw [ite_eq_right]
      · rw [hy, Fin.append_left]
        rfl
      · rintro ⟨i', _, he, _⟩
        have := congrArg Fin.val he
        simp [gr, rpos] at this
        omega
    · simp only [Function.comp_apply, gJG, MCGATE.sumEmb_natAdd, hy2, Fin.append_right]
      rw [ite_eq_right]
      · rw [hy, Fin.append_right]
        rfl
      · rintro ⟨i', _, he, _⟩
        have := congrArg Fin.val he
        simp [gr] at this
        omega
  have hfill2 : fill (gJG n) (Fin.append j 0) y2 = Fin.append (gmap pos x) 0 := by
    apply fill_eq_of
    · intro i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · have hn : ¬∃ i', (Fin.castAddEmb (1 + n)) a = rpos i' ∧ x (tpos n) = 1 ∧
            pos (fun i => x (Fin.castAdd (1 + n) i)) 0 i' = 1 := by
          rintro ⟨i', he, _⟩
          have := congrArg Fin.val he
          simp [rpos] at this
          omega
        rw [gJG, MCGATE.sumEmb_castAdd, Fin.append_left, Fin.append_left, gmap, ite_eq_right hn]
        rfl
      · rw [gJG, MCGATE.sumEmb_natAdd, Fin.append_right, Fin.append_right]
        rfl
    · intro k hk
      induction k using Fin.addCases with
      | left a =>
        rw [Fin.append_left, gmap, hy2]
        simp only [hy, gt, gG, gr, Fin.append_left, Fin.append_right, List.mem_finRange, true_and,
          Fin.castAdd_inj]
        rfl
      | right b => exact absurd (by rw [gJG, MCGATE.sumEmb_natAdd]; rfl) (hk (Fin.natAdd n b))
  have e1 : Circuit.eval (interp O)
      [(⟨Sum.inr ⟨Box.pos, BoxSym.fwd⟩, gJG n⟩ : Instr (QSym Box (size n p) access) ((n + (1 + n)) + n))] =
      embed (k := n + n) (gJG n) (O .pos) := by
    show 1 * _ = _
    rw [one_mul]
    rfl
  have e2 : Circuit.eval (interp O)
      [(⟨Sum.inr ⟨Box.pos, BoxSym.inv rfl⟩, gJG n⟩ : Instr (QSym Box (size n p) access) ((n + (1 + n)) + n))] =
      embed (k := n + n) (gJG n) (O .pos)ᴴ := by
    show 1 * _ = _
    rw [one_mul]
    rfl
  have s1 : act (embed (k := n + n) (gJG n) (O .pos)) (ket (Fin.append x 0)) = ket y := by
    have := act_embed_ket_of_eq (gJG n) (U := (O .pos : Op (n + n))) (y := Fin.append x 0)
      (by rw [hcomp0]; exact hOj)
    rw [hfill1] at this
    exact this
  have s2 : act (MBU.gateOp (toffLayer (gt n) gG gr (List.finRange n))) (ket y) = ket y2 :=
    act_toffLayer (gt n) gG gr gr_injective (fun i h => by
        have := congrArg Fin.val h
        simp [gt, gG, tpos] at this
        omega)
      (fun i h => by
        have := congrArg Fin.val h
        simp [gt, gr, tpos, rpos] at this)
      (fun i i' h => by
        have := congrArg Fin.val h
        simp [gG, gr, rpos] at this
        omega)
      (List.finRange n) (List.nodup_finRange n) y
  have s3 : act (embed (k := n + n) (gJG n) (O .pos)ᴴ) (ket y2) =
      ket (Fin.append (gmap pos x) 0) := by
    have := act_embed_ket_of_eq (gJG n) (U := ((O .pos)ᴴ : Op (n + n))) (y := y2)
      (by rw [hcomp2]; exact hOjH)
    rw [hfill2] at this
    exact this
  rw [gBlock, Circuit.eval_append, Circuit.eval_append, eval_ofCircuit', e1, e2, AA.act_mul_apply,
    AA.act_mul_apply, s1, s2, s3, MCGATE.act_perm_ket, tensor_ket]

end GB

end

end QCertBench.SSOORACLE
