import QCertBench.SSOORACLE.Y

/-!
# SSOORACLE: `Y` on `|β, j⟩|0⟩` (Eqs. (43)–(44); issue SSO-18)

The labels `lab β t j r = |β, j⟩|t, r⟩|00⟩` of `R₁R₂q₃q₄`, the action of the three classical parts of
`Y` on them (`act_P_lab`, `act_G_lab`, `act_tail_lab`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT

noncomputable section

/-! ## `fill` on joined registers -/

section Fill

variable {a b c d : ℕ}

lemma fill_sumEmb (e : Fin a ↪ Fin c) (f : Fin b ↪ Fin d) (u : Qubits a) (v : Qubits b)
    (x : Qubits c) (y : Qubits d) :
    fill (MCGATE.sumEmb e f) (Fin.append u v) (Fin.append x y) =
      Fin.append (fill e u x) (fill f v y) := by
  apply fill_eq_of
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [MCGATE.sumEmb_castAdd, Fin.append_left, Fin.append_left]
      exact congrFun (fill_comp e u x) i
    | right i =>
      rw [MCGATE.sumEmb_natAdd, Fin.append_right, Fin.append_right]
      exact congrFun (fill_comp f v y) i
  · intro k hk
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left, Fin.append_left]
      exact ((agree_fill e u x) k fun i h => hk (Fin.castAdd b i) (by
        rw [MCGATE.sumEmb_castAdd, h])).symm
    | right k =>
      rw [Fin.append_right, Fin.append_right]
      exact ((agree_fill f v y) k fun i h => hk (Fin.natAdd a i) (by
        rw [MCGATE.sumEmb_natAdd, h])).symm

lemma fill_natAddEmb (u : Qubits a) (v w : Qubits b) :
    fill (Fin.natAddEmb a) v (Fin.append u w) = Fin.append u v := by
  apply fill_eq_of
  · intro i
    exact Fin.append_right u v i
  · intro k hk
    induction k using Fin.addCases with
    | left k => rw [Fin.append_left, Fin.append_left]
    | right k => exact absurd rfl (hk k)

lemma fill_castAddEmb (u w : Qubits a) (v : Qubits b) :
    fill (Fin.castAddEmb b) u (Fin.append w v) = Fin.append u v := by
  apply fill_eq_of
  · intro i
    exact Fin.append_left u v i
  · intro k hk
    induction k using Fin.addCases with
    | left k => exact absurd rfl (hk k)
    | right k => rw [Fin.append_right, Fin.append_right]

lemma fill_trans (g : Fin a ↪ Fin b) (h : Fin b ↪ Fin c) (v : Qubits a) (x : Qubits c) :
    fill (g.trans h) v x = fill h (fill g v (x ∘ h)) x := by
  apply fill_eq_of
  · intro i
    show fill h _ x (h (g i)) = v i
    rw [show fill h (fill g v (x ∘ h)) x (h (g i)) = (fill h (fill g v (x ∘ h)) x ∘ h) (g i) from rfl,
      fill_comp]
    exact congrFun (fill_comp g v _) i
  · intro k hk
    by_cases hk' : ∃ i', h i' = k
    · obtain ⟨i', rfl⟩ := hk'
      rw [show fill h (fill g v (x ∘ h)) x (h i') = (fill h (fill g v (x ∘ h)) x ∘ h) i' from rfl,
        fill_comp]
      exact ((agree_fill g v (x ∘ h)) i' fun i e => hk i (by
        show h (g i) = h i'
        rw [e])).symm
    · push Not at hk'
      exact ((agree_fill h _ x) k hk').symm

end Fill

/-! ## Labels of `R₁R₂q₃q₄` -/

variable {n : ℕ}

/-- `|β, j⟩|t, r⟩|00⟩`. -/
def lab (β t : Fin 2) (j r : Qubits n) : Qubits (Rg n) :=
  Fin.append (Fin.append ![β] j) (Fin.append (Fin.append ![t] r) (0 : Qubits 2))

lemma append_comp_natAddEmb {m : ℕ} (u : Qubits m) (v : Qubits n) :
    Fin.append u v ∘ Fin.natAddEmb m = v := by
  funext i
  exact Fin.append_right u v i

lemma append_comp_castAddEmb {m : ℕ} (u : Qubits m) (v : Qubits n) :
    Fin.append u v ∘ Fin.castAddEmb n = u := by
  funext i
  exact Fin.append_left u v i

lemma lab_comp_ejr (β t : Fin 2) (j r : Qubits n) : lab β t j r ∘ ejr n = Fin.append j r := by
  rw [lab, ejr, MCGATE.append_comp_sumEmb, append_comp_natAddEmb]
  congr 1
  funext i
  show Fin.append (Fin.append ![t] r) (0 : Qubits 2) (Fin.castAdd 2 (Fin.natAdd 1 i)) = r i
  rw [Fin.append_left, Fin.append_right]

lemma lab_comp_eG (β t : Fin 2) (j r : Qubits n) :
    lab β t j r ∘ eG n = Fin.append j (Fin.append ![t] r) := by
  rw [lab, eG, MCGATE.append_comp_sumEmb, append_comp_natAddEmb, append_comp_castAddEmb]

lemma fill_ejr_lab (β t : Fin 2) (j r r' : Qubits n) :
    fill (ejr n) (Fin.append j r') (lab β t j r) = lab β t j r' := by
  rw [lab, ejr, fill_sumEmb, fill_natAddEmb, fill_trans, append_comp_castAddEmb, fill_natAddEmb,
    fill_castAddEmb]
  rfl

lemma fill_eG_lab (β t t' : Fin 2) (j r r' : Qubits n) :
    fill (eG n) (Fin.append j (Fin.append ![t'] r')) (lab β t j r) = lab β t' j r' := by
  rw [lab, eG, fill_sumEmb, fill_natAddEmb, fill_castAddEmb]
  rfl

/-- **`O_pos` on `(j, r)`** of a label with `r < d`. -/
lemma act_P_lab {d : ℕ} {A : Op n} {pos : Qubits n → Qubits n → Qubits n} {P : Op (n + n)}
    (hP : Sparse.IsPositionOracle (s := d) A pos P) (β t : Fin 2) (j r : Qubits n)
    (hr : toNat r < d) : act (embed (ejr n) P) (ket (lab β t j r)) = ket (lab β t j (pos j r)) := by
  rw [act_embed_ket_of_eq (ejr n) (z := Fin.append j (pos j r))
    (by rw [lab_comp_ejr]; exact hP.2.1 j r hr), fill_ejr_lab]

/-- **The `G` block** on a label. -/
lemma act_G_lab (pos : Qubits n → Qubits n → Qubits n) (β t : Fin 2) (j r : Qubits n) :
    act (embed (eG n) (EXACTUNIV.perm (gmap pos))) (ket (lab β t j r)) =
      ket (lab β t j (fun i => if t = 1 ∧ pos j 0 i = 1 then r i + 1 else r i)) := by
  rw [AA.act_embed_ket_of_perm (eG n) (gmap pos) (fun z => MCGATE.act_perm_ket _ z), lab_comp_eG]
  have hg : gmap pos (Fin.append j (Fin.append ![t] r)) =
      Fin.append j (Fin.append ![t] (fun i => if t = 1 ∧ pos j 0 i = 1 then r i + 1 else r i)) := by
    funext k
    have hj : (fun i => Fin.append j (Fin.append ![t] r) (Fin.castAdd (1 + n) i)) = j := by
      funext i
      rw [Fin.append_left]
    induction k using Fin.addCases with
    | left k =>
      rw [gmap, hj, Fin.append_left, Fin.append_left, ite_eq_right]
      rintro ⟨i, he, _⟩
      have := congrArg Fin.val he
      simp [rpos] at this
      omega
    | right k =>
      rw [gmap, hj, Fin.append_right, Fin.append_right]
      induction k using Fin.addCases with
      | left k =>
        rw [Fin.append_left, Fin.append_left, ite_eq_right]
        rintro ⟨i, he, _⟩
        have := congrArg Fin.val he
        simp [rpos] at this
      | right k =>
        rw [Fin.append_right, Fin.append_right]
        simp only [tpos, rpos, Fin.append_right, Fin.append_left, Fin.natAdd_inj, exists_eq_left']
        rfl
  rw [hg, fill_eG_lab]

/-- A label of `R₁R₂q₃q₄` is determined by `β`, `t`, `j`, `r` when `q₃q₄ = 00`. -/
lemma eq_lab {z : Qubits (Rg n)} {β t : Fin 2} {j r : Qubits n} (hb : z (yb n) = β)
    (ht : z (yt n) = t) (hj : ∀ i, z (yj i) = j i) (hr : ∀ i, z (yr i) = r i)
    (hq : ∀ q : Fin 2, z (Fin.natAdd (1 + n) (Fin.natAdd (1 + n) q)) = 0) : z = lab β t j r := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    induction k using Fin.addCases with
    | left k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [lab, Fin.append_left, Fin.append_left]
      exact hb
    | right k =>
      rw [lab, Fin.append_left, Fin.append_right]
      exact hj k
  | right k =>
    induction k using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left k =>
        obtain rfl : k = 0 := Subsingleton.elim _ _
        rw [lab, Fin.append_right, Fin.append_left, Fin.append_left]
        exact ht
      | right k =>
        rw [lab, Fin.append_right, Fin.append_left, Fin.append_right]
        exact hr k
    | right k =>
      rw [lab, Fin.append_right, Fin.append_right]
      exact hq k

lemma lab_yb (β t : Fin 2) (j r : Qubits n) : lab β t j r (yb n) = β := by
  simp [lab, yb]

lemma lab_yt (β t : Fin 2) (j r : Qubits n) : lab β t j r (yt n) = t := by
  simp [lab, yt]

lemma lab_yj (β t : Fin 2) (j r : Qubits n) (i : Fin n) : lab β t j r (yj i) = j i := by
  simp [lab, yj]

lemma lab_yr (β t : Fin 2) (j r : Qubits n) (i : Fin n) : lab β t j r (yr i) = r i := by
  simp [lab, yr]

lemma lab_q (β t : Fin 2) (j r : Qubits n) (q : Fin 2) :
    lab β t j r (Fin.natAdd (1 + n) (Fin.natAdd (1 + n) q)) = 0 := by
  simp [lab]

lemma yr_injective : Function.Injective (yr (n := n)) := by
  intro i i' h
  simpa [yr] using h

/-- **The tail of `Y`** on a label: `r ⊕= t·j`, then `t ↦ t + 1 + β`. -/
lemma act_tail_lab (β t : Fin 2) (j r : Qubits n) :
    act (MBU.gateOp (tailC n)) (ket (lab β t j r)) =
      ket (lab β (t + 1 + β) j (fun i => if t = 1 ∧ j i = 1 then r i + 1 else r i)) := by
  have hX : MBU.gateOp (MBU.oneC Gate.X (yt n)) = embed (AA.wire (yt n)) Gate.X.mat := by
    rw [MBU.oneC, MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, one_mul]
    rfl
  have hne : yb n ≠ yt n := by
    intro h
    have := congrArg Fin.val h
    simp [yb, yt] at this
    omega
  have hC : MBU.gateOp (MCGATE.ctrlC Gate.X (yb n) (yt n)) = EXACTUNIV.perm
      (fun y => if y (yb n) = 1 then Function.update y (yt n) (y (yt n) + 1) else y) := by
    rw [MCGATE.gateOp_ctrlC_fib Gate.X hne,
      show MCGATE.m2 Gate.X = pauliXMat by ext a b; rfl]
    exact EXACTUNIV.fib_X_eq_perm (yt n) (fun y => y (yb n) = 1)
      (fun y b => by rw [Function.update_of_ne hne])
  rw [tailC, MBU.gateOp, Circuit.eval_append, Circuit.eval_append, AA.act_mul_apply,
    AA.act_mul_apply]
  show act (MBU.gateOp (MCGATE.ctrlC Gate.X (yb n) (yt n)))
    (act (MBU.gateOp (MBU.oneC Gate.X (yt n)))
      (act (MBU.gateOp (toffLayer (yt n) yj yr (List.finRange n))) (ket (lab β t j r)))) = _
  rw [act_toffLayer (yt n) yj yr yr_injective
    (fun i h => by have := congrArg Fin.val h; simp [yt, yj] at this; try omega)
    (fun i h => by have := congrArg Fin.val h; simp [yt, yr] at this)
    (fun i i' h => by have := congrArg Fin.val h; simp [yj, yr] at this; try omega)
    (List.finRange n) (List.nodup_finRange n), hX, AA.act_X_wire, hC, MCGATE.act_perm_ket]
  congr 1
  have hbt : yb n ≠ yt n := hne
  have hbr : ∀ i : Fin n, yb n ≠ yr i := fun i h => by have := congrArg Fin.val h; simp [yb, yr] at this; try omega
  have htr : ∀ i : Fin n, yt n ≠ yr i := fun i h => by have := congrArg Fin.val h; simp [yt, yr] at this
  have hjr : ∀ i i' : Fin n, yj i ≠ yr i' := fun i i' h => by
    have := congrArg Fin.val h; simp [yj, yr] at this; try omega
  have hqr : ∀ (q : Fin 2) (i : Fin n), Fin.natAdd (1 + n) (Fin.natAdd (1 + n) q) ≠ yr i := fun q i h => by
    have := congrArg Fin.val h; simp [yr] at this; try omega
  have hqt : ∀ q : Fin 2, Fin.natAdd (1 + n) (Fin.natAdd (1 + n) q) ≠ yt n := fun q h => by
    have := congrArg Fin.val h; simp [yt] at this
  have hjt : ∀ i : Fin n, yj i ≠ yt n := fun i h => by
    have := congrArg Fin.val h; simp [yj, yt] at this; try omega
  have hS : ∀ i, (∃ i' ∈ List.finRange n, yr i = yr i' ∧ lab β t j r (yt n) = 1 ∧
      lab β t j r (yj i') = 1) ↔ t = 1 ∧ j i = 1 := by
    intro i
    simp only [List.mem_finRange, true_and, yr_injective.eq_iff, lab_yt, lab_yj]
    constructor
    · rintro ⟨i', rfl, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨i, rfl, h1, h2⟩
  apply eq_lab
  · rw [ite_apply]
    simp only [Function.update_of_ne hbt, ite_self]
    simp [hbr, lab_yb]
  · rw [ite_apply, Function.update_self, Function.update_of_ne hbt, Function.update_self]
    simp only [htr, hbr, lab_yb, lab_yt, List.mem_finRange, true_and, false_and, exists_false,
      ite_false]
    rcases EXACTUNIV.fin2_cases β with rfl | rfl <;> rcases EXACTUNIV.fin2_cases t with rfl | rfl <;>
      decide
  · intro i
    rw [ite_apply, Function.update_of_ne (hjt i), Function.update_of_ne (hjt i),
      Function.update_of_ne hbt]
    simp [hbr, fun i' => hjr i i', lab_yb, lab_yj]
  · intro i
    rw [ite_apply, Function.update_of_ne (htr i).symm, Function.update_of_ne (htr i).symm,
      Function.update_of_ne hbt]
    simp only [hS i]
    simp [hbr, lab_yb, lab_yr]
  · intro q
    rw [ite_apply, Function.update_of_ne (hqt q), Function.update_of_ne (hqt q),
      Function.update_of_ne hbt]
    simp [hbr, hqr q, lab_yb, lab_q]


/-! ## `Y` on `|β, j⟩|0⟩` -/

lemma tensor_add_right' {m k : ℕ} (u : State m) (v v' : State k) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply, mul_add]

lemma tensor_sum_left' {m k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → State m) (v : State k) :
    tensor (∑ i ∈ s, f i) v = ∑ i ∈ s, tensor (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact tensor_zero_left v
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensor_add_left, ih]

lemma append_zero_one : (Fin.append ![(0 : Fin 2)] (0 : Qubits n) : Qubits (1 + n)) = 0 := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  | right k => rw [Fin.append_right]; rfl

lemma lab_eq_tensor (β t : Fin 2) (j r : Qubits n) :
    ket (lab β t j r) = tensor (ket (Fin.append ![β] j)) (tensor (ket (Fin.append ![t] r))
      (ket (0 : Qubits 2))) := by
  rw [tensor_ket, tensor_ket]
  rfl

/-- **`Y|β, j⟩|0⟩`** before relabelling: `(d+1)^{-1/2}(∑_{l<d} |β, j⟩|1+β, f(j,l)⟩ + |β, j⟩|β, j⟩)`. -/
theorem act_yOp {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) {A : Op n}
    {pos : Qubits n → Qubits n → Qubits n} {P : Op (n + n)}
    (hP : Sparse.IsPositionOracle (s := d) A pos P) (β : Fin 2) (j : Qubits n) :
    act (yOp d pos P) (ket (lab β 0 j 0)) =
      SSOLCU.nrm d • ((∑ l ∈ Finset.univ.filter fun l : Qubits n => toNat l < d,
        ket (lab β (1 + β) j (pos j l))) + ket (lab β β j j)) := by
  have hprep : act (embed (eR2 n) (prepOp n d)) (ket (lab β 0 j 0)) =
      SSOLCU.nrm d • ((∑ l ∈ Finset.univ.filter fun l : Qubits n => toNat l < d,
        ket (lab β 0 j l)) + ket (lab β 1 j 0)) := by
    have he : embed (eR2 n) (prepOp n d) =
        DENSITY.kron (1 : Op (1 + n)) (DENSITY.kron (prepOp n d) (1 : Op 2)) := by
      rw [eR2, embed_trans_natAdd, DENSITY.embed_castAddEmb_eq_kron]
      rfl
    rw [he, lab_eq_tensor, append_zero_one, LTQLSP.act_kron, LTQLSP.act_kron, act_one_apply,
      act_one_apply, act_prepOp hd hdn, prepState, tensor_smul_left, tensor_smul_right,
      tensor_add_left, tensor_add_right', tensor_sum_left', tensor_sum_right']
    simp only [lab_eq_tensor]
  have hfst : ∀ l : Qubits n, toNat l < d →
      act (MBU.gateOp (tailC n) * (embed (eG n) (EXACTUNIV.perm (gmap pos)) * embed (ejr n) P))
        (ket (lab β 0 j l)) = ket (lab β (1 + β) j (pos j l)) := by
    intro l hl
    rw [AA.act_mul_apply, AA.act_mul_apply, act_P_lab hP β 0 j l hl, act_G_lab, act_tail_lab]
    simp
  have hsnd : act (MBU.gateOp (tailC n) * (embed (eG n) (EXACTUNIV.perm (gmap pos)) * embed (ejr n) P))
      (ket (lab β 1 j 0)) = ket (lab β β j j) := by
    rw [AA.act_mul_apply, AA.act_mul_apply, act_P_lab hP β 1 j 0 (by rw [toNat_zero0]; omega),
      act_G_lab, act_tail_lab]
    congr 2
    · rcases EXACTUNIV.fin2_cases β with rfl | rfl <;> decide
    · funext i
      rcases EXACTUNIV.fin2_cases (pos j 0 i) with h | h <;>
        rcases EXACTUNIV.fin2_cases (j i) with h' | h' <;> simp [h, h']
  rw [yOp, ← mul_assoc (embed (eG n) _) (embed (ejr n) P) (embed (eR2 n) _),
    ← mul_assoc (MBU.gateOp (tailC n)),
    AA.act_mul_apply, hprep, map_smul, map_add, map_sum, hsnd]
  congr 2
  exact Finset.sum_congr rfl fun l hl => hfst l (Finset.mem_filter.1 hl).2

end

end QCertBench.SSOORACLE
