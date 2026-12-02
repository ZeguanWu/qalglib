import QCertBench.SSOORACLE.Count

/-!
# SSOORACLE: the controlled `G = U_b̄ e^{iπP₀} U_b̄†` (factors F1 and F10)

`U_b̄ = H ⊗ U_b` on `R₁` with one forward call of `U_b` (`ubProg`), and its inverse program with one
inverse call; between them MCGATE's reflection network on `R₁` with controls `q`, `b₃` and `c` (closed
for F10; for F1 the condition `c = 0` makes `c` one of the reflected wires). The `U_b̄` parts are not
controlled: where the reflection does not act they cancel (`blk_gProd`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)

noncomputable section

variable {n p : ℕ}

/-! ## Reflections on data wires -/

lemma reflWires_gD {wk m : ℕ} (cs rs : List (Fin (Dr n))) (t : Fin (Dr n)) (ws : Fin m ↪ Fin wk)
    (hnd : (cs ++ rs).Nodup) (ht : t ∉ cs ++ rs) (hlen : (cs ++ rs).length = m + 1) :
    MCGATE.ReflWires (cs.map (gD (wk := wk))) (rs.map (gD (wk := wk))) (gD t)
      ((List.finRange m).map fun j => Fin.natAdd (Dr n) (ws j)) := by
  have key : ∀ (d : Fin (Dr n)) (j : Fin m), gD (wk := wk) d ≠ Fin.natAdd (Dr n) (ws j) :=
    fun d j h => by
      have := congrArg Fin.val h
      rw [gD, Fin.val_castAdd, Fin.val_natAdd] at this
      have := d.isLt
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
  · rw [← List.map_append]
    exact hnd.map gD_injective
  · exact (List.nodup_finRange _).map fun i j h => ws.injective (Fin.natAdd_injective _ _ h)
  · intro c hc hw
    rw [← List.map_append, List.mem_map] at hc
    obtain ⟨d, -, rfl⟩ := hc
    rw [List.mem_map] at hw
    obtain ⟨j, -, hj⟩ := hw
    exact key d j hj.symm
  · rw [← List.map_append, List.mem_map]
    rintro ⟨d, hd, h⟩
    exact ht (gD_injective h ▸ hd)
  · rw [List.mem_map]
    rintro ⟨j, -, hj⟩
    exact key t j hj.symm
  · rw [← List.map_append, List.length_map, List.length_map, List.length_finRange, hlen]

/-- A reflection network on data wires of the select, work on `ws`. -/
def reflD {wk m : ℕ} (cs rs : List (Fin (Dr n))) (t : Fin (Dr n)) (ws : Fin m ↪ Fin wk) :
    Circuit Gate (Dr n + wk) :=
  MCGATE.reflNet (cs.map gD) (rs.map gD) (gD t) ((List.finRange m).map fun j => Fin.natAdd (Dr n) (ws j))

/-- Its phase. -/
def dR (cs rs : List (Fin (Dr n))) (t : Fin (Dr n)) (x : Qubits (Dr n)) : ℂ :=
  if (∀ c ∈ cs, x c = 1) ∧ (∀ r ∈ rs, x r = 0) ∧ x t = 0 then -1 else 1

theorem cleanImpl_reflD {wk m : ℕ} (cs rs : List (Fin (Dr n))) (t : Fin (Dr n))
    (ws : Fin m ↪ Fin wk)
    (hW : MCGATE.ReflWires (cs.map (gD (wk := wk))) (rs.map (gD (wk := wk))) (gD t)
      ((List.finRange m).map fun j => Fin.natAdd (Dr n) (ws j))) :
    MCGATE.CleanImpl MCGATE.gateI (reflD cs rs t ws) (Matrix.diagonal (dR cs rs t)) := by
  apply MCGATE.cleanImpl_of_ket
  intro x
  have hy : ∀ w ∈ ((List.finRange m).map fun j => Fin.natAdd (Dr n) (ws j)),
      (Fin.append x (0 : Qubits wk)) w = 0 := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨j, -, rfl⟩ := hw
    rw [Fin.append_right]
    rfl
  have hgD : ∀ d : Fin (Dr n), Fin.append x (0 : Qubits wk) (gD d) = x d := fun d => by
    rw [gD, Fin.append_left]
  rw [show Circuit.eval MCGATE.gateI (reflD cs rs t ws) = MBU.gateOp (reflD cs rs t ws) from rfl,
    reflD, MCGATE.act_reflNet hW _ hy, act_diagonal_ket, tensor_smul_left, tensor_ket]
  congr 1
  simp only [dR, List.forall_mem_map, hgD]

lemma size_reflD {wk m : ℕ} (cs rs : List (Fin (Dr n))) (t : Fin (Dr n)) (ws : Fin m ↪ Fin wk)
    (hW : MCGATE.ReflWires (cs.map (gD (wk := wk))) (rs.map (gD (wk := wk))) (gD t)
      ((List.finRange m).map fun j => Fin.natAdd (Dr n) (ws j))) :
    Circuit.size (reflD cs rs t ws) = 2 * (rs.length + 1) + (32 * ((cs ++ rs).length - 1) + 1) := by
  rw [reflD, MCGATE.size_reflNet hW, ← List.map_append, List.length_map, List.length_map]

/-! ## `R₁` and `U_b̄` -/

/-- `R₁` in the select's data register. -/
def eR1 (n : ℕ) : Fin (1 + n) ↪ Fin (Dr n) := (Fin.castAddEmb (SSOLCU.L n)).trans (eRgD n)

lemma embed_eR1 (X : Op (1 + n)) : embed (eR1 n) X = embed (eRgD n) (SSOLCU.liftR X) := by
  rw [eR1, AE.embed_trans, DENSITY.embed_castAddEmb_eq_kron]
  rfl

lemma app_eR1 (q : Fin 2) (l : Qubits 5) (z : Qubits (sys n)) (i : Fin (1 + n)) :
    (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (eR1 n i) =
      z (rgEmb n (Fin.castAdd (SSOLCU.L n) i)) := by
  simp [eR1, eRgD]

lemma val_eR1 (i : Fin (1 + n)) : ((eR1 n i : Fin (Dr n)) : ℕ) = 7 + i := by
  simp [eR1, eRgD, rgEmb]
  omega

/-- **`U_b̄ = H ⊗ U_b`** on `R₁`: `H` on its first wire, one forward call of `U_b` on the others. -/
def ubProg {wk : ℕ} (n p : ℕ) : Program Box (size n p) access (Dr n + wk) :=
  [⟨Sum.inl Gate.H, ((Fin.castAddEmb n).trans (eR1 n)).trans (Fin.castAddEmb wk)⟩,
    ⟨Sum.inr ⟨Box.ub, BoxSym.fwd⟩, ((Fin.natAddEmb 1).trans (eR1 n)).trans (Fin.castAddEmb wk)⟩]

lemma ubar_embed {wk : ℕ} (U : Op n) :
    embed (((Fin.natAddEmb 1).trans (eR1 n)).trans (Fin.castAddEmb wk)) U *
      embed (((Fin.castAddEmb n).trans (eR1 n)).trans (Fin.castAddEmb wk)) Gate.H.mat =
      kron (embed (eR1 n) (Ubar U)) (1 : Op wk) := by
  rw [embed_trans_castAdd, embed_trans_castAdd, AE.embed_trans, AE.embed_trans,
    DENSITY.embed_natAddEmb_eq_kron, DENSITY.embed_castAddEmb_eq_kron]
  show kron _ (1 : Op wk) * kron _ (1 : Op wk) = _
  rw [DENSITY.kron_mul_kron, mul_one, ← embed_mul, DENSITY.kron_mul_kron, one_mul, mul_one]
  rfl

lemma eval_ubProg {wk : ℕ} (O : ∀ i, Op (size n p i)) :
    Circuit.eval (interp O) (ubProg (wk := wk) n p) =
      kron (embed (eR1 n) (Ubar (O .ub : Op n))) (1 : Op wk) := by
  show 1 * _ * _ = _
  rw [one_mul]
  exact ubar_embed (O .ub : Op n)

theorem cleanImpl_ubProg {wk : ℕ} (O : ∀ i, Op (size n p i)) :
    MCGATE.CleanImpl (interp O) (ubProg (wk := wk) n p) (embed (eR1 n) (Ubar (O .ub : Op n))) := by
  intro ψ
  rw [eval_ubProg, LTQLSP.act_kron, act_one_apply]

lemma calls_ubProg {wk : ℕ} (i : Box) (c : Call) :
    Program.calls i c (ubProg (wk := wk) n p) = if i = Box.ub ∧ c = Call.fwd then 1 else 0 := by
  cases i <;> cases c <;> rfl

lemma gateCount_ubProg {wk : ℕ} : gateCount (ubProg (wk := wk) n p) = 1 := rfl

lemma gatesTwoQubit_ubProg {wk : ℕ} : GatesTwoQubit (ubProg (wk := wk) n p) := by
  intro i hi hg
  simp only [ubProg, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · show 1 ≤ 2
    omega
  · simp [isGate] at hg

/-! ## The `G` factor -/

/-- `U_b̄†`, the reflection, `U_b̄`. -/
def gFac {wk m : ℕ} (n p : ℕ) (cs rs : List (Fin (Dr n))) (t : Fin (Dr n)) (ws : Fin m ↪ Fin wk) :
    Program Box (size n p) access (Dr n + wk) :=
  Circuit.inverse qadj (ubProg n p) ++ Program.ofCircuit (reflD cs rs t ws) ++ ubProg n p

theorem cleanImpl_gFac {code : Sparse.ValueCode p} {A : Op n} {O : ∀ i, Op (size n p i)}
    (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ) (hO : IsValXor code A (O .val))
    {wk m : ℕ} (cs rs : List (Fin (Dr n))) (t : Fin (Dr n)) (ws : Fin m ↪ Fin wk)
    (hW : MCGATE.ReflWires (cs.map (gD (wk := wk))) (rs.map (gD (wk := wk))) (gD t)
      ((List.finRange m).map fun j => Fin.natAdd (Dr n) (ws j))) :
    MCGATE.CleanImpl (interp O) (gFac n p cs rs t ws)
      (embed (eR1 n) (Ubar (O .ub : Op n)) * (Matrix.diagonal (dR cs rs t) *
        (embed (eR1 n) (Ubar (O .ub : Op n)))ᴴ)) := by
  have h3 := cleanImpl_ubProg (wk := wk) O
  have hu := isU_of_cleanImpl h3 (Circuit.eval_mem_unitaryGroup _ (interp_mem_unitaryGroup hU) _)
  have h1 := cleanImpl_inv hU hO hu h3
  have h2 : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit (reflD cs rs t ws) : Program Box (size n p) access _)
      (Matrix.diagonal (dR cs rs t)) := cleanImpl_ofCircuit (cleanImpl_reflD cs rs t ws hW)
  exact MCGATE.cleanImpl_append (I := interp O) (MCGATE.cleanImpl_append (I := interp O) h1 h2) h3

lemma calls_gFac {wk m : ℕ} (cs rs : List (Fin (Dr n))) (t : Fin (Dr n)) (ws : Fin m ↪ Fin wk)
    (i : Box) (c : Call) :
    Program.calls i c (gFac n p cs rs t ws) = if i = Box.ub ∧ (c = Call.fwd ∨ c = Call.inv) then 1 else 0 := by
  rw [gFac, calls_append, calls_append, calls_inverse, calls_ofCircuit, calls_ubProg, calls_ubProg]
  cases i <;> cases c <;> rfl

lemma gatesTwoQubit_gFac {wk m : ℕ} (cs rs : List (Fin (Dr n))) (t : Fin (Dr n))
    (ws : Fin m ↪ Fin wk) : GatesTwoQubit (gFac n p cs rs t ws) :=
  gatesTwoQubit_append (gatesTwoQubit_append (gatesTwoQubit_inverse gatesTwoQubit_ubProg)
    (gatesTwoQubit_ofCircuit (MCGATE.twoQubit_reflNet _ _ _ _))) gatesTwoQubit_ubProg

/-! ## Block forms -/

lemma liftR_mul (X Y : Op (1 + n)) :
    SSOLCU.liftR (X * Y) = SSOLCU.liftR X * SSOLCU.liftR Y := by
  rw [SSOLCU.liftR, SSOLCU.liftR, SSOLCU.liftR, DENSITY.kron_mul_kron, mul_one]

lemma liftR_one : SSOLCU.liftR (1 : Op (1 + n)) = 1 := DENSITY.kron_one_one

lemma act_liftR_ePi (r : Qubits (Rg n)) :
    act (SSOLCU.liftR (SSOLCU.ePi (SSOLCU.P0 n))) (ket r) =
      (if (fun i => r (Fin.castAdd (SSOLCU.L n) i)) = 0 then -1 else 1 : ℂ) • ket r := by
  have hP : SSOLCU.ePi (SSOLCU.P0 n) = AA.refl0 (1 + n) :=
    SSOLCU.expPiProj _ _ (proj_mul_self _)
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := r)]
  rw [← tensor_ket, SSOLCU.liftR, LTQLSP.act_kron, hP, MCGATE.act_refl0_ket, act_one_apply,
    tensor_smul_left, tensor_ket, Fin.append_castAdd_natAdd]

/-- **`U_b̄ · D · U_b̄†`** in block form, when `D` acts as `e^{iπP₀}` on `R₁` under a condition. -/
lemma blk_gProd (Ub : Op n) (hUb : SSOLCU.IsU (Ubar Ub)) (cond : Fin 2 → Qubits 5 → Prop)
    [∀ q l, Decidable (cond q l)] {D : Op (Dr n)}
    (hD : Blk D (fun q l => if cond q l then uR (SSOLCU.liftR (SSOLCU.ePi (SSOLCU.P0 n))) else 1)) :
    Blk (embed (eR1 n) (Ubar Ub) * (D * (embed (eR1 n) (Ubar Ub))ᴴ))
      (fun q l => if cond q l then uR (SSOLCU.liftR (SSOLCU.G (Ubar Ub))) else 1) := by
  have hA := blk_eRgD (SSOLCU.liftR (Ubar Ub))
  have hB := blk_eRgD (SSOLCU.liftR (Ubar Ub)ᴴ)
  rw [← embed_eR1] at hA
  rw [← embed_eR1, embed_conjTranspose] at hB
  have h := (hB.mul hD).mul hA
  have hu : Ubar Ub * (Ubar Ub)ᴴ = 1 := by
    have := mem_unitaryGroup_iff.1 hUb
    rwa [star_eq_conjTranspose] at this
  refine Blk.congr h fun q l => ?_
  split_ifs
  · rw [← uR_mul, ← uR_mul, ← liftR_mul, ← liftR_mul, SSOLCU.G, mul_assoc]
  · rw [one_mul, ← uR_mul, ← liftR_mul, hu, liftR_one, uR_one]

/-! ## F1 and F10: wires -/

/-- `R₁`'s first wire (the target of the reflection) and its other wires. -/
def r1top (n : ℕ) : Fin (Dr n) := eR1 n (Fin.castAdd n 0)
def r1rest (n : ℕ) : List (Fin (Dr n)) := (List.finRange n).map fun i => eR1 n (Fin.natAdd 1 i)

lemma nodup_r1 (pre : List (Fin (Dr n))) (hpre : pre.Nodup) (hlt : ∀ x ∈ pre, (x : ℕ) < 7) :
    (pre ++ r1rest n).Nodup ∧ r1top n ∉ pre ++ r1rest n := by
  have hv : ∀ j : Fin n, ((eR1 n (Fin.natAdd 1 j) : Fin (Dr n)) : ℕ) = 8 + j := fun j => by
    rw [val_eR1, Fin.val_natAdd]
    omega
  have ht : ((r1top n : Fin (Dr n)) : ℕ) = 7 := by
    rw [r1top, val_eR1]
    simp
  refine ⟨List.nodup_append.2 ⟨hpre, ?_, ?_⟩, ?_⟩
  · exact (List.nodup_finRange n).map fun a b h => Fin.ext (by
      have := congrArg Fin.val h
      rw [hv, hv] at this
      omega)
  · intro a ha b hb hab
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    have := congrArg Fin.val hab
    rw [hv] at this
    have := hlt a ha
    omega
  · intro h
    rcases List.mem_append.1 h with h | h
    · have := hlt _ h
      rw [ht] at this
      omega
    · obtain ⟨j, -, hj⟩ := List.mem_map.1 h
      have := congrArg Fin.val hj
      rw [hv, ht] at this
      omega

lemma length_r1rest : (r1rest n).length = n := by
  rw [r1rest, List.length_map, List.length_finRange]

/-- The controls and reflected wires of F1 (`c = 0`) and F10 (`c = 1`). -/
def cs1 (n : ℕ) : List (Fin (Dr n)) := [dq n, dl n 4]
def rs1 (n : ℕ) : List (Fin (Dr n)) := dl n 0 :: r1rest n
def cs10 (n : ℕ) : List (Fin (Dr n)) := [dq n, dl n 0, dl n 4]

lemma reflWires1 {wk : ℕ} (ws : Fin (n + 2) ↪ Fin wk) :
    MCGATE.ReflWires ((cs1 n).map (gD (wk := wk))) ((rs1 n).map (gD (wk := wk))) (gD (r1top n))
      ((List.finRange (n + 2)).map fun j => Fin.natAdd (Dr n) (ws j)) := by
  have hpre : ([dq n, dl n 4, dl n 0] : List (Fin (Dr n))).Nodup := by
    have e : ([dq n, dl n 4, dl n 0] : List (Fin (Dr n))).map Fin.val = [0, 5, 1] := by
      simp [dq, dl]
    exact List.Nodup.of_map Fin.val (e ▸ (by decide))
  obtain ⟨h1, h2⟩ := nodup_r1 _ hpre (by simp [dq, dl])
  refine reflWires_gD _ _ _ ws ?_ ?_ ?_
  · simpa [cs1, rs1] using h1
  · simpa [cs1, rs1] using h2
  · simp [cs1, rs1, length_r1rest]

lemma reflWires10 {wk : ℕ} (ws : Fin (n + 2) ↪ Fin wk) :
    MCGATE.ReflWires ((cs10 n).map (gD (wk := wk))) ((r1rest n).map (gD (wk := wk))) (gD (r1top n))
      ((List.finRange (n + 2)).map fun j => Fin.natAdd (Dr n) (ws j)) := by
  have hpre : ([dq n, dl n 0, dl n 4] : List (Fin (Dr n))).Nodup := by
    have e : ([dq n, dl n 0, dl n 4] : List (Fin (Dr n))).map Fin.val = [0, 1, 5] := by
      simp [dq, dl]
    exact List.Nodup.of_map Fin.val (e ▸ (by decide))
  obtain ⟨h1, h2⟩ := nodup_r1 _ hpre (by simp [dq, dl])
  refine reflWires_gD _ _ _ ws ?_ ?_ ?_
  · simpa [cs10] using h1
  · simpa [cs10] using h2
  · simp [cs10, length_r1rest]

lemma r1_cond (q : Fin 2) (l : Qubits 5) (z : Qubits (sys n)) :
    ((∀ r ∈ r1rest n, (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) r = 0) ∧
      (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (r1top n) = 0) ↔
      (fun i => (z ∘ rgEmb n) (Fin.castAdd (SSOLCU.L n) i)) = 0 := by
  simp only [r1rest, r1top, List.forall_mem_map, app_eR1, Function.comp_apply]
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    induction i using Fin.addCases with
    | left i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h2
    | right i => exact h1 i (List.mem_finRange i)
  · intro h
    exact ⟨fun i _ => congrFun h _, congrFun h _⟩

lemma blk_dR1 : Blk (Matrix.diagonal (dR (cs1 n) (rs1 n) (r1top n)))
    (fun q l => if q = 1 ∧ l 0 = 0 ∧ l 4 = 1 then
      uR (SSOLCU.liftR (SSOLCU.ePi (SSOLCU.P0 n))) else 1) := by
  apply blk_diagonal
  intro q l z
  have hcond : ((∀ c ∈ cs1 n, (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) c = 1) ∧
      (∀ r ∈ rs1 n, (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) r = 0) ∧
      (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (r1top n) = 0) ↔
      (q = 1 ∧ l 0 = 0 ∧ l 4 = 1) ∧
        ((∀ r ∈ r1rest n, (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) r = 0) ∧
          (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (r1top n) = 0) := by
    simp only [cs1, rs1, List.forall_mem_cons, app_dq, app_dl]
    constructor
    · rintro ⟨⟨hq, h4, -⟩, ⟨h0, hr⟩, ht⟩
      exact ⟨⟨hq, h0, h4⟩, hr, ht⟩
    · rintro ⟨⟨hq, h0, h4⟩, hr, ht⟩
      exact ⟨⟨hq, h4, fun x hx => by simp at hx⟩, ⟨h0, hr⟩, ht⟩
  replace hcond := hcond.trans (and_congr Iff.rfl (r1_cond q l z))
  unfold dR
  by_cases h : q = 1 ∧ l 0 = 0 ∧ l 4 = 1
  · rw [ite_eq_left h, act_uR_diag _ _ act_liftR_ePi]
    congr 1
    by_cases hz : (fun i => (z ∘ rgEmb n) (Fin.castAdd (SSOLCU.L n) i)) = 0
    · rw [ite_eq_left hz, ite_eq_left (hcond.2 ⟨h, hz⟩)]
    · rw [ite_eq_right hz, ite_eq_right fun h' => hz (hcond.1 h').2]
  · rw [ite_eq_right h, act_one_apply, ite_eq_right fun h' => h (hcond.1 h').1, one_smul]

lemma blk_dR10 : Blk (Matrix.diagonal (dR (cs10 n) (r1rest n) (r1top n)))
    (fun q l => if q = 1 ∧ l 0 = 1 ∧ l 4 = 1 then
      uR (SSOLCU.liftR (SSOLCU.ePi (SSOLCU.P0 n))) else 1) := by
  apply blk_diagonal
  intro q l z
  have hcond : ((∀ c ∈ cs10 n, (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) c = 1) ∧
      (∀ r ∈ r1rest n, (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) r = 0) ∧
      (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (r1top n) = 0) ↔
      (q = 1 ∧ l 0 = 1 ∧ l 4 = 1) ∧
        ((∀ r ∈ r1rest n, (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) r = 0) ∧
          (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (r1top n) = 0) := by
    simp only [cs10, List.forall_mem_cons, app_dq, app_dl]
    constructor
    · rintro ⟨⟨hq, h0, h4, -⟩, hr, ht⟩
      exact ⟨⟨hq, h0, h4⟩, hr, ht⟩
    · rintro ⟨⟨hq, h0, h4⟩, hr, ht⟩
      exact ⟨⟨hq, h0, h4, fun x hx => by simp at hx⟩, hr, ht⟩
  replace hcond := hcond.trans (and_congr Iff.rfl (r1_cond q l z))
  unfold dR
  by_cases h : q = 1 ∧ l 0 = 1 ∧ l 4 = 1
  · rw [ite_eq_left h, act_uR_diag _ _ act_liftR_ePi]
    congr 1
    by_cases hz : (fun i => (z ∘ rgEmb n) (Fin.castAdd (SSOLCU.L n) i)) = 0
    · rw [ite_eq_left hz, ite_eq_left (hcond.2 ⟨h, hz⟩)]
    · rw [ite_eq_right hz, ite_eq_right fun h' => hz (hcond.1 h').2]
  · rw [ite_eq_right h, act_one_apply, ite_eq_right fun h' => h (hcond.1 h').1, one_smul]

/-! ## F1 and F10 -/

/-- **F1**: `controlled G` for `c = 0`, `b₃ = 1`. -/
def g1Fac {wk : ℕ} (n p : ℕ) (ws : Fin (n + 2) ↪ Fin wk) : Program Box (size n p) access (Dr n + wk) :=
  gFac n p (cs1 n) (rs1 n) (r1top n) ws

/-- **F10**: `controlled G` for `c = 1`, `b₃ = 1`. -/
def g10Fac {wk : ℕ} (n p : ℕ) (ws : Fin (n + 2) ↪ Fin wk) : Program Box (size n p) access (Dr n + wk) :=
  gFac n p (cs10 n) (r1rest n) (r1top n) ws

lemma isU_Ubar {O : ∀ i, Op (size n p i)} (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ) :
    SSOLCU.IsU (Ubar (O .ub : Op n)) :=
  SSOLCU.kron_mem_unitaryGroup (gate_mat_mem_unitaryGroup_and_adjoint Gate.H).1 (hU .ub)

lemma blk_g1 {O : ∀ i, Op (size n p i)} (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ) :
    Blk (embed (eR1 n) (Ubar (O .ub : Op n)) * (Matrix.diagonal (dR (cs1 n) (rs1 n) (r1top n)) *
        (embed (eR1 n) (Ubar (O .ub : Op n)))ᴴ))
      (fun q l => if q = 1 then uR (Rfo (Ubar (O .ub : Op n)) l) else 1) := by
  refine Blk.congr (blk_gProd _ (isU_Ubar hU) _ blk_dR1) fun q l => ?_
  rcases EXACTUNIV.fin2_cases q with rfl | rfl <;> rcases EXACTUNIV.fin2_cases (l 0) with h0 | h0 <;>
    rcases EXACTUNIV.fin2_cases (l 4) with h4 | h4 <;> simp [Rfo, Gb, h0, h4, uR_one] <;> rfl

lemma blk_g10 {O : ∀ i, Op (size n p i)} (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ) :
    Blk (embed (eR1 n) (Ubar (O .ub : Op n)) * (Matrix.diagonal (dR (cs10 n) (r1rest n) (r1top n)) *
        (embed (eR1 n) (Ubar (O .ub : Op n)))ᴴ))
      (fun q l => if q = 1 then uR (Lfo (Ubar (O .ub : Op n)) l) else 1) := by
  refine Blk.congr (blk_gProd _ (isU_Ubar hU) _ blk_dR10) fun q l => ?_
  rcases EXACTUNIV.fin2_cases q with rfl | rfl <;> rcases EXACTUNIV.fin2_cases (l 0) with h0 | h0 <;>
    rcases EXACTUNIV.fin2_cases (l 4) with h4 | h4 <;> simp [Lfo, Gb, h0, h4, uR_one] <;> rfl

lemma gateCount_g1Fac {wk : ℕ} (ws : Fin (n + 2) ↪ Fin wk) :
    gateCount (g1Fac n p ws) ≤ 34 * n + 71 := by
  rw [g1Fac, gFac, gateCount_append, gateCount_append, gateCount_inverse, gateCount_ofCircuit,
    gateCount_ubProg, size_reflD _ _ _ _ (reflWires1 ws)]
  simp [cs1, rs1, length_r1rest]
  omega

lemma gateCount_g10Fac {wk : ℕ} (ws : Fin (n + 2) ↪ Fin wk) :
    gateCount (g10Fac n p ws) ≤ 34 * n + 71 := by
  rw [g10Fac, gFac, gateCount_append, gateCount_append, gateCount_inverse, gateCount_ofCircuit,
    gateCount_ubProg, size_reflD _ _ _ _ (reflWires10 ws)]
  simp [cs10, length_r1rest]
  omega

end

end QCertBench.SSOORACLE
