import QCertBench.SSOORACLE.Count

/-!
# SSOORACLE: the gates on `a₁` and the signs (factors F11 and F12)

F11 = `controlled (X Z^a ⊗ 1)`: `C²(Z)` on `(q, a; a₁)` (MCGATE's `mcGate` with phase `π`), then
`CNOT` from `q` to `a₁`. F12 = the sign `(−1)^{[c=0 ∧ a=1] + b₁ + b₂}` under `q`, from
`(−1)^{[c=0 ∧ a=1]} = (−1)^a (−1)^{c·a}`: three `CZ` gates and one `C²(Z)`.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)

noncomputable section

variable {n : ℕ}

/-! ## Phase gates on basis states -/

lemma act_mcGate_pi {N : ℕ} (t : Fin N) (L ws : List (Fin N)) (hL : L.Nodup) (hws : ws.Nodup)
    (hLw : ∀ c ∈ L, c ∉ ws) (htL : t ∉ L) (htw : t ∉ ws) (hlen : L.length = ws.length + 1)
    (y : Qubits N) (hy : ∀ w ∈ ws, y w = 0) :
    act (MBU.gateOp (MCGATE.mcGate t (Gate.phase Real.pi) L ws)) (ket y) =
      (if (∀ c ∈ L, y c = 1) ∧ y t = 1 then -1 else 1 : ℂ) • ket y := by
  obtain ⟨P, hop, hP⟩ :=
    MCGATE.mcGate_fib t (Gate.phase Real.pi) L ws hL hws hLw htL htw (Or.inl hlen)
  have hy' : ∀ w ∈ ws, Function.update y t 0 w = 0 := fun w hw => by
    rw [Function.update_of_ne (fun (h : w = t) => htw (h ▸ hw))]
    exact hy w hw
  have hc : ∀ c ∈ L, Function.update y t 0 c = y c := fun c hc =>
    Function.update_of_ne (fun (e : c = t) => htL (e ▸ hc)) _ _
  have hPiff : P (Function.update y t 0) = true ↔ ∀ c ∈ L, y c = 1 := by
    rw [hP _ hy']
    constructor
    · intro h c hc'
      rw [← hc c hc']
      exact h c hc'
    · intro h c hc'
      rw [hc c hc']
      exact h c hc'
  rw [hop, MCGATE.act_fib_ket_diag]
  · congr 1
    by_cases hP' : P (Function.update y t 0) = true
    · rw [ite_eq_left hP', MCGATE.m2_phase_pi]
      by_cases ht : y t = 1
      · rw [ite_eq_left ht, ite_eq_left ⟨hPiff.1 hP', ht⟩]
      · rw [ite_eq_right ht, ite_eq_right fun h => ht h.2]
    · rw [ite_eq_right hP', one_apply_eq, ite_eq_right]
      rintro ⟨hall, -⟩
      exact hP' (hPiff.2 hall)
  · intro z a b hab
    split_ifs
    · exact MCGATE.m2_phase_offdiag _ a b hab
    · exact one_apply_ne hab

/-- `C^k(Z)` on data wires of the select: controls `cs`, target `t`, work `ws`. -/
def zD {wk : ℕ} (cs : List (Fin (Dr n))) (t : Fin (Dr n)) (ws : List (Fin wk)) :
    Circuit Gate (Dr n + wk) :=
  MCGATE.mcGate (gD t) (Gate.phase Real.pi) (cs.map gD) (ws.map (Fin.natAdd (Dr n)))

/-- Its phase. -/
def dZ (cs : List (Fin (Dr n))) (t : Fin (Dr n)) (x : Qubits (Dr n)) : ℂ :=
  if (∀ c ∈ cs, x c = 1) ∧ x t = 1 then -1 else 1

lemma act_zD {wk : ℕ} {cs : List (Fin (Dr n))} {t : Fin (Dr n)} {ws : List (Fin wk)}
    (hcs : cs.Nodup) (htc : t ∉ cs) (hws : ws.Nodup) (hlen : cs.length = ws.length + 1)
    (x : Qubits (Dr n)) :
    act (MBU.gateOp (zD cs t ws)) (ket (Fin.append x (0 : Qubits wk))) =
      dZ cs t x • ket (Fin.append x (0 : Qubits wk)) := by
  have hgD : ∀ d : Fin (Dr n), Fin.append x (0 : Qubits wk) (gD d) = x d := fun d => by
    rw [gD, Fin.append_left]
  have key : ∀ (d : Fin (Dr n)) (j : Fin wk), gD (wk := wk) d ≠ Fin.natAdd (Dr n) j := fun d j h => by
    have := congrArg Fin.val h
    rw [gD, Fin.val_castAdd, Fin.val_natAdd] at this
    have := d.isLt
    omega
  rw [zD, act_mcGate_pi]
  · congr 1
    simp only [dZ, List.forall_mem_map, hgD]
  · exact hcs.map gD_injective
  · exact hws.map (Fin.natAdd_injective _ _)
  · intro c hc hw
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, -, hj⟩ := List.mem_map.1 hw
    exact key d j hj.symm
  · intro h
    obtain ⟨d, hd, h'⟩ := List.mem_map.1 h
    exact htc (gD_injective h' ▸ hd)
  · intro h
    obtain ⟨j, -, hj⟩ := List.mem_map.1 h
    exact key t j hj.symm
  · rw [List.length_map, List.length_map, hlen]
  · intro w hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    rw [Fin.append_right]
    rfl

theorem cleanImpl_zD {wk : ℕ} {cs : List (Fin (Dr n))} {t : Fin (Dr n)} {ws : List (Fin wk)}
    (hcs : cs.Nodup) (htc : t ∉ cs) (hws : ws.Nodup) (hlen : cs.length = ws.length + 1) :
    MCGATE.CleanImpl MCGATE.gateI (zD cs t ws) (Matrix.diagonal (dZ cs t)) := by
  apply MCGATE.cleanImpl_of_ket
  intro x
  rw [show Circuit.eval MCGATE.gateI (zD cs t ws) = MBU.gateOp (zD cs t ws) from rfl,
    act_zD hcs htc hws hlen, act_diagonal_ket, tensor_smul_left, tensor_ket]

lemma size_mcNet_le {N : ℕ} (t : Fin N) (g : Gate 1) : ∀ (cs ws : List (Fin N)) (acc : Fin N),
    Circuit.size (MCGATE.mcNet t g acc cs ws) ≤ 32 * cs.length + 1
  | c :: cs, w :: ws, acc => by
    show Circuit.size (MCGATE.ncToffoli acc c w ++ MCGATE.mcNet t g w cs ws ++
      MCGATE.ncToffoli acc c w) ≤ _
    rw [MCGATE.size_append, MCGATE.size_append]
    have h1 := size_mcNet_le t g cs ws w
    have h2 := size_ncToffoli_le acc c w
    simp only [List.length_cons]
    omega
  | [], ws, acc => by
    show Circuit.size (MCGATE.ctrlC g acc t) ≤ _
    have := size_ctrlC_le g acc t
    omega
  | c :: cs, [], acc => by
    show Circuit.size (MCGATE.ctrlC g acc t) ≤ _
    have := size_ctrlC_le g acc t
    omega

lemma size_zD {wk : ℕ} {cs : List (Fin (Dr n))} {t : Fin (Dr n)} {ws : List (Fin wk)}
    (hcs : cs.length ≤ 2) : Circuit.size (zD cs t ws) ≤ 33 := by
  rcases cs with _ | ⟨c, cs⟩
  · show Circuit.size (MBU.oneC (Gate.phase Real.pi) (gD t)) ≤ 33
    rw [MCGATE.size_oneC]
    omega
  · show Circuit.size (MCGATE.mcNet (gD t) (Gate.phase Real.pi) (gD c) (cs.map gD)
      (ws.map (Fin.natAdd (Dr n)))) ≤ 33
    have := size_mcNet_le (gD t) (Gate.phase Real.pi) (cs.map gD) (ws.map (Fin.natAdd (Dr n))) (gD c)
    rw [List.length_map] at this
    simp only [List.length_cons] at hcs
    omega

/-! ## `a₁` -/

/-- `a₁` in the system and in the select's data register. -/
def a1w (n : ℕ) : Fin (sys n) := Fin.castAdd (SSOLCU.L n) (Fin.castAdd (1 + n) (0 : Fin 1))
def da1 (n : ℕ) : Fin (Dr n) := ds (a1w n)

def a1Emb (n : ℕ) : Fin 1 ↪ Fin (sys n) :=
  (Fin.castAddEmb (Rg n)).trans (finCongr (Nat.add_assoc 1 (1 + n) (SSOLCU.L n)).symm).toEmbedding

lemma a1Emb_zero : a1Emb n 0 = a1w n := Fin.ext (by simp [a1Emb, a1w])

lemma embed_a1Emb (M : Matrix (Fin 2) (Fin 2) ℂ) : embed (a1Emb n) (op1 M) = aop M := by
  rw [a1Emb, embed_trans_cast, DENSITY.embed_castAddEmb_eq_kron]
  rfl

lemma aop_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : aop (n := n) (A * B) = aop A * aop B := by
  rw [aop, aop, aop, ← unassoc_mul', DENSITY.kron_mul_kron, op1_mul, mul_one]

lemma aop_one : aop (n := n) 1 = 1 := by
  rw [aop, op1_one, DENSITY.kron_one_one, unassoc_one']

lemma act_Z_ket (v : Qubits 1) :
    act (op1 PAULI.pauliZMat) (ket v) = (if v 0 = 1 then -1 else 1 : ℂ) • ket v := by
  obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, qubits1_eq v⟩
  rw [act_op1_ket]
  rcases EXACTUNIV.fin2_cases u with rfl | rfl <;> simp [PAULI.pauliZMat]

lemma act_aop_Za (b : Fin 2) (z : Qubits (sys n)) :
    act (aop (if b = 1 then PAULI.pauliZMat else 1)) (ket z) =
      (if b = 1 ∧ z (a1w n) = 1 then -1 else 1 : ℂ) • ket z := by
  by_cases hb : b = 1
  · rw [ite_eq_left hb, ← embed_a1Emb, AA.act_embed_ket_of_diag (a1Emb n) _ act_Z_ket]
    simp [hb, a1Emb_zero]
  · rw [ite_eq_right hb, aop_one, act_one_apply, ite_eq_right (fun h => hb h.1), one_smul]

lemma act_aop_X (z : Qubits (sys n)) :
    act (aop pauliXMat) (ket z) = ket (Function.update z (a1w n) (z (a1w n) + 1)) := by
  rw [← embed_a1Emb, AA.act_embed_ket_of_perm (U := op1 pauliXMat) (a1Emb n) (fun v => ![1 - v 0])
    (fun v => AA.act_X_ket v)]
  congr 1
  apply fill_eq_of
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [a1Emb_zero, Function.update_self]
    show z (a1w n) + 1 = 1 - z (a1w n)
    rcases EXACTUNIV.fin2_cases (z (a1w n)) with h | h <;> rw [h] <;> decide
  · intro j hj
    rw [Function.update_of_ne (fun h => hj 0 (by rw [a1Emb_zero, h]))]

/-! ## F11 -/

lemma da1_ne_dq : da1 n ≠ dq n := fun h => by
  have := congrArg Fin.val h
  simp [da1, ds, dq, a1w] at this

lemma da1_ne_dl (k : Fin 5) : da1 n ≠ dl n k := fun h => by
  have h1 := congrArg Fin.val h
  have := k.isLt
  simp [da1, ds, dl, a1w] at h1
  omega

lemma nodup_dq_dl (k : Fin 5) : [dq n, dl n k].Nodup := by
  rw [List.nodup_cons, List.mem_singleton]
  refine ⟨fun h => ?_, List.nodup_singleton _⟩
  have := congrArg Fin.val h
  simp [dq, dl] at this
  omega

/-- **F11**, first part: `C²(Z)` on `(q, a; a₁)`. -/
def zaCirc {wk : ℕ} (n : ℕ) (w0 : Fin wk) : Circuit Gate (Dr n + wk) :=
  zD [dq n, dl n 1] (da1 n) [w0]

theorem cleanImpl_zaCirc {wk : ℕ} (w0 : Fin wk) :
    MCGATE.CleanImpl MCGATE.gateI (zaCirc n w0) (Matrix.diagonal (dZ [dq n, dl n 1] (da1 n))) :=
  cleanImpl_zD (nodup_dq_dl 1) (by simp [da1_ne_dq, da1_ne_dl]) (List.nodup_singleton _) rfl

lemma blk_za : Blk (Matrix.diagonal (dZ [dq n, dl n 1] (da1 n)))
    (fun q l => if q = 1 then aop (if l 1 = 1 then PAULI.pauliZMat else 1) else 1) := by
  apply blk_diagonal
  intro q l z
  rcases EXACTUNIV.fin2_cases q with rfl | rfl
  · simp [dZ, app_dq, act_one_apply]
  · rw [ite_eq_left rfl, act_aop_Za]
    simp [dZ, app_dq, app_dl, da1, app_ds]

/-- **F11**, second part: `CNOT` from `q` to `a₁`. -/
def xaCirc (n : ℕ) : Circuit Gate (Dr n) := cnot (dq n) (da1 n)

lemma blk_xa : Blk (MBU.gateOp (xaCirc n)) (fun q _ => if q = 1 then aop pauliXMat else 1) := by
  have hop : MBU.gateOp (xaCirc n) =
      EXACTUNIV.perm (fun y => Function.update y (da1 n) (y (da1 n) + y (dq n))) :=
    AA.op_ext fun y => by rw [xaCirc, act_cnot (Ne.symm da1_ne_dq), MCGATE.act_perm_ket]
  rw [hop]
  refine blk_perm _ (fun q _ z => if q = 1 then Function.update z (a1w n) (z (a1w n) + 1) else z)
    (fun q l z => ?_) (fun q l z => ?_)
  · rw [da1, app_ds, app_dq, ds, Sanity.update_append_right, Sanity.update_append_right]
    rcases EXACTUNIV.fin2_cases q with rfl | rfl
    · rw [add_zero, Function.update_eq_self, ite_eq_right (by decide)]
    · rw [ite_eq_left rfl]
  · split_ifs
    · exact act_aop_X z
    · exact act_one_apply _

lemma blk_f11 :
    Blk (MBU.gateOp (xaCirc n) * Matrix.diagonal (dZ [dq n, dl n 1] (da1 n)))
      (fun q l => if q = 1 then aop (Za l) else 1) := by
  refine Blk.congr (blk_za.mul blk_xa) fun q l => ?_
  by_cases hq : q = 1
  · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq, Za, aop_mul]
  · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq, mul_one]

/-! ## F12 -/

/-- **F12**: the signs under `q`: `CZ(q, b₁)`, `CZ(q, b₂)`, `CZ(q, a)`, `C²(Z)` on `(q, c; a)`. -/
def sgnCirc {wk : ℕ} (n : ℕ) (w0 : Fin wk) : Circuit Gate (Dr n + wk) :=
  zD [dq n] (dl n 2) [] ++ zD [dq n] (dl n 3) [] ++ zD [dq n] (dl n 1) [] ++
    zD [dq n, dl n 0] (dl n 1) [w0]

/-- Its phase. -/
def d12 (n : ℕ) (x : Qubits (Dr n)) : ℂ :=
  dZ [dq n] (dl n 2) x * dZ [dq n] (dl n 3) x * dZ [dq n] (dl n 1) x * dZ [dq n, dl n 0] (dl n 1) x

lemma act_append_diag {N : ℕ} {C₁ C₂ : Circuit Gate N} {y : Qubits N} {a b : ℂ}
    (h1 : act (MBU.gateOp C₁) (ket y) = a • ket y) (h2 : act (MBU.gateOp C₂) (ket y) = b • ket y) :
    act (MBU.gateOp (C₁ ++ C₂)) (ket y) = (a * b) • ket y := by
  rw [MBU.gateOp, Circuit.eval_append, AA.act_mul_apply]
  show act (MBU.gateOp C₂) (act (MBU.gateOp C₁) (ket y)) = _
  rw [h1, map_smul, h2, smul_smul]

lemma dq_not_mem (k : Fin 5) : dl n k ∉ [dq n] := by
  rw [List.mem_singleton]
  intro h
  have := congrArg Fin.val h
  simp [dq, dl] at this

theorem cleanImpl_sgnCirc {wk : ℕ} (w0 : Fin wk) :
    MCGATE.CleanImpl MCGATE.gateI (sgnCirc n w0) (Matrix.diagonal (d12 n)) := by
  apply MCGATE.cleanImpl_of_ket
  intro x
  have h1 := act_zD (wk := wk) (List.nodup_singleton (dq n)) (dq_not_mem 2) List.nodup_nil rfl x
  have h2 := act_zD (wk := wk) (List.nodup_singleton (dq n)) (dq_not_mem 3) List.nodup_nil rfl x
  have h3 := act_zD (wk := wk) (List.nodup_singleton (dq n)) (dq_not_mem 1) List.nodup_nil rfl x
  have h4 := act_zD (wk := wk) (t := dl n 1) (nodup_dq_dl 0) (by
      rw [List.mem_cons, List.mem_singleton]
      rintro (h | h) <;> · have := congrArg Fin.val h; simp [dq, dl] at this)
    (List.nodup_singleton w0) rfl x
  rw [show Circuit.eval MCGATE.gateI (sgnCirc n w0) = MBU.gateOp (sgnCirc n w0) from rfl, sgnCirc,
    act_append_diag (act_append_diag (act_append_diag h1 h2) h3) h4, act_diagonal_ket,
    tensor_smul_left, tensor_ket]
  rfl

lemma act_smul_one {k : ℕ} (c : ℂ) (v : State k) : act (c • (1 : Op k)) v = c • v := by
  rw [act_smul, _root_.smul_apply, act_one_apply]

lemma blk_f12 : Blk (Matrix.diagonal (d12 n)) (fun q l => if q = 1 then sgn l • (1 : Op (sys n)) else 1) := by
  apply blk_diagonal
  intro q l z
  rcases EXACTUNIV.fin2_cases q with rfl | rfl
  · simp [d12, dZ, app_dq, act_one_apply]
  · rw [ite_eq_left rfl, act_smul_one]
    congr 1
    have hm : ((-1 : ℂ) ^ 3) = -1 := by norm_num
    rcases EXACTUNIV.fin2_cases (l 0) with h0 | h0 <;> rcases EXACTUNIV.fin2_cases (l 1) with h1 | h1 <;>
      rcases EXACTUNIV.fin2_cases (l 2) with h2 | h2 <;> rcases EXACTUNIV.fin2_cases (l 3) with h3 | h3 <;>
      simp [d12, dZ, sgn, app_dq, app_dl, h0, h1, h2, h3, hm]

/-! ## Counts -/

lemma size_zaCirc_le {wk : ℕ} (w0 : Fin wk) : Circuit.size (zaCirc n w0) ≤ 33 :=
  size_zD (by simp)

lemma size_sgnCirc_le {wk : ℕ} (w0 : Fin wk) : Circuit.size (sgnCirc n w0) ≤ 132 := by
  rw [sgnCirc, MCGATE.size_append, MCGATE.size_append, MCGATE.size_append]
  have h1 : Circuit.size (zD (wk := wk) [dq n] (dl n 2) []) ≤ 33 := size_zD (by simp)
  have h2 : Circuit.size (zD (wk := wk) [dq n] (dl n 3) []) ≤ 33 := size_zD (by simp)
  have h3 : Circuit.size (zD (wk := wk) [dq n] (dl n 1) []) ≤ 33 := size_zD (by simp)
  have h4 : Circuit.size (zD [dq n, dl n 0] (dl n 1) [w0]) ≤ 33 := size_zD (by simp)
  omega

lemma twoQubit_zD {wk : ℕ} (cs : List (Fin (Dr n))) (t : Fin (Dr n)) (ws : List (Fin wk)) :
    MCGATE.TwoQubit (zD cs t ws) :=
  MCGATE.twoQubit_mcGate _ _ _ _

end

end QCertBench.SSOORACLE
