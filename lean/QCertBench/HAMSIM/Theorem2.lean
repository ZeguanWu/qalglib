import QCertBench.HAMSIM.OneSparse
import QCertBench.HAMSIM.Lemma1
import QCertBench.AA.Iterate

/-!
# HAMSIM: BACS Theorem 2

The programs of `QCertBench.HAMSIM.OneSparse` are on the product type `WW`. Here they are carried over
to `n + a` qubits, with the simulated register first, the box's `S` qubits next and the memory last
(`eW`, `toQAlg`). Then:

* `Lemma 2` gives the `6d²` pieces with query algorithms of depth `T = 4(z_n + 2)`;
* each exponential of a piece costs `8T` box calls (`wCalls_wordL`) and acts exactly (`wordL_action`);
* `seq_core` (BACS Theorem 1 with `m = 6d²`) bounds the error and the number of exponentials;
* `final_bound` is the arithmetic of (3).
-/

namespace QCertBench.HAMSIM

open QCertBench.CIRCUIT QCertBench.Sparse QCertBench.Query Matrix QCertBench.TROTTER
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {n l g b d T : ℕ}

/-! ## The registers -/

/-- The qubits of the memory. -/
abbrev RegR (n b T : ℕ) : ℕ := T * (n + b) + (n + b)

theorem card_mem : Fintype.card (Mem n b T) = Fintype.card (Qubits (RegR n b T)) := by
  simp only [Mem, Ans, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [pow_add 2 (T * (n + b)) (n + b), pow_mul', ← pow_add]

/-- The memory on qubits, with `0` at `0`. -/
def eR : Mem n b T ≃ Qubits (RegR n b T) :=
  (Fintype.equivOfCardEq card_mem).trans (Equiv.swap (Fintype.equivOfCardEq card_mem 0) 0)

theorem eR_zero : eR (n := n) (b := b) (T := T) 0 = 0 := by
  simp [eR]

/-- The workspace on qubits. -/
def eW : WW n l g b T ≃ Qubits (n + (RegS n l g b + RegR n b T)) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) eR).trans (Fin.appendEquiv _ _))).trans (Fin.appendEquiv _ _)

theorem eW_apply (x : Qubits n) (s : Qubits (RegS n l g b)) (m : Mem n b T) :
    eW (x, s, m) = Fin.appendEquiv n _ (x, Fin.appendEquiv _ _ (s, eR m)) := rfl

/-- The wires of the box. -/
def boxWires : Fin (RegS n l g b) ↪ Fin (n + (RegS n l g b + RegR n b T)) :=
  (Fin.castAddEmb (RegR n b T)).trans (Fin.natAddEmb n)

theorem embed_boxWires (U : Op (RegS n l g b)) :
    embed (boxWires (T := T)) U = reindex eW eW (boxW (T := T) U) := by
  rw [boxWires, embed_trans_natAdd, embed_castAddEmb]
  ext z z'
  obtain ⟨⟨x, s, m⟩, rfl⟩ := eW.surjective z
  obtain ⟨⟨x', s', m'⟩, rfl⟩ := eW.surjective z'
  have hsym : ∀ (x : Qubits n) (s : Qubits (RegS n l g b)) (m : Mem n b T),
      (Fin.appendEquiv n (RegS n l g b + RegR n b T)).symm (eW (x, s, m)) =
        (x, Fin.appendEquiv _ _ (s, eR m)) := fun x s m => by
    rw [eW_apply, Equiv.symm_apply_apply]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hsym, kroneckerMap_apply,
    boxW, of_apply, Matrix.one_apply, eR.injective.eq_iff]
  by_cases h1 : x = x'
  · by_cases h2 : m = m'
    · simp [h1, h2]
    · simp [h2]
  · simp [h1]

theorem reindex_mem_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℂ} (h : A ∈ unitaryGroup α ℂ) :
    reindex e e A ∈ unitaryGroup β ℂ := by
  rw [mem_unitaryGroup_iff'] at h ⊢
  rw [star_eq_conjTranspose] at h ⊢
  rw [conjTranspose_reindex, reindex_mul_reindex, h]
  simp [reindex_apply]

theorem mem_unitary_of_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) {A : Matrix α α ℂ} (h : reindex e e A ∈ unitaryGroup β ℂ) :
    A ∈ unitaryGroup α ℂ := by
  have := reindex_mem_unitary e.symm h
  simpa [reindex_apply] using this

theorem boxW_mem {U : Op (RegS n l g b)} (hU : U ∈ unitaryGroup _ ℂ) :
    boxW (T := T) U ∈ unitaryGroup (WW n l g b T) ℂ := by
  refine mem_unitary_of_reindex eW ?_
  rw [← embed_boxWires]
  exact embed_mem_unitaryGroup _ hU

/-- The access and sizes of BACS's single box. -/
abbrev Prog (n l g b T : ℕ) : Type :=
  QAlg Unit (fun _ => n + l + g + (n + b)) (fun _ => fAccess) (n + (RegS n l g b + RegR n b T))

/-- A step on `W` as an instruction on qubits. -/
def toInstr : WStep (WW n l g b T) →
    Instr (FSym Unit (fun _ => n + l + g + (n + b)) (fun _ => fAccess))
      (n + (RegS n l g b + RegR n b T))
  | .free V hV => ⟨Sum.inl ⟨reindex eW eW V, reindex_mem_unitary eW hV⟩, Function.Embedding.refl _⟩
  | .fwd => ⟨Sum.inr ⟨(), BoxSym.fwd⟩, boxWires⟩
  | .inv => ⟨Sum.inr ⟨(), BoxSym.inv rfl⟩, boxWires⟩

/-- A list of steps as a query algorithm. -/
def toQAlg (L : List (WStep (WW n l g b T))) : Prog n l g b T :=
  L.map toInstr

theorem eval_toQAlg (U : Op (RegS n l g b)) (L : List (WStep (WW n l g b T))) :
    QAlg.eval (fun _ => U) (toQAlg L) = reindex eW eW (wEval (boxW (T := T) U) L) := by
  induction L with
  | nil =>
    simp only [toQAlg, List.map_nil, QAlg.eval, Circuit.eval, wEval]
    ext a b
    simp [reindex_apply, Matrix.one_apply]
  | cons s L ih =>
    have h1 : QAlg.eval (fun _ => U) (toQAlg (s :: L)) =
        QAlg.eval (fun _ => U) (toQAlg L) * Instr.eval (QAlg.interp fun _ => U) (toInstr s) := rfl
    rw [h1, ih, wEval, ← reindex_mul_reindex]
    congr 1
    cases s with
    | free V hV =>
      show embed (Function.Embedding.refl _) (reindex eW eW V) = _
      rw [embed_refl]
      rfl
    | fwd =>
      show embed boxWires U = _
      rw [embed_boxWires]
      rfl
    | inv =>
      show embed boxWires Uᴴ = _
      rw [embed_conjTranspose, embed_boxWires, conjTranspose_reindex]
      rfl

theorem queries_toQAlg (L : List (WStep (WW n l g b T))) : QAlg.queries (toQAlg L) = wCalls L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    have h1 : QAlg.queries (toQAlg (s :: L)) =
        (if ((toInstr s).gate).isRight then QAlg.queries (toQAlg L) + 1
          else QAlg.queries (toQAlg L)) := by
      simp only [QAlg.queries, toQAlg, List.map_cons, Circuit.count, List.countP_cons]
      split_ifs <;> rfl
    rw [h1, ih]
    cases s <;> rfl

theorem append_zero_zero {p r : ℕ} : Fin.appendEquiv p r (0, 0) = (0 : Qubits (p + r)) := by
  funext i
  rw [Fin.appendEquiv_apply]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp

theorem ket_zero_append {p r : ℕ} (s : Qubits p) (e : Qubits r) :
    ket (0 : Qubits (p + r)) (Fin.appendEquiv p r (s, e)) = if s = 0 ∧ e = 0 then 1 else 0 := by
  rw [ket_apply]
  by_cases h : s = 0 ∧ e = 0
  · rw [if_pos h, if_pos]
    rw [h.1, h.2]
    exact append_zero_zero
  · rw [if_neg h, if_neg]
    intro hc
    rw [← append_zero_zero] at hc
    have := (Fin.appendEquiv p r).injective hc
    exact h (Prod.mk.inj this)

/-- `|ψ⟩|0⟩` read on `W`. -/
theorem tensor_eW (ψ : State n) (w : WW n l g b T) :
    tensor ψ (ket 0) (eW w) = ∑ x, (VV (fun _ => 0) : Matrix (WW n l g b T) (Qubits n) ℂ) w x * ψ x := by
  obtain ⟨x, s, m⟩ := w
  have hlabel : (fun i => (eW (x, s, m) : Qubits (n + (RegS n l g b + RegR n b T)))
      (Fin.castAdd _ i)) = x := by
    have := Fin.appendEquiv_symm_apply n (RegS n l g b + RegR n b T)
      (eW (x, s, m) : Qubits (n + (RegS n l g b + RegR n b T)))
    rw [eW_apply, Equiv.symm_apply_apply] at this
    have h2 := congrArg Prod.fst this
    exact h2.symm
  have hlabel2 : (fun j => (eW (x, s, m) : Qubits (n + (RegS n l g b + RegR n b T)))
      (Fin.natAdd n j)) = Fin.appendEquiv _ _ (s, eR m) := by
    have := Fin.appendEquiv_symm_apply n (RegS n l g b + RegR n b T)
      (eW (x, s, m) : Qubits (n + (RegS n l g b + RegR n b T)))
    rw [eW_apply, Equiv.symm_apply_apply] at this
    have h2 := congrArg Prod.snd this
    exact h2.symm
  rw [tensor_apply, hlabel, hlabel2, ket_zero_append, Finset.sum_eq_single x]
  · have hiff : ((x, s, m) : WW n l g b T) = (x, 0, 0, 0) ↔ s = 0 ∧ eR m = 0 := by
      constructor
      · intro h
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
        exact ⟨rfl, by rw [show m = 0 from h3]; exact eR_zero⟩
      · rintro ⟨rfl, h⟩
        have : m = 0 := eR.injective (h.trans eR_zero.symm)
        subst this
        rfl
    simp only [VV, Vmat, of_apply, hiff]
    by_cases h : s = 0 ∧ eR m = 0 <;> simp [h, mul_comm]
  · intro y _ hy
    simp only [VV, Vmat, of_apply, Prod.mk.injEq]
    rw [if_neg (fun h => hy h.1.symm), zero_mul]
  · simp

/-- If `A V₀ = V₀ E` on `W`, then the program acts on `|ψ⟩|0⟩` as `E` on `ψ`. -/
theorem act_tensor_of_action {A : Matrix (WW n l g b T) (WW n l g b T) ℂ} {E : Op n}
    (h : mulR A (VV fun _ => 0) = mulL (VV fun _ => 0) E) (ψ : State n) :
    act (reindex eW eW A) (tensor ψ (ket 0)) = tensor (act E ψ) (ket 0) := by
  ext z
  obtain ⟨w, rfl⟩ := eW.surjective z
  rw [act_apply, ← Equiv.sum_comp eW, tensor_eW]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, tensor_eW, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Qubits n, ∑ a, A w a * ((VV fun _ => 0 : Matrix (WW n l g b T) (Qubits n) ℂ) a x * ψ x) =
      mulR A (VV fun _ => 0) w x * ψ x := fun x => by
    rw [mulR_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h1, h, mulL_apply, act_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring

/-! ## The oracle -/

theorem outClean_of_oracle {idx : Fin d → Qubits l} (hidx : ∀ i, toNat (idx i) = i)
    {f : Qubits n → Fin d → Ans n b} {U : Op (RegS n l g b)} (hO : IsRowOracle (g := g) f U) :
    OutClean idx f U := by
  intro a s hs
  have hlt : toNat (idx a.2) < d := by rw [hidx]; exact a.2.isLt
  obtain ⟨φ, hφ⟩ := hO.2 a.1 (idx a.2) hlt
  have hf : f a.1 ⟨toNat (idx a.2), hlt⟩ = f a.1 a.2 := by
    congr 1
    exact Fin.ext (hidx a.2)
  rw [hf] at hφ
  have h1 := congrArg (fun v : State (RegS n l g b) => v s) hφ
  simp only [act_ket] at h1
  rw [show enc idx a = oracleInput (g := g) (b := b) a.1 (idx a.2) from rfl]
  refine h1.trans ?_
  rw [tensor_apply, ket_apply, if_neg, mul_zero]
  intro hc
  apply hs
  have h2 := Fin.appendEquiv_symm_apply n b
    (Fin.appendEquiv n b ((f a.1 a.2).1, (f a.1 a.2).2))
  rw [Equiv.symm_apply_apply] at h2
  have h3 : Fin.append (f a.1 a.2).1 (f a.1 a.2).2 =
      Fin.appendEquiv n b ((f a.1 a.2).1, (f a.1 a.2).2) := funext fun i => by
    rw [Fin.appendEquiv_apply]
  rw [h3] at hc
  rw [← hc] at h2
  exact h2.symm

/-! ## The arithmetic of (3) -/

theorem final_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {D τ ε : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (hε : 0 < ε) {N : ℕ}
    (hN : (N : ℝ) ≤ 2 * (6 * D) * (5 : ℝ) ^ (2 * k) *
        (6 * D * τ) ^ ((1 : ℝ) + 1 / (2 * k)) / ε ^ ((1 : ℝ) / (2 * k))) :
    ((8 * (4 * (zn n + 2)) * N : ℕ) : ℝ) ≤
      82944 * logStar n * D * (5 : ℝ) ^ (2 * k) *
        (D * τ) ^ ((1 : ℝ) + 1 / (2 * k)) / ε ^ ((1 : ℝ) / (2 * k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set e : ℝ := 1 / (2 * (k : ℝ)) with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    linarith
  have hX : (6 * D * τ) ^ ((1 : ℝ) + e) ≤ 36 * (D * τ) ^ ((1 : ℝ) + e) := by
    rw [show 6 * D * τ = 6 * (D * τ) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have : (6 : ℝ) ^ ((1 : ℝ) + e) ≤ 6 ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h36 : (6 : ℝ) ^ (2 : ℝ) = 36 := by norm_num
    rw [h36] at this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hz : ((zn n : ℝ) + 2) ≤ 6 * (logStar n : ℝ) := by
    have h1 : (zn n : ℝ) ≤ (logStar n : ℝ) + 3 := by exact_mod_cast zn_le n
    have h2 : (1 : ℝ) ≤ logStar n := by exact_mod_cast one_le_logStar hn
    linarith
  set Y : ℝ := (5 : ℝ) ^ (2 * k) * (D * τ) ^ ((1 : ℝ) + e) / ε ^ e with hY
  have hY0 : 0 ≤ Y := by positivity
  have hNY : (N : ℝ) ≤ 432 * D * Y := by
    refine hN.trans ?_
    have h5 : (0 : ℝ) < (5 : ℝ) ^ (2 * k) := by positivity
    have hεe : 0 < ε ^ e := by positivity
    rw [hY]
    calc 2 * (6 * D) * (5 : ℝ) ^ (2 * k) * (6 * D * τ) ^ ((1 : ℝ) + e) / ε ^ e
        ≤ 2 * (6 * D) * (5 : ℝ) ^ (2 * k) * (36 * (D * τ) ^ ((1 : ℝ) + e)) / ε ^ e := by gcongr
      _ = _ := by ring
  push_cast
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc 8 * (4 * ((zn n : ℝ) + 2)) * (N : ℝ) ≤ 8 * (4 * (6 * (logStar n : ℝ))) * (N : ℝ) := by gcongr
    _ ≤ 8 * (4 * (6 * (logStar n : ℝ))) * (432 * D * Y) := by gcongr
    _ = 82944 * logStar n * D * (5 : ℝ) ^ (2 * k) *
        (D * τ) ^ ((1 : ℝ) + e) / ε ^ e := by rw [hY]; ring

/-! ## Theorem 2 -/

/-- **BACS Theorem 2**, with `C = 82944`. -/
theorem theorem2 : Theorem2 := by
  refine ⟨82944, ?_⟩
  intro n d l g b code k t τ ε hn hdl hk hτ hε hε1 hrange
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      norm_num at hrange
    · exact h
  have hidx : ∀ i : Fin d, ∃ y : Qubits l, toNat y = i := fun i => by
    have hlt : (i : ℕ) ∈ Set.Iio (2 ^ l) := Set.mem_Iio.2 (lt_of_lt_of_le i.isLt hdl)
    obtain ⟨y, -, hy⟩ := (toNat_bijOn (n := l)).surjOn hlt
    exact ⟨y, hy⟩
  choose idx hidxv using hidx
  set T : ℕ := 4 * (zn n + 2) with hT
  set a0 : Qubits n × Fin d := (0, ⟨0, hd⟩) with ha0
  set m : ℕ := Fintype.card (Colour d) with hm
  have hmR : (m : ℝ) = 6 * (d : ℝ) ^ 2 := by
    have : m = 6 * d ^ 2 := by simp [hm, Colour]; ring
    rw [this]; push_cast; ring
  set ec : Fin m ≃ Colour d := (Fintype.equivFin (Colour d)).symm with hec
  set r : ℕ := steps k m τ ε with hr
  set w : List (Fin m × ℝ) := fullWord k m t r with hw
  set Q : Colour d → Qubits n → QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b) :=
    fun c x => gQ code c x with hQ
  set L : List (WStep (WW n l g b T)) := wordL idx a0 code ec Q w with hL
  have hrange' : 1 ≤ 2 * (m : ℝ) * (5 : ℝ) ^ (k - 1) * τ := by rw [hmR]; exact hrange
  -- the length of the sequence does not depend on `H`
  have hlen : ((w.length : ℕ) : ℝ) ≤ 2 * (m : ℝ) * (5 : ℝ) ^ (2 * k) * ((m : ℝ) * τ) ^ ((1 : ℝ) + 1 / (2 * k)) /
      ε ^ ((1 : ℝ) / (2 * k)) := by
    have h := steps_arith (m := m) hk hτ hε hε1 hrange'
    rw [hw, length_fullWord _ _ _ _ hk]
    push_cast
    exact h.2.2
  refine ⟨RegS n l g b + RegR n b T, toQAlg L, ?_, ?_⟩
  · rw [queries_toQAlg, hL, wCalls_wordL]
    refine (final_bound hn hk (by positivity) hτ hε ?_)
    rw [hmR] at hlen
    exact hlen
  · intro H f U hH hnorm hf hO ψ
    have hB : boxW (T := T) U ∈ unitaryGroup (WW n l g b T) ℂ := boxW_mem hO.1
    have hclean : OutClean idx f U := outClean_of_oracle hidxv hO
    have hdepth : ∀ c x, (Q c x).DepthLE T := fun c x => depth_gQ code c x
    have hrun : ∀ c x, (Q c x).run (fA f) = gRow code f c x := fun c x => run_gQ code f c x
    have hpart : ∀ c x, (((Q c (((Q c x).run (fA f)).1)).run (fA f)).1 = x) ∧
        code.dec ((Q c (((Q c x).run (fA f)).1)).run (fA f)).2 =
          conj (code.dec ((Q c x).run (fA f)).2) := fun c x => by
      simp only [hrun]
      exact gRow_partner hH hf c x
    have hvalid : ∀ c x, code.Valid ((Q c x).run (fA f)).2 := fun c x => by
      rw [hrun]
      exact valid_gRow hf c x
    have haction := wordL_action (g := g) (T := T) idx a0 code ec Q hB hclean hdepth hpart hvalid w
    set Hs : Fin m → Op n := fun j => rowPiece code (gRow code f (ec j)) with hHs
    have hHsQ : (fun j => rowPiece code fun x => (Q (ec j) x).run (fA f)) = Hs := by
      funext j
      simp only [hrun, hHs]
    rw [hHsQ] at haction
    have hsum : ∑ j, Hs j = H := by
      rw [hHs]
      have := Equiv.sum_comp ec (fun c => rowPiece code (gRow code f c))
      rw [this]
      exact sum_rowPiece hH hf
    have hτj : ∀ j, ‖Hs j‖ * |t| ≤ τ := fun j =>
      (mul_le_mul_of_nonneg_right (norm_rowPiece_le hH hf (ec j)) (abs_nonneg t)).trans hnorm
    have herr := (seq_core Hs (fun j => rowPiece_isHermitian hH hf (ec j)) hk hτj hτ hε hε1 hrange').1
    rw [hsum] at herr
    have hact := act_tensor_of_action haction ψ
    rw [eval_toQAlg, hact]
    have hWu : wordOp Hs w ∈ unitaryGroup (Qubits n) ℂ :=
      wordOp_mem_unitary (fun j => rowPiece_isHermitian hH hf (ec j)) w
    have hExu : NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) ∈ unitaryGroup (Qubits n) ℂ :=
      exp_mem_unitary hH t
    set W : Op n := wordOp Hs w with hWdef
    set Ex : Op n := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) with hEx
    have hsub : tensor (act W ψ) (ket 0) - tensor (act Ex ψ) (ket 0) =
        tensor (act (W - Ex) ψ) (ket (0 : Qubits (RegS n l g b + RegR n b T))) := by
      ext z
      simp only [PiLp.sub_apply, tensor_apply, act_apply, Matrix.sub_apply, sub_mul,
        Finset.sum_sub_distrib]
    have hle : ‖act (W - Ex) ψ‖ ≤ ‖W - Ex‖ * ‖ψ‖ := by
      have := (act (W - Ex)).le_opNorm ψ
      rwa [act, Matrix.l2_opNorm_toEuclideanCLM] at this
    have hmain : ‖tensor (act W ψ) (ket (0 : Qubits (RegS n l g b + RegR n b T))) -
        tensor (act Ex ψ) (ket 0)‖ ≤ ε * ‖ψ‖ := by
      rw [hsub, norm_tensor, norm_ket, mul_one]
      refine hle.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_sub_rev]
      exact herr
    refine ⟨hmain, fun hψ => ?_⟩
    have hu1 : ‖tensor (act W ψ) (ket (0 : Qubits (RegS n l g b + RegR n b T)))‖ = 1 := by
      rw [norm_tensor, norm_ket, mul_one, QCertBench.AA.norm_act_unitary hWu, hψ]
    have hu2 : ‖tensor (act Ex ψ) (ket (0 : Qubits (RegS n l g b + RegR n b T)))‖ = 1 := by
      rw [norm_tensor, norm_ket, mul_one, QCertBench.AA.norm_act_unitary hExu, hψ]
    refine (traceDist_ketbra_le _ _ hu1 hu2).trans ?_
    have := hmain
    rwa [hψ, mul_one] at this

end

end QCertBench.HAMSIM
