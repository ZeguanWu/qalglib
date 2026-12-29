import QAlgLib.LIUUSYN.Frame4

/-!
# LIUUSYN, part 4: the pieces of the circuit (proof)

The pieces of Theorem 4's circuit, each in the common frame `(n + W) + (B + 1)` and each given the
catalyst (App. E2 "Error analysis", p. 24):
* `seg_piece`: one segment `e^{itK}` of a stage: Lemma 3's circuit (item `LIUQSVTSIM`) at precision
  `δ`, compiled by part 1's `SegmentCompile` with the stage's four query programs and every
  rotation at error `η`; error `N_rot η + δ`.
* `basis_piece`: an exact Clifford+T circuit with clean ancillas (the changes of basis, Lemma 5),
  error `0`.
* `phase_piece`: the global phase `e^{iΦ}`, a rotation `diag(e^{iΦ}, e^{−iΦ}) ∈ SU(2)` on a clean
  work wire synthesized by the flagged Eq. (3) to error `η` (p. 24: "Synthesize the accumulated
  phase `Φ = Σφ_l + Σχ_j` to error `ε/8` using Eq. (3)").
* `stage_compile`: one stage, `P`, its segments in order, `Pᵀ`; errors add.
Lemma 3's circuit is chosen once for each `(a, n, α, t, δ)` (`l3`), so that the number of
rotations of all segments is known before `η` is chosen.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open QAlgLib.LIUSELECT (ExactOp inSt exactOp_query qEmb)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Lemma 3's circuits, chosen once -/

/-- **Lemma 3's guarantees** (item `LIUQSVTSIM`) for the circuit `S` on `n + m` wires at
`(a, n, α, t, δ)` with the constant `C`: the query bounds (general and short-time), the Clifford,
Toffoli and rotation counts, the ancillas, and the implementation of `e^{itA}` to error `δ` for
every `(α, a, 0)`-block encoding `U` of a Hermitian `A`. -/
def L3Good (C : ℝ) (a n : ℕ) (α t δ : ℝ) (m : ℕ) (S : Circuit (LIUQSVTSIM.Sym a n) (n + m)) :
    Prop :=
  (LIUQSVTSIM.queries S : ℝ) ≤ C * (α * |t| + Real.log (1 / δ)) ∧
    (∀ θ : ℝ, θ = Real.exp 1 * α * |t| / 2 → 0 < θ → θ < 1 →
      (LIUQSVTSIM.queries S : ℝ) ≤ C * (1 + Real.log (1 / δ) / Real.log (1 / θ))) ∧
    (LIUQSVTSIM.cliffordToffoli S : ℝ) ≤ C * ((a + 1) * LIUQSVTSIM.queries S) ∧
    (LIUQSVTSIM.rotations S : ℝ) ≤ C * LIUQSVTSIM.queries S ∧
    (m : ℝ) ≤ C * (a + 1) ∧
    ∀ (A : Op n) (U : Op (a + n)), A.IsHermitian → BLOCKENC.IsBlockEncoding α a 0 A U →
      LIUQSVTSIM.Implements (Circuit.eval (LIUQSVTSIM.Sym.mat U) S) (LIUQSVTSIM.evolution A t) δ

lemma lemma3_good : ∃ C : ℝ, ∀ (a n : ℕ) (α t δ : ℝ), 0 < α → 0 < δ → δ < 1 / 2 →
    ∃ (m : ℕ) (S : Circuit (LIUQSVTSIM.Sym a n) (n + m)), L3Good C a n α t δ m S := by
  obtain ⟨C, hC⟩ := LIUQSVTSIM.lemma3
  refine ⟨C, fun a n α t δ hα hδ hδ2 => ?_⟩
  obtain ⟨m, S, h1, h2, h3, h4, h5, h6⟩ := hC a n α t δ hα hδ hδ2
  exact ⟨m, S, h1, h2, h3, h4, h5, fun A U hA hU => (h6 A U hA hU).1⟩

/-- Lemma 3's constant. -/
def C3 : ℝ :=
  Classical.choose lemma3_good

/-- Lemma 3's ancilla count and circuit, chosen once for each `(a, n, α, t, δ)` in its range (and
the empty circuit outside it). -/
def l3 (a n : ℕ) (α t δ : ℝ) : Σ m : ℕ, Circuit (LIUQSVTSIM.Sym a n) (n + m) :=
  if h : 0 < α ∧ 0 < δ ∧ δ < 1 / 2 then
    ⟨Classical.choose (Classical.choose_spec lemma3_good a n α t δ h.1 h.2.1 h.2.2),
      Classical.choose
        (Classical.choose_spec (Classical.choose_spec lemma3_good a n α t δ h.1 h.2.1 h.2.2))⟩
  else ⟨0, []⟩

lemma l3_good {a n : ℕ} {α t δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    L3Good C3 a n α t δ (l3 a n α t δ).1 (l3 a n α t δ).2 := by
  unfold l3
  rw [dite_eq_left ⟨hα, hδ, hδ2⟩]
  exact Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec lemma3_good a n α t δ hα hδ hδ2))

/-! ## Part 1's compiler -/

/-- Part 1's constant for compiling a QSVT circuit (`SegmentCompile`). -/
def cSeg (hSC : SegmentCompile) : ℝ :=
  Classical.choose hSC

/-! ## One segment -/

lemma evolution_eq_expI {n : ℕ} (K : Op n) (t : ℝ) :
    LIUQSVTSIM.evolution K t = QDRIFT.expI K t := by
  unfold LIUQSVTSIM.evolution QDRIFT.expI
  rw [mul_comm]

/-- **One segment** (App. E2 "Error analysis", p. 24): Lemma 3's circuit for `e^{itK}` at precision
`δ`, compiled with the four query programs of `QueryCost` and each rotation at error `η`, placed in
the common frame: at most `c·bnd` T gates per query, error `N_rot η + δ`. -/
theorem seg_piece (hSC : SegmentCompile) {n a W B : ℕ} {c bnd α t δ η : ℝ} {K : Op n}
    {Ub : Op (a + n)} (hK : K.IsHermitian) (hbe : BLOCKENC.IsBlockEncoding α a 0 K Ub)
    (hq : QueryCost c bnd B Ub) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1)
    (hW : (l3 a n α t δ).1 + ⌊c * bnd⌋₊ ≤ W) :
    ∃ P : Program ((n + W) + (B + 1)),
      (tCount P : ℝ) ≤ c * bnd * LIUQSVTSIM.queries (l3 a n α t δ).2 +
          cSeg hSC * LIUQSVTSIM.cliffordToffoli (l3 a n α t δ).2 +
          cSeg hSC * Real.logb 2 (2 / η) * LIUQSVTSIM.rotations (l3 a n α t δ).2 ∧
        ApproxOp P (QDRIFT.expI K t) (LIUQSVTSIM.rotations (l3 a n α t δ).2 * η + δ) := by
  obtain ⟨⟨w₁, C₁, t₁, k₁, e₁⟩, ⟨w₂, C₂, t₂, k₂, e₂⟩, ⟨w₃, C₃, t₃, k₃, e₃⟩,
    ⟨w₄, C₄, t₄, k₄, e₄⟩⟩ := hq
  have hcb : 0 ≤ c * bnd := le_trans (Nat.cast_nonneg _) t₁
  have hT : ∀ (k : ℕ) (C : Program k), (tCount C : ℝ) ≤ c * bnd → tCount C ≤ ⌊c * bnd⌋₊ :=
    fun _ _ h => Nat.le_floor h
  have hw : ∀ v : ℕ, ((v + (B + 1) : ℕ) : ℝ) ≤ c * bnd → v ≤ ⌊c * bnd⌋₊ := fun v h => by
    apply Nat.le_floor
    push_cast at h
    have : (0 : ℝ) ≤ B + 1 := by positivity
    linarith
  have hgood := l3_good (a := a) (n := n) (t := t) hbe.2.1 hδ0 hδ1
  obtain ⟨V, hVt, hVa⟩ := Classical.choose_spec hSC a n (l3 a n α t δ).1 (l3 a n α t δ).2 Ub
    hbe.1 B ⌊c * bnd⌋₊ w₁ w₂ w₃ w₄ ⌊c * bnd⌋₊ C₁ C₂ C₃ C₄ (hw w₁ k₁) (hw w₂ k₂) (hw w₃ k₃)
    (hw w₄ k₄) e₁ e₂ e₃ e₄ (hT _ C₁ t₁) (hT _ C₂ t₂) (hT _ C₃ t₃) (hT _ C₄ t₄) η hη0 hη1
  have hY := (hgood.2.2.2.2.2 K Ub hK hbe).2
  rw [evolution_eq_expI] at hY
  refine ⟨Circuit.mapWires (rgE hW B) V, ?_, approxOp_regroup hW (fun x => hVa x) hY⟩
  rw [tCount_mapWires]
  have hq' : ((⌊c * bnd⌋₊ : ℕ) : ℝ) ≤ c * bnd := Nat.floor_le hcb
  have hQ : ((⌊c * bnd⌋₊ : ℕ) : ℝ) * LIUQSVTSIM.queries (l3 a n α t δ).2 ≤
      c * bnd * LIUQSVTSIM.queries (l3 a n α t δ).2 :=
    mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg _)
  unfold cSeg
  linarith

/-! ## Exact pieces -/

/-- **An exact Clifford+T circuit with clean ancillas** (Lemma 5's changes of basis) as a piece of
the common frame, with error `0` and the same T-count. -/
theorem basis_piece {n k W B ℓ : ℕ} {G : Op n} (h : HasExactImpl G ℓ k) (hk : k ≤ W) :
    ∃ P : Program ((n + W) + (B + 1)), tCount P = ℓ ∧ ApproxOp P G 0 := by
  obtain ⟨C, hCt, hC⟩ := h
  have hX : ApproxOp (w := 0) (B := B) (Circuit.mapWires (qEmb (n + k) 0 B) C) (progOp C) 0 :=
    approxOp_of_exactOp_eq (exactOp_query C) rfl
  have hY : ImplementsWithin (progOp C) G 0 := (exactIsZeroError_claim n k C G).1 hC
  have hkW : k + 0 ≤ W := by omega
  refine ⟨Circuit.mapWires (rgE hkW B) (Circuit.mapWires (qEmb (n + k) 0 B) C), ?_, ?_⟩
  · rw [tCount_mapWires, tCount_mapWires, hCt]
  · have h := approxOp_regroup hkW hX hY
    rwa [show (0 : ℝ) + 0 = 0 by norm_num] at h

/-! ## The global phase -/

lemma act_op1_phase (Φ : ℝ) :
    act (op1 (QSPCHAR.phase Φ)) (ket (0 : Qubits 1)) = eI Φ • ket (0 : Qubits 1) := by
  rw [act_ket]
  ext x
  have hx : x = Fin.cons (x 0) Fin.elim0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, op1, Matrix.of_apply, Pi.zero_apply]
  rcases Fin.exists_fin_two.1 ⟨x 0, rfl⟩ with h0 | h1
  · have : x = 0 := funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl
    rw [ite_eq_left this, h0, mul_one]
    simp [QSPCHAR.phase, eI]
  · have : x ≠ 0 := fun h => by
      have := congrFun h 0
      rw [h1] at this
      exact absurd this (by decide)
    rw [ite_eq_right this, h1, mul_zero]
    simp [QSPCHAR.phase]

/-- `diag(e^{iΦ}, e^{−iΦ})` on one clean ancilla implements the global phase `e^{iΦ}` exactly. -/
lemma implementsWithin_phase {n : ℕ} (Φ : ℝ) :
    ImplementsWithin (embed (Fin.natAddEmb n) (op1 (QSPCHAR.phase Φ))) (eI Φ • (1 : Op n)) 0 := by
  refine (pointwiseForm_claim n 1 _ _ 0).2 ⟨le_rfl, fun ψ => ?_⟩
  have hs : act (eI Φ • (1 : Op n)) ψ = eI Φ • ψ := by
    rw [act_smul]
    show eI Φ • act 1 ψ = eI Φ • ψ
    rw [act_one_apply]
  rw [act_natAdd_tensor, act_op1_phase, hs, tensor_smul_right, tensor_smul_left, sub_self,
    norm_zero, zero_mul]

/-- **The global phase** (App. E2 "Error analysis", p. 24): `e^{iΦ}` on the data, a rotation on a
clean work wire synthesized by the flagged Eq. (3) to error `η`, with at most `c₀ log₂(2/η)` T
gates. -/
theorem phase_piece (hCT : FLAGGED.SingleQubitCliffordTApprox) {n W B : ℕ} (hW : 1 ≤ W) (Φ : ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ P : Program ((n + W) + (B + 1)),
      (tCount P : ℝ) ≤ Classical.choose hCT * Real.logb 2 (2 / η) ∧
        ApproxOp P (eI Φ • (1 : Op n)) η := by
  have hR : QSPCHAR.phase Φ ∈ specialUnitaryGroup (Fin 2) ℂ := by
    have h := phase_neg_mem (-Φ)
    rwa [neg_neg] at h
  obtain ⟨wd, j, hlen, -, hdist⟩ := Classical.choose_spec hCT η hη0 hη1 _ hR
  obtain ⟨P₀, hPt, hPop⟩ := EXACTAMP.exists_wordProg ((Fin.natAddEmb n : Fin 1 ↪ Fin (n + 1)) 0)
    wd j
  have hX : ApproxOp (w := 0) (B := B) (Circuit.mapWires (qEmb (n + 1) 0 B) P₀)
      (embed (Fin.natAddEmb n) (op1 (QSPCHAR.phase Φ))) η := by
    refine approxOp_of_exactOp (exactOp_query P₀) ?_
    rw [hPop, wire_eq, ← embed_sub]
    refine (norm_embed_le _ _).trans ?_
    have h4 : op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd) - op1 (QSPCHAR.phase Φ) =
        op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd - QSPCHAR.phase Φ) := rfl
    rw [h4]
    refine (EXACTAMP.norm_op1_le _).trans ?_
    rw [norm_sub_rev]
    exact hdist
  have h1W : 1 + 0 ≤ W := by omega
  refine ⟨Circuit.mapWires (rgE h1W B) (Circuit.mapWires (qEmb (n + 1) 0 B) P₀), ?_, ?_⟩
  · rw [tCount_mapWires, tCount_mapWires]
    have : (tCount P₀ : ℝ) ≤ wd.length := by exact_mod_cast hPt
    linarith
  · have h := approxOp_regroup h1W hX (implementsWithin_phase Φ)
    rwa [show η + 0 = η by ring] at h

/-! ## One stage -/

/-- The phase-free update of a stage, `QᵀVQ` (line 17 and (E7) without `e^{iφ}`). -/
def stageOp {n : ℕ} (st : Stage n) : Op n :=
  (realOp st.Q)ᵀ * segProd st.K st.t * realOp st.Q

/-- Lemma 3's circuit for segment `u` of the stage `st` at precision `δ`. -/
def segC {n : ℕ} (st : Stage n) (δ : ℝ) (u : Fin st.Nq) :
    Σ m : ℕ, Circuit (LIUQSVTSIM.Sym st.a n) (n + m) :=
  l3 st.a n st.α (st.t u) δ

/-- **One stage** (Algorithm 4, line 17 and (E7); App. E2 "Error analysis", p. 24): the change of
basis `P`, the segments in order, then `Pᵀ`, all given the catalyst in the common frame; the phase
`e^{iφ}` is left to the accumulated phase. Errors add (`N_rot η + δ` per segment); T gates: at most
`c√N` per change of basis and part 1's count per segment. -/
theorem stage_compile (hSC : SegmentCompile) {n W B : ℕ} {c bnd δ η : ℝ} (st : Stage n)
    (hst : StageGood c B bnd st) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1)
    (hW : ∀ u, (segC st δ u).1 + ⌊c * bnd⌋₊ ≤ W) (hWb : ⌊c * Real.sqrt (2 ^ n)⌋₊ ≤ W) :
    ∃ P : Program ((n + W) + (B + 1)),
      (tCount P : ℝ) ≤ 2 * (c * Real.sqrt (2 ^ n)) +
          ∑ u, (c * bnd * LIUQSVTSIM.queries (segC st δ u).2 +
            cSeg hSC * LIUQSVTSIM.cliffordToffoli (segC st δ u).2 +
            cSeg hSC * Real.logb 2 (2 / η) * LIUQSVTSIM.rotations (segC st δ u).2) ∧
        ApproxOp P (stageOp st) (∑ u, (LIUQSVTSIM.rotations (segC st δ u).2 * η + δ)) := by
  obtain ⟨hQ, ⟨⟨ℓ₁, k₁, hℓ₁, hk₁, h₁⟩, ⟨ℓ₂, k₂, hℓ₂, hk₂, h₂⟩⟩, hseg⟩ := hst
  have hkW : ∀ k : ℕ, (k : ℝ) ≤ c * Real.sqrt (2 ^ n) → k ≤ W := fun k hk =>
    le_trans (Nat.le_floor hk) hWb
  obtain ⟨P₁, hP₁t, hP₁⟩ := basis_piece (B := B) h₁ (hkW k₁ hk₁)
  obtain ⟨P₂, hP₂t, hP₂⟩ := basis_piece (B := B) h₂ (hkW k₂ hk₂)
  have hs : ∀ u, ∃ P : Program ((n + W) + (B + 1)),
      (tCount P : ℝ) ≤ c * bnd * LIUQSVTSIM.queries (segC st δ u).2 +
          cSeg hSC * LIUQSVTSIM.cliffordToffoli (segC st δ u).2 +
          cSeg hSC * Real.logb 2 (2 / η) * LIUQSVTSIM.rotations (segC st δ u).2 ∧
        ApproxOp P (QDRIFT.expI (st.K u) (st.t u))
          (LIUQSVTSIM.rotations (segC st δ u).2 * η + δ) := fun u =>
    seg_piece hSC (hseg u).1 (hseg u).2.2.1 (hseg u).2.2.2 hδ0 hδ1 hη0 hη1 (hW u)
  choose Ps hPst hPsa using hs
  obtain ⟨hsegA, hsegN, hsegT⟩ := approxOp_ordered (fun u => QDRIFT.expI (st.K u) (st.t u)) id Ps
    (fun u => LIUQSVTSIM.rotations (segC st δ u).2 * η + δ) hPsa
    (fun u => norm_le_one_of_unitary (expI_mem (hseg u).1 _))
    (fun u => by positivity)
  have hQu := realOp_mem_unitaryGroup hQ
  have hn1 : ‖realOp st.Q‖ ≤ 1 := norm_le_one_of_unitary hQu
  have hn2 : ‖segProd st.K st.t * realOp st.Q‖ ≤ 1 := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have := norm_nonneg (realOp st.Q)
    have h' : ‖segProd st.K st.t‖ ≤ 1 := hsegN
    nlinarith
  have hsum : 0 ≤ ∑ u, (LIUQSVTSIM.rotations (segC st δ u).2 * η + δ) :=
    Finset.sum_nonneg fun u _ => by positivity
  have hA := approxOp_append (approxOp_append hP₁ hsegA hn1 hsum) hP₂ hn2 le_rfl
  refine ⟨(P₁ ++ (List.ofFn Ps).flatten) ++ P₂, ?_, ?_⟩
  · rw [tCount_append, tCount_append, hsegT, hP₁t, hP₂t]
    push_cast
    have hsum' : (∑ u, (tCount (Ps u) : ℝ)) ≤ ∑ u, (c * bnd *
        LIUQSVTSIM.queries (segC st δ u).2 + cSeg hSC * LIUQSVTSIM.cliffordToffoli (segC st δ u).2 +
        cSeg hSC * Real.logb 2 (2 / η) * LIUQSVTSIM.rotations (segC st δ u).2) :=
      Finset.sum_le_sum fun u _ => hPst u
    linarith
  · unfold stageOp
    rw [Matrix.mul_assoc]
    have e : (0 : ℝ) + ∑ u, (LIUQSVTSIM.rotations (segC st δ u).2 * η + δ) + 0 =
        ∑ u, (LIUQSVTSIM.rotations (segC st δ u).2 * η + δ) := by ring
    rw [← e]
    exact hA

end

end QAlgLib.LIUUSYN
