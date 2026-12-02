import QCertBench.DYSONSIM.Program
import QCertBench.DYSONSIM.Params
import QCertBench.ROAA.Trace
import QCertBench.QUBSIM.Main

/-!
# DYSONSIM: Theorem 3 from Lemma 5

* `flatW`, `block_flat`: the program's wires, read as `ancillas a M K` ancillas and `s` system qubits;
* `block_tds2`: the block of `TDS₂` is `Ũ/2`, with `β/2 = cos(θ/2)` (DSIM-10), `Ũ` the truncated sum of Lemma 5;
* `finalProg`: `TDS = −TDS₂ (REF ⊗ 𝟙) TDS₂† (REF ⊗ 𝟙) TDS₂`, (B16), with its counts;
* `theorem3_of_lemma5`: Theorem 3, with Lemma 14 from item `ROAA`, given the corrected Lemma 5 of item
  `DYSONTRUNC`, which is passed as an argument only here, and supplied in `QCertBench.DYSONSIM.Main`;
* `oracleForm`: Definition 2's identity, for `M = 2^d`.
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query Set
open QCertBench.DYSONTRUNC (IsEvolutionOn Regular maxNorm MBound truncatedSeries discreteB)
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ## Padded labels -/

section Pad

variable {n s : ℕ}

/-- The label `z` is `0` on its first `m` wires, then `y`. -/
def IsPad (m : ℕ) (z : Qubits n) (y : Qubits s) : Prop :=
  (∀ i : Fin n, i.val < m → z i = 0) ∧
    ∀ (i : Fin n) (h : i.val - m < s), m ≤ i.val → z i = y ⟨i.val - m, h⟩

lemma isPad_base (y : Qubits s) : IsPad 0 y y :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun i h _ => by
    congr 1⟩

lemma isPad_append {m k : ℕ} {z : Qubits n} {y : Qubits s} (hz : IsPad m z y) :
    IsPad (k + m) (Fin.append (0 : Qubits k) z) y := by
  constructor
  · intro i
    refine Fin.addCases (fun c => ?_) (fun c => ?_) i
    · intro _
      rw [Fin.append_left]
      rfl
    · intro h
      rw [Fin.append_right]
      exact hz.1 c (by simpa using h)
  · intro i
    refine Fin.addCases (fun c => ?_) (fun c => ?_) i
    · intro _ h
      have := c.isLt
      simp at h
      omega
    · intro h1 h2
      rw [Fin.append_right]
      have hv : (Fin.natAdd k c).val = k + c.val := rfl
      have h3 : m ≤ c.val := by rw [hv] at h2; omega
      have h4 : c.val - m < s := by rw [hv] at h1; omega
      rw [hz.2 c h4 h3]
      congr 1
      apply Fin.ext
      show c.val - m = (k + c.val) - (k + m)
      omega

lemma isPad_unique {m m' : ℕ} (hm : m = m') (hn : n = m + s) {z z' : Qubits n} {y : Qubits s}
    (h : IsPad m z y) (h' : IsPad m' z' y) : z = z' := by
  subst hm
  funext i
  by_cases hi : i.val < m
  · rw [h.1 i hi, h'.1 i hi]
  · have hi' := i.isLt
    have h1 : i.val - m < s := by omega
    rw [h.2 i h1 (by omega), h'.2 i h1 (by omega)]

lemma vec_zero : (![0] : Qubits 1) = 0 := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

lemma append_zero_zero {m k : ℕ} : Fin.append (0 : Qubits m) (0 : Qubits k) = 0 := by
  funext i
  refine Fin.addCases (fun c => ?_) (fun c => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

end Pad

/-! ## The flat register -/

/-- The label of `|0⟩…|0⟩|y⟩` on the nested registers. -/
def padL (a d s nc : ℕ) (y : Qubits s) : Qubits (1 + N0 a d s nc) :=
  Fin.append ![0] (Fin.append ![0] (Fin.append (Fin.append (0 : Qubits (nc + 1)) (0 : Qubits nc))
    (Fin.append (0 : Qubits (a + (d + 1))) (Fin.append (0 : Qubits d) y))))

lemma isPad_padL (a d s nc : ℕ) (y : Qubits s) :
    IsPad (1 + (1 + ((nc + 1 + nc) + ((a + (d + 1)) + (d + 0))))) (padL a d s nc y) y := by
  rw [padL, vec_zero, append_zero_zero]
  exact isPad_append (isPad_append (isPad_append (isPad_append (isPad_append (isPad_base y)))))

lemma ket_padL (a d s nc : ℕ) (y : Qubits s) :
    ket (padL a d s nc y) = tensor (ket ![0]) (J0 nc a d (ket y)) := by
  rw [J0, J, tensor_ket (0 : Qubits d) y, tensor_ket (0 : Qubits (a + (d + 1))), tensor_ket, tensor_ket,
    tensor_ket, padL]

/-- The two ways of writing the number of qubits. -/
lemma wires_eq (a M K s : ℕ) :
    1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)) = ancillas a M K + s := by
  simp only [ancillas, N0]
  omega

/-- The wires of the nested registers in the flat register, in the same order. -/
def flatW (a M K s : ℕ) :
    Fin (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1))) ↪ Fin (ancillas a M K + s) :=
  (finCongr (wires_eq a M K s)).toEmbedding

lemma flatW_val (a M K s : ℕ) (i : Fin (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)))) :
    (flatW a M K s i).val = i.val :=
  rfl

/-- The block on the flat register is the element between padded labels. -/
lemma block_flat (a M K s : ℕ) (X : Op (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)))) (y' y : Qubits s) :
    block (embed (flatW a M K s) X) y' y =
      X (padL a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)) y') (padL a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)) y) := by
  have hag : ∀ u v : Qubits (ancillas a M K + s), Agree (flatW a M K s) u v := fun u v j hj =>
    absurd ((finCongr (wires_eq a M K s)).apply_symm_apply j) (hj _)
  have hc : ∀ w : Qubits s, (Fin.append (0 : Qubits (ancillas a M K)) w) ∘ flatW a M K s =
      padL a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)) w := by
    intro w
    have h1 : IsPad (ancillas a M K + 0) (Fin.append (0 : Qubits (ancillas a M K)) w) w :=
      isPad_append (isPad_base w)
    have h2 : IsPad (ancillas a M K + 0) ((Fin.append (0 : Qubits (ancillas a M K)) w) ∘ flatW a M K s) w :=
      ⟨fun i hi => h1.1 _ (by rwa [flatW_val]), fun i hi hi2 => by
        have := h1.2 (flatW a M K s i) (by rwa [flatW_val]) (by rwa [flatW_val])
        simpa [flatW_val] using this⟩
    refine isPad_unique ?_ ?_ h2 (isPad_padL a _ s _ w)
    · simp only [ancillas, N0]; omega
    · simp only [ancillas, N0]; omega
  rw [block_apply, embed_apply, ite_eq_left (hag _ _), hc, hc]

/-! ## The block of `TDS₂` -/

section Block2

variable {a s M K : ℕ} {α t : ℝ} {H : ℝ → Op s}

/-- The scalar computation of (B15), with `α` restored (DSIM-8): `(β/2)·√(x^k/β)²(−i)^k/(α^k M^k) = (−it/M)^k/2`. -/
lemma coef_eq {α t β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {M : ℕ} (hM : (M : ℂ) ≠ 0) (k : ℕ) (R : ℂ)
    (hR : R * R = (((α * t) ^ k / β : ℝ) : ℂ)) (b : ℂ) :
    ((β / 2 : ℝ) : ℂ) * (((-Complex.I) ^ k * R) * R) * (((M : ℂ)⁻¹) ^ k * (((α : ℂ)⁻¹) ^ k * b)) =
      ((2 : ℝ) : ℂ)⁻¹ * ((-Complex.I * ((t / M : ℝ) : ℂ)) ^ k * b) := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  rw [mul_assoc ((-Complex.I) ^ k), hR]
  push_cast
  rw [mul_pow, mul_pow, div_pow]
  simp only [inv_pow]
  field_simp

/-- **The block of `TDS₂` is `Ũ/2`**: (B15) with Lemma 13, (B11), (B14) corrected, and the rotation. -/
theorem block_tds2 (hM : 0 < M) (hα : 0 < α) {x : ℝ} (hxdef : x = α * t) (hx : 0 ≤ x)
    {Ud : Op (Nat.clog 2 M)} (hUu : Ud ∈ unitaryGroup (Qubits (Nat.clog 2 M)) ℂ)
    (hU : act Ud (ket 0) = uState M (Nat.clog 2 M))
    {O : Op (a + (Nat.clog 2 M + s))} (hO : IsHamT M α t H O)
    (hK : K + 1 ≤ 2 ^ Nat.clog 2 (K + 1)) {X' X : Op (Nat.clog 2 (K + 1) + 1)}
    (hX' : act X' (ket 0) = ∑ k ∈ Finset.range (K + 1),
      ((rCoef x K k : ℝ) : ℂ) • ket (bLab (Nat.clog 2 (K + 1)) k))
    (hX : act X (ket 0) = ∑ k ∈ Finset.range (K + 1),
      ((-Complex.I) ^ k * ((rCoef x K k : ℝ) : ℂ)) • ket (bLab (Nat.clog 2 (K + 1)) k))
    {θ : ℝ} (hθ : Real.cos (θ / 2) = betaSum x K / 2) :
    block (embed (flatW a M K s) (QSP.anc (ryMat θ) (tdsOp (Nat.clog 2 (K + 1)) K X' X O Ud))) =
      ((2 : ℝ) : ℂ)⁻¹ • truncatedSeries H t M K := by
  have hd : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
  have hβ : betaSum x K ≠ 0 := by linarith [one_le_betaSum hx K]
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set F : ℕ → Op s := fun m => ((α : ℝ) : ℂ)⁻¹ • H ((m : ℝ) * t / M) with hF
  have hOF : ∀ x : Qubits (Nat.clog 2 M), toNat x < M → ∀ ψ : State s,
      act (block O) (tensor (ket x) ψ) = tensor (ket x) (act (F (toNat x)) ψ) := hO.2
  ext y' y
  rw [block_flat, ket_entry (QSP.anc _ _), ket_padL, ket_padL, QSP.anc, act_reindex_kronecker,
    QUBITIZATION.inner_tensor,
    inner_tds hM hd hUu hU hOF hK hX' hX (ket y') (ket y)]
  have hc : ⟪(ket ![0] : State 1), act (op1 (ryMat θ)) (ket ![0])⟫_ℂ = ((betaSum x K / 2 : ℝ) : ℂ) := by
    rw [act_op1_ket, inner_add_right, inner_smul_right, inner_smul_right, UNCOMPUTE.inner_ket_ket,
      UNCOMPUTE.inner_ket_ket, if_pos rfl, if_neg vec1_zero_ne_one]
    simp [ryMat, hθ]
  rw [hc, Matrix.smul_apply, truncatedSeries, Matrix.sum_apply, Finset.mul_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hchain : chainB F k M = (((α : ℝ) : ℂ)⁻¹) ^ k • discreteB H t M k := by
    rw [hF, chainB_smul]
    rfl
  have hentry : ⟪(ket y' : State s), act (chainB F k M) (ket y)⟫_ℂ =
      (((α : ℝ) : ℂ)⁻¹) ^ k * discreteB H t M k y' y := by
    rw [← ket_entry, hchain, Matrix.smul_apply, smul_eq_mul]
  have hR : ((rCoef x K k : ℝ) : ℂ) * ((rCoef x K k : ℝ) : ℂ) =
      (((α * t) ^ k / betaSum x K : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, rCoef_sq hx, hxdef]
  rw [hentry, Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul,
    ← coef_eq hα.ne' hβ hMc k _ hR]
  ring

end Block2

/-! ## The program of (B16) -/

section Final

variable (a s M K : ℕ)

/-- `REF` of (B16), from elementary gates. -/
lemma realizable_reflP (n m : ℕ) (hn : 0 < n + m) : Realizable (ROAA.reflP n m) := by
  have h : ROAA.reflP n m = Matrix.diagonal fun z : Qubits (n + m) =>
      if (fun i => z (Fin.castAdd m i)) = (0 : Qubits n) then (-1 : ℂ) else 1 := by
    refine AA.op_ext fun z => ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv n m).surjective z
    show act _ (ket (Fin.append u v)) = act _ (ket (Fin.append u v))
    rw [act_diagonal_ket, ROAA.reflP, AA.act_sub, act_smul, _root_.sub_apply, _root_.smul_apply, act_one,
      ContinuousLinearMap.one_apply, act_zeroProj_ket]
    have hl : (fun i => (Fin.append u v : Qubits (n + m)) (Fin.castAdd m i)) = u := by
      funext i
      rw [Fin.append_left]
    rw [hl]
    by_cases hu : u = 0
    · rw [if_pos hu, if_pos hu, two_smul]
      simp
    · rw [if_neg hu, if_neg hu]
      simp
  rw [h]
  refine realizable_diag_pos hn _ fun z => ?_
  split_ifs <;> simp

/-- `−𝟙` of (B16), from elementary gates. -/
lemma realizable_neg_one {n : ℕ} (hn : 0 < n) : Realizable (-1 : Op n) := by
  have h : (-1 : Op n) = Matrix.diagonal fun _ => (-1 : ℂ) := by
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hxy]
  rw [h]
  exact realizable_diag_pos hn _ fun _ => by simp

lemma ancillas_pos : 0 < ancillas a M K + s := by
  rw [ancillas]
  omega

/-- **The program of Theorem 3**, (B16) on the flat register:
`−TDS₂ (REF ⊗ 𝟙) TDS₂† (REF ⊗ 𝟙) TDS₂`. -/
def finalProg (P2 : Prog a (Nat.clog 2 M) s (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)))) :
    Prog a (Nat.clog 2 M) s (ancillas a M K + s) :=
  Circuit.mapWires (flatW a M K s) P2 ++
    Program.ofCircuit (realizable_reflP (ancillas a M K) s (ancillas_pos a s M K)).circ ++
    Circuit.mapWires (flatW a M K s) (dagger P2) ++
    Program.ofCircuit (realizable_reflP (ancillas a M K) s (ancillas_pos a s M K)).circ ++
    Circuit.mapWires (flatW a M K s) P2 ++
    Program.ofCircuit (realizable_neg_one (ancillas_pos a s M K)).circ

variable {a s M K}

lemma eval_finalProg (P2 : Prog a (Nat.clog 2 M) s (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1))))
    (O : Op (a + (Nat.clog 2 M + s))) :
    Program.eval (boxes O) (finalProg a s M K P2) =
      ROAA.ampA (embed (flatW a M K s) (Program.eval (boxes O) P2)) := by
  have hm : ∀ Q : Prog a (Nat.clog 2 M) s (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1))),
      Program.eval (boxes O) (Circuit.mapWires (flatW a M K s) Q : Prog a (Nat.clog 2 M) s (ancillas a M K + s)) =
        embed (flatW a M K s) (Program.eval (boxes O) Q) := fun Q => AE.eval_mapWires _ _ _
  rw [finalProg]
  simp only [AA.Program.eval_append, AA.Program.eval_ofCircuit, hm, Realizable.gop_circ, eval_dagger,
    embed_conjTranspose]
  rw [ROAA.ampA]
  simp only [neg_mul, one_mul, Matrix.mul_assoc]

lemma calls_finalProg {P2 : Prog a (Nat.clog 2 M) s (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)))}
    (h : ∀ c, Program.calls Box.hamT c P2 = if c = .ctrl then K else 0) (i : Box) (c : Call) :
    (finalProg a s M K P2).calls i c = simCalls K i c := by
  cases i
  have hm : ∀ Q : Prog a (Nat.clog 2 M) s (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1))),
      Program.calls Box.hamT c
        (Circuit.mapWires (flatW a M K s) Q : Prog a (Nat.clog 2 M) s (ancillas a M K + s)) =
        Program.calls Box.hamT c Q := fun Q => AE.count_mapWires _ _ _
  rw [finalProg]
  simp only [UNCOMPUTE.calls_append, UNCOMPUTE.calls_ofCircuit, hm, calls_dagger, h]
  cases c <;> simp [simCalls, flipCall] <;> omega

lemma queries_finalProg {P2 : Prog a (Nat.clog 2 M) s (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1)))}
    (h : Program.queries P2 = K) : (finalProg a s M K P2).queries = 3 * K := by
  have hm : ∀ Q : Prog a (Nat.clog 2 M) s (1 + N0 a (Nat.clog 2 M) s (Nat.clog 2 (K + 1))),
      Program.queries
        (Circuit.mapWires (flatW a M K s) Q : Prog a (Nat.clog 2 M) s (ancillas a M K + s)) =
        Program.queries Q := fun Q => AE.count_mapWires _ _ _
  rw [finalProg]
  simp only [UNCOMPUTE.queries_append, UNCOMPUTE.queries_ofCircuit, hm, queries_dagger, h]
  omega

end Final

/-! ## Success -/

/-- `‖W − V‖ ≤ ε` and `V` unitary give the outcome's probability. -/
lemma simulates_of_norm {n s : ℕ} {P : Op (n + s)} {V : Op s} {ε : ℝ}
    (hP : P ∈ unitaryGroup (Qubits (n + s)) ℂ) (hV : V ∈ unitaryGroup (Qubits s) ℂ)
    (h : ‖block P - V‖ ≤ ε) : Simulates P V ε := by
  refine ⟨hP, h, fun ψ hψ => ?_⟩
  have hm := QUBSIM.measProj_block P ψ
  refine ⟨hm, ?_⟩
  rw [prob, hm, norm_tensor, norm_ket, one_mul]
  have h1 : ‖act V ψ‖ = 1 := by rw [AA.norm_act_unitary hV, hψ]
  have h2 : ‖act (block P - V) ψ‖ ≤ ε := by
    refine (ROAA.norm_act_le _ _).trans ?_
    rw [hψ, mul_one]
    exact h
  have h3 : ‖act V ψ‖ ≤ ‖act (block P) ψ‖ + ‖act (block P - V) ψ‖ := by
    have e : act V ψ = act (block P) ψ - act (block P - V) ψ := by
      rw [AA.act_sub, _root_.sub_apply]
      abel
    rw [e]
    exact norm_sub_le _ _
  have h4 := norm_nonneg (act (block P) ψ)
  have hb : 1 - ε ≤ ‖act (block P) ψ‖ := by linarith
  by_cases hc : 0 ≤ 1 - ε
  · have := pow_le_pow_left₀ hc hb 2
    nlinarith [sq_nonneg ε]
  · have := sq_nonneg ‖act (block P) ψ‖
    linarith

/-! ## Theorem 3 -/

/-- `δ` is positive, inside Lemma 5's range, and `3δ ≤ ε`. -/
lemma stepError_facts {ε : ℝ} (hε : 0 < ε) :
    0 < stepError ε ∧ stepError ε ≤ (2 : ℝ) ^ (1 - Real.exp 1) ∧ 3 * stepError ε ≤ ε := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 - Real.exp 1) := by positivity
  refine ⟨lt_min (by positivity) h2, min_le_right _ _, ?_⟩
  have := min_le_left (ε / 3) ((2 : ℝ) ^ (1 - Real.exp 1))
  rw [stepError]
  linarith

/-- **LW18 Theorem 3, from the corrected Lemma 5.** The program is chosen from `a, s, M, α, t, ε`. Lemma 5 is
used only after the program, for the error of the truncated sum. -/
theorem theorem3_of_lemma5 (h5 : ∀ s, DYSONTRUNC.Lemma5Corrected (Qubits s)) : Theorem3 := by
  intro a s M α t ε hM hα ht ht2 hε
  have hx0 : 0 ≤ α * t := mul_nonneg hα.le ht
  have hx2 : α * t ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left ht2 hα.le
    have e : α * (1 / (2 * α)) = 1 / 2 := by
      field_simp
    rwa [e] at this
  have hK : order ε + 1 ≤ 2 ^ Nat.clog 2 (order ε + 1) := Nat.le_pow_clog (by norm_num) _
  obtain ⟨Ud, hUd, hUk⟩ := exists_prep (Nat.clog 2 M) (uState M (Nat.clog 2 M)) (uState_nonneg M)
    (norm_uState hM (Nat.le_pow_clog (by norm_num) M))
  obtain ⟨X', X, hRX', hRX, hX', hX⟩ := exists_coef hx0 hK
  set θ : ℝ := 2 * Real.arccos (betaSum (α * t) (order ε) / 2) with hθ
  have hb1 := one_le_betaSum hx0 (order ε)
  have hb2 := betaSum_le_two hx0 hx2 (order ε)
  have hcos : Real.cos (θ / 2) = betaSum (α * t) (order ε) / 2 := by
    rw [hθ, mul_div_cancel_left₀ _ two_ne_zero]
    exact Real.cos_arccos (by linarith) (by linarith)
  set P2 := prog2 a s (Nat.clog 2 (order ε + 1)) (order ε) hUd hRX' hRX θ with hP2
  refine ⟨finalProg a s M (order ε) P2, calls_finalProg (calls_prog2 hUd hRX' hRX θ _),
    queries_finalProg (queries_prog2 hUd hRX' hRX θ _), ?_⟩
  intro H O hH hReg hmax hMB hO U hEv
  obtain ⟨hδ0, hδ1, hδ3⟩ := stepError_facts hε
  have hUt := evolution_mem_unitaryGroup ht hH hEv
  have hln : maxNorm H t * t ≤ Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hmax ht
    have h2 := Real.log_two_gt_d9
    norm_num at h2
    linarith
  have hE : ‖truncatedSeries H t M (order ε) - U t‖ ≤ stepError ε := by
    rw [norm_sub_rev]
    exact h5 s H t (stepError ε) (order ε) M ht hReg hδ0 hδ1 hln rfl hMB U hEv
  have hPu : Program.eval (boxes O) P2 ∈ unitaryGroup (Qubits _) ℂ := eval_mem_unitaryGroup hO.1 P2
  have hPe : Program.eval (boxes O) P2 = QSP.anc (ryMat θ)
      (tdsOp (Nat.clog 2 (order ε + 1)) (order ε) X' X O Ud) := eval_prog2 hUd hRX' hRX θ O (order ε)
  have hbl : block (embed (flatW a M (order ε) s) (Program.eval (boxes O) P2)) =
      ((2 : ℝ) : ℂ)⁻¹ • truncatedSeries H t M (order ε) := by
    rw [hPe]
    exact block_tds2 hM hα rfl hx0 hUd.mem_unitaryGroup hUk hO hK hX' hX hcos
  have hsetup : ROAA.Setup (embed (flatW a M (order ε) s) (Program.eval (boxes O) P2))
      (truncatedSeries H t M (order ε)) 2 :=
    ⟨embed_mem_unitaryGroup _ hPu, by norm_num, hbl⟩
  have hfin := ROAA.lemma14 _ _ _ _ _ _ hsetup hUt hE
  rw [← eval_finalProg] at hfin
  exact simulates_of_norm (eval_mem_unitaryGroup hO.1 _) hUt (hfin.trans hδ3)

/-! ## Definition 2 -/

/-- **Definition 2, its implied identity**, for `M = 2^d`. -/
theorem oracleForm : OracleForm := by
  intro a d s M α t H O hMd hα
  have hlt : ∀ x : Qubits d, toNat x < M := fun x => hMd ▸ toNat_lt x
  have hsel : ∀ (x : Qubits d) (ψ : State s),
      act (LCUEXACT.select d fun m : Fin M => H ((m : ℕ) * t / M)) (tensor (ket x) ψ) =
        tensor (ket x) (act (H ((toNat x : ℝ) * t / M)) ψ) := by
    intro x ψ
    rw [← UNCOMPUTE.sum_smul_ket ψ, UNCOMPUTE.tensor_sum_right, map_sum, map_sum, UNCOMPUTE.tensor_sum_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [tensor_smul_right, map_smul, map_smul, tensor_smul_right]
    congr 1
    ext z
    obtain ⟨⟨x', y'⟩, rfl⟩ := (Fin.appendEquiv d s).surjective z
    show act _ (tensor (ket x) (ket y)) (Fin.append x' y') = tensor (ket x) (act _ (ket y)) (Fin.append x' y')
    rw [tensor_ket, act_ket]
    show LCUEXACT.select d _ (Fin.append x' y') (Fin.append x y) = _
    rw [LCUEXACT.select_apply, tensor_apply, act_ket]
    have e1 : (fun i => (Fin.append x' y' : Qubits (d + s)) (Fin.castAdd s i)) = x' := by
      funext i; rw [Fin.append_left]
    have e2 : (fun j => (Fin.append x' y' : Qubits (d + s)) (Fin.natAdd d j)) = y' := by
      funext j; rw [Fin.append_right]
    rw [e1, e2, ket_apply]
    by_cases hx : x' = x
    · subst hx
      simp [LCUEXACT.selOp, hlt x']
    · simp [hx]
  have hα' : ((α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  constructor
  · rintro ⟨hU, h⟩
    refine ⟨hU, hα, le_rfl, ?_⟩
    have : LCUEXACT.select d (fun m : Fin M => H ((m : ℕ) * t / M)) - ((α : ℝ) : ℂ) • block O = 0 := by
      rw [sub_eq_zero]
      refine AA.op_ext fun z => ?_
      obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv d s).surjective z
      show act _ (ket (Fin.append x y)) = act _ (ket (Fin.append x y))
      rw [← tensor_ket, hsel, act_smul, _root_.smul_apply, h x (hlt x), act_smul, _root_.smul_apply,
        tensor_smul_right, smul_smul, mul_inv_cancel₀ hα', one_smul]
    rw [this, norm_zero]
  · rintro ⟨hU, -, -, h⟩
    have h0 : LCUEXACT.select d (fun m : Fin M => H ((m : ℕ) * t / M)) = ((α : ℝ) : ℂ) • block O :=
      sub_eq_zero.1 (norm_le_zero_iff.1 h)
    refine ⟨hU, fun x _ ψ => ?_⟩
    have h1 := hsel x ψ
    rw [h0, act_smul, _root_.smul_apply] at h1
    have h2 : act (block O) (tensor (ket x) ψ) =
        ((α : ℝ) : ℂ)⁻¹ • tensor (ket x) (act (H ((toNat x : ℝ) * t / M)) ψ) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hα', one_smul]
    rw [h2, act_smul, _root_.smul_apply, tensor_smul_right]

end

end QCertBench.DYSONSIM
