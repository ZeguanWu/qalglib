import QCertBench.LCUNONUNIT.Programs

/-!
# LCUNONUNIT: the state every attempt leaves (CKS Eq. (11), "exactly prepares")

* `attempt_decomp` (a local derivation from item `AA`'s round, BHMT Eq. (1)): with `ψ = 𝒜|0⟩`, `G` its good part and
  `B = ψ − G`, every attempt `Q^j𝒜|0⟩` is `c G + d B` with real `c`, `d`: `S_χ` sends `cG + dB` to `−cG + dB`, and
  `𝒜S₀𝒜⁻¹ = I − 2|ψ⟩⟨ψ|` adds a multiple of `ψ = G + B` with the real coefficient `−c‖G‖² + d‖B‖²`.
* `act_progA_ket0`, `good_part`: `𝒜|0⟩ = W|0^{m+t}⟩|b⟩`, whose flag-zero part is `|0^{m+t}⟩ ⊗ α⁻¹M|b⟩` (`Eq10`).
* `goodProb_flags`: item `AA`'s `goodProb` for the flags is the flag measurement's probability (the flag law).
* `goodProb_A`: Eq. (11)'s `(‖M|b⟩‖/α)²`. `exact_attempt`: an attempt whose flag outcome `0` has positive probability
  leaves `±|0^{m+t}⟩ ⊗ M|b⟩/‖M|b⟩‖`.
-/

namespace QCertBench.LCUNONUNIT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.LCUEXACT Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## Every attempt in the plane of the good and the bad part of `𝒜|0⟩` -/

section Generic

variable {n : ℕ}

/-- **Every attempt is `c G + d B` with real `c`, `d`**, for `G` the good part of `𝒜|0⟩` and
`B = 𝒜|0⟩ − G`. -/
theorem attempt_decomp {A : Op n} (hA : A ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (j : ℕ) :
    ∃ c d : ℝ, AAUNK.attemptState A χ j =
      (c : ℂ) • (AA.goodSub χ).starProjection (act A (ket 0)) +
        (d : ℂ) • (act A (ket 0) - (AA.goodSub χ).starProjection (act A (ket 0))) := by
  set K := AA.goodSub χ
  set ψ := act A (ket 0)
  set G := K.starProjection ψ
  set B := ψ - G
  have hG : G ∈ K := K.starProjection_apply_mem ψ
  have hB : B ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have hPG : K.starProjection G = G := Submodule.starProjection_eq_self_iff.2 hG
  have hPB : K.starProjection B = 0 := (Submodule.starProjection_apply_eq_zero_iff K).2 hB
  have hψ : ψ = G + B := (add_sub_cancel G ψ).symm
  have hiG : ⟪ψ, G⟫_ℂ = ((‖G‖ ^ 2 : ℝ) : ℂ) := by
    rw [hψ, inner_add_left, Submodule.inner_left_of_mem_orthogonal hG hB, add_zero,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hiB : ⟪ψ, B⟫_ℂ = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    rw [hψ, inner_add_left, Submodule.inner_right_of_mem_orthogonal hG hB, zero_add,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  induction j with
  | zero =>
    refine ⟨1, 1, ?_⟩
    rw [AAUNK.attemptState_zero hA, Complex.ofReal_one, one_smul, one_smul]
    exact hψ
  | succ j ih =>
    obtain ⟨c, d, h⟩ := ih
    set r : ℝ := -c * ‖G‖ ^ 2 + d * ‖B‖ ^ 2
    refine ⟨c + 2 * r, -d + 2 * r, ?_⟩
    have hstep : AAUNK.attemptState A χ (j + 1) = ROT2.iter K ψ (AAUNK.attemptState A χ j) := by
      rw [AAUNK.attemptState, AAUNK.attemptState, AA.Program.run_eq, AA.Program.run_eq,
        AA.eval_aaProgram, AA.eval_aaProgram, pow_succ', mul_assoc, AA.act_mul_apply,
        AA.act_iterProg hA]
    have hR : ROT2.reflSub K ((c : ℂ) • G + (d : ℂ) • B) = (-(c : ℂ)) • G + (d : ℂ) • B := by
      rw [ROT2.reflSub, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
        map_add, map_smul, map_smul, hPG, hPB, smul_zero, add_zero]
      module
    have hin : ⟪ψ, (-(c : ℂ)) • G + (d : ℂ) • B⟫_ℂ = (r : ℂ) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hiG, hiB]
      push_cast [r]
      ring
    rw [hstep, h, ROT2.iter, _root_.neg_apply, mul_apply_eq_comp, hR,
      ROT2.reflState, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hin]
    rw [hψ]
    push_cast
    module

end Generic

/-! ## `𝒜|0⟩` and its good part -/

variable {K m t s : ℕ}

lemma append_zero_zero {a b : ℕ} : Fin.append (0 : Qubits a) (0 : Qubits b) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma ket_zero_split :
    (ket 0 : State (m + (t + s))) =
      tensor (ket (0 : Qubits m)) (tensor (ket (0 : Qubits t)) (ket (0 : Qubits s))) := by
  rw [tensor_ket, tensor_ket, append_zero_zero, append_zero_zero]

lemma act_embed_natAdd_tensor {a k : ℕ} (X : Op k) (u : State a) (v : State k) :
    act (embed (Fin.natAddEmb a) X) (tensor u v) = tensor u (act X v) := by
  rw [embed_natAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

lemma act_embed_sys (PB : Op s) (u : State m) (v : State t) (w : State s) :
    act (embed (sysWires m t s) PB) (tensor u (tensor v w)) = tensor u (tensor v (act PB w)) := by
  rw [sysWires, ← embed_embed, act_embed_natAdd_tensor, act_embed_natAdd_tensor]

/-- `𝒜|0⟩ = W|0^{m+t}⟩ ⊗ P_B|0^s⟩`. -/
theorem act_progA_ket0 (PB : Op s) (U : Op (m + (t + s))) (V : Op m) :
    act ((progA m t s).eval (oracles PB U V)) (ket 0) =
      act (lcuOp V U) (tensor (ket 0) (tensor (ket 0) (act PB (ket 0)))) := by
  rw [eval_progA, AA.act_mul_apply, ket_zero_split, act_embed_sys]
  rfl

/-- The flag measurement with outcome `0` is the projection onto the good subspace. -/
lemma measProj_flag_eq :
    measProj (flagWires m t s) (0 : Qubits (m + t)) =
      (AA.goodSub (flagsZero m t s)).starProjection := by
  rw [AA.starProjection_goodSub, goodMat_flagsZero, measProj_eq]

/-- Item `AA`'s `goodProb` for the flags is the probability of the flag outcome `0`. -/
theorem goodProb_flags (φ : State (m + (t + s))) :
    AA.goodProb (flagsZero m t s) φ = ‖measProj (flagWires m t s) (0 : Qubits (m + t)) φ‖ ^ 2 := by
  have h := flagLaw_proof m t s φ 0
  rw [prob] at h
  rw [h, AA.goodProb]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
  unfold flagsZero
  split_ifs with hx <;> simp [hx]

/-- The flag-zero part of `𝒜|0⟩` is `|0^{m+t}⟩ ⊗ α⁻¹M|b⟩` (Eqs. (10)–(11)). -/
theorem good_part {α : Fin K → ℝ} {T : Fin K → Op s} {Us : Fin K → Op (t + s)} {PB : Op s}
    {U : Op (m + (t + s))} {V : Op m} (hK : K ≤ 2 ^ m) (hα : ∀ i, 0 < α i)
    (hB : ∀ i, IsBlockOf (Us i) (T i)) (hVk : act V (ket 0) = prepState m α)
    (hUs : IsSelectOn U Us) :
    measProj (flagWires m t s) (0 : Qubits (m + t))
        (act ((progA m t s).eval (oracles PB U V)) (ket 0)) =
      tensor (ket 0) (tensor (ket 0)
        (((normOne α : ℂ))⁻¹ • act (lcu α T) (act PB (ket 0)))) := by
  rw [act_progA_ket0, measProj_flag_lcuOp hK hα hB hVk hUs]

/-- `‖|0⟩ ⊗ |0⟩ ⊗ x‖ = ‖x‖`. -/
lemma norm_tensor_zero (x : State s) :
    ‖tensor (ket (0 : Qubits m)) (tensor (ket (0 : Qubits t)) x)‖ = ‖x‖ := by
  rw [norm_tensor, norm_tensor, norm_ket, norm_ket, one_mul, one_mul]

lemma normOne_pos_of {α : Fin K → ℝ} {T : Fin K → Op s} {b : State s} (hα : ∀ i, 0 < α i)
    (hMb : act (lcu α T) b ≠ 0) : 0 < normOne α := by
  refine normOne_pos fun h0 => hMb ?_
  rw [lcu]
  have hK : K = 0 := by
    by_contra hK
    exact (hα ⟨0, Nat.pos_of_ne_zero hK⟩).ne' (congrFun h0 _)
  subst hK
  simp [act_zero]

/-- **Eq. (11)**: the initial success probability is `(‖M|b⟩‖/α)²`. -/
theorem goodProb_A {α : Fin K → ℝ} {T : Fin K → Op s} {Us : Fin K → Op (t + s)} {PB : Op s}
    {U : Op (m + (t + s))} {V : Op m} (hK : K ≤ 2 ^ m) (hα : ∀ i, 0 < α i)
    (hB : ∀ i, IsBlockOf (Us i) (T i)) (hVk : act V (ket 0) = prepState m α)
    (hUs : IsSelectOn U Us) :
    AA.goodProb (flagsZero m t s) (act ((progA m t s).eval (oracles PB U V)) (ket 0)) =
      (‖act (lcu α T) (act PB (ket 0))‖ / normOne α) ^ 2 := by
  rw [goodProb_flags, good_part hK hα hB hVk hUs, norm_tensor_zero, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (normOne_nonneg α), inv_mul_eq_div]

/-- **"Exactly prepares"**: an attempt whose flag outcome `0` has positive probability leaves
`±|0^{m+t}⟩ ⊗ M|b⟩/‖M|b⟩‖`. -/
theorem exact_attempt {α : Fin K → ℝ} {T : Fin K → Op s} {Us : Fin K → Op (t + s)} {PB : Op s}
    {U : Op (m + (t + s))} {V : Op m} (hK : K ≤ 2 ^ m) (hα : ∀ i, 0 < α i)
    (hB : ∀ i, IsBlockOf (Us i) (T i)) (hPB : PB ∈ unitaryGroup (Qubits s) ℂ)
    (hU : U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ) (hV : V ∈ unitaryGroup (Qubits m) ℂ)
    (hVk : act V (ket 0) = prepState m α) (hUs : IsSelectOn U Us)
    (hMb : act (lcu α T) (act PB (ket 0)) ≠ 0) (j : ℕ)
    (hj : 0 < AA.goodProb (flagsZero m t s)
      (AAUNK.attemptState ((progA m t s).eval (oracles PB U V)) (flagsZero m t s) j)) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      post (measProj (flagWires m t s))
          (AAUNK.attemptState ((progA m t s).eval (oracles PB U V)) (flagsZero m t s) j)
          (0 : Qubits (m + t)) =
        σ • tensor (ket 0) (tensor (ket 0)
          (((‖act (lcu α T) (act PB (ket 0))‖ : ℂ))⁻¹ • act (lcu α T) (act PB (ket 0)))) := by
  set A := (progA m t s).eval (oracles PB U V)
  set χ := flagsZero m t s
  set Mb := act (lcu α T) (act PB (ket 0))
  set X : State (m + (t + s)) := tensor (ket (0 : Qubits m)) (tensor (ket (0 : Qubits t)) Mb)
  set a := normOne α
  have ha : 0 < a := normOne_pos_of hα hMb
  have hMbn : 0 < ‖Mb‖ := norm_pos_iff.2 hMb
  have hX : ‖X‖ = ‖Mb‖ := norm_tensor_zero Mb
  have hA := progA_mem hPB hU hV
  obtain ⟨c, d, h⟩ := attempt_decomp hA χ j
  have hP := measProj_flag_eq (m := m) (t := t) (s := s)
  have hGood : (AA.goodSub χ).starProjection (act A (ket 0)) = ((a : ℂ))⁻¹ • X := by
    rw [← hP, good_part hK hα hB hVk hUs, tensor_smul_right, tensor_smul_right]
  have hPj : measProj (flagWires m t s) (0 : Qubits (m + t)) (AAUNK.attemptState A χ j) =
      ((c : ℂ) * ((a : ℂ))⁻¹) • X := by
    rw [h, hP, map_add, map_smul, map_smul, map_sub, Submodule.starProjection_eq_self_iff.2
      ((AA.goodSub χ).starProjection_apply_mem _), sub_self, smul_zero, add_zero, hGood, smul_smul]
  have hc : c ≠ 0 := by
    intro hc0
    rw [goodProb_flags, hPj, hc0, Complex.ofReal_zero, zero_mul, zero_smul, norm_zero] at hj
    norm_num at hj
  have hnorm : ‖((c : ℂ) * ((a : ℂ))⁻¹) • X‖ = |c| * a⁻¹ * ‖Mb‖ := by
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha, hX]
  have htarget : tensor (ket (0 : Qubits m)) (tensor (ket (0 : Qubits t)) (((‖Mb‖ : ℂ))⁻¹ • Mb)) =
      ((‖Mb‖ : ℂ))⁻¹ • X := by
    rw [tensor_smul_right, tensor_smul_right]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hM' : ((‖Mb‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hMbn.ne'
  rw [post, hPj, hnorm, htarget, smul_smul]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [smul_smul]
    congr 1
    rw [abs_of_neg hneg]
    push_cast
    field_simp
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [smul_smul]
    congr 1
    rw [abs_of_pos hpos]
    push_cast
    field_simp

end

end QCertBench.LCUNONUNIT
