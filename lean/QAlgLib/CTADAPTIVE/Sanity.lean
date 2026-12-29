import QAlgLib.CTADAPTIVE.Basic
import QAlgLib.DIAMOND.Channel
import QAlgLib.PAULI.Strings

/-!
# CTADAPTIVE: sanity checks

1. **Circuits without measurements** (`ofProgram`), for every `n` and `a`. They end with probability
   one, their channel is the source's first example `𝒜(ρ) = U(ρ ⊗ |0^a⟩⟨0^a|)U†` (p. 20), and
   `𝒯⁰ = 𝒯 = 𝒯_max` is the T-count of the program (p. 21). An exact implementation with clean ancillas
   in item `CTMODEL`'s sense meets (55) and (58) with error `0`. So the hypotheses of Claim 4.5, Fact
   4.10 and Claim 4.11 hold together for every `n`, every `a` and every `0 ≤ ε < 1/6`.
2. **An unbounded circuit** (`repeatCircuit`): repeat until success. It has infinitely many branches
   and no bound on its measurements, `𝒯_max = ∞`, and yet it ends with probability one and
   `𝒯⁰ = 2`. It meets the hypotheses of Claim 4.5, with `t = 4`. A model with boundedly many
   measurements would not contain it (footnote 27).
3. **`Halts` is a condition**: a circuit that measures forever has no branch at all.
4. **The other definitions**: the Hermitian Pauli operators are the Hermitian ones among `i^b P'`
   (p. 23), `|T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`, and `|ι⟩` is item `DENSITY`'s maximally entangled state.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.DENSITY QAlgLib.TRACEDIST
open scoped ENNReal ComplexOrder

noncomputable section

variable {n a N : ℕ}

/-! ## 1. Circuits without measurements -/

/-- A Clifford+T program on `n + a` wires, as an adaptive circuit without measurements. -/
def ofProgram (C : Program (n + a)) : AdaptiveCircuit n a where
  gates _ := C
  next _ := none

section

variable (C : Program (n + a))

lemma branch_ofProgram_nil : (ofProgram C).branch [] = some (C.map .gate) :=
  AdaptiveCircuit.branch_nil_of_none _ rfl

lemma branch_ofProgram_of_ne {r : List (Fin 2)} (hr : r ≠ []) : (ofProgram C).branch r = none := by
  cases r with
  | nil => exact absurd rfl hr
  | cons b r => exact AdaptiveCircuit.branch_cons_of_none _ rfl b r

lemma kraus_ofProgram_nil : (ofProgram C).kraus [] = progOp C := by
  rw [AdaptiveCircuit.kraus_of_branch _ (branch_ofProgram_nil C), stepsOp_gates]

lemma branchT_ofProgram_nil : (ofProgram C).branchT [] = tCount C := by
  rw [AdaptiveCircuit.branchT_of_branch _ (branch_ofProgram_nil C), stepsT_gates]

lemma prob_ofProgram_nil {ρ : Op n} (hρ : IsDensity ρ) : (ofProgram C).prob [] ρ = 1 := by
  rw [AdaptiveCircuit.prob, kraus_ofProgram_nil, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 (progOp_mem_unitaryGroup C), Matrix.one_mul, trace_kron, hρ.2,
    (isDensity_proj _).2, mul_one, Complex.one_re]

/-- A circuit without measurements ends with probability one. -/
theorem halts_ofProgram : (ofProgram C).Halts := fun ρ hρ => by
  have h := hasSum_single (f := fun r => (ofProgram C).prob r ρ) [] fun r hr =>
    AdaptiveCircuit.prob_of_none _ (branch_ofProgram_of_ne C hr) ρ
  rwa [prob_ofProgram_nil C hρ] at h

/-- The source's first example (p. 20): `𝒜(ρ) = U (ρ ⊗ |0^a⟩⟨0^a|) U†`. -/
theorem map_ofProgram (M : Op n) :
    (ofProgram C).map M = progOp C * kron M (proj (0 : Qubits a)) * (progOp C)ᴴ := by
  have h : ∀ u v : Qubits n, ∑' r, (ofProgram C).kraus r *
      kron (Matrix.single u v 1) (proj (0 : Qubits a)) * ((ofProgram C).kraus r)ᴴ =
        (ofProgram C).red [] * Matrix.single u v (1 : ℂ) * ((ofProgram C).red [])ᴴ := fun u v => by
    rw [tsum_eq_single [] fun r hr => by
      rw [AdaptiveCircuit.kraus_of_none _ (branch_ofProgram_of_ne C hr), Matrix.zero_mul,
        Matrix.zero_mul], AdaptiveCircuit.kraus_conj]
  rw [← kraus_ofProgram_nil C, AdaptiveCircuit.kraus_conj, conj_eq_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [h]

lemma expT_ofProgram {ρ : Op n} (hρ : IsDensity ρ) : (ofProgram C).expT ρ = tCount C := by
  rw [AdaptiveCircuit.expT, tsum_eq_single [] fun r hr => by
    rw [AdaptiveCircuit.prob_of_none _ (branch_ofProgram_of_ne C hr), ENNReal.ofReal_zero, zero_mul],
    prob_ofProgram_nil C hρ, branchT_ofProgram_nil, ENNReal.ofReal_one, one_mul]

/-- "If the circuit is unitary and has no measurements, then all three of these measures equal the
T-count of the unitary" (p. 21). -/
theorem tcounts_ofProgram : (ofProgram C).T0 = tCount C ∧ (ofProgram C).Tworst = tCount C ∧
    (ofProgram C).Tmax = tCount C := by
  refine ⟨expT_ofProgram C (isDensity_proj _), le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact iSup₂_le fun ρ hρ => (expT_ofProgram C hρ).le
  · exact (expT_ofProgram C (isDensity_proj 0)).ge.trans
      (le_iSup₂ (f := fun (ρ : Op n) (_ : IsDensity ρ) => (ofProgram C).expT ρ) _
        (isDensity_proj 0))
  · refine iSup_le fun r => ?_
    by_cases hr : r = []
    · rw [hr, branchT_ofProgram_nil]
    · rw [AdaptiveCircuit.branchT_of_none _ (branch_ofProgram_of_ne C hr), Nat.cast_zero]
      exact zero_le
  · rw [← branchT_ofProgram_nil C]
    exact le_iSup (fun r => ((ofProgram C).branchT r : ℝ≥0∞)) []

open scoped Matrix.Norms.L2Operator in
/-- The channel of an exact implementation of `U` with clean ancillas is `𝒰` of (57). -/
theorem map_ofProgram_of_exact {U : Op n} (h : ExactImpl C U) :
    (ofProgram C).map = unitaryMap U a := by
  have h0 := (exactIsZeroError_claim n a C U).1 h
  rw [implementsWithin_iff_norm, norm_le_zero_iff, sub_eq_zero] at h0
  refine LinearMap.ext fun M => ?_
  rw [map_ofProgram, ← kraus_ofProgram_nil C, AdaptiveCircuit.kraus_conj, AdaptiveCircuit.red,
    kraus_ofProgram_nil, h0]
  change _ = kron (U * M * Uᴴ) (proj 0)
  rw [kron_proj_zero, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The hypotheses of Fact 4.10 and Claim 4.11 hold together**: an exact implementation of a
unitary `U` in item `CTMODEL`'s sense, with any number `a` of clean ancillas, gives an adaptive
circuit that implements `U` to within every error `ε ≥ 0`; here `t` is twice its T-count. -/
theorem hypotheses_4_11 {U : Op n} (h : ExactImpl C U) {ε : ℝ} (hε : 0 ≤ ε) :
    (ofProgram C).Halts ∧ (ofProgram C).Implements U ε ∧
      IsFloor (2 * tCount C) (2 * (ofProgram C).Tworst) := by
  refine ⟨halts_ofProgram C, ?_, ?_⟩
  · rw [AdaptiveCircuit.Implements, map_ofProgram_of_exact C h, sub_self, DIAMOND.diamondNorm_zero]
    exact hε
  · rw [IsFloor, (tcounts_ofProgram C).2.1]
    push_cast
    exact ⟨le_rfl, ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.natCast_ne_top _)) one_ne_zero⟩

/-- **The hypotheses of Claim 4.5 hold together**: the same circuit prepares `U|0^n⟩`. -/
theorem hypotheses_4_5 {U : Op n} (h : ExactImpl C U) {ε : ℝ} (hε : 0 ≤ ε) :
    (ofProgram C).Halts ∧ (ofProgram C).Prepares (act U (ket 0)) ε ∧
      IsFloor (2 * tCount C) (2 * (ofProgram C).T0) := by
  refine ⟨halts_ofProgram C, ?_, ?_⟩
  · rw [AdaptiveCircuit.Prepares, map_ofProgram_of_exact C h, ketbra_act, ketbra_ket]
    change traceDist (kron (U * proj 0 * Uᴴ) (proj 0)) _ ≤ ε
    rw [traceDist, sub_self, DIAMOND.traceNorm_zero, zero_div]
    exact hε
  · rw [(tcounts_ofProgram C).1, ← (tcounts_ofProgram C).2.1]
    exact (hypotheses_4_11 C h hε).2.2

end

/-- The identity on any number of qubits, with any number of ancillas: an instance for every `n` and
`a`. -/
theorem exactImpl_nil (n a : ℕ) : ExactImpl ([] : Program (n + a)) (1 : Op n) := fun ψ => by
  change act (1 : Op (n + a)) _ = _
  rw [act_one, act_one]
  rfl

/-! ## 2. A circuit with no bound on its measurements -/

/-- **Repeat until success** on one ancilla: run `T` and `H`, measure; stop at outcome `0`, start
again at outcome `1`. -/
def repeatCircuit : AdaptiveCircuit 0 1 where
  gates r := if (0 : Fin 2) ∈ r then [] else ct1 .T 0 ++ ct1 .H 0
  next r := if (0 : Fin 2) ∈ r then none else some 0

/-- The outcomes of the run that succeeds in round `k + 1`: `k` times `1`, then `0`. -/
def success (k : ℕ) : List (Fin 2) :=
  List.replicate k 1 ++ [0]

lemma success_injective : Function.Injective success := fun k l h => by
  have h' := congrArg List.length h
  simpa [success] using h'

lemma repeat_next : repeatCircuit.next [] = some 0 := by
  simp [repeatCircuit]

lemma repeat_gates : repeatCircuit.gates [] = ct1 .T 0 ++ ct1 .H 0 := by
  simp [repeatCircuit]

lemma repeat_after_one : repeatCircuit.after 1 = repeatCircuit := by
  simp [AdaptiveCircuit.after, repeatCircuit]

lemma repeat_after_zero : repeatCircuit.after 0 = ofProgram [] := by
  simp [AdaptiveCircuit.after, repeatCircuit, ofProgram]

lemma repeat_branch_eq_none : ∀ r : List (Fin 2), r ∉ Set.range success →
    repeatCircuit.branch r = none
  | [], _ => repeatCircuit.branch_nil_of_some repeat_next
  | b :: r, h => by
    rw [repeatCircuit.branch_cons_of_some repeat_next]
    rcases fin2_cases b with rfl | rfl
    · have hr : r ≠ [] := fun h' => h ⟨0, by rw [h']; rfl⟩
      rw [repeat_after_zero, branch_ofProgram_of_ne _ hr, Option.map_none]
    · have hr : r ∉ Set.range success := fun ⟨k, hk⟩ => h ⟨k + 1, by rw [← hk]; rfl⟩
      rw [repeat_after_one, repeat_branch_eq_none r hr, Option.map_none]

lemma repeat_branch_success : ∀ k : ℕ, repeatCircuit.branch (success k) ≠ none
  | 0 => by
    rw [show success 0 = [0] from rfl, repeatCircuit.branch_cons_of_some repeat_next,
      repeat_after_zero, branch_ofProgram_nil]
    exact Option.some_ne_none _
  | k + 1 => by
    rw [show success (k + 1) = 1 :: success k from rfl,
      repeatCircuit.branch_cons_of_some repeat_next, repeat_after_one]
    exact fun h => repeat_branch_success k (Option.map_eq_none_iff.1 h)

/-- The run that succeeds in round `k + 1` uses `k + 1` T gates. -/
lemma repeat_branchT : ∀ k : ℕ, repeatCircuit.branchT (success k) = k + 1
  | 0 => by
    rw [show success 0 = [0] from rfl, repeatCircuit.branchT_cons repeat_next, repeat_after_zero,
      branchT_ofProgram_nil, repeat_gates]
    · rfl
    · rw [repeat_after_zero, branch_ofProgram_nil]
      exact Option.some_ne_none _
  | k + 1 => by
    rw [show success (k + 1) = 1 :: success k from rfl, repeatCircuit.branchT_cons repeat_next,
      repeat_after_one, repeat_branchT k, repeat_gates, Nat.add_comm]
    · rfl
    · rw [repeat_after_one]
      exact repeat_branch_success k

/-- One round, on a basis state: outcome `c` has amplitude of modulus `1/√2` and leaves `|c⟩`. -/
lemma repeat_round (c : Fin 2) (x : Qubits (0 + 1)) : ∃ z : ℂ, ‖z‖ ^ 2 = 1 / 2 ∧
    act (embed (AA.wire (0 : Fin (0 + 1))) (proj ![c]) * progOp (repeatCircuit.gates [])) (ket x) =
      z • ket fun _ => c := by
  have hw : AA.wire (0 : Fin (0 + 1)) = Function.Embedding.refl (Fin 1) := by
    ext i
    simp [AA.wire]
  have hop : progOp (repeatCircuit.gates []) = op1 (hadamardMat * phaseMat (Real.pi / 4)) := by
    rw [repeat_gates, op1_mul]
    change (1 : Op 1) * embed (AA.wire 0) (op1 hadamardMat) *
      embed (AA.wire 0) (op1 (phaseMat (Real.pi / 4))) = _
    rw [hw, embed_refl, embed_refl, Matrix.one_mul]
  have hM : (hadamardMat * phaseMat (Real.pi / 4)) c (x 0) =
      hadamardMat c (x 0) * phaseMat (Real.pi / 4) (x 0) (x 0) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases (x 0) with h | h <;> rw [h] <;> simp [phaseMat]
  refine ⟨hadamardMat c (x 0) * phaseMat (Real.pi / 4) (x 0) (x 0), ?_, ?_⟩
  · have hH : ∀ i j : Fin 2, ‖hadamardMat i j‖ ^ 2 = 1 / 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hadamardMat]
    have hT : ∀ i : Fin 2, ‖phaseMat (Real.pi / 4) i i‖ = 1 := by
      intro i
      fin_cases i
      · simp [phaseMat]
      · simpa [phaseMat] using Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
    rw [norm_mul, mul_pow, hH, hT, one_pow, mul_one]
  · rw [hop, hw, embed_refl, act_ket, ← hM]
    ext y
    change (proj ![c] * op1 (hadamardMat * phaseMat (Real.pi / 4))) y x = _ * ket (fun _ => c) y
    rw [ket_apply, proj]
    by_cases hy : y = fun _ => c
    · subst hy
      rw [ite_eq_left rfl, mul_one, show (![c] : Qubits 1) = fun _ => c from by
        ext i; simp, single_mul_apply_same, one_mul]
      rfl
    · rw [ite_eq_right hy, mul_zero, single_mul_apply_of_ne]
      exact fun h => hy (h.trans (by ext i; simp))

/-- On a basis state every branch ends in `|0⟩`, and success in round `k + 1` has probability
`2^{-(k+1)}`. -/
lemma repeat_kraus : ∀ (k : ℕ) (x : Qubits (0 + 1)), ∃ z : ℂ, ‖z‖ ^ 2 = (1 / 2) ^ (k + 1) ∧
    act (repeatCircuit.kraus (success k)) (ket x) = z • ket fun _ => 0
  | 0, x => by
    obtain ⟨z, hz, h⟩ := repeat_round 0 x
    refine ⟨z, by rw [hz]; norm_num, ?_⟩
    rw [show success 0 = [0] from rfl, repeatCircuit.kraus_cons repeat_next, repeat_after_zero,
      kraus_ofProgram_nil, progOp_nil, Matrix.one_mul, h]
  | k + 1, x => by
    obtain ⟨z, hz, h⟩ := repeat_round 1 x
    obtain ⟨z', hz', h'⟩ := repeat_kraus k fun _ => 1
    refine ⟨z * z', by rw [norm_mul, mul_pow, hz, hz']; ring, ?_⟩
    rw [show success (k + 1) = 1 :: success k from rfl, repeatCircuit.kraus_cons repeat_next,
      repeat_after_one, Matrix.mul_assoc, AA.act_mul_apply, h, map_smul, h', smul_smul]

lemma repeat_prob (k : ℕ) : repeatCircuit.prob (success k) (proj 0) = (1 / 2) ^ (k + 1) := by
  obtain ⟨z, hz, h⟩ := repeat_kraus k (Fin.append 0 0)
  rw [← ketbra_ket, AdaptiveCircuit.prob_ketbra, tensor_ket, h, norm_smul, norm_ket, mul_one, hz]

/-- There is one state of `0` qubits. -/
lemma eq_proj_zero {ρ : Op 0} (hρ : IsDensity ρ) : ρ = proj 0 := by
  ext x y
  have h : ρ 0 0 = 1 := by
    have h := hρ.2
    rwa [trace, Fintype.sum_eq_single (0 : Qubits 0) fun x hx => absurd (Subsingleton.elim x 0) hx] at h
  rw [Subsingleton.elim x 0, Subsingleton.elim y 0, h, proj, single_apply_same]

lemma repeat_hasSum : HasSum (fun r => repeatCircuit.prob r (proj 0)) 1 := by
  refine (success_injective.hasSum_iff fun r hr =>
    repeatCircuit.prob_of_none (repeat_branch_eq_none r hr) _).1 ?_
  have h : (fun r => repeatCircuit.prob r (proj 0)) ∘ success = fun k => 1 / 2 / 2 ^ k := by
    funext k
    rw [Function.comp_apply, repeat_prob, pow_succ, _root_.one_div_pow]
    ring
  rw [h]
  exact hasSum_geometric_two' 1

/-- Repeat until success ends with probability one. -/
theorem halts_repeatCircuit : repeatCircuit.Halts := fun ρ hρ => by
  rw [eq_proj_zero hρ]
  exact repeat_hasSum

/-- No bound on the T gates of a run. -/
theorem tmax_repeatCircuit : repeatCircuit.Tmax = ⊤ := by
  refine iSup_eq_top.2 fun b hb => ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hb.ne
  refine ⟨success k, hk.trans ?_⟩
  rw [repeat_branchT]
  exact_mod_cast Nat.lt_succ_self k

/-- The expected T-count is `∑_k (k + 1)/2^{k+1} = 2`. -/
theorem t0_repeatCircuit : repeatCircuit.T0 = 2 := by
  have hs : Function.support (fun r => ENNReal.ofReal (repeatCircuit.prob r (proj 0)) *
      (repeatCircuit.branchT r : ℝ≥0∞)) ⊆ Set.range success := fun r hr => by
    by_contra h
    refine hr ?_
    change ENNReal.ofReal (repeatCircuit.prob r (proj 0)) * (repeatCircuit.branchT r : ℝ≥0∞) = 0
    rw [repeatCircuit.prob_of_none (repeat_branch_eq_none r h), ENNReal.ofReal_zero, zero_mul]
  have h2 : HasSum (fun k : ℕ => ((k : ℝ) + 1) * (1 / 2) ^ (k + 1)) 2 := by
    have h := (hasSum_nat_add_iff' 1).2
      (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num))
    norm_num at h
    simpa using h
  have hk : ∀ k, ENNReal.ofReal (repeatCircuit.prob (success k) (proj 0)) *
      (repeatCircuit.branchT (success k) : ℝ≥0∞) =
        ENNReal.ofReal (((k : ℝ) + 1) * (1 / 2) ^ (k + 1)) := fun k => by
    rw [repeat_prob, repeat_branchT, mul_comm, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  rw [AdaptiveCircuit.T0, AdaptiveCircuit.expT, ← success_injective.tsum_eq hs, tsum_congr hk,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h2.summable, h2.tsum_eq]
  norm_num

/-- It prepares the state of `0` qubits exactly and returns its ancilla. -/
theorem prepares_repeatCircuit : repeatCircuit.Prepares (ket 0) 0 := by
  have hr : ∀ r, repeatCircuit.kraus r * kron (Matrix.single 0 0 1) (proj (0 : Qubits 1)) *
      (repeatCircuit.kraus r)ᴴ = ((repeatCircuit.prob r (proj 0) : ℝ) : ℂ) • proj 0 := fun r => by
    by_cases h : r ∈ Set.range success
    · obtain ⟨k, rfl⟩ := h
      obtain ⟨z, hz, h⟩ := repeat_kraus k (Fin.append 0 0)
      rw [repeat_prob, ← hz, show (Matrix.single 0 0 1 : Op 0) = ketbra (ket 0) from
        (ketbra_ket 0).symm, conj_ketbra_zero, tensor_ket, h, ketbra_smul, ketbra_ket]
      rfl
    · rw [repeatCircuit.kraus_of_none (repeat_branch_eq_none r h), Matrix.zero_mul,
        Matrix.zero_mul, repeatCircuit.prob_of_none (repeat_branch_eq_none r h), Complex.ofReal_zero,
        zero_smul]
  have hmap : repeatCircuit.map (proj 0) = proj 0 := by
    change ∑ u, ∑ v, (proj 0 : Op 0) u v • ∑' r, repeatCircuit.kraus r *
      kron (Matrix.single u v 1) (proj (0 : Qubits 1)) * (repeatCircuit.kraus r)ᴴ = _
    rw [Fintype.sum_eq_single (0 : Qubits 0) fun x hx => absurd (Subsingleton.elim x 0) hx,
      Fintype.sum_eq_single (0 : Qubits 0) fun x hx => absurd (Subsingleton.elim x 0) hx, proj,
      single_apply_same, one_smul, tsum_congr hr]
    have h := (Complex.hasSum_ofReal.2 repeat_hasSum).smul_const (proj (0 : Qubits (0 + 1)))
    rw [h.tsum_eq, Complex.ofReal_one, one_smul]
  have hout : kron (ketbra (ket (0 : Qubits 0))) (proj (0 : Qubits 1)) = proj 0 := by
    rw [kron_ketbra_zero, tensor_ket, ketbra_ket]
    congr 1
    ext i
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
    rw [Fin.append_right]
    rfl
  rw [AdaptiveCircuit.Prepares, hmap, hout, traceDist, sub_self, DIAMOND.traceNorm_zero, zero_div]

/-- **The hypotheses of Claim 4.5 for a circuit with no bound on its measurements.** -/
theorem hypotheses_repeatCircuit : repeatCircuit.Halts ∧ repeatCircuit.Prepares (ket 0) 0 ∧
    IsFloor 4 (2 * repeatCircuit.T0) ∧ repeatCircuit.Tmax = ⊤ := by
  refine ⟨halts_repeatCircuit, prepares_repeatCircuit, ?_, tmax_repeatCircuit⟩
  rw [IsFloor, t0_repeatCircuit]
  constructor <;> norm_num

/-! ## 3. `Halts` is a condition -/

/-- A circuit that measures its ancilla forever. -/
def foreverCircuit : AdaptiveCircuit 0 1 where
  gates _ := []
  next _ := some 0

lemma forever_branch : ∀ r : List (Fin 2), foreverCircuit.branch r = none
  | [] => foreverCircuit.branch_nil_of_some (q := 0) rfl
  | b :: r => by
    rw [foreverCircuit.branch_cons_of_some (q := 0) rfl, show foreverCircuit.after b = foreverCircuit
      from rfl, forever_branch r, Option.map_none]

theorem not_halts_foreverCircuit : ¬ foreverCircuit.Halts := fun h => by
  have h0 := h (proj 0) (isDensity_proj 0)
  simp only [foreverCircuit.prob_of_none (forever_branch _)] at h0
  exact zero_ne_one (hasSum_zero.unique h0)

/-! ## 4. The other definitions -/

/-- Page 23: "`P` is an `n`-qubit Pauli iff `P = i^b P'` …; if `b ∈ {0, 2}`, then `P` is a Hermitian
Pauli". The operators of `HermPauli` are the Hermitian ones among item `PAULI`'s Pauli operators. -/
theorem hermPauli_iff (A : Op N) :
    (∃ P : HermPauli N, A = P.op) ↔ PAULI.IsPauliOp A ∧ A.IsHermitian := by
  constructor
  · rintro ⟨⟨b, s⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases fin2_cases b with rfl | rfl
      · exact ⟨0, s, by simp [HermPauli.op]⟩
      · exact ⟨2, s, by simp [HermPauli.op]⟩
    · rw [IsHermitian, HermPauli.op, conjTranspose_smul, PAULI.pauliString_conjTranspose, star_pow,
        star_neg, star_one]
  · rintro ⟨⟨k, s, rfl⟩, h⟩
    rw [IsHermitian, conjTranspose_smul, PAULI.pauliString_conjTranspose] at h
    have h' : star (Complex.I ^ (k : ℕ)) = Complex.I ^ (k : ℕ) :=
      smul_left_injective ℂ (PAULI.pauliString_ne_zero s) h
    have hI : ¬ -Complex.I = Complex.I := fun h => by
      have := congrArg Complex.im h
      norm_num at this
    fin_cases k
    · exact ⟨⟨0, s⟩, by simp [HermPauli.op]⟩
    · exact absurd (by simpa using h') hI
    · exact ⟨⟨1, s⟩, by simp [HermPauli.op]⟩
    · exact absurd (by simpa [pow_succ] using h'.symm) hI

/-- Page 23: `|T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`. -/
theorem magic_one : magic 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (ket ![0] + Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • ket ![1]) := by
  ext x
  rw [qubits1_eq x]
  rcases fin2_cases (x 0) with h | h <;> rw [h] <;> simp [magic, ket_apply, ω]

/-- `|ι⟩` is item `DENSITY`'s maximally entangled state. -/
theorem iota_eq_maxEnt (n : ℕ) : iota n = maxEnt n := by
  rw [maxEnt_eq_sum, iota, amp, Complex.ofReal_inv]

/-- The Choi state of the identity is `|ι⟩`. -/
theorem choiState_one (n : ℕ) : choiState (1 : Op n) = iota n := by
  rw [choiState, iota, act_one]
  rfl

end

end QAlgLib.CTADAPTIVE
