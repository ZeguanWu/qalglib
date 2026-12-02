import QCertBench.PAULI.Generation

/-!
# PAULI: the projector of a stabilizer group

For a subgroup `G` of `𝒫ₙ` without `-I`, the average `P_G = (1/|G|) ∑_{g ∈ G} g` is the orthogonal
projector onto the states `G` stabilizes, and `tr P_G = 2ⁿ/|G|`. This gives the content of NC Prop. 10.5
that the statement uses: `|G| ≤ 2ⁿ` when `G` stabilizes a state, and `|G| = 2ⁿ` exactly when that state is
unique up to a global phase. NC counts orthogonal translates of the projector; the trace gives the same
number directly. The claims `StabilizerBasics` and `GroupDeterminesState` are here.
-/

namespace QCertBench.PAULI

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

/-! ## The action of operators -/

lemma act_mul_apply (U V : Op n) (φ : State n) : act (U * V) φ = act U (act V φ) := by
  rw [act_mul]
  rfl

lemma act_one_apply (φ : State n) : act (1 : Op n) φ = φ := by
  rw [act_one]
  rfl

lemma act_smul_apply (c : ℂ) (U : Op n) (φ : State n) : act (c • U) φ = c • act U φ := by
  rw [act_smul]
  rfl

lemma act_neg_apply (U : Op n) (φ : State n) : act (-U) φ = -act U φ := by
  have h : -U = (-1 : ℂ) • U := by simp
  rw [h, act_smul_apply]
  simp

lemma act_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Op n) (φ : State n) :
    act (∑ i ∈ s, f i) φ = ∑ i ∈ s, act (f i) φ := by
  rw [act_sum, _root_.sum_apply]

lemma act_ext {A B : Op n} (h : ∀ φ : State n, act A φ = act B φ) : A = B := by
  ext x y
  have h1 := congrArg (fun v : State n => v x) (h (ket y))
  simpa [act_ket] using h1

lemma mem_stabGroup {ψ : State n} {U : UOp n} : U ∈ stabGroup ψ ↔ act (U : Op n) ψ = ψ :=
  Iff.rfl

lemma mem_pauliStabilizer {ψ : State n} {U : UOp n} :
    U ∈ pauliStabilizer ψ ↔ U ∈ pauliGroup n ∧ act (U : Op n) ψ = ψ :=
  Iff.rfl

lemma pauliStabilizer_le (ψ : State n) : pauliStabilizer ψ ≤ pauliGroup n := inf_le_left

lemma pauliStabilizer_ne_neg {ψ : State n} (hψ : ψ ≠ 0) {U : UOp n} (hU : U ∈ pauliStabilizer ψ) :
    (U : Op n) ≠ -1 := by
  intro h
  have h1 := (mem_pauliStabilizer.1 hU).2
  rw [h, act_neg_apply, act_one_apply] at h1
  have h2 : (2 : ℂ) • ψ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    simp
  exact hψ ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

lemma ne_zero_of_norm {ψ : State n} (hψ : ‖ψ‖ = 1) : ψ ≠ 0 := by
  rintro rfl
  simp at hψ

/-! ## Elements of `𝒫ₙ` -/

/-- Two elements of `𝒫ₙ` commute or anticommute. -/
lemma pauli_comm_or_anti {U V : UOp n} (hU : U ∈ pauliGroup n) (hV : V ∈ pauliGroup n) :
    (U : Op n) * V = V * U ∨ (U : Op n) * V = -((V : Op n) * U) := by
  obtain ⟨k, s, hk⟩ := (mem_pauliGroup_iff U).1 hU
  obtain ⟨l, t, hl⟩ := (mem_pauliGroup_iff V).1 hV
  rw [hk, hl, smul_mul_smul_comm, smul_mul_smul_comm, pauliString_comm s t, mul_comm (Complex.I ^ (l : ℕ))]
  rcases Nat.even_or_odd (anticommCount s t) with h | h
  · left
    rw [h.neg_one_pow, one_smul]
  · right
    rw [h.neg_one_pow, smul_smul, mul_neg, mul_one, neg_smul]

/-- The elements of a subgroup of `𝒫ₙ` without `-I`, other than `1`, have trace `0`. -/
lemma trace_of_mem {G : Subgroup (UOp n)} (hG : G ≤ pauliGroup n) (hneg : ∀ U ∈ G, (U : Op n) ≠ -1)
    {U : UOp n} (hU : U ∈ G) (hne : U ≠ 1) : (U : Op n).trace = 0 := by
  obtain ⟨k, s, hk⟩ := (mem_pauliGroup_iff U).1 (hG hU)
  have htr := pauliString_trace_mul s fun _ => 0
  rw [pauliString_zero', mul_one] at htr
  by_cases hs : s = fun _ => 0
  · exfalso
    subst hs
    rw [pauliString_zero'] at hk
    have hsq : ((U * U : UOp n) : Op n) = ((-1 : ℂ) ^ (k : ℕ)) • (1 : Op n) := by
      rw [coe_uMul, hk]
      have := sq_smul_pauliString k (fun _ => (0 : Fin 4) : PauliIndex n)
      rwa [pauliString_zero'] at this
    have hnegk : ¬ Odd (k : ℕ) := by
      intro hodd
      rw [hodd.neg_one_pow] at hsq
      exact hneg _ (mul_mem hU hU) (by rw [hsq]; simp)
    have hk2 : (k : ℕ) ≠ 2 := by
      intro h2
      apply hneg U hU
      rw [hk, h2, Complex.I_sq]
      simp
    have hk0 : k = 0 := by
      fin_cases k
      · rfl
      · exact absurd (by decide) hnegk
      · exact absurd rfl hk2
      · exact absurd (by decide) hnegk
    apply hne
    apply uOp_ext
    rw [hk, hk0]
    simp
  · rw [hk, Matrix.trace_smul, htr, ite_eq_right hs, smul_zero]

/-! ## The average -/

section Average

variable (G : Subgroup (UOp n)) [Fintype G]

/-- `P_G = (1/|G|) ∑_{g ∈ G} g`. -/
def avgOp : Op n :=
  ((Fintype.card G : ℂ))⁻¹ • ∑ g : G, ((g : UOp n) : Op n)

variable {G}

lemma card_ne_zero' : (Fintype.card G : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

lemma mem_mul_sum {U : UOp n} (hU : U ∈ G) :
    (U : Op n) * ∑ g : G, ((g : UOp n) : Op n) = ∑ g : G, ((g : UOp n) : Op n) := by
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨U, hU⟩ : G)) _ _ fun g => rfl

lemma mem_mul_avgOp {U : UOp n} (hU : U ∈ G) : (U : Op n) * avgOp G = avgOp G := by
  rw [avgOp, mul_smul_comm, mem_mul_sum hU]

lemma sum_mul_mem {U : UOp n} (hU : U ∈ G) :
    (∑ g : G, ((g : UOp n) : Op n)) * (U : Op n) = ∑ g : G, ((g : UOp n) : Op n) := by
  rw [Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight (⟨U, hU⟩ : G)) _ _ fun g => rfl

lemma avgOp_mul_self : avgOp G * avgOp G = avgOp G := by
  conv_lhs => lhs; rw [avgOp]
  rw [smul_mul_assoc, Finset.sum_mul]
  have h : ∀ g : G, ((g : UOp n) : Op n) * avgOp G = avgOp G := fun g => mem_mul_avgOp g.2
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ card_ne_zero', one_smul]

lemma avgOp_conjTranspose : (avgOp G)ᴴ = avgOp G := by
  rw [avgOp, conjTranspose_smul, conjTranspose_sum]
  congr 1
  · simp
  · exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => rfl

lemma trace_sum_avg (hG : G ≤ pauliGroup n) (hneg : ∀ U ∈ G, (U : Op n) ≠ -1) :
    (∑ g : G, ((g : UOp n) : Op n)).trace = 2 ^ n := by
  rw [Matrix.trace_sum, Finset.sum_eq_single (1 : G)]
  · simp [Matrix.trace_one]
  · intro g _ hg
    exact trace_of_mem hG hneg g.2 fun h => hg (Subtype.ext h)
  · simp

lemma trace_avgOp (hG : G ≤ pauliGroup n) (hneg : ∀ U ∈ G, (U : Op n) ≠ -1) :
    (avgOp G).trace = 2 ^ n / (Fintype.card G : ℂ) := by
  rw [avgOp, Matrix.trace_smul, trace_sum_avg hG hneg, smul_eq_mul, div_eq_inv_mul]

lemma act_avgOp_of_fixed {φ : State n} (hφ : ∀ U ∈ G, act (U : Op n) φ = φ) :
    act (avgOp G) φ = φ := by
  rw [avgOp, act_smul_apply, act_sum_apply]
  have h : ∀ g ∈ (Finset.univ : Finset G), act ((g : UOp n) : Op n) φ = φ :=
    fun g _ => hφ _ g.2
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ card_ne_zero', one_smul]

lemma fixed_act_avgOp (v : State n) {U : UOp n} (hU : U ∈ G) :
    act (U : Op n) (act (avgOp G) v) = act (avgOp G) v := by
  rw [← act_mul_apply, mem_mul_avgOp hU]

/-! ## Comparing with `|ψ⟩⟨ψ|` -/

lemma mul_ketbra_of_fixed {A : Op n} {ψ : State n} (h : act A ψ = ψ) : A * ketbra ψ = ketbra ψ := by
  ext x y
  simp only [Matrix.mul_apply, ketbra, Matrix.of_apply]
  have hx : (act A ψ) x = ψ x := by rw [h]
  rw [act_apply] at hx
  rw [← hx, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `Q = P_G - |ψ⟩⟨ψ|` is idempotent and Hermitian, when `G` fixes the state `ψ`. -/
lemma sub_ketbra_mul_self {ψ : State n} (hψ : ‖ψ‖ = 1) (hP : act (avgOp G) ψ = ψ) :
    (avgOp G - ketbra ψ)ᴴ * (avgOp G - ketbra ψ) = avgOp G - ketbra ψ := by
  have h1 := mul_ketbra_of_fixed hP
  have h2 : ketbra ψ * avgOp G = ketbra ψ := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, avgOp_conjTranspose, (ketbra_isHermitian ψ).eq] at this
  rw [conjTranspose_sub, avgOp_conjTranspose, (ketbra_isHermitian ψ).eq, sub_mul, mul_sub, mul_sub, h1, h2,
    avgOp_mul_self, ketbra_mul_self hψ]
  abel

lemma trace_sub_ketbra {ψ : State n} (hψ : ‖ψ‖ = 1)
    (hG : G ≤ pauliGroup n) (hneg : ∀ U ∈ G, (U : Op n) ≠ -1) :
    (avgOp G - ketbra ψ).trace = 2 ^ n / (Fintype.card G : ℂ) - 1 := by
  rw [Matrix.trace_sub, trace_avgOp hG hneg, ketbra_trace hψ]

/-- `|G| ≤ 2ⁿ` if `G` fixes a state. -/
lemma card_le_of_avg {ψ : State n} (hψ : ‖ψ‖ = 1) (hG : G ≤ pauliGroup n)
    (hneg : ∀ U ∈ G, (U : Op n) ≠ -1) (hP : act (avgOp G) ψ = ψ) :
    Fintype.card G ≤ 2 ^ n := by
  have hnn : 0 ≤ ((avgOp G - ketbra ψ)ᴴ * (avgOp G - ketbra ψ)).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  rw [sub_ketbra_mul_self hψ hP, trace_sub_ketbra hψ hG hneg] at hnn
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hval : (2 : ℂ) ^ n / (Fintype.card G : ℂ) - 1 = (((2 : ℝ) ^ n / Fintype.card G - 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hval, Complex.zero_le_real] at hnn
  have h1 : (1 : ℝ) ≤ 2 ^ n / Fintype.card G := by linarith
  rw [le_div_iff₀ hcard, one_mul] at h1
  exact_mod_cast h1

lemma avgOp_eq_ketbra {ψ : State n} (hψ : ‖ψ‖ = 1) (hG : G ≤ pauliGroup n)
    (hneg : ∀ U ∈ G, (U : Op n) ≠ -1) (hP : act (avgOp G) ψ = ψ)
    (hcard : Fintype.card G = 2 ^ n) : avgOp G = ketbra ψ := by
  have h0 : (avgOp G - ketbra ψ).trace = 0 := by
    rw [trace_sub_ketbra hψ hG hneg, hcard]
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    rw [div_self h2, sub_self]
  have h1 : ((avgOp G - ketbra ψ)ᴴ * (avgOp G - ketbra ψ)).trace = 0 := by
    rw [sub_ketbra_mul_self hψ hP, h0]
  exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h1)

lemma act_ketbra (ψ φ : State n) :
    act (ketbra ψ) φ = (∑ y, star (ψ y) * φ y) • ψ := by
  ext x
  rw [act_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  simp only [ketbra, Matrix.of_apply]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- From `φ = c ψ`, unit vectors give a unit `c`. -/
lemma eqUpToPhase_of_smul {φ ψ : State n} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) {c : ℂ} (h : φ = c • ψ) :
    EqUpToPhase φ ψ := by
  refine ⟨c, ?_, h⟩
  have := congrArg norm h
  rwa [hφ, norm_smul, hψ, mul_one, eq_comm] at this

/-- **`|G| = 2ⁿ`: the fixed state is unique.** -/
lemma unique_of_card {ψ φ : State n} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hG : G ≤ pauliGroup n)
    (hneg : ∀ U ∈ G, (U : Op n) ≠ -1) (hψG : ∀ U ∈ G, act (U : Op n) ψ = ψ)
    (hφG : ∀ U ∈ G, act (U : Op n) φ = φ) (hcard : Fintype.card G = 2 ^ n) :
    EqUpToPhase φ ψ := by
  have hP := avgOp_eq_ketbra hψ hG hneg (act_avgOp_of_fixed hψG) hcard
  have h := act_avgOp_of_fixed hφG
  rw [hP, act_ketbra] at h
  exact eqUpToPhase_of_smul hφ hψ h.symm

/-- **A unique fixed state: `|G| = 2ⁿ`.** -/
lemma card_of_unique {ψ : State n} (hψ : ‖ψ‖ = 1) (hG : G ≤ pauliGroup n)
    (hneg : ∀ U ∈ G, (U : Op n) ≠ -1) (hψG : ∀ U ∈ G, act (U : Op n) ψ = ψ)
    (hu : ∀ φ : State n, ‖φ‖ = 1 → (∀ U ∈ G, act (U : Op n) φ = φ) → EqUpToPhase φ ψ) :
    Fintype.card G = 2 ^ n := by
  have hP : act (avgOp G) ψ = ψ := act_avgOp_of_fixed hψG
  have hdual : ∀ v : State n, (∑ y, star (ψ y) * (act (avgOp G) v) y) = ∑ y, star (ψ y) * v y := by
    intro v
    have hm : ketbra ψ * avgOp G = ketbra ψ := by
      have := congrArg conjTranspose (mul_ketbra_of_fixed hP)
      rwa [conjTranspose_mul, avgOp_conjTranspose, (ketbra_isHermitian ψ).eq] at this
    have h1 : act (ketbra ψ) (act (avgOp G) v) = act (ketbra ψ) v := by
      rw [← act_mul_apply, hm]
    rw [act_ketbra, act_ketbra] at h1
    exact smul_left_injective ℂ (ne_zero_of_norm hψ) h1
  have heq : avgOp G = ketbra ψ := by
    refine act_ext fun v => ?_
    rw [act_ketbra, ← hdual v]
    by_cases hχ : act (avgOp G) v = 0
    · rw [hχ]
      simp
    · have hnorm : ‖act (avgOp G) v‖ ≠ 0 := norm_ne_zero_iff.2 hχ
      set χ := act (avgOp G) v with hχdef
      have hunit : ‖((‖χ‖ : ℂ))⁻¹ • χ‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hnorm]
      obtain ⟨c, -, hc⟩ := hu _ hunit fun U hU => by
        rw [map_smul]
        congr 1
        exact fixed_act_avgOp v hU
      have hχc : χ = ((‖χ‖ : ℂ) * c) • ψ := by
        rw [mul_smul, ← hc, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hnorm), one_smul]
      have hinner : (∑ y, star (ψ y) * χ y) = (‖χ‖ : ℂ) * c := by
        conv_lhs => rw [hχc]
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hs : ∑ y, star (ψ y) * ψ y = 1 := by
          have h1 := ketbra_trace hψ
          simp only [Matrix.trace, Matrix.diag_apply, ketbra, Matrix.of_apply] at h1
          rw [← h1]
          exact Finset.sum_congr rfl fun y _ => mul_comm _ _
        calc ∑ y, star (ψ y) * ((‖χ‖ : ℂ) * c * ψ y)
            = (‖χ‖ : ℂ) * c * ∑ y, star (ψ y) * ψ y := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
          _ = _ := by rw [hs, mul_one]
      rw [hinner]
      exact hχc
  have htr := trace_avgOp (G := G) hG hneg
  rw [heq, ketbra_trace hψ] at htr
  have hc : (Fintype.card G : ℂ) = 2 ^ n := by
    have := card_ne_zero' (G := G)
    field_simp at htr
    exact htr
  exact_mod_cast hc

/-- `G` stabilizes some state. -/
lemma exists_fixed_unit (hG : G ≤ pauliGroup n) (hneg : ∀ U ∈ G, (U : Op n) ≠ -1) :
    ∃ ψ : State n, ‖ψ‖ = 1 ∧ ∀ U ∈ G, act (U : Op n) ψ = ψ := by
  have htr := trace_avgOp (G := G) hG hneg
  have hne : avgOp G ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero] at htr
    exact (div_ne_zero (pow_ne_zero _ two_ne_zero) card_ne_zero') htr.symm
  obtain ⟨y, hy⟩ : ∃ y : Qubits n, act (avgOp G) (ket y) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine act_ext fun φ => ?_
    ext x
    rw [act_apply]
    simp only [act_zero, _root_.zero_apply, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    have h1 := congrArg (fun v : State n => v x) (hall z)
    simp only [act_ket, PiLp.zero_apply] at h1
    have h2 : avgOp G x z = 0 := h1
    rw [h2, zero_mul]
  have hnorm : ‖act (avgOp G) (ket y)‖ ≠ 0 := norm_ne_zero_iff.2 hy
  refine ⟨((‖act (avgOp G) (ket y)‖ : ℂ))⁻¹ • act (avgOp G) (ket y), ?_, fun U hU => ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hnorm]
  · rw [map_smul]
    congr 1
    exact fixed_act_avgOp _ hU

end Average

end

end QCertBench.PAULI
