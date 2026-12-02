import QCertBench.MNRSSEARCH.Search
import QCertBench.BBHTAVG.Trig

/-!
# MNRSSEARCH: MNRS Theorem 7, correctness (pp. 10–11)

* `sampleProb_eq`: step 1 samples `x` with probability `π_x`.
* `maskM`: the marked part of a state of the whole register (the outcomes `e x`, `x ∈ M`, of the
  first register); `sum_observe_eq` writes the probability of a marked outcome as `‖maskM ψ‖²`, and
  `sum_observe_ideal` gives the ideal state's `sin²((2T + 1)θ)`.
* `marked_lower`: with the hybrid bound `‖ψ_T − φ_T‖ ≤ 1/16`, a marked outcome has probability at
  least `sin²((2T + 1)θ) − 1/8`.
* `theorem7_of`: the claim `Theorem7`, given item APPROXREFL's claims. If `p_M > 1/4`, step 1
  succeeds with probability at least `1 − (3/4)^5`; otherwise BBHT's average gives `1/4 − 1/8`.
-/

namespace QCertBench.MNRSSEARCH

open QCertBench.CIRCUIT QCertBench.Query Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB spanOf phaseGap)
open QCertBench.BACKTRACK (encode IsReflBox)
open scoped InnerProductSpace

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {r : ℕ}

/-! ## Step 1 -/

lemma norm_sq_measProj {m n : ℕ} (w : Fin m ↪ Fin n) (a : Qubits m) (φ : State n) :
    ‖measProj w a φ‖ ^ 2 = ∑ z, if z ∘ w = a then ‖φ z‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show (measProj w a φ).ofLp z = measProj w a φ z from rfl, measProj_apply]
  split_ifs <;> simp

lemma sampleProb_eq {P : Matrix X X ℝ} {π : X → ℝ} {M : Finset X} {e : X ↪ Qubits r} {x₀ : X}
    {U : ∀ b : Box, Op (size r b)} (he : e x₀ = 0) (hU : IsBoxes P π M e x₀ U)
    (hπ : ∀ x, 0 ≤ π x) (x : X) : sampleProb U (e x) = π x := by
  have h0 : pairEnc e (x₀, x₀) = 0 := by
    show Fin.append (e x₀) (e x₀) = 0
    rw [he, zero_append_zero]
  have hS : act (opS U) (ket (pairEnc e (x₀, x₀))) = encode (pairEnc e) (setupState π x₀) :=
    hU.setupMaps
  show ‖measProj (Fin.castAddEmb r) (e x) (act (opS U) (ket 0))‖ ^ 2 = π x
  rw [← h0, hS, setupState, encode_sum, map_sum, Finset.sum_eq_single x]
  · rw [BACKTRACK.encode_smul, map_smul, encode_single, ket_pairEnc, measProj_tensor_ket,
      ite_eq_left rfl, norm_smul, norm_tensor, norm_ket, norm_ket, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hπ x)]
  · intro y _ hy
    rw [BACKTRACK.encode_smul, map_smul, encode_single, ket_pairEnc, measProj_tensor_ket,
      ite_eq_right fun h => hy (e.injective h), smul_zero]
  · simp

/-! ## The marked outcomes of step 5 -/

/-- `1` on the labels whose first register reads `e x` for some `x ∈ M`, else `0`. -/
def markCount {a : ℕ} (e : X ↪ Qubits r) (M : Finset X) (z : Qubits (a + (r + r))) : ℝ :=
  ∑ x ∈ M, if z ∘ xWires a r = e x then 1 else 0

omit [Fintype X] [DecidableEq X] in
lemma markCount_le_one {a : ℕ} (e : X ↪ Qubits r) (M : Finset X) (z : Qubits (a + (r + r))) :
    0 ≤ markCount e M z ∧ markCount e M z ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
  by_cases h : ∃ x ∈ M, z ∘ xWires a r = e x
  · obtain ⟨x, hx, hzx⟩ := h
    rw [markCount, Finset.sum_eq_single x]
    · rw [ite_eq_left hzx]
    · intro y _ hy
      rw [ite_eq_right]
      intro hzy
      exact hy (e.injective (hzy.symm.trans hzx))
    · intro hx'
      exact absurd hx hx'
  · rw [markCount, Finset.sum_eq_zero fun y hy => ite_eq_right fun hzy => h ⟨y, hy, hzy⟩]
    norm_num

omit [Fintype X] [DecidableEq X] in
lemma markCount_sq {a : ℕ} (e : X ↪ Qubits r) (M : Finset X) (z : Qubits (a + (r + r))) :
    markCount e M z ^ 2 = markCount e M z := by
  by_cases h : ∃ x ∈ M, z ∘ xWires a r = e x
  · obtain ⟨x, hx, hzx⟩ := h
    have : markCount e M z = 1 := by
      rw [markCount, Finset.sum_eq_single x]
      · rw [ite_eq_left hzx]
      · intro y _ hy
        rw [ite_eq_right]
        intro hzy
        exact hy (e.injective (hzy.symm.trans hzx))
      · intro hx'
        exact absurd hx hx'
    rw [this]; norm_num
  · have : markCount e M z = 0 := by
      rw [markCount, Finset.sum_eq_zero fun y hy => ite_eq_right fun hzy => h ⟨y, hy, hzy⟩]
    rw [this]; norm_num

/-- The marked part of a state. -/
def maskM {a : ℕ} (e : X ↪ Qubits r) (M : Finset X) (ψ : State (a + (r + r))) :
    State (a + (r + r)) :=
  WithLp.toLp 2 fun z => (markCount e M z : ℂ) * ψ z

omit [Fintype X] [DecidableEq X] in
lemma norm_sq_maskM {a : ℕ} (e : X ↪ Qubits r) (M : Finset X) (ψ : State (a + (r + r))) :
    ‖maskM e M ψ‖ ^ 2 = ∑ z, markCount e M z * ‖ψ z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  show ‖(markCount e M z : ℂ) * ψ z‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, markCount_sq]

omit [Fintype X] [DecidableEq X] in
lemma norm_maskM_le {a : ℕ} (e : X ↪ Qubits r) (M : Finset X) (ψ : State (a + (r + r))) :
    ‖maskM e M ψ‖ ≤ ‖ψ‖ := by
  have h1 := norm_sq_maskM e M ψ
  have h2 : ‖ψ‖ ^ 2 = ∑ z, ‖ψ z‖ ^ 2 := EuclideanSpace.norm_sq_eq ψ
  have h3 : ‖maskM e M ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [h1, h2]
    refine Finset.sum_le_sum fun z _ => ?_
    have := (markCount_le_one e M z).2
    nlinarith [sq_nonneg ‖ψ z‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

omit [Fintype X] [DecidableEq X] in
lemma maskM_sub {a : ℕ} (e : X ↪ Qubits r) (M : Finset X) (ψ φ : State (a + (r + r))) :
    maskM e M (ψ - φ) = maskM e M ψ - maskM e M φ := by
  ext z
  simp only [maskM, PiLp.sub_apply]
  ring

omit [Fintype X] [DecidableEq X] in
/-- The probability of a marked outcome of step 5 is `‖maskM ψ‖²`. -/
lemma sum_observe_eq {a : ℕ} (e : X ↪ Qubits r) (M : Finset X) (ψ : State (a + (r + r))) :
    ∑ x ∈ M, ‖measProj (xWires a r) (e x) ψ‖ ^ 2 = ‖maskM e M ψ‖ ^ 2 := by
  rw [norm_sq_maskM]
  simp only [norm_sq_measProj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [markCount, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Observing the first register of `|0⟩|v⟩` on the walk register. -/
lemma measProj_x_tensor {a : ℕ} (b : Qubits r) (v : State (r + r)) :
    measProj (xWires a r) b (tensor (ket (0 : Qubits a)) v) =
      tensor (ket 0) (measProj (Fin.castAddEmb r) b v) := by
  rw [measProj_eq, measProj_eq, xWires, AE.embed_trans, AE.act_embed_natAdd]

lemma encode_apply_sum {V : Type} [Fintype V] {q : ℕ} (enc : V ↪ Qubits q)
    (w : EuclideanSpace ℂ V) (z : Qubits q) :
    encode enc w z = ∑ p, if z = enc p then w p else 0 := by
  rw [encode, sum_apply']
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The row `y ↦ v(x, y)`. -/
def rowVec (v : EuclideanSpace ℂ (X × X)) (x : X) : EuclideanSpace ℂ X :=
  WithLp.toLp 2 fun y => v (x, y)

omit [DecidableEq X] in
lemma measProj_encode (e : X ↪ Qubits r) (v : EuclideanSpace ℂ (X × X)) (x : X) :
    measProj (Fin.castAddEmb r) (e x) (encode (pairEnc e) v) =
      tensor (ket (e x)) (encode e (rowVec v x)) := by
  ext z
  rw [measProj_apply, tensor_apply, ket_apply, encode_apply_sum, encode_apply_sum]
  have hcomp : z ∘ Fin.castAddEmb r = fun i => z (Fin.castAdd r i) := rfl
  rw [hcomp]
  by_cases h : (fun i => z (Fin.castAdd r i)) = e x
  · rw [ite_eq_left h, ite_eq_left h, one_mul, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun y _ => ?_
      have hiff : (z = pairEnc e (x, y)) ↔ (fun j => z (Fin.natAdd r j)) = e y := by
        rw [show pairEnc e (x, y) = Fin.append (e x) (e y) from rfl, eq_append_iff]
        exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
      by_cases hy : (fun j => z (Fin.natAdd r j)) = e y
      · rw [ite_eq_left (hiff.2 hy), ite_eq_left hy]
        rfl
      · rw [ite_eq_right fun h' => hy (hiff.1 h'), ite_eq_right hy]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right]
      intro h'
      rw [show pairEnc e (x', y) = Fin.append (e x') (e y) from rfl, eq_append_iff] at h'
      exact hx' (e.injective (h'.1.symm.trans h))
    · simp
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

omit [DecidableEq X] in
lemma norm_sq_rowVec (v : EuclideanSpace ℂ (X × X)) (x : X) :
    ‖rowVec v x‖ ^ 2 = ∑ y, ‖v (x, y)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- **The ideal state's marked outcomes** have probability its marked weight. -/
lemma sum_observe_ideal {a : ℕ} (e : X ↪ Qubits r) (M : Finset X)
    (g : EuclideanSpace ℂ (X × X)) :
    ∑ x ∈ M, ‖measProj (xWires a r) (e x)
        (tensor (ket (0 : Qubits a)) (encode (pairEnc e) g))‖ ^ 2 = markedWeight M g := by
  simp only [measProj_x_tensor, measProj_encode, norm_tensor, norm_ket, one_mul,
    BACKTRACK.norm_encode, norm_sq_rowVec]
  rw [markedWeight, Fintype.sum_prod_type]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ M) (fun x hx => by
    simp [(Finset.mem_filter.1 hx).2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [hx]

/-- `a ≥ b − d` with `0 ≤ b ≤ 1`, `0 ≤ d` gives `a² ≥ b² − 2d`. -/
lemma sq_lower {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hd : 0 ≤ d)
    (h : b - d ≤ a) : b ^ 2 - 2 * d ≤ a ^ 2 := by
  by_cases hbd : b ≤ d
  · nlinarith
  · push Not at hbd
    nlinarith

/-! ## Unitarity -/

lemma box_unitary {P : Matrix X X ℝ} {π : X → ℝ} {M : Finset X} {e : X ↪ Qubits r} {x₀ : X}
    {U : ∀ b : Box, Op (size r b)} (hU : IsBoxes P π M e x₀ U) :
    ∀ b, U b ∈ unitaryGroup (Qubits (size r b)) ℂ
  | .setup => hU.setupUnitary
  | .updA => hU.updates.unitaryA
  | .updB => hU.updates.unitaryB
  | .check => hU.check.1

lemma interpM_unitary {P : Matrix X X ℝ} {π : X → ℝ} {M : Finset X} {e : X ↪ Qubits r}
    {x₀ : X} {U : ∀ b : Box, Op (size r b)} (hU : IsBoxes P π M e x₀ U) :
    ∀ (k : ℕ) (g : MSym r k), interp U k g ∈ unitaryGroup (Qubits k) ℂ
  | _, .inl g => (gates_unitary _ g).1
  | _, .inr ⟨b, .fwd⟩ => box_unitary hU b
  | _, .inr ⟨b, .inv _⟩ => by
    show (U b)ᴴ ∈ _
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem (box_unitary hU b)
  | _, .inr ⟨b, .ctrl h⟩ => by cases b <;> simp [access] at h
  | _, .inr ⟨b, .ctrlInv _ h⟩ => by cases b <;> simp [access] at h

lemma norm_finalState {P : Matrix X X ℝ} {π : X → ℝ} {M : Finset X} {e : X ↪ Qubits r}
    {x₀ : X} {U : ∀ b : Box, Op (size r b)} (hU : IsBoxes P π M e x₀ U) (s T : ℕ) :
    ‖finalState U s T‖ = 1 := by
  have hu : Program.eval U (searchProg T (kBits T) s r) ∈
      unitaryGroup (Qubits (T * (kBits T * s) + (r + r))) ℂ :=
    Circuit.eval_mem_unitaryGroup _ (interpM_unitary hU) _
  rw [finalState, norm_act hu, norm_ket]

/-! ## Theorem 7 -/

lemma kBits_bound (T : ℕ) : (T : ℝ) * (2 / 2 ^ kBits T) ≤ 1 / 16 := by
  have h1 : (T : ℝ) ≤ 2 ^ Nat.clog 2 T := by exact_mod_cast Nat.le_pow_clog one_lt_two T
  have h2 : (0 : ℝ) < 2 ^ Nat.clog 2 T := by positivity
  have h3 : (2 : ℝ) ^ kBits T = 2 ^ Nat.clog 2 T * 32 := by
    rw [kBits, pow_add]; norm_num
  rw [h3, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **MNRS Theorem 7, correctness**, given item APPROXREFL's claims. -/
theorem theorem7_of (h6 : APPROXREFL.Theorem6) (hUF : APPROXREFL.UniqueFixed)
    (hEB : APPROXREFL.EstimateBits) : Theorem7 := by
  intro X _ _ P π δ ε M hch r e x₀ he U hU
  set s := APPROXREFL.sBits (phaseGap P) with hs
  have hπ0 := hch.stationary.nonneg
  have hsamp := sampleProb_eq he hU hπ0
  have hp0 : 0 ≤ pM π M := Finset.sum_nonneg fun x _ => hπ0 x
  have hp1 : pM π M ≤ 1 := by
    rw [← hch.stationary.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg hπ0
  set f := roundFail U e M with hfdef
  have hf : f = 1 - pM π M := by
    rw [hfdef, roundFail]
    simp only [hsamp]
  have hf0 : 0 ≤ f := by rw [hf]; linarith
  have hf1 : f ≤ 1 := by rw [hf]; linarith
  set m := tCount ε with hm
  have hm0 : (0 : ℝ) < m := by rw [hm, tCount]; positivity
  have hobs0 : ∀ T a, 0 ≤ observeProb U s T a := fun T a => sq_nonneg _
  have havg0 : ∀ a, 0 ≤ avgObserveProb U s ε a := fun a =>
    Finset.sum_nonneg fun T _ => mul_nonneg (by positivity) (hobs0 T a)
  have hout0 : ∀ x, 0 ≤ outputProb U e M s ε x := by
    intro x
    rw [outputProb]
    split_ifs
    · have : 0 ≤ ∑ j ∈ Finset.range 5, f ^ j := Finset.sum_nonneg fun j _ => pow_nonneg hf0 j
      exact add_nonneg (mul_nonneg this (by rw [hsamp]; exact hπ0 x))
        (mul_nonneg (pow_nonneg hf0 5) (havg0 _))
    · exact le_rfl
  -- `Q`: the probability of a marked outcome in step 5, averaged over `T`
  set Q := ∑ x ∈ M, avgObserveProb U s ε (e x) with hQdef
  have hQ : Q = ∑ T ∈ Finset.range m, (1 / (m : ℝ)) *
      ‖maskM e M (finalState U s T)‖ ^ 2 := by
    rw [hQdef]
    simp only [avgObserveProb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum]
    simp only [observeProb]
    rw [sum_observe_eq]
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun x _ => havg0 _
  have hQ1 : Q ≤ 1 := by
    rw [hQ]
    calc ∑ T ∈ Finset.range m, (1 / (m : ℝ)) * ‖maskM e M (finalState U s T)‖ ^ 2
        ≤ ∑ T ∈ Finset.range m, (1 / (m : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := norm_maskM_le e M (finalState U s T)
          rw [norm_finalState hU] at this
          nlinarith [norm_nonneg (maskM e M (finalState U s T))]
      _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  -- the sum of the output probabilities
  have hsumM : ∑ x ∈ M, outputProb U e M s ε x = 1 - f ^ 5 + f ^ 5 * Q := by
    have h1 : ∑ x ∈ M, outputProb U e M s ε x =
        (∑ j ∈ Finset.range 5, f ^ j) * pM π M + f ^ 5 * Q := by
      rw [hQdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [outputProb, ite_eq_left hx, hsamp]
    rw [h1, hf]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hall : ∑ x, outputProb U e M s ε x = ∑ x ∈ M, outputProb U e M s ε x :=
    (Finset.sum_subset (Finset.subset_univ M) fun x _ hx => by
      rw [outputProb, ite_eq_right hx]).symm
  have hf5 : f ^ 5 ≤ 1 := pow_le_one₀ hf0 hf1
  refine ⟨hout0, fun x hx => by rw [outputProb, ite_eq_right hx], ?_, fun hM => ?_⟩
  · rw [hall, hsumM]
    nlinarith [pow_nonneg hf0 5]
  rw [hsumM]
  have hpε : ε ≤ pM π M := hch.mass hM
  by_cases hbig : 1 / 4 < pM π M
  · -- step 1 succeeds with probability at least `1 − (3/4)^5`
    have hf34 : f ≤ 3 / 4 := by rw [hf]; linarith
    have : f ^ 5 ≤ (3 / 4) ^ 5 := pow_le_pow_left₀ hf0 hf34 5
    nlinarith [pow_nonneg hf0 5]
  · push Not at hbig
    -- the state space has two states
    obtain ⟨x1, hx1⟩ := hM
    have hy : ∃ y, y ∉ M := by
      by_contra hc
      push Not at hc
      have : pM π M = 1 := by
        rw [← hch.stationary.sum_eq_one, pM]
        exact Finset.sum_subset (Finset.subset_univ M) (fun y _ hy => absurd (hc y) hy)
      linarith
    obtain ⟨y1, hy1⟩ := hy
    have h2 : 2 ≤ Fintype.card X := by
      have : x1 ≠ y1 := fun h => hy1 (h ▸ hx1)
      exact Fintype.one_lt_card_iff.2 ⟨x1, y1, this⟩
    have hAC : APPROXREFL.ChainHyps P π :=
      ⟨hch.stochastic, hch.ergodic, hch.stationary, hch.reversible, h2⟩
    obtain ⟨-, -, -, hΔ0, hΔπ⟩ := hUF X P π hAC
    have h2π : 2 * Real.pi ≤ 2 ^ s * phaseGap P := (hEB (phaseGap P) hΔ0 hΔπ).1
    -- each `T`: a marked outcome with probability at least `sin²((2T+1)θ) − 1/8`
    set θ := Real.arcsin (Real.sqrt (pM π M)) with hθ
    have hq : ∀ T : ℕ, Real.sin ((2 * T + 1) * θ) ^ 2 - 1 / 8 ≤
        ‖maskM e M (finalState U s T)‖ ^ 2 := by
      intro T
      have hd := hybrid_of h6 hAC he hU T (kBits T) s h2π
      have hd' : ‖finalState U s T -
          tensor (ket 0) (encode (pairEnc e) (idealState P π M T))‖ ≤ 1 / 16 :=
        hd.trans (kBits_bound T)
      set φT := tensor (ket (0 : Qubits (T * (kBits T * s))))
        (encode (pairEnc e) (idealState P π M T)) with hφT
      have hφ1 : ‖φT‖ = 1 := by
        rw [hφT, norm_tensor, norm_ket, BACKTRACK.norm_encode, one_mul,
          norm_ideal hch.stochastic hch.stationary]
      have hbar : ‖maskM e M φT‖ ^ 2 = Real.sin ((2 * T + 1) * θ) ^ 2 := by
        rw [← sum_observe_eq, hφT, sum_observe_ideal,
          markedWeight_ideal hch.stochastic hch.stationary]
      have hb1 : ‖maskM e M φT‖ ≤ 1 := (norm_maskM_le e M φT).trans hφ1.le
      have hdiff : ‖maskM e M φT‖ - 1 / 16 ≤ ‖maskM e M (finalState U s T)‖ := by
        have h1 : ‖maskM e M φT‖ - ‖maskM e M (finalState U s T)‖ ≤
            ‖maskM e M (finalState U s T) - maskM e M φT‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        have h2 : ‖maskM e M (finalState U s T) - maskM e M φT‖ ≤ 1 / 16 := by
          rw [← maskM_sub]; exact (norm_maskM_le e M _).trans hd'
        linarith
      have := sq_lower (norm_nonneg _) (norm_nonneg _) hb1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        hdiff
      rw [hbar] at this
      linarith
    -- BBHT's average
    have hsinθ : Real.sin θ = Real.sqrt (pM π M) :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (pM π M)])
        (Real.sqrt_le_one.2 hp1)
    have hcosθ : Real.cos θ = Real.sqrt (1 - pM π M) := by
      rw [hθ, Real.cos_arcsin, Real.sq_sqrt hp0]
    have hsin2 : Real.sqrt ε ≤ Real.sin (2 * θ) := by
      rw [Real.sin_two_mul, hsinθ, hcosθ]
      have h1 : Real.sqrt ε ≤ Real.sqrt (pM π M) := Real.sqrt_le_sqrt hpε
      have h2 : Real.sqrt (3 / 4) ≤ Real.sqrt (1 - pM π M) := Real.sqrt_le_sqrt (by linarith)
      have h3 : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg ε, Real.sqrt_nonneg (pM π M), Real.sqrt_nonneg (1 - pM π M)]
    have hε0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hch.ε_pos
    have hsin2pos : 0 < Real.sin (2 * θ) := hε0.trans_le hsin2
    have hmbig : 1 / Real.sin (2 * θ) ≤ m := by
      have h1 : 1 / Real.sin (2 * θ) ≤ 1 / Real.sqrt ε :=
        one_div_le_one_div_of_le hε0 hsin2
      have h2 : 1 / Real.sqrt ε < m := by
        rw [hm, tCount]
        push_cast
        exact Nat.lt_floor_add_one _
      linarith
    have havg := (BBHTAVG.average_proof θ m (fun j => Real.sin ((2 * j + 1) * θ) ^ 2)
      (by rw [hm, tCount]; omega) hsin2pos.ne' (fun j _ => rfl)).2 hsin2pos hmbig
    have hQ8 : 1 / 8 ≤ Q := by
      rw [hQ]
      have : BBHTAVG.average m (fun j => Real.sin ((2 * j + 1) * θ) ^ 2) - 1 / 8 ≤
          ∑ T ∈ Finset.range m, (1 / (m : ℝ)) * ‖maskM e M (finalState U s T)‖ ^ 2 := by
        rw [BBHTAVG.average]
        have hc : ∑ T ∈ Finset.range m, (1 / (m : ℝ)) * (1 / 8) = 1 / 8 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
        rw [← hc, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun T _ => ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (by linarith [hq T]) (by positivity)
      linarith
    nlinarith [pow_nonneg hf0 5]

/-- **The claim `Theorem7`**, given item APPROXREFL's statement. -/
theorem theorem7 (hA : APPROXREFL.Statement) : Theorem7 :=
  theorem7_of hA.2.2.1 hA.1 hA.2.1

end

end QCertBench.MNRSSEARCH
