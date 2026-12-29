import QAlgLib.LIUUSYN.MainPart2
import QAlgLib.LIUUSYN.Arith3

/-!
# LIUUSYN, part 3: the two loops of Algorithm 4

Stage I (the levels) and Stage II (the corrections) of Algorithm 4 (p. 23), each as a run that
chooses, at every step, data with part 2's bounds for the current ideal product. App. E2 "Level
contraction" (pp. 23–24) gives the invariant `‖U − W_l‖ ≤ ε_l` of the levels; "Corrections and
stopping" (p. 24) gives the invariant of the corrections: the next factor `2C_A√D‖G₀‖log(8N)` is at
most `A_j`, with `A_{j+1} = A_j/N²` ((E12)).
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Running a list of stages -/

/-- The product of a list of stages applied from `W₀`, the first stage first. -/
def runFrom {n : ℕ} (W₀ : Op n) (sts : List (Stage n)) : Op n :=
  sts.foldl (fun W st => st.update W) W₀

lemma planProd_eq {n : ℕ} (sts : List (Stage n)) : planProd sts = runFrom 1 sts := rfl

lemma runFrom_append {n : ℕ} (W₀ : Op n) (l₁ l₂ : List (Stage n)) :
    runFrom W₀ (l₁ ++ l₂) = runFrom (runFrom W₀ l₁) l₂ := by
  unfold runFrom
  rw [List.foldl_append]

lemma runFrom_range_succ {n : ℕ} (W₀ : Op n) (f : ℕ → Stage n) (k : ℕ) :
    runFrom W₀ ((List.range (k + 1)).map f) = (f k).update (runFrom W₀ ((List.range k).map f)) := by
  rw [List.range_succ, List.map_append, runFrom_append]
  rfl

instance stageNonempty (n : ℕ) : Nonempty (Stage n) :=
  ⟨⟨0, 1, 0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩

/-- **A run**: at step `k`, a stage that satisfies `P k W` for the current product `W` (chosen when
one exists). -/
def greedyW {n : ℕ} (W₀ : Op n) (P : ℕ → Op n → Stage n → Prop) : ℕ → Op n
  | 0 => W₀
  | k + 1 => (Classical.epsilon (P k (greedyW W₀ P k))).update (greedyW W₀ P k)

/-- The stage chosen at step `k`. -/
def greedySt {n : ℕ} (W₀ : Op n) (P : ℕ → Op n → Stage n → Prop) (k : ℕ) : Stage n :=
  Classical.epsilon (P k (greedyW W₀ P k))

lemma runFrom_greedy {n : ℕ} (W₀ : Op n) (P : ℕ → Op n → Stage n → Prop) (k : ℕ) :
    runFrom W₀ ((List.range k).map (greedySt W₀ P)) = greedyW W₀ P k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runFrom_range_succ, ih]
    rfl

/-- **The invariant of a run**: if `Inv` holds at the start, every step `k < K` with `Inv k W` has a
stage with `P k W`, and such a stage gives `Inv (k + 1)`, then the run keeps `Inv` and every chosen
stage satisfies `P`. -/
lemma greedy_inv {n : ℕ} (W₀ : Op n) (P : ℕ → Op n → Stage n → Prop) (Inv : ℕ → Op n → Prop)
    (K : ℕ) (h0 : Inv 0 W₀) (hex : ∀ k W, k < K → Inv k W → ∃ st, P k W st)
    (hstep : ∀ k W st, k < K → Inv k W → P k W st → Inv (k + 1) (st.update W)) :
    ∀ k, k ≤ K → Inv k (greedyW W₀ P k) ∧
      (k < K → P k (greedyW W₀ P k) (greedySt W₀ P k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨h0, fun hk => Classical.epsilon_spec (hex 0 W₀ hk h0)⟩
  | succ k ih =>
    intro hk
    obtain ⟨hinv, hP⟩ := ih (by omega)
    have hPk := hP (by omega)
    have hinv' : Inv (k + 1) (greedyW W₀ P (k + 1)) := hstep k _ _ (by omega) hinv hPk
    exact ⟨hinv', fun hk' => Classical.epsilon_spec (hex (k + 1) _ hk' hinv')⟩

/-! ## The residual -/

lemma expI_pLog {n : ℕ} {R : Op n} (hR : R ∈ unitaryGroup (Qubits n) ℂ) :
    QDRIFT.expI (pLog R) 1 = R := by
  rw [expI_one, exp_pLog hR]

/-- `‖UW† − I‖ = ‖U − W‖` for unitary `W`. -/
lemma norm_residual_sub_one {n : ℕ} {U W : Op n} (hW : W ∈ unitaryGroup (Qubits n) ℂ) :
    ‖U * Wᴴ - 1‖ = ‖U - W‖ := by
  have hWW : Wᴴ * W = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hW
  have h : U - W = (U * Wᴴ - 1) * W := by
    rw [sub_mul, mul_assoc, hWW, mul_one, one_mul]
  rw [h, CStarRing.norm_mul_mem_unitary _ hW]

/-- The traceless part of the principal logarithm of the residual: `‖H₀‖ ≤ π‖U − W‖` and
`‖H₀‖ ≤ 2π` (part 1's `ResidualData`). -/
lemma norm_traceless_pLog {n : ℕ} {U W : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hW : W ∈ unitaryGroup (Qubits n) ℂ) :
    ‖traceless (pLog (U * Wᴴ))‖ ≤ Real.pi * ‖U - W‖ ∧
      ‖traceless (pLog (U * Wᴴ))‖ ≤ 2 * Real.pi := by
  have hR := unitary_residual hU hW
  obtain ⟨-, hdata⟩ := residualData n (U * Wᴴ) hR
  obtain ⟨h1, h2, -, -, -, -, h3⟩ :=
    hdata (pLog (U * Wᴴ)) (pLog_isHermitian _) (principalRange_pLog hR) (expI_pLog hR)
  rw [norm_residual_sub_one hW] at h1
  constructor <;> linarith

/-! ## Stage I: the levels -/

/-- What a level's chosen stage satisfies (App. E2 "Level contraction"). -/
def LevelOK (CA c : ℝ) (β τ B : ℕ) (s : ℕ → ℕ) (U : Op (β + τ)) (l : ℕ) (W : Op (β + τ))
    (st : Stage (β + τ)) : Prop :=
  LevelGoodStage CA c (β + τ) β τ B (s l) (aL l) st ∧
    st.update W ∈ unitaryGroup (Qubits (β + τ)) ℂ ∧ ‖U - st.update W‖ ≤ epsL l

/-- The invariant of the levels: `W_{−1} = I` and `‖U − W_{l−1}‖ ≤ ε_{l−1}`. -/
def LevelInv {β τ : ℕ} (U : Op (β + τ)) (l : ℕ) (W : Op (β + τ)) : Prop :=
  W ∈ unitaryGroup (Qubits (β + τ)) ℂ ∧ (l = 0 → W = 1) ∧ ∀ k, l = k + 1 → ‖U - W‖ ≤ epsL k

/-- **One level exists** (App. E2, p. 23: "Initially `‖H₀^{(0)}‖ ≤ 2π = a₀`; for `l ≥ 1`, the
induction hypothesis … giving `‖H₀^{(l)}‖ ≤ 2‖H^{(l)}‖ ≤ πϵ_{l−1} < a_l`"), by part 2's `LevelStep`. -/
lemma level_exists {CA c : ℝ} (hLS : LevelStep CA c) {β τ B : ℕ} {s : ℕ → ℕ}
    {U : Op (β + τ)} (hU : U ∈ unitaryGroup (Qubits (β + τ)) ℂ) (l : ℕ) (W : Op (β + τ))
    (hinv : LevelInv U l W) (hs1 : 1 ≤ s l) (hsN : (s l : ℝ) ≤ 2 ^ (β + τ))
    (hsz : (s l : ℝ) * zeta (β + τ) * Real.log (8 * 2 ^ (β + τ)) ^ 2 ≤ 2 ^ β / CA ^ 2)
    (hsz' : (s l : ℝ) * zeta (β + τ) ≤ 2 ^ β) (hB : 3 * (β + τ) + 3 ≤ B)
    (hE1 : 9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) /
      2 ^ B ≤ 1 / ((2 : ℝ) ^ (β + τ)) ^ 2) :
    ∃ st, LevelOK CA c β τ B s U l W st := by
  obtain ⟨hW, hW0, hWk⟩ := hinv
  have hR := unitary_residual hU hW
  set H := pLog (U * Wᴴ) with hHdef
  obtain ⟨hpi, h2pi⟩ := norm_traceless_pLog hU hW
  have ha : ‖traceless H‖ ≤ aL l := by
    cases l with
    | zero => simpa [aL] using h2pi
    | succ k =>
      have hk := hWk k rfl
      have h1 : Real.pi * ‖U - W‖ ≤ Real.pi * epsL k :=
        mul_le_mul_of_nonneg_left hk Real.pi_pos.le
      exact hpi.trans (h1.trans (pi_eps_le_aL k))
  obtain ⟨Q, σ, Nq, α, K, t, Ub, hQ, hQc, -, hσ, hNq, hu, hsum, hWu, herr⟩ :=
    hLS β τ B (s l) U W H (aL l) (epsL l) hU hW (pLog_isHermitian _) (principalRange_pLog hR)
      (expI_pLog hR) ha (epsL_pos' l) (epsL_le' l) (aL_le_eps l) hs1 hsN hsz hsz' hB hE1
  exact ⟨⟨scalarPhase H, Q, σ + 1, α, Nq, K, t, Ub⟩, ⟨⟨hQ, hQc, hu⟩, ⟨σ, rfl, hσ⟩, hNq, hsum⟩,
    hWu, herr⟩

lemma level_step {CA c : ℝ} {β τ B : ℕ} {s : ℕ → ℕ} {U : Op (β + τ)} (l : ℕ) (W : Op (β + τ))
    (st : Stage (β + τ)) (h : LevelOK CA c β τ B s U l W st) : LevelInv U (l + 1) (st.update W) :=
  ⟨h.2.1, fun h' => absurd h' (Nat.succ_ne_zero l), fun k hk => by
    have : k = l := by omega
    rw [this]
    exact h.2.2⟩

/-! ## Stage II: the corrections -/

/-- What a correction's chosen stage satisfies (App. E2 "Corrections and stopping"): part 2's data,
`0 ≤ α ≤ A_j`, and `‖U − W^{(j)}‖ ≤ ρ_j ≤ 16παb2^{−B}`. -/
def CorrOK (c : ℝ) (β τ B : ℕ) (A : ℕ → ℝ) (U : Op (β + τ)) (j : ℕ) (W : Op (β + τ))
    (st : Stage (β + τ)) : Prop :=
  CorrGoodStage c (β + τ) β τ B st ∧ 0 ≤ st.α ∧ st.α ≤ A j ∧
    st.update W ∈ unitaryGroup (Qubits (β + τ)) ℂ ∧
    ‖U - st.update W‖ ≤ 16 * Real.pi * 2 ^ τ / 2 ^ B * st.α

/-- The invariant of the corrections: the factor bound `2C_A√D‖G₀‖log(8N)` of the next correction
is at most `A_j`. -/
def CorrInv (CA : ℝ) {β τ : ℕ} (A : ℕ → ℝ) (U : Op (β + τ)) (j : ℕ) (W : Op (β + τ)) : Prop :=
  W ∈ unitaryGroup (Qubits (β + τ)) ℂ ∧
    2 * CA * Real.sqrt (2 ^ β) * ‖traceless (pLog (U * Wᴴ))‖ * Real.log (8 * 2 ^ (β + τ)) ≤ A j

lemma segProd_one {n : ℕ} (K : Op n) (t : ℝ) :
    segProd (fun _ : Fin 1 => K) (fun _ => t) = QDRIFT.expI K t := by
  simp [segProd, LIUQDRIFT.orderedProd]

lemma segProd_zero {n : ℕ} (K : Fin 0 → Op n) (t : Fin 0 → ℝ) : segProd K t = 1 := rfl

/-- **One correction exists** (p. 22, Algorithm 4 lines 21–28 and App. E2 "Corrections and
stopping", p. 24): for `G_{0,j} ≠ 0` by part 2's `CorrectionStep`; for `G_{0,j} = 0`, "`P^c_j = I`,
`G̃_j = 0`, and `α_j = ρ_j = 0`. Then the scalar phase alone gives `W^{(j)} = U`". -/
lemma corr_exists {CA : ℝ} (hCS : CorrectionStep CA cc2) {β τ B : ℕ} (A : ℕ → ℝ)
    {U : Op (β + τ)} (hU : U ∈ unitaryGroup (Qubits (β + τ)) ℂ) (j : ℕ) (W : Op (β + τ))
    (hinv : CorrInv CA A U j W) (hB : 3 * (β + τ) + 3 ≤ B) (hA : 0 ≤ A j) :
    ∃ st, CorrOK cc2 β τ B A U j W st := by
  obtain ⟨hW, hbound⟩ := hinv
  have hR := unitary_residual hU hW
  set G := pLog (U * Wᴴ) with hGdef
  have hG := pLog_isHermitian (U * Wᴴ)
  have hP := principalRange_pLog hR
  have hexp := expI_pLog hR
  by_cases h0 : traceless G = 0
  · -- the phase alone
    obtain ⟨-, hdata⟩ := residualData (β + τ) (U * Wᴴ) hR
    obtain ⟨-, -, -, -, hRdec, -, -⟩ := hdata G hG hP hexp
    rw [h0, expI_zero_one] at hRdec
    have hWW : Wᴴ * W = 1 := by
      rw [← star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 hW
    have hUW : U = eI (scalarPhase G) • W := by
      calc U = U * Wᴴ * W := by rw [mul_assoc, hWW, mul_one]
        _ = eI (scalarPhase G) • W := by rw [hRdec, Matrix.smul_mul, one_mul]
    let st : Stage (β + τ) := ⟨scalarPhase G, 1, (β + 1) + 1, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
    have hupd : st.update W = U := by
      show nextProd (scalarPhase G) 1 (segProd (Fin.elim0 : Fin 0 → Op (β + τ)) Fin.elim0) W = U
      rw [segProd_zero]
      unfold nextProd
      rw [realOp_one_eq, transpose_one, one_mul, mul_one, one_mul, ← hUW]
    refine ⟨st, ⟨⟨by simp [st], basisCircuits_one (β + τ), fun u => Fin.elim0 u⟩, rfl,
      Nat.zero_le 1, fun u => Fin.elim0 u⟩, le_rfl, hA, ?_, ?_⟩
    · rw [hupd]
      exact hU
    · rw [hupd, sub_self, norm_zero]
      show (0 : ℝ) ≤ 16 * Real.pi * 2 ^ τ / 2 ^ B * 0
      rw [mul_zero]
  · obtain ⟨Q, α, Gt, Ub, hQ, hQc, hα, hαle, hGt, hUb, hcost, hρ, hWu, herr⟩ :=
      hCS β τ B U W G hU hW hG hP hexp h0 hB
    let st : Stage (β + τ) :=
      ⟨scalarPhase G, Q, (β + 1) + 1, α, 1, fun _ => Gt, fun _ => 1, fun _ => Ub⟩
    have hupd : st.update W = nextProd (scalarPhase G) Q (QDRIFT.expI Gt 1) W := by
      show nextProd (scalarPhase G) Q (segProd (fun _ : Fin 1 => Gt) (fun _ => (1 : ℝ))) W = _
      rw [segProd_one]
    refine ⟨st, ⟨⟨hQ, hQc, fun _ => ⟨hGt, zero_le_one, hUb, hcost⟩⟩, rfl, le_rfl, fun _ => rfl⟩,
      hα.le, hαle.trans hbound, ?_, ?_⟩
    · rw [hupd]
      exact hWu
    · rw [hupd]
      refine herr.trans (hρ.trans (le_of_eq ?_))
      show 16 * Real.pi * α * 2 ^ τ / 2 ^ B = 16 * Real.pi * 2 ^ τ / 2 ^ B * α
      ring

/-- **(E12)** (p. 24): a correction's stage gives the invariant at `j + 1` with `A_{j+1} = A_j/N²`. -/
lemma corr_step {CA : ℝ} (hCA : 1 ≤ CA) {β τ B : ℕ} (hBw : B = wordLength CA (β + τ))
    (A : ℕ → ℝ) (hAs : ∀ j, A (j + 1) = A j / ((2 : ℝ) ^ (β + τ)) ^ 2) {U : Op (β + τ)}
    (hU : U ∈ unitaryGroup (Qubits (β + τ)) ℂ) (j : ℕ) (W : Op (β + τ)) (st : Stage (β + τ))
    (h : CorrOK cc2 β τ B A U j W st) : CorrInv CA A U (j + 1) (st.update W) := by
  obtain ⟨-, hα0, hαA, hWu, herr⟩ := h
  refine ⟨hWu, ?_⟩
  obtain ⟨hpi, -⟩ := norm_traceless_pLog hU hWu
  have hg : ‖traceless (pLog (U * (st.update W)ᴴ))‖ ≤
      Real.pi * (16 * Real.pi * 2 ^ τ / 2 ^ wordLength CA (β + τ) * st.α) := by
    rw [← hBw]
    exact hpi.trans (mul_le_mul_of_nonneg_left herr Real.pi_pos.le)
  have h1 := e12_step hCA β τ hα0 hg
  rw [hAs]
  have hN : (0 : ℝ) < ((2 : ℝ) ^ (β + τ)) ^ 2 := by positivity
  exact h1.trans (div_le_div_of_nonneg_right hαA hN.le)

end

end QAlgLib.LIUUSYN
