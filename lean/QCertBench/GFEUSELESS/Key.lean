import QCertBench.GFEUSELESS.ProdOp
import QCertBench.GFEUSELESS.Statement

/-!
# GFEUSELESS: the key step and Eq. (1)

GFE09 p. 2: "Each element of `G` is labeled by a product state `|α⟩` corresponding to the local
measurement outcomes. The probability of the event associated with `|α⟩` to occur is
`|⟨α|Ψ⟩|² ≤ 2^{-E_g(|Ψ⟩)} ≤ 2^{-n+δ}`. Hence `1/2 ≤ Prob(G) < |G| 2^{-n+δ}`", and Eq. (1).

* `uprob`: the run's probabilities with unnormalized vectors (each branch carries the product of
  its projections applied to `Ψ`); it agrees with CIRCUIT's sequential Born rule on unit states
  (`qprob_eq_uprob`).
* `uprob_le`: on a branch that has measured `M`, every event has probability at most
  `2^{n-|M|} · sup_α |⟨α|Ψ⟩|²` times its probability with fair coins, by induction on the tree;
  a coin gives the factor `1/2` on both sides, a measurement of a new qubit halves the factor
  `2^{n-|M|}` and is a coin on the right.
* `keyStep` (claim `KeyStep`) and `eq1` (claim `Eq1`).
-/

namespace QCertBench.GFEUSELESS

open Matrix QCertBench.CIRCUIT QCertBench.QFT
open scoped InnerProductSpace

noncomputable section

universe u

variable {n : ℕ} {Y : Type u}

open Classical in
/-- The probability of the event `E` with unnormalized vectors: a branch ending at `φ` has weight
`‖φ‖²`. -/
def uprob : Ctrl n Y → State n → (Y → ℕ → Prop) → ℝ
  | .done c y, φ, E => if E y c then ‖φ‖ ^ 2 else 0
  | .flip c k, φ, E => ∑ b, (1 / 2 : ℝ) * uprob (k b) φ (fun y T => E y (c + 1 + T))
  | .meas c q u k, φ, E => ∑ b, uprob (k b) (measOp q u b φ) (fun y T => E y (c + 1 + T))

lemma uprob_smul (S : Ctrl n Y) (a : ℂ) :
    ∀ (φ : State n) (E : Y → ℕ → Prop), uprob S (a • φ) E = ‖a‖ ^ 2 * uprob S φ E := by
  induction S with
  | done c y =>
    intro φ E
    simp only [uprob]
    split_ifs
    · rw [norm_smul, mul_pow]
    · rw [mul_zero]
  | flip c k ih =>
    intro φ E
    simp only [uprob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih]
    ring
  | meas c q u k ih =>
    intro φ E
    simp only [uprob, Finset.mul_sum, map_smul, ih]

lemma uprob_zero (S : Ctrl n Y) (E : Y → ℕ → Prop) : uprob S 0 E = 0 := by
  have h := uprob_smul S 0 0 E
  rwa [zero_smul, norm_zero, zero_pow two_ne_zero, zero_mul] at h

/-- On a unit vector, the unnormalized probability is CIRCUIT's sequential Born rule. -/
lemma qprob_eq_uprob (S : Ctrl n Y) :
    ∀ ψ : State n, ‖ψ‖ = 1 → ∀ E : Y → ℕ → Prop, S.qprob ψ E = uprob S ψ E := by
  induction S with
  | done c y =>
    intro ψ hψ E
    simp [Ctrl.qprob, uprob, hψ]
  | flip c k ih =>
    intro ψ hψ E
    simp only [Ctrl.qprob, uprob, ih _ ψ hψ]
  | meas c q u k ih =>
    intro ψ hψ E
    simp only [Ctrl.qprob, uprob]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h0 : measOp q u b ψ = 0
    · rw [CIRCUIT.prob, h0, norm_zero, zero_pow two_ne_zero, zero_mul, uprob_zero]
    · have hn : ‖measOp q u b ψ‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hpost : ‖post (measOp q u) ψ b‖ = 1 := by
        rw [post, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ hn]
      rw [ih b _ hpost, post, uprob_smul, CIRCUIT.prob, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow,
        one_mul]

/-- **The key comparison on a branch**: after the qubits `M` have been measured, every event has
probability at most `2^{n-|M|} · sup_α |⟨α|Ψ⟩|²` times its probability with fair coins. -/
theorem uprob_le (Ψ : State n) (S : Ctrl n Y) :
    ∀ (M : Finset (Fin n)) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (E : Y → ℕ → Prop),
      S.Valid M → Branch M A →
        uprob S (act (prodOp A) Ψ) E ≤ 2 ^ (n - M.card) * maxOverlap Ψ * S.coins.cprob E := by
  induction S with
  | done c y =>
    intro M A E _ hA
    simp only [uprob, Ctrl.coins, Ctrl.cprob]
    split_ifs
    · rw [mul_one]
      have hle : M.card ≤ n := by simpa using M.card_le_univ
      exact norm_sq_branch_le Ψ (n - M.card) M A (by omega) hA
    · rw [mul_zero]
  | flip c k ih =>
    intro M A E hV hA
    simp only [uprob, Ctrl.coins, Ctrl.cprob, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h := ih b M A (fun y T => E y (c + 1 + T)) (hV b) hA
    calc (1 / 2 : ℝ) * uprob (k b) (act (prodOp A) Ψ) (fun y T => E y (c + 1 + T))
        ≤ (1 / 2 : ℝ) * (2 ^ (n - M.card) * maxOverlap Ψ *
            (k b).coins.cprob (fun y T => E y (c + 1 + T))) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 2 ^ (n - M.card) * maxOverlap Ψ *
            ((1 / 2 : ℝ) * (k b).coins.cprob (fun y T => E y (c + 1 + T))) := by ring
  | meas c q u k ih =>
    intro M A E hV hA
    obtain ⟨hq, hk⟩ := hV
    have hlt : M.card < n := by
      have h := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ M) |>.2
        ⟨q, Finset.mem_univ q, hq⟩)
      simpa using h
    have h2 : (2 : ℝ) ^ (n - M.card) = 2 * 2 ^ (n - (insert q M).card) := by
      rw [Finset.card_insert_of_notMem hq, ← pow_succ']
      congr 1
      omega
    simp only [uprob, Ctrl.coins, Ctrl.cprob, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [measOp_act_prodOp q u b A (hA.1 q hq)]
    have h := ih b (insert q M) _ (fun y T => E y (c + 1 + T)) (hk b) (branch_insert hA hq u b)
    calc uprob (k b) (act (prodOp (Function.update A q (colProj u b))) Ψ)
          (fun y T => E y (c + 1 + T))
        ≤ 2 ^ (n - (insert q M).card) * maxOverlap Ψ *
            (k b).coins.cprob (fun y T => E y (c + 1 + T)) := h
      _ = 2 ^ (n - M.card) * maxOverlap Ψ *
            ((1 / 2 : ℝ) * (k b).coins.cprob (fun y T => E y (c + 1 + T))) := by
          rw [h2]
          ring

/-- **The key step** (claim `KeyStep`, GFE09 p. 2). -/
theorem keyStep : KeyStep := by
  intro n Ψ Y S E hΨ hV
  rw [qprob_eq_uprob S Ψ hΨ E, two_rpow_neg_geomMeasure hΨ]
  have h := uprob_le Ψ S ∅ (fun _ => 1) E hV branch_empty
  rwa [prodOp_one, act_one, one_apply_eq_self, Finset.card_empty, Nat.sub_zero] at h

/-- **GFE09 Eq. (1)** (claim `Eq1`). -/
theorem eq1 : Eq1 := by
  intro n Ψ δ Y S E hΨ hE hV hq
  have hk := keyStep n Ψ Y S E hΨ hV
  rw [two_rpow_neg_geomMeasure hΨ] at hk
  have hs := maxOverlap_lt hΨ hE
  have hs0 := maxOverlap_pos hΨ
  have h2n : (2 : ℝ) ^ n * (2 : ℝ) ^ (δ - n) = (2 : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hp : 0 < S.coins.cprob E := by
    by_contra h0
    have h := not_lt.1 h0
    have : (2 : ℝ) ^ n * maxOverlap Ψ * S.coins.cprob E ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hlt : (1 : ℝ) / 2 < 2 ^ δ * S.coins.cprob E := by
    calc (1 : ℝ) / 2 ≤ 2 ^ n * maxOverlap Ψ * S.coins.cprob E := hq.trans hk
      _ < 2 ^ n * 2 ^ (δ - n) * S.coins.cprob E :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs hpos) hp
      _ = 2 ^ δ * S.coins.cprob E := by rw [h2n]
  have hδ : (2 : ℝ) ^ (-δ - 1) = 1 / (2 * 2 ^ δ) := by
    rw [show -δ - 1 = -(δ + 1) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_add_one (by norm_num)]
    ring
  rw [hδ, div_lt_iff₀ (by positivity)]
  linarith

end

end QCertBench.GFEUSELESS
