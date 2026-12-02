import QCertBench.AQFT.Basic

/-!
# AQFT: the approximate circuit computes Coppersmith's `(AFFT_m)` (`Formula`)

Item QFT's route (CEMM §4, de Wolf §4.5) with the deleted gates left out: on the input `|k⟩`, wire
`t`'s approximate pass leaves `(1/√2)(|0⟩ + e^{2πiθ_t}|1⟩)` on wire `t`, where
`θ_t = k_t/2 + ∑_{j+1<m} k_{t+1+j}/2^{j+2} = ∑_{t ≤ i < t+m} k_i/2^{i+1-t}` is the binary fraction
`0.k_t ⋯ k_{t+m-1}` cut after `m` bits; the SWAPs reverse the wires. The amplitude at the output
label `c` is then `(1/√2^n) exp(2πi ∑_ℓ c_ℓ θ_{n-1-ℓ})`, and `∑_ℓ c_ℓ θ_{n-1-ℓ} = 2^{-n}
∑_{n-m ≤ j+k ≤ n-1} a_j c_k 2^{j+k}` in Coppersmith's bit indexing (Coppersmith p. 3: each
`Q_JK` carries one term of the exponent).
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT Matrix

noncomputable section

variable {n : ℕ}

/-- The phase of wire `t` after its approximate pass on `|k⟩`: `∑_{t ≤ i < t+m} k_i/2^{i+1-t}`. -/
def truncPhase (m : ℕ) (k : Qubits n) (t : Fin n) : ℝ :=
  ∑ i : Fin n, if t ≤ i ∧ (i : ℕ) < t + m then ((k i : ℕ) : ℝ) / 2 ^ ((i : ℕ) + 1 - t) else 0

lemma sum_map_filter {α : Type*} (L : List α) (p : α → Bool) (f : α → ℝ) :
    ((L.filter p).map f).sum = (L.map fun a => if p a then f a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a <;> simp [h, ih]

/-- The phases of wire `t`'s approximate pass add up to `θ_t`. -/
lemma truncPhase_eq_pass {m : ℕ} (hm : 1 ≤ m) (k : Qubits n) (t : Fin n) :
    ((k t : ℕ) : ℝ) / 2 +
        (((List.finRange (n - 1 - (t : ℕ))).filter
          (fun j : Fin (n - 1 - (t : ℕ)) => decide ((j : ℕ) + 1 < m))).map
          fun j => ((k (ctrlWire t j) : ℕ) : ℝ) / 2 ^ ((j : ℕ) + 2)).sum =
      truncPhase m k t := by
  rw [sum_map_filter, ← Fin.sum_univ_def]
  have ht := t.isLt
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : Fin n, g i =
      if (t : ℕ) ≤ i ∧ (i : ℕ) < t + m then ((k i : ℕ) : ℝ) / 2 ^ ((i : ℕ) + 1 - t) else 0 :=
    ⟨fun i => if h : i < n then
        (if (t : ℕ) ≤ i ∧ i < t + m then ((k ⟨i, h⟩ : ℕ) : ℝ) / 2 ^ (i + 1 - t) else 0) else 0,
      fun i => by simp [i.isLt]⟩
  have hL : truncPhase m k t = ∑ i ∈ Finset.Ico (t : ℕ) n, g i := by
    rw [truncPhase]
    rw [show (∑ i : Fin n, if t ≤ i ∧ (i : ℕ) < t + m then
        ((k i : ℕ) : ℝ) / 2 ^ ((i : ℕ) + 1 - t) else 0) = ∑ i : Fin n, g i from
      Finset.sum_congr rfl fun i _ => by rw [hg]; simp only [Fin.le_iff_val_le_val]]
    rw [Fin.sum_univ_eq_sum_range g n, ← Finset.sum_range_add_sum_Ico _ ht.le,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        have : ¬ ((t : ℕ) ≤ i) := by omega
        by_cases hin : i < n
        · have := hg ⟨i, hin⟩
          simp only at this
          rw [this, ite_eq_right (fun h => absurd h.1 (by omega))]
        · have : ¬ (i < n) := hin
          omega,
      zero_add]
  rw [hL, Finset.sum_Ico_eq_sum_range, show n - (t : ℕ) = n - 1 - t + 1 by omega,
    Finset.sum_range_succ', add_comm]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun j => g (t + (j + 1)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (t : ℕ) + ((j : ℕ) + 1) = (ctrlWire t j : ℕ) := by
      simp only [ctrlWire]
      omega
    rw [h1, hg]
    have h2 : (ctrlWire t j : ℕ) = t + 1 + j := rfl
    have h3 : (ctrlWire t j : ℕ) + 1 - t = (j : ℕ) + 2 := by omega
    rw [h3]
    by_cases hj : (j : ℕ) + 1 < m
    · rw [ite_eq_left (by simp [hj]), ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right (by simp [hj]), ite_eq_right (fun h => absurd h.2 (by omega))]
  · have := hg t
    simp only [add_zero] at this ⊢
    rw [this, ite_eq_left ⟨le_rfl, by omega⟩, show (t : ℕ) + 1 - t = 1 by omega, pow_one]

/-- Wire `t`'s approximate pass on a product state whose wires `t, t + 1, …` hold the basis bits
of `k`: wire `t` ends in `(1/√2)(|0⟩ + e^{2πiθ_t}|1⟩)`. -/
lemma act_apass {m : ℕ} (hm : 1 ≤ m) (t : Fin n) (k : Qubits n) (w : Fin n → Fin 2 → ℂ)
    (hw : ∀ c : Fin n, t ≤ c → w c = basisVec (k c)) :
    act (Circuit.eval (fun _ g => Gate.mat g) (apass m t)) (prodState w) =
      prodState (Function.update w t (qubitPhase (truncPhase m k t))) := by
  unfold apass
  rw [Circuit.eval_cons, act_mul_apply, act_hInstr, hw t le_rfl, hadamardMat_mulVec_basisVec,
    act_controls t k w (fun j => hw _ (lt_ctrlWire t j).le), truncPhase_eq_pass hm]

lemma act_apasses_list {m : ℕ} (hm : 1 ≤ m) (k : Qubits n) :
    ∀ T : List (Fin n), T.Pairwise (· < ·) → ∀ w : Fin n → Fin 2 → ℂ,
      (∀ i, (∃ t ∈ T, t ≤ i) → w i = basisVec (k i)) →
      act (Circuit.eval (fun _ g => Gate.mat g) (T.flatMap (apass m))) (prodState w) =
        prodState (fun i => if i ∈ T then qubitPhase (truncPhase m k i) else w i) := by
  intro T
  induction T with
  | nil =>
    intro _ w _
    simp [act_one]
  | cons t T ih =>
    intro hT w hw
    rw [List.pairwise_cons] at hT
    rw [List.flatMap_cons, Circuit.eval_append, act_mul_apply,
      act_apass hm t k w fun c hc => hw c ⟨t, List.mem_cons_self, hc⟩]
    rw [ih hT.2 _ fun i ⟨t', ht', hi⟩ => by
      rw [Function.update_of_ne (fun h => by subst h; exact absurd (hT.1 t' ht') (not_lt.2 hi))]
      exact hw i ⟨t', List.mem_cons_of_mem t ht', hi⟩]
    congr 1
    funext i
    by_cases hi : i = t
    · subst hi
      have : i ∉ T := fun h => lt_irrefl i (hT.1 i h)
      simp [this]
    · simp [hi]

/-- The approximate circuit on `|k⟩`: output wire `ℓ` holds the factor of input wire `n - 1 - ℓ`. -/
lemma act_aqft_ket {m : ℕ} (hm : 1 ≤ m) (k : Qubits n) :
    act (Circuit.eval (fun _ g => Gate.mat g) (aqftCircuit n m)) (ket k) =
      prodState (fun ℓ => qubitPhase (truncPhase m k (Fin.rev ℓ))) := by
  rw [aqftCircuit_eq, Circuit.eval_append, act_mul_apply, ket_eq_prodState,
    act_apasses_list hm k _ (List.pairwise_lt_finRange n) _ fun i _ => rfl,
    act_reversal_prodState]
  congr 1
  funext ℓ
  simp

/-- `∑_ℓ c_ℓ θ_{n-1-ℓ} = 2^{-n} ∑_{n-m ≤ j+k ≤ n-1} a_j c_k 2^{j+k}`, with `a = k` the input. -/
lemma sum_truncPhase (m : ℕ) (k c : Qubits n) :
    ∑ ℓ : Fin n, ((c ℓ : ℕ) : ℝ) * truncPhase m k (Fin.rev ℓ) = (afftSum n m k c : ℝ) / 2 ^ n := by
  simp only [truncPhase, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, afftSum, Nat.cast_sum, Finset.sum_div]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  rw [Nat.cast_sum, Finset.sum_div]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun ℓ => ?_
  simp only [Fin.revPerm_apply, bit, Fin.rev_rev, Fin.le_iff_val_le_val, Fin.val_rev]
  have hi := i.isLt
  have hl := ℓ.isLt
  by_cases h : n - ((ℓ : ℕ) + 1) ≤ i ∧ (i : ℕ) < n - ((ℓ : ℕ) + 1) + m
  · have h' : n - m ≤ n - ((i : ℕ) + 1) + (n - ((ℓ : ℕ) + 1)) ∧
        n - ((i : ℕ) + 1) + (n - ((ℓ : ℕ) + 1)) ≤ n - 1 := by omega
    rw [ite_eq_left h, ite_eq_left h']
    have he : n - ((i : ℕ) + 1) + (n - ((ℓ : ℕ) + 1)) + ((i : ℕ) + 1 - (n - ((ℓ : ℕ) + 1))) = n := by
      omega
    have h2n : (2 : ℝ) ^ n = 2 ^ (n - ((i : ℕ) + 1) + (n - ((ℓ : ℕ) + 1))) *
        2 ^ ((i : ℕ) + 1 - (n - ((ℓ : ℕ) + 1))) := by
      rw [← pow_add, he]
    rw [h2n]
    push_cast
    field_simp
  · have h' : ¬ (n - m ≤ n - ((i : ℕ) + 1) + (n - ((ℓ : ℕ) + 1)) ∧
        n - ((i : ℕ) + 1) + (n - ((ℓ : ℕ) + 1)) ≤ n - 1) := by omega
    rw [ite_eq_right h, ite_eq_right h']
    simp

/-- **Cop p. 2, `(AFFT_m)`**: for `m ≥ 1` the approximate circuit computes Coppersmith's matrix. -/
theorem formula : Formula := by
  intro n m hm
  refine op_ext_ket fun k => ?_
  ext c
  rw [act_aqft_ket hm, act_ket, prodState_apply]
  change _ = afftOp n m c k
  simp only [qubitPhase_apply, afftOp, Matrix.of_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [sqrt_two_pow]
    push_cast
    rw [inv_pow]
  · simp_rw [← Complex.exp_nat_mul]
    rw [← Complex.exp_sum]
    congr 1
    have hkey := congrArg (fun x : ℝ => (x : ℂ)) (sum_truncPhase m k c)
    push_cast at hkey
    rw [mul_div_assoc, ← hkey, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring

end

end QCertBench.AQFT
