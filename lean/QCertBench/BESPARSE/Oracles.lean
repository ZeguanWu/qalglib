import QCertBench.BESPARSE.Gates

/-!
# BESPARSE: what the printed oracle actions give

From the hypotheses `IsRowIndexOracle`, `IsColIndexOracle` (with the sparsity hypotheses): maps `ρ`,
`σ` on the labels `κ ∈ [s]` (`kset`) with `O_r|i⟩|κ⟩ = |i⟩|ρ_iκ⟩` and `O_c|κ⟩|j⟩ = |σ_jκ⟩|j⟩`, and, for
a nonzero entry `A_ij`, exactly one `κ ∈ [s_r]` with `ρ_iκ = j` and exactly one `κ ∈ [s_c]` with
`σ_jκ = i`. This is the counting behind GSLW's "It is easy to see that
`⟨0|^{w+2}⟨i|V_L†V_R|0⟩^{w+2}|j⟩ = 1/√(s_r s_c)` if `a_ij ≠ 0`": a padded index `k + 2^w` is never an
index `j < 2^w`, and the list of nonzero entries names each one once.
-/

namespace QCertBench.BESPARSE

open QCertBench.CIRCUIT QCertBench.Sparse Matrix

noncomputable section

variable {w : ℕ}

/-- The index found at a position `k`, as a number below `2^w`, names the `k`-th listed entry. -/
private lemma unique_of_gslwIndex {v : Qubits w → ℂ} {pos : ℕ → Qubits w} {s : ℕ}
    (hlist : ListsNonzeros v pos) (hN : nnz v ≤ s) (j : Qubits w) (hj : v j ≠ 0) :
    ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ s ∧ k₀ < 2 ^ (1 + w) ∧ gslwIndex v pos k₀ = toNat j ∧
      ∀ k, 1 ≤ k → gslwIndex v pos k = toNat j → k = k₀ := by
  obtain ⟨-, hinj, hsurj⟩ := hlist
  obtain ⟨k₀, hk1, hk2, hpk⟩ := hsurj j hj
  have hNw := nnz_le v
  have hpow : 2 ^ (1 + w) = 2 * 2 ^ w := by rw [pow_add, pow_one]
  refine ⟨k₀, hk1, by omega, by omega, by rw [gslwIndex, if_pos hk2, hpk], fun k hk h => ?_⟩
  rw [gslwIndex] at h
  split_ifs at h with hle
  · have hpj : pos k = j := toNat_injective h
    exact hinj _ _ hk hle hk1 hk2 (hpj.trans hpk.symm)
  · have := toNat_lt j
    omega

/-- **The row oracle on `[s_r]`**: `O_r|idx i⟩|κ⟩ = |idx i⟩|ρ_iκ⟩`, and for `A_ij ≠ 0` exactly one
`κ ∈ [s_r]` has `ρ_iκ = idx j`. -/
lemma rowOracle_spec {s : ℕ} {A : Op w} {O : Op ((1 + w) + (1 + w))} (hs : IsRowSparse s A)
    (h : IsRowIndexOracle s A O) :
    ∃ ρ : Qubits w → Qubits (1 + w) → Qubits (1 + w),
      (∀ i κ, κ ∈ kset (1 + w) s →
        act O (ket (Fin.append (idx i) κ)) = ket (Fin.append (idx i) (ρ i κ))) ∧
      ∀ i j, A i j ≠ 0 → ∃ κ₀ ∈ kset (1 + w) s, ρ i κ₀ = idx j ∧
        ∀ κ ∈ kset (1 + w) s, ρ i κ = idx j → κ = κ₀ := by
  obtain ⟨-, pos, hlist, hO⟩ := h
  have hex : ∀ i κ, ∃ ρ : Qubits (1 + w), κ ∈ kset (1 + w) s →
      toNat ρ = gslwIndex (fun j => A i j) (pos i) (toNat κ) ∧
        act O (ket (Fin.append (idx i) κ)) = ket (Fin.append (idx i) ρ) := by
    intro i κ
    by_cases hκ : κ ∈ kset (1 + w) s
    · obtain ⟨κ', ρ, hκ', hρ, hact⟩ := hO i (toNat κ) (mem_kset.1 hκ).1 (mem_kset.1 hκ).2
      obtain rfl : κ' = κ := toNat_injective hκ'
      exact ⟨ρ, fun _ => ⟨hρ, hact⟩⟩
    · exact ⟨0, fun h => absurd h hκ⟩
  choose ρ hρ using hex
  refine ⟨ρ, fun i κ hκ => (hρ i κ hκ).2, fun i j hij => ?_⟩
  obtain ⟨k₀, hk1, hk2, hk3, hg, huniq⟩ := unique_of_gslwIndex (hlist i) (hs i) j hij
  obtain ⟨κ₀, hκ₀⟩ := exists_toNat_eq hk3
  have hκ₀K : κ₀ ∈ kset (1 + w) s := mem_kset.2 ⟨by omega, by omega⟩
  refine ⟨κ₀, hκ₀K, toNat_injective ?_, fun κ hκ hρκ => toNat_injective ?_⟩
  · rw [(hρ i κ₀ hκ₀K).1, toNat_idx, hκ₀, hg]
  · have h1 := (hρ i κ hκ).1
    rw [hρκ, toNat_idx] at h1
    rw [hκ₀]
    exact huniq _ (mem_kset.1 hκ).1 h1.symm

/-- **The column oracle on `[s_c]`**: `O_c|κ⟩|idx j⟩ = |σ_jκ⟩|idx j⟩`, and for `A_ij ≠ 0` exactly one
`κ ∈ [s_c]` has `σ_jκ = idx i`. -/
lemma colOracle_spec {s : ℕ} {A : Op w} {O : Op ((1 + w) + (1 + w))} (hs : IsColSparse s A)
    (h : IsColIndexOracle s A O) :
    ∃ σ : Qubits w → Qubits (1 + w) → Qubits (1 + w),
      (∀ j κ, κ ∈ kset (1 + w) s →
        act O (ket (Fin.append κ (idx j))) = ket (Fin.append (σ j κ) (idx j))) ∧
      ∀ i j, A i j ≠ 0 → ∃ κ₀ ∈ kset (1 + w) s, σ j κ₀ = idx i ∧
        ∀ κ ∈ kset (1 + w) s, σ j κ = idx i → κ = κ₀ := by
  obtain ⟨-, pos, hlist, hO⟩ := h
  have hex : ∀ j κ, ∃ ρ : Qubits (1 + w), κ ∈ kset (1 + w) s →
      toNat ρ = gslwIndex (fun i => A i j) (pos j) (toNat κ) ∧
        act O (ket (Fin.append κ (idx j))) = ket (Fin.append ρ (idx j)) := by
    intro j κ
    by_cases hκ : κ ∈ kset (1 + w) s
    · obtain ⟨κ', ρ, hκ', hρ, hact⟩ := hO j (toNat κ) (mem_kset.1 hκ).1 (mem_kset.1 hκ).2
      obtain rfl : κ' = κ := toNat_injective hκ'
      exact ⟨ρ, fun _ => ⟨hρ, hact⟩⟩
    · exact ⟨0, fun h => absurd h hκ⟩
  choose σ hσ using hex
  refine ⟨σ, fun j κ hκ => (hσ j κ hκ).2, fun i j hij => ?_⟩
  obtain ⟨k₀, hk1, hk2, hk3, hg, huniq⟩ := unique_of_gslwIndex (hlist j) (hs j) i hij
  obtain ⟨κ₀, hκ₀⟩ := exists_toNat_eq hk3
  have hκ₀K : κ₀ ∈ kset (1 + w) s := mem_kset.2 ⟨by omega, by omega⟩
  refine ⟨κ₀, hκ₀K, toNat_injective ?_, fun κ hκ hσκ => toNat_injective ?_⟩
  · rw [(hσ j κ₀ hκ₀K).1, toNat_idx, hκ₀, hg]
  · have h1 := (hσ j κ hκ).1
    rw [hσκ, toNat_idx] at h1
    rw [hκ₀]
    exact huniq _ (mem_kset.1 hκ).1 h1.symm

/-- **The printed oracles force `s ≤ 2^w`**, so `D_s` exists on `w + 1` qubits (`s < 2^{w+1}`). -/
lemma lt_of_rowOracle {s : ℕ} {A : Op w} {O : Op ((1 + w) + (1 + w))} (h : IsRowIndexOracle s A O)
    (hs : 1 ≤ s) : s < 2 ^ (1 + w) := by
  obtain ⟨-, _, -, hO⟩ := h
  obtain ⟨κ, -, hκ, -, -⟩ := hO 0 s hs le_rfl
  rw [← hκ]
  exact toNat_lt κ

lemma lt_of_colOracle {s : ℕ} {A : Op w} {O : Op ((1 + w) + (1 + w))} (h : IsColIndexOracle s A O)
    (hs : 1 ≤ s) : s < 2 ^ (1 + w) := by
  obtain ⟨-, _, -, hO⟩ := h
  obtain ⟨κ, -, hκ, -, -⟩ := hO 0 s hs le_rfl
  rw [← hκ]
  exact toNat_lt κ

/-- The sum of the amplitudes `1/√s` over the labels in `[s]` with a property held by exactly one of
them is `1/√s`. -/
lemma sum_unif_unique {n s : ℕ} (p : Qubits n → Prop) [DecidablePred p] {κ₀ : Qubits n}
    (h0 : κ₀ ∈ kset n s) (hp : p κ₀) (huniq : ∀ κ ∈ kset n s, p κ → κ = κ₀) :
    ∑ κ, unif n s κ * (if p κ then 1 else 0) = ((Real.sqrt s : ℝ) : ℂ)⁻¹ := by
  rw [Finset.sum_eq_single κ₀]
  · rw [unif, if_pos h0, if_pos hp, mul_one]
  · intro κ _ hκ
    by_cases hK : κ ∈ kset n s
    · rw [if_neg fun h => hκ (huniq κ hK h), mul_zero]
    · rw [unif, if_neg hK, zero_mul]
  · simp

end

end QCertBench.BESPARSE
