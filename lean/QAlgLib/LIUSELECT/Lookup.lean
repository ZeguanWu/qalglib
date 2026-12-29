import QAlgLib.LIUSELECT.Frame
import QAlgLib.BOOLORCL.Lookup
import QAlgLib.BOOLORCL.Count

/-!
# LIUSELECT, part 1: the table lookup (proof)

Liu26 p. 18: "Lemma 1 loads and erases this table at cost `O(d√(MB))`, following the lookup
scheme in [7, Lemma 4.1]." Item `BOOLORCL`'s lookup circuit (`exists_lookup`, the select–swap
scheme with the address split into `h` high and `k` low bits) XORs `f(x)` into `r` output wires,
placed on any wires of a larger register, with clean ancillas. With item `BOOLORCL`'s choice of
`k` (`lowBits`, `split_le`) its T-count and its ancillas are `O(√(r 2^μ) + r)`, as in item
`TANPROD`'s `lookup_le`. `lookup_placed` states it with the placement free, so that the circuits
of this item can put the address, the table and the ancillas on their own wires.
-/

namespace QAlgLib.LIUSELECT

open QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

/-- **The lookup on any wires**: one constant `c`; for all `μ` and `r ≥ 1` an ancilla type and a
T-count, both at most `c(√(r 2^μ) + r)`, such that for every table `f` and every injective placement
of the address, the output and the ancillas there is a program with that T-count that XORs
`f(x)` into the output wires when the ancillas are clean. -/
theorem lookup_placed : ∃ c : ℝ, 0 ≤ c ∧ ∀ (μ r : ℕ), 1 ≤ r → ∃ (AL : Type) (_ : Fintype AL),
    (Fintype.card AL : ℝ) ≤ c * (Real.sqrt ((r : ℝ) * 2 ^ μ) + r) ∧
    ∃ ℓ : ℕ, (ℓ : ℝ) ≤ c * (Real.sqrt ((r : ℝ) * 2 ^ μ) + r) ∧
    ∀ (f : Qubits μ → Qubits r) (N : ℕ) (w : Fin μ ⊕ Fin r ⊕ AL → Fin N),
      Function.Injective w →
      ∃ C : Program N, tCount C = ℓ ∧ ∀ y : Qubits N, (∀ a, y (w (.inr (.inr a))) = 0) →
        Maps C y (y + ∑ j, (Pi.single (w (.inr (.inl j))) (f (fun i => y (w (.inl i))) j) :
          Qubits N)) := by
  refine ⟨189, by norm_num, fun μ r hr => ?_⟩
  have hs := Real.sqrt_nonneg ((r : ℝ) * 2 ^ μ)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨h, k, hμ, hX⟩ : ∃ h k : ℕ, h + k = μ ∧
      ((2 ^ h + r * 2 ^ k : ℕ) : ℝ) ≤ 3 * (Real.sqrt ((r : ℝ) * 2 ^ μ) + r) := by
    rcases le_or_gt r (2 ^ μ) with hrn | hrn
    · refine ⟨μ - lowBits μ r, lowBits μ r, Nat.sub_add_cancel (lowBits_le hr hrn), ?_⟩
      have := split_le hr hrn
      push_cast
      linarith
    · refine ⟨μ, 0, add_zero μ, ?_⟩
      have h1 : ((2 ^ μ : ℕ) : ℝ) < r := by exact_mod_cast hrn
      push_cast at h1 ⊢
      linarith
  subst hμ
  obtain ⟨A₁, _, q₁, hA₁, hq₁, i₁⟩ := exists_indicator h
  obtain ⟨A₂, _, q₂, hA₂, hq₂, i₂⟩ := exists_indicator k
  have hQ : 2 ^ k ≤ r * 2 ^ k := Nat.le_mul_of_pos_left _ hr
  have hcard : Fintype.card (LookupAnc h k r A₁ A₂) =
      2 ^ h + 2 ^ k + 2 ^ k * r + Fintype.card A₁ + Fintype.card A₂ := by
    simp [LookupAnc, Fintype.card_sum, Fintype.card_prod]
    ring
  refine ⟨LookupAnc h k r A₁ A₂, inferInstance, ?_, (2 * q₁ + 2 * q₂ + 2 ^ k * r) * 7, ?_, ?_⟩
  · have h1 : Fintype.card (LookupAnc h k r A₁ A₂) ≤ 4 * (2 ^ h + r * 2 ^ k) := by
      rw [hcard, mul_comm (2 ^ k) r]
      omega
    have h2 : (Fintype.card (LookupAnc h k r A₁ A₂) : ℝ) ≤ 4 * ((2 ^ h + r * 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast h1
    nlinarith
  · have h1 : (2 * q₁ + 2 * q₂ + 2 ^ k * r) * 7 ≤ 63 * (2 ^ h + r * 2 ^ k) := by
      rw [mul_comm (2 ^ k) r]
      omega
    have h2 : (((2 * q₁ + 2 * q₂ + 2 ^ k * r) * 7 : ℕ) : ℝ) ≤ 63 * ((2 ^ h + r * 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast h1
    nlinarith
  · intro f N w hw
    exact exists_lookup i₁ i₂ f w hw

end

end QAlgLib.LIUSELECT
