import QCertBench.BKDEPTH.Statement

/-!
# BKDEPTH: operators acting on some wires (for Lemma 8.10)

The light-cone argument behind BK09 Lemma 8.10 (p. 27: "the state of the last output qubit depends on
every input qubit") is written in the Heisenberg picture. An operator `A` on `n` qubits **acts on the
wires `S`** (`SuppOn S A`) when:
* its entries vanish unless the two labels agree off `S`;
* otherwise they depend only on the labels on `S`.

These are the operators `A_S ⊗ 1`.
* A gate placed on wires `w` acts on the image of `w` (`suppOn_embed`).
* Products act on the union (`suppOn_mul`); adjoints act on the same wires (`suppOn_conjTranspose`).
* Operators on disjoint wires commute (`commute_of_disjoint`).
-/

namespace QCertBench.BKDEPTH

open QCertBench.CIRCUIT

variable {n : ℕ}

/-- **`A` acts on the wires `S`**: its entries vanish unless the labels agree off `S`, and
otherwise depend only on the labels on `S`. -/
def SuppOn (S : Finset (Fin n)) (A : Op n) : Prop :=
  (∀ x y : Qubits n, (∃ i ∉ S, x i ≠ y i) → A x y = 0) ∧
    ∀ x y x' y' : Qubits n, (∀ i ∉ S, x i = y i) → (∀ i ∉ S, x' i = y' i) →
      (∀ i ∈ S, x i = x' i) → (∀ i ∈ S, y i = y' i) → A x y = A x' y'

lemma SuppOn.mono {S T : Finset (Fin n)} {A : Op n} (h : SuppOn S A) (hST : S ⊆ T) :
    SuppOn T A := by
  refine ⟨fun x y ⟨i, hi, hxy⟩ => h.1 x y ⟨i, fun h' => hi (hST h'), hxy⟩, ?_⟩
  intro x y x' y' hxy hxy' hx hy
  by_cases hd : ∃ i ∉ S, x i ≠ y i
  · obtain ⟨i, hi, hne⟩ := hd
    have hiT : i ∈ T := by
      by_contra hiT
      exact hne (hxy i hiT)
    rw [h.1 x y ⟨i, hi, hne⟩, h.1 x' y' ⟨i, hi, by rw [← hx i hiT, ← hy i hiT]; exact hne⟩]
  · push Not at hd
    refine h.2 x y x' y' hd ?_ (fun i hi => hx i (hST hi)) (fun i hi => hy i (hST hi))
    intro i hi
    by_cases hiT : i ∈ T
    · rw [← hx i hiT, ← hy i hiT]
      exact hd i hi
    · exact hxy' i hiT

lemma suppOn_conjTranspose {S : Finset (Fin n)} {A : Op n} (h : SuppOn S A) :
    SuppOn S A.conjTranspose := by
  refine ⟨fun x y ⟨i, hi, hxy⟩ => ?_, fun x y x' y' hxy hxy' hx hy => ?_⟩
  · rw [Matrix.conjTranspose_apply, h.1 y x ⟨i, hi, fun h => hxy h.symm⟩, star_zero]
  · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      h.2 y x y' x' (fun i hi => (hxy i hi).symm) (fun i hi => (hxy' i hi).symm) hy hx]

lemma suppOn_embed {k : ℕ} (w : Fin k ↪ Fin n) (U : Op k) :
    SuppOn (Finset.univ.image w) (embed w U) := by
  have hag : ∀ x y : Qubits n, (∀ i ∉ Finset.univ.image w, x i = y i) → Agree w x y :=
    fun x y h j hj => h j (by simpa using fun a ha => hj a ha)
  refine ⟨fun x y ⟨i, hi, hxy⟩ => ?_, fun x y x' y' hxy hxy' hx hy => ?_⟩
  · have hn : ¬ Agree w x y := fun hA => hxy (hA i (by simpa using hi))
    simp only [embed_apply, hn, ↓reduceIte]
  · simp only [embed_apply, hag x y hxy, hag x' y' hxy', ↓reduceIte]
    congr 1
    · funext a
      exact hx (w a) (by simp)
    · funext a
      exact hy (w a) (by simp)

/-- Flipping, off the wires `U`, the labels that differ between `x` and `x'`. -/
def shiftOff (U : Finset (Fin n)) (x x' : Qubits n) (z : Qubits n) : Qubits n :=
  fun i => if i ∈ U then z i else z i + x i + x' i

lemma shiftOff_involutive (U : Finset (Fin n)) (x x' : Qubits n) :
    Function.Involutive (shiftOff U x x') := by
  intro z
  funext i
  unfold shiftOff
  split_ifs with h
  · rfl
  · generalize z i = a
    generalize x i = b
    generalize x' i = c
    revert a b c
    decide

lemma suppOn_mul {S T : Finset (Fin n)} {A B : Op n} (hA : SuppOn S A) (hB : SuppOn T B) :
    SuppOn (S ∪ T) (A * B) := by
  refine ⟨fun x y ⟨i, hi, hxy⟩ => ?_, fun x y x' y' hxy hxy' hx hy => ?_⟩
  · rw [Finset.mem_union, not_or] at hi
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : x i = z i
    · rw [hB.1 z y ⟨i, hi.2, by rw [← hz]; exact hxy⟩, mul_zero]
    · rw [hA.1 x z ⟨i, hi.1, hz⟩, zero_mul]
  · set U := S ∪ T
    let e : Qubits n ≃ Qubits n :=
      ⟨shiftOff U x x', shiftOff U x x', shiftOff_involutive U x x',
        shiftOff_involutive U x x'⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv e _ _ fun z => ?_
    have hez : ∀ i, i ∈ U → (e z) i = z i := fun i hi => by
      show shiftOff U x x' z i = z i
      simp [shiftOff, hi]
    have hez' : ∀ i, i ∉ U → (e z) i = z i + x i + x' i := fun i hi => by
      show shiftOff U x x' z i = z i + x i + x' i
      simp [shiftOff, hi]
    by_cases hzx : ∀ i ∉ U, z i = x i
    · -- `z` agrees with `x` off `U`, and `e z` with `x'`
      have hzx' : ∀ i ∉ U, (e z) i = x' i := fun i hi => by
        rw [hez' i hi, hzx i hi]
        generalize x i = b
        generalize x' i = c
        revert b c
        decide
      have h1 : A x z = A x' (e z) := by
        by_cases hd : ∃ i ∉ S, x i ≠ z i
        · obtain ⟨i, hi, hne⟩ := hd
          have hiU : i ∈ U := by
            by_contra hiU
            exact hne (hzx i hiU).symm
          rw [hA.1 x z ⟨i, hi, hne⟩, hA.1 x' (e z) ⟨i, hi, by
            rw [hez i hiU, ← hx i hiU]; exact hne⟩]
        · push Not at hd
          refine hA.2 x z x' (e z) hd (fun i hi => ?_) (fun i hi => hx i (Finset.mem_union_left _ hi))
            (fun i hi => (hez i (Finset.mem_union_left _ hi)).symm)
          by_cases hiU : i ∈ U
          · rw [hez i hiU, ← hx i hiU]
            exact hd i hi
          · rw [hzx' i hiU]
      have h2 : B z y = B (e z) y' := by
        by_cases hd : ∃ i ∉ T, z i ≠ y i
        · obtain ⟨i, hi, hne⟩ := hd
          have hiU : i ∈ U := by
            by_contra hiU
            exact hne ((hzx i hiU).trans (hxy i hiU))
          rw [hB.1 z y ⟨i, hi, hne⟩, hB.1 (e z) y' ⟨i, hi, by
            rw [hez i hiU, ← hy i hiU]; exact hne⟩]
        · push Not at hd
          refine hB.2 z y (e z) y' hd (fun i hi => ?_)
            (fun i hi => (hez i (Finset.mem_union_right _ hi)).symm)
            (fun i hi => hy i (Finset.mem_union_right _ hi))
          by_cases hiU : i ∈ U
          · rw [hez i hiU, ← hy i hiU]
            exact hd i hi
          · rw [hzx' i hiU]
            exact hxy' i hiU
      show A x z * B z y = A x' (e z) * B (e z) y'
      rw [h1, h2]
    · -- otherwise both terms vanish
      push Not at hzx
      obtain ⟨i, hi, hne⟩ := hzx
      have hiS : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
      have hne' : x' i ≠ (e z) i := by
        rw [hez' i hi]
        intro h
        apply hne
        revert h
        generalize z i = a
        generalize x i = b
        generalize x' i = c
        revert a b c
        decide
      show A x z * B z y = A x' (e z) * B (e z) y'
      rw [hA.1 x z ⟨i, hiS, fun h => hne h.symm⟩, hA.1 x' (e z) ⟨i, hiS, hne'⟩, zero_mul, zero_mul]

/-- **Operators on disjoint wires commute.** -/
lemma commute_of_disjoint {S T : Finset (Fin n)} {A B : Op n} (hA : SuppOn S A) (hB : SuppOn T B)
    (hST : Disjoint S T) : A * B = B * A := by
  ext x y
  by_cases hd : ∃ i ∉ S ∪ T, x i ≠ y i
  · rw [(suppOn_mul hA hB).1 x y hd,
      (suppOn_mul hB hA).1 x y (by simpa [Finset.union_comm] using hd)]
  · push Not at hd
    have hST' : ∀ i ∈ T, i ∉ S := fun i hi hiS => Finset.disjoint_left.1 hST hiS hi
    -- the only middle labels that count
    let z₀ : Qubits n := fun i => if i ∈ S then y i else x i
    let z₁ : Qubits n := fun i => if i ∈ S then x i else y i
    have hAB : (A * B) x y = A x z₀ * B z₀ y := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single z₀ (fun z _ hz => ?_) (by simp)
      by_cases h1 : ∃ i ∉ S, x i ≠ z i
      · rw [hA.1 x z h1, zero_mul]
      · push Not at h1
        have h2 : ∃ i ∉ T, z i ≠ y i := by
          by_contra h2
          push Not at h2
          apply hz
          funext i
          by_cases hiS : i ∈ S
          · simp only [z₀, hiS, ↓reduceIte]
            exact h2 i (fun h => hST' i h hiS)
          · simp only [z₀, hiS, ↓reduceIte]
            exact (h1 i hiS).symm
        rw [hB.1 z y h2, mul_zero]
    have hBA : (B * A) x y = B x z₁ * A z₁ y := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single z₁ (fun z _ hz => ?_) (by simp)
      by_cases h1 : ∃ i ∉ T, x i ≠ z i
      · rw [hB.1 x z h1, zero_mul]
      · push Not at h1
        have h2 : ∃ i ∉ S, z i ≠ y i := by
          by_contra h2
          push Not at h2
          apply hz
          funext i
          by_cases hiS : i ∈ S
          · simp only [z₁, hiS, ↓reduceIte]
            exact (h1 i (fun h => hST' i h hiS)).symm
          · simp only [z₁, hiS, ↓reduceIte]
            exact h2 i hiS
        rw [hA.1 z y h2, mul_zero]
    have e1 : A x z₀ = A z₁ y :=
      hA.2 x z₀ z₁ y (fun i hi => by simp [z₀, hi]) (fun i hi => by simp [z₁, hi])
        (fun i hi => by simp [z₁, hi]) (fun i hi => by simp [z₀, hi])
    have e2 : B z₀ y = B x z₁ := by
      refine hB.2 z₀ y x z₁ (fun i hi => ?_) (fun i hi => ?_)
        (fun i hi => by simp [z₀, hST' i hi]) (fun i hi => by simp [z₁, hST' i hi])
      · simp only [z₀]
        split_ifs with hiS
        · rfl
        · exact hd i (by simp [hiS, hi])
      · simp only [z₁]
        split_ifs with hiS
        · rfl
        · exact hd i (by simp [hiS, hi])
    rw [hAB, hBA, e1, e2, mul_comm]

end QCertBench.BKDEPTH
