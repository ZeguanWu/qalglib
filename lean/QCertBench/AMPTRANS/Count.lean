import QCertBench.AMPTRANS.Comparator

/-!
# AMPTRANS: the cost (claim `Cost`)

Counts of Toffoli gates, Hadamards and measurements, from the lists of `Statement`: one lemma per
block, then induction on the nesting.
-/

namespace QCertBench.AMPTRANS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS QCertBench.QFT

noncomputable section

variable {M : ℕ}

/-- The number of instructions of a run that satisfy `p`. -/
abbrev tally (p : (Σ k, MGate k) → Bool) (C : Circuit MGate M) : ℕ :=
  Circuit.count (fun j s => p ⟨j, s⟩) C

lemma tally_append (p : (Σ k, MGate k) → Bool) (C₁ C₂ : Circuit MGate M) :
    tally p (C₁ ++ C₂) = tally p C₁ + tally p C₂ :=
  List.countP_append

/-! ## Blocks -/

/-- A count that vanishes on the listed one-gate circuits. -/
structure Cliffordless (p : (Σ k, MGate k) → Bool) : Prop where
  x : p ⟨1, MGate.gate Gate.X⟩ = false
  cnot : p ⟨2, MGate.gate Gate.CNOT⟩ = false

lemma Cliffordless.tally_xC {p : (Σ k, MGate k) → Bool} (hp : Cliffordless p) (t : Fin M) :
    tally p (lift (xC t)) = 0 := by
  simp [tally, Circuit.count, lift, xC, hp.x]

lemma Cliffordless.tally_cnotC {p : (Σ k, MGate k) → Bool} (hp : Cliffordless p) (s t : Fin M) :
    tally p (lift (cnotC s t)) = 0 := by
  unfold cnotC
  split
  · rfl
  · simp [tally, Circuit.count, lift, hp.cnot]

lemma Cliffordless.tally_carryCnot {p : (Σ k, MGate k) → Bool} (hp : Cliffordless p)
    (c : Option (Fin M)) (t : Fin M) : tally p (lift (carryCnot c t)) = 0 := by
  cases c with
  | none => rfl
  | some s => exact hp.tally_cnotC s t

lemma cliffordless_toffoli : Cliffordless isToffoli := ⟨rfl, rfl⟩
lemma cliffordless_hadamard : Cliffordless isHadamard := ⟨rfl, rfl⟩
lemma cliffordless_measurement : Cliffordless isMeasurement := ⟨rfl, rfl⟩

lemma tally_toffC_of_ne {p : (Σ k, MGate k) → Bool} {a b t : Fin M} (hab : a ≠ b) (hat : a ≠ t)
    (hbt : b ≠ t) : tally p (lift (toffC a b t)) = if p ⟨3, MGate.gate toffoli⟩ then 1 else 0 := by
  rw [toffC, dite_eq_left ⟨hab, hat, hbt⟩]
  simp [tally, Circuit.count, lift, List.countP_cons]

/-- The first half of a block: one Toffoli gate, and no Hadamard or measurement. -/
lemma tally_blockUp {p : (Σ k, MGate k) → Bool} (hp : Cliffordless p) {c : Option (Fin M)}
    {a b c' : Fin M} (hab : a ≠ b) (hac : a ≠ c') (hbc : b ≠ c') :
    tally p (lift (blockUp c a b c')) = if p ⟨3, MGate.gate toffoli⟩ then 1 else 0 := by
  simp only [blockUp, lift_append, tally_append, hp.tally_xC, hp.tally_carryCnot,
    tally_toffC_of_ne hab hac hbc, zero_add, add_zero]

lemma tally_flagStep {p : (Σ k, MGate k) → Bool} (hp : Cliffordless p) (c : Option (Fin M))
    (f : Fin M) : tally p (lift (flagStep c f)) = 0 := by
  simp only [flagStep, lift_append, tally_append, hp.tally_xC, hp.tally_carryCnot, zero_add]

/-- The second half of a block, for each kind of count. -/
lemma tally_blockDown (c : Option (Fin M)) (a b c' : Fin M) (m : Fin 2) :
    tally isToffoli (blockDown c a b c' m) = 0 ∧
    tally isHadamard (blockDown c a b c' m) = 1 ∧
    tally isMeasurement (blockDown c a b c' m) = 1 := by
  have hcz : ∀ p : (Σ k, MGate k) → Bool, p ⟨2, MGate.gate czGate⟩ = false →
      tally p (lift (czC a b)) = 0 := by
    intro p hp
    unfold czC
    split
    · rfl
    · simp [tally, Circuit.count, lift, hp]
  have hif : ∀ p : (Σ k, MGate k) → Bool, Cliffordless p → p ⟨2, MGate.gate czGate⟩ = false →
      tally p (if m = 1 then lift (czC a b) ++ lift (xC c') else []) = 0 := by
    intro p hp hz
    split
    · rw [tally_append, hcz p hz, hp.tally_xC]
    · rfl
  have hH : ∀ p : (Σ k, MGate k) → Bool,
      tally p (lift (hC c')) = if p ⟨1, MGate.gate Gate.H⟩ then 1 else 0 := by
    intro p
    simp [tally, Circuit.count, lift, hC, hInstr, List.countP_cons]
  have hO : ∀ p : (Σ k, MGate k) → Bool,
      tally p [⟨MGate.outcome m, wire c'⟩] = if p ⟨1, MGate.outcome m⟩ then 1 else 0 := by
    intro p
    simp [tally, Circuit.count, List.countP_cons]
  have hup : ∀ p : (Σ k, MGate k) → Bool, Cliffordless p →
      tally p (lift (carryCnot c b ++ carryCnot c a ++ xC a)) = 0 := by
    intro p hp
    simp only [lift_append, tally_append, hp.tally_xC, hp.tally_carryCnot, zero_add]
  have hall : ∀ p : (Σ k, MGate k) → Bool, Cliffordless p → p ⟨2, MGate.gate czGate⟩ = false →
      tally p (blockDown c a b c' m) =
        (if p ⟨1, MGate.gate Gate.H⟩ then 1 else 0) + (if p ⟨1, MGate.outcome m⟩ then 1 else 0) := by
    intro p hp hz
    rw [blockDown, andUncompute, tally_append, tally_append, tally_append, tally_append,
      hp.tally_carryCnot, hH, hO, hif p hp hz, hup p hp]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hall _ cliffordless_toffoli rfl]
    rfl
  · rw [hall _ cliffordless_hadamard rfl]
    rfl
  · rw [hall _ cliffordless_measurement rfl]
    rfl

/-! ## The nesting -/

/-- The counts of the nesting. -/
lemma tally_nest {f : Fin M} : ∀ (k : ℕ) (c : Option (Fin M)) (A B C : Fin k → Fin M)
    (m : Fin k → Fin 2), Wires c f A B C →
    tally isToffoli (nest c f k A B C m) = k ∧ tally isHadamard (nest c f k A B C m) = k ∧
      tally isMeasurement (nest c f k A B C m) = k
  | 0, c, _, _, _, _, _ => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [nest]
    · exact tally_flagStep cliffordless_toffoli c f
    · exact tally_flagStep cliffordless_hadamard c f
    · exact tally_flagStep cliffordless_measurement c f
  | k + 1, c, A, B, C, m, hW => by
    obtain ⟨h1, h2, h3⟩ := tally_nest k (some (C 0)) _ _ _ (m ∘ Fin.succ) hW.tail
    obtain ⟨d1, d2, d3⟩ := tally_blockDown c (A 0) (B 0) (C 0) (m 0)
    refine ⟨?_, ?_, ?_⟩ <;> rw [nest, tally_append, tally_append]
    · rw [h1, d1, tally_blockUp cliffordless_toffoli (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0)]
      show (if true = true then 1 else 0) + k + 0 = k + 1
      simp
      omega
    · rw [h2, d2, tally_blockUp cliffordless_hadamard (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0)]
      show (if false = true then 1 else 0) + k + 1 = k + 1
      simp
    · rw [h3, d3, tally_blockUp cliffordless_measurement (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0)]
      show (if false = true then 1 else 0) + k + 1 = k + 1
      simp

/-- A count closed under adjoints is the same on a reversed circuit. -/
lemma tally_reversed {p : (Σ k, MGate k) → Bool}
    (hp : ∀ (j : ℕ) (g : Gate j), p ⟨j, MGate.gate g.adjoint⟩ = p ⟨j, MGate.gate g⟩)
    (C : Circuit Gate M) : tally p (lift (reversed C)) = tally p (lift C) := by
  simp only [tally, Circuit.count, lift, reversed, Circuit.inverse, List.countP_map,
    List.countP_reverse]
  congr 1
  funext i
  exact hp _ _

lemma isToffoli_adjoint (j : ℕ) (g : Gate j) :
    isToffoli ⟨j, MGate.gate g.adjoint⟩ = isToffoli ⟨j, MGate.gate g⟩ := by
  cases g with
  | ctrl g =>
    cases g with
    | ctrl g =>
      cases g <;> rfl
    | _ => rfl
  | _ => rfl

lemma isHadamard_adjoint (j : ℕ) (g : Gate j) :
    isHadamard ⟨j, MGate.gate g.adjoint⟩ = isHadamard ⟨j, MGate.gate g⟩ := by
  cases g <;> rfl

lemma isMeasurement_adjoint (j : ℕ) (g : Gate j) :
    isMeasurement ⟨j, MGate.gate g.adjoint⟩ = isMeasurement ⟨j, MGate.gate g⟩ := rfl

/-- The counts of the unitary nesting. -/
lemma tally_nestU {f : Fin M} : ∀ (k : ℕ) (c : Option (Fin M)) (A B C : Fin k → Fin M),
    Wires c f A B C →
    tally isToffoli (lift (nestU c f k A B C)) = 2 * k ∧
      tally isHadamard (lift (nestU c f k A B C)) = 0 ∧
      tally isMeasurement (lift (nestU c f k A B C)) = 0
  | 0, c, _, _, _, _ => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [nestU]
    · exact tally_flagStep cliffordless_toffoli c f
    · exact tally_flagStep cliffordless_hadamard c f
    · exact tally_flagStep cliffordless_measurement c f
  | k + 1, c, A, B, C, hW => by
    obtain ⟨h1, h2, h3⟩ := tally_nestU k (some (C 0)) _ _ _ hW.tail
    refine ⟨?_, ?_, ?_⟩ <;> rw [nestU, lift_append, lift_append, tally_append, tally_append]
    · rw [h1, tally_reversed isToffoli_adjoint,
        tally_blockUp cliffordless_toffoli (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0)]
      show (if true = true then 1 else 0) + 2 * k + (if true = true then 1 else 0) = 2 * (k + 1)
      simp
      omega
    · rw [h2, tally_reversed isHadamard_adjoint,
        tally_blockUp cliffordless_hadamard (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0)]
      rfl
    · rw [h3, tally_reversed isMeasurement_adjoint,
        tally_blockUp cliffordless_measurement (hW.ab 0 0) (hW.ac 0 0) (hW.bc 0 0)]
      rfl

/-! ## Which instructions occur -/

lemma allowed_of_inGateSet {i : Instr Gate M} (hi : InGateSet i) :
    IsAllowed (⟨MGate.gate i.gate, i.wires⟩ : Instr MGate M) := by
  have hmap : ∀ s t : (Σ k, Gate k), s = t →
      (⟨s.1, MGate.gate s.2⟩ : Σ k, MGate k) = ⟨t.1, MGate.gate t.2⟩ := by
    rintro _ _ rfl
    rfl
  rcases hi with hi | hi | hi
  · exact Or.inr (Or.inr (Or.inl (hmap _ _ hi)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmap _ _ hi)))))
  · refine Or.inl ?_
    show isToffoli (⟨_, MGate.gate i.gate⟩ : Σ k, MGate k) = true
    have h := hmap _ _ hi
    exact (congrArg isToffoli h).trans rfl

lemma allowed_lift {C : Circuit Gate M} (hC : ∀ i ∈ C, InGateSet i) :
    ∀ i ∈ lift C, IsAllowed i := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact allowed_of_inGateSet (hC j hj)

lemma inGateSet_carryCnot {c : Option (Fin M)} {t : Fin M} :
    ∀ i ∈ carryCnot c t, InGateSet i := by
  intro i hi
  cases c with
  | none => simp [carryCnot] at hi
  | some s => exact inGateSet_of_mem_cnotC hi

lemma allowed_hC (t : Fin M) : ∀ i ∈ lift (hC t), IsAllowed i := by
  intro i hi
  simp only [lift, hC, List.map_cons, List.map_nil, List.mem_singleton] at hi
  subst hi
  exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

lemma allowed_czC (a b : Fin M) : ∀ i ∈ lift (czC a b), IsAllowed i := by
  intro i hi
  unfold czC at hi
  split at hi
  · simp [lift] at hi
  · simp only [lift, List.map_cons, List.map_nil, List.mem_singleton] at hi
    subst hi
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

lemma allowed_blockUp (c : Option (Fin M)) (a b c' : Fin M) :
    ∀ i ∈ lift (blockUp c a b c'), IsAllowed i := by
  refine allowed_lift fun i hi => ?_
  simp only [blockUp, List.mem_append] at hi
  rcases hi with (((hi | hi) | hi) | hi) | hi
  · exact inGateSet_of_mem_xC hi
  · exact inGateSet_carryCnot i hi
  · exact inGateSet_carryCnot i hi
  · exact inGateSet_of_mem_toffC hi
  · exact inGateSet_carryCnot i hi

lemma allowed_blockDown (c : Option (Fin M)) (a b c' : Fin M) (m : Fin 2) :
    ∀ i ∈ blockDown c a b c' m, IsAllowed i := by
  intro i hi
  simp only [blockDown, andUncompute, List.mem_append] at hi
  rcases hi with (hi | ((hi | hi) | hi)) | hi
  · exact allowed_lift inGateSet_carryCnot i hi
  · exact allowed_hC c' i hi
  · rw [List.mem_singleton] at hi
    subst hi
    exact Or.inr (Or.inl rfl)
  · split at hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact allowed_czC a b i hi
      · exact allowed_lift (fun j hj => inGateSet_of_mem_xC hj) i hi
    · simp at hi
  · refine allowed_lift (fun j hj => ?_) i hi
    simp only [List.mem_append] at hj
    rcases hj with (hj | hj) | hj
    · exact inGateSet_carryCnot j hj
    · exact inGateSet_carryCnot j hj
    · exact inGateSet_of_mem_xC hj

lemma allowed_nest {f : Fin M} : ∀ (k : ℕ) (c : Option (Fin M)) (A B C : Fin k → Fin M)
    (m : Fin k → Fin 2), ∀ i ∈ nest c f k A B C m, IsAllowed i
  | 0, c, _, _, _, _ => by
    intro i hi
    rw [nest] at hi
    refine allowed_lift (fun j hj => ?_) i hi
    rcases List.mem_append.1 hj with hj | hj
    · exact inGateSet_of_mem_xC hj
    · exact inGateSet_carryCnot j hj
  | k + 1, c, A, B, C, m => by
    intro i hi
    rw [nest] at hi
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact allowed_blockUp _ _ _ _ i hi
      · exact allowed_nest k _ _ _ _ _ i hi
    · exact allowed_blockDown _ _ _ _ _ i hi

/-! ## The Hadamards on `ref` -/

section Registers

variable {k n : ℕ}

lemma tally_refH (p : (Σ k, MGate k) → Bool) :
    tally p (lift (refH k n)) = if p ⟨1, MGate.gate Gate.H⟩ then n else 0 := by
  simp only [tally, Circuit.count, lift, refH, List.map_map, List.countP_map]
  by_cases hp : p ⟨1, MGate.gate Gate.H⟩ = true
  · rw [ite_eq_left hp, List.countP_eq_length.2, List.length_finRange]
    intro i _
    simpa [hInstr] using hp
  · rw [ite_eq_right hp, List.countP_eq_zero]
    intro i _
    simpa [hInstr] using hp

lemma allowed_refH : ∀ i ∈ lift (refH k n), IsAllowed i := by
  intro i hi
  simp only [lift, refH, List.map_map, List.mem_map] at hi
  obtain ⟨j, -, rfl⟩ := hi
  exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- **Claim `Cost`.** -/
theorem cost : Cost := by
  intro k n
  have hW : Wires none (flagW k n) (refW k n) (dataW k n) (ancW k n) := wires_comparator
  have hUc := tally_nestU n none _ _ _ hW
  refine ⟨fun m => ?_, hUc.1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := tally_nest n none _ _ _ m hW
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · show tally isToffoli (lift (refH k n) ++ comparator k n m ++ lift (refH k n)) = n
      rw [tally_append, tally_append, tally_refH]
      show (if false = true then n else 0) + tally isToffoli (nest none _ n _ _ _ m) +
        (if false = true then n else 0) = n
      rw [h1]
      simp
    · show tally isHadamard (lift (refH k n) ++ comparator k n m ++ lift (refH k n)) = 3 * n
      rw [tally_append, tally_append, tally_refH]
      show (if true = true then n else 0) + tally isHadamard (nest none _ n _ _ _ m) +
        (if true = true then n else 0) = 3 * n
      rw [h2]
      simp
      omega
    · show tally isMeasurement (lift (refH k n) ++ comparator k n m ++ lift (refH k n)) = n
      rw [tally_append, tally_append, tally_refH]
      show (if false = true then n else 0) + tally isMeasurement (nest none _ n _ _ _ m) +
        (if false = true then n else 0) = n
      rw [h3]
      simp
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · rcases List.mem_append.1 hi with hi | hi
        · exact allowed_refH i hi
        · exact allowed_nest _ _ _ _ _ _ i hi
      · exact allowed_refH i hi
  · show tally isToffoli (lift (refH k n ++ comparatorU k n ++ refH k n)) = 2 * n
    rw [lift_append, lift_append, tally_append, tally_append, tally_refH]
    show (if false = true then n else 0) + tally isToffoli (lift (nestU none _ n _ _ _)) +
      (if false = true then n else 0) = 2 * n
    rw [hUc.1]
    simp
  · show tally isHadamard (lift (refH k n ++ comparatorU k n ++ refH k n)) = 2 * n
    rw [lift_append, lift_append, tally_append, tally_append, tally_refH]
    show (if true = true then n else 0) + tally isHadamard (lift (nestU none _ n _ _ _)) +
      (if true = true then n else 0) = 2 * n
    rw [hUc.2.1]
    simp
    omega
  · show tally isMeasurement (lift (refH k n ++ comparatorU k n ++ refH k n)) = 0
    rw [lift_append, lift_append, tally_append, tally_append, tally_refH]
    show (if false = true then n else 0) + tally isMeasurement (lift (nestU none _ n _ _ _)) +
      (if false = true then n else 0) = 0
    rw [hUc.2.2]
    simp
  · simp only [Size]
    omega

end Registers

end

end QCertBench.AMPTRANS
