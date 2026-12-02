import QCertBench.MBU.Statement

/-!
# MBU: the counts, read from the lists

Proves the claims `AndComputeCost` and `AndUncomputeCost`, and the counts of `ReverseAlternative`.
-/

namespace QCertBench.MBU

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH

noncomputable section

variable {n : ℕ}

lemma tCount_append (C₁ C₂ : Circuit Gate n) : tCount (C₁ ++ C₂) = tCount C₁ + tCount C₂ := by
  simp [tCount, Circuit.count, List.countP_append]

lemma isT_T : isT T = true := by
  simp [isT, T]

lemma isT_Tdg : isT Tdg = true := by
  simp [isT, Tdg]

lemma isT_S : isT S = false := by
  have h := Real.pi_pos
  have h1 : Real.pi / 2 ≠ Real.pi / 4 := by linarith
  have h2 : Real.pi / 2 ≠ -(Real.pi / 4) := by linarith
  simp [isT, S, h1, h2]

lemma isClifford_S : isClifford S = true := by
  simp [isClifford, S]

lemma isClifford_CZ : isClifford CZ = true :=
  decide_eq_true rfl

lemma tCount_oneC (g : Gate 1) (a : Fin n) : tCount (oneC g a) = if isT g = true then 1 else 0 := by
  simp [tCount, Circuit.count, oneC, List.countP_cons]

lemma tCount_cnotC (s t : Fin n) : tCount (cnotC s t) = 0 := by
  unfold cnotC
  split <;> simp [tCount, Circuit.count, isT]

lemma tCount_czC (s t : Fin n) : tCount (czC s t) = 0 := by
  unfold czC
  split <;> simp [tCount, Circuit.count, isT, CZ]

lemma tCount_tPrep (a : Fin n) : tCount (tPrep a) = 1 := by
  rw [tPrep, tCount_append, tCount_oneC, tCount_oneC, isT_T]
  simp [isT]

lemma tCount_andBody (W : AndWires n) : tCount (andBody W) = 3 := by
  simp only [andBody, tCount_append, tCount_cnotC, tCount_oneC, isT_T, isT_Tdg, isT_S]
  simp [isT]

lemma tCount_andCompute (W : AndWires n) : tCount (andCompute W) = 4 := by
  rw [andCompute, tCount_append, tCount_tPrep, tCount_andBody]

lemma isT_adjoint : ∀ {k : ℕ} (g : Gate k), isT g.adjoint = isT g
  | _, .H => rfl
  | _, .X => rfl
  | _, .phase φ => by
    have h : (-φ = Real.pi / 4 ∨ -φ = -(Real.pi / 4)) ↔ (φ = Real.pi / 4 ∨ φ = -(Real.pi / 4)) := by
      constructor <;> rintro (h | h)
      · right
        linarith
      · left
        linarith
      · right
        linarith
      · left
        linarith
    simp only [isT, Gate.adjoint]
    exact decide_eq_decide.2 h
  | _, .Ry _ => rfl
  | _, .SWAP => rfl
  | _, .ctrl _ => rfl

/-- The reversed circuit has the same T-count (CIRCUIT's `Inverse`). -/
lemma tCount_inverse (C : Circuit Gate n) :
    tCount (Circuit.inverse (fun _ g => g.adjoint) C) = tCount C :=
  (inverse_claim Gate (fun _ g => g.mat) (fun _ g => g.adjoint) n C
    (fun k g => (gates_unitary k g).2)).2.2.2 (fun _ g => isT g) (fun _ g => isT_adjoint g)

lemma mem_cnotC_clifford {s t : Fin n} {i : Instr Gate n} (hi : i ∈ cnotC s t) :
    isClifford i.gate = true := by
  unfold cnotC at hi
  split at hi
  · simp at hi
  · rw [List.mem_singleton] at hi
    subst hi
    rfl

lemma mem_czC_clifford {s t : Fin n} {i : Instr Gate n} (hi : i ∈ czC s t) :
    isClifford i.gate = true := by
  unfold czC at hi
  split at hi
  · simp at hi
  · rw [List.mem_singleton] at hi
    subst hi
    exact isClifford_CZ

/-- The claim `AndComputeCost`. -/
theorem and_compute_cost : AndComputeCost := by
  intro n W
  refine ⟨tCount_tPrep _, tCount_andBody W, tCount_andCompute W, fun i hi => ?_⟩
  simp only [andCompute, tPrep, andBody, List.mem_append, oneC, List.mem_singleton] at hi
  rcases hi with (rfl | rfl) | ((((((((((h | h) | h) | h) | rfl) | rfl) | rfl) | h) | h) | rfl) | rfl)
  · exact Or.inr rfl
  · exact Or.inl isT_T
  · exact Or.inr (mem_cnotC_clifford h)
  · exact Or.inr (mem_cnotC_clifford h)
  · exact Or.inr (mem_cnotC_clifford h)
  · exact Or.inr (mem_cnotC_clifford h)
  · exact Or.inl isT_Tdg
  · exact Or.inl isT_Tdg
  · exact Or.inl isT_T
  · exact Or.inr (mem_cnotC_clifford h)
  · exact Or.inr (mem_cnotC_clifford h)
  · exact Or.inr rfl
  · exact Or.inr isClifford_S

/-- The claim `AndUncomputeCost`. -/
theorem and_uncompute_cost : AndUncomputeCost := by
  intro n W
  have hb : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  refine ⟨fun b => ?_, ?_, fun b i hi => ?_, rfl, rfl, ?_⟩
  · rcases hb b with rfl | rfl
    · show tCount (oneC Gate.H W.a) + tCount ([] : Circuit Gate n) = 0
      rw [tCount_oneC]
      simp [isT, tCount, Circuit.count]
    · show tCount (oneC Gate.H W.a) + tCount (czC W.x W.y) = 0
      rw [tCount_oneC, tCount_czC]
      simp [isT]
  · intro i hi
    have hi' : i ∈ oneC Gate.H W.a := hi
    rw [oneC, List.mem_singleton] at hi'
    subst hi'
    rfl
  · rcases hb b with rfl | rfl
    · simp [andUncompute] at hi
    · have hi' : i ∈ czC W.x W.y := hi
      exact mem_czC_clifford hi'
  · show Circuit.size (czC W.x W.y) = 1
    rw [czC, dite_eq_right W.hxy]
    rfl

end

end QCertBench.MBU
