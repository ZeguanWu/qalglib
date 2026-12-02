import QCertBench.AA.Rotation

/-!
# AA: BHMT Theorem 2

`theorem2_proof : Theorem2`.
* **Counts.** The program `aaProgram n m` is `𝒜` and then `m` copies of one round, and each round
  calls `S_χ`, `𝒜⁻¹` and `𝒜` once and otherwise uses elementary gates.
* **Bound** (`theorem2_bound`), with `m = ⌊π/(4θ_a)⌋`:
  - if `m = 0`, then `θ_a > π/4`, so `a > 1/2`; the program is `𝒜` alone and the probability is
    `a = max(1 − a, a)` (issue AA-2: the case BHMT leaves implicit);
  - if `m ≥ 1`, then `θ_a ≤ π/4`, so `a ≤ 1/2` and `max(1 − a, a) = 1 − a`; the probability is
    `sin²((2m + 1)θ_a)` (BHMT p. 7, `measureAfter_proof`), and BBHT §3 (arXiv:quant-ph/9605034v1)
    gives `cos²((2m + 1)θ_a) ≤ sin²θ_a = a`: `|(2m + 1)θ_a − π/2| ≤ θ_a ≤ π/2`.
-/

namespace QCertBench.AA

open QCertBench.CIRCUIT QCertBench.Query Matrix

noncomputable section

variable {n : ℕ}

/-! ## Counting calls -/

section Count

variable {G : ℕ → Type}

lemma count_append (p : ∀ k, G k → Bool) (C D : Circuit G n) :
    Circuit.count p (C ++ D) = Circuit.count p C + Circuit.count p D :=
  List.countP_append

lemma count_cons (p : ∀ k, G k → Bool) (i : Instr G n) (C : Circuit G n) :
    Circuit.count p (i :: C) = Circuit.count p C + if p i.arity i.gate then 1 else 0 :=
  List.countP_cons

lemma count_flatten_replicate (p : ∀ k, G k → Bool) (C : Circuit G n) (m : ℕ) :
    Circuit.count p (List.replicate m C).flatten = m * Circuit.count p C := by
  induction m with
  | zero => rw [List.replicate_zero, List.flatten_nil, zero_mul]; rfl
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, count_append, ih]; ring

end Count

/-- A circuit of elementary gates makes no call to a box. -/
lemma count_ofCircuit {ι : Type} {size : ι → ℕ} {acc : ι → Access}
    (p : ∀ k, QSym ι size acc k → Bool) (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false)
    (C : Circuit Gate n) :
    Circuit.count p (Program.ofCircuit C : Program ι size acc n) = 0 := by
  unfold Circuit.count Program.ofCircuit
  rw [List.countP_map, List.countP_eq_zero]
  intro i _
  simp [hp]

/-- One round calls each of `S_χ`, `𝒜⁻¹`, `𝒜` once and makes no other call. -/
lemma count_iterProg (p : ∀ k, QSym Box (size n) access k → Bool)
    (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false) :
    Circuit.count p (iterProg n) =
      ((if p _ (callChi n).gate then 1 else 0) + (if p _ (callAinv n).gate then 1 else 0)) +
        (if p _ (callA n).gate then 1 else 0) := by
  rw [iterProg, count_append, count_append, count_ofCircuit p hp, count_cons, count_cons,
    count_cons]
  have h0 : Circuit.count p ([] : Circuit (QSym Box (size n) access) n) = 0 := rfl
  rw [h0]
  ring

lemma count_aaProgram (p : ∀ k, QSym Box (size n) access k → Bool)
    (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false) (m : ℕ) :
    Circuit.count p (aaProgram n m) =
      m * (((if p _ (callChi n).gate then 1 else 0) + (if p _ (callAinv n).gate then 1 else 0)) +
        (if p _ (callA n).gate then 1 else 0)) + (if p _ (callA n).gate then 1 else 0) := by
  rw [aaProgram, count_cons, count_flatten_replicate, count_iterProg p hp]

lemma calls_aaProgram_A_fwd (m : ℕ) : (aaProgram n m).calls Box.A Call.fwd = m + 1 := by
  rw [Program.calls, count_aaProgram _ (fun _ _ => rfl)]
  simp [callA, callAinv, callChi, BoxSym.call]

lemma calls_aaProgram_A_inv (m : ℕ) : (aaProgram n m).calls Box.A Call.inv = m := by
  rw [Program.calls, count_aaProgram _ (fun _ _ => rfl)]
  simp [callA, callAinv, callChi, BoxSym.call]

lemma calls_aaProgram_chi_fwd (m : ℕ) : (aaProgram n m).calls Box.chi Call.fwd = m := by
  rw [Program.calls, count_aaProgram _ (fun _ _ => rfl)]
  simp [callA, callAinv, callChi, BoxSym.call]

lemma queries_aaProgram (m : ℕ) : (aaProgram n m).queries = 2 * m + 1 + m := by
  rw [Program.queries, count_aaProgram _ (fun _ _ => rfl)]
  simp [callA, callAinv, callChi]
  ring

/-! ## The bound -/

/-- `sin²θ = 1/2 − cos(2θ)/2`. -/
lemma sin_sq_eq (θ : ℝ) : Real.sin θ ^ 2 = 1 / 2 - Real.cos (2 * θ) / 2 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.cos_sq θ
  linarith

/-- **BHMT Theorem 2, the bound.** -/
theorem theorem2_bound {a θ : ℝ} (ha : 0 < a) (hs : Real.sin θ ^ 2 = a) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ Real.pi / 2) {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) (hA : goodProb χ (act U (ket 0)) = a) :
    max (1 - a) a ≤
      goodProb χ ((aaProgram n ⌊Real.pi / (4 * θ)⌋₊).run (boxes U χ) (ket 0)) := by
  have h4θ : 0 < 4 * θ := by linarith
  rcases Nat.eq_zero_or_pos ⌊Real.pi / (4 * θ)⌋₊ with hm0 | hm0
  · -- `m = 0`: `θ > π/4`, so `a > 1/2`, and the program is `𝒜` alone.
    have hlt : Real.pi / (4 * θ) < 1 := Nat.floor_eq_zero.1 hm0
    rw [div_lt_iff₀ h4θ] at hlt
    have hcos : Real.cos (2 * θ) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos])
    have hhalf : 1 / 2 < a := by rw [← hs, sin_sq_eq]; linarith
    rw [hm0, run_aaProgram hU, pow_zero, one_apply_eq_self, hA]
    exact max_le (by linarith) le_rfl
  · -- `m ≥ 1`: `θ ≤ π/4`, so `a ≤ 1/2`; BBHT's bound.
    set m := ⌊Real.pi / (4 * θ)⌋₊ with hm
    have hge : 1 ≤ Real.pi / (4 * θ) := Nat.floor_pos.1 hm0
    rw [le_div_iff₀ h4θ] at hge
    have hcos : 0 ≤ Real.cos (2 * θ) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have hhalf : a ≤ 1 / 2 := by rw [← hs, sin_sq_eq]; linarith
    have hprob := measureAfter_proof n U χ hU (by rw [hA]; exact ha) (by rw [hA]; linarith) θ
      (by rw [hA]; exact hs) hθ0.le hθ1 m
    rw [hprob, max_eq_left (by linarith)]
    have hfl : (m : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (div_nonneg Real.pi_pos.le h4θ.le)
    have hlt : Real.pi / (4 * θ) < m + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ h4θ] at hfl
    rw [div_lt_iff₀ h4θ] at hlt
    -- `x = (2m + 1)θ − π/2` has `|x| ≤ θ`.
    have hx1 : (2 * (m : ℝ) + 1) * θ - Real.pi / 2 ≤ θ := by nlinarith
    have hx2 : -θ ≤ (2 * (m : ℝ) + 1) * θ - Real.pi / 2 := by nlinarith
    have hsin1 : Real.sin ((2 * (m : ℝ) + 1) * θ - Real.pi / 2) ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ1 hx1
    have hsin2 : -Real.sin θ ≤ Real.sin ((2 * (m : ℝ) + 1) * θ - Real.pi / 2) := by
      rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx2
    have hsq := sq_le_sq' hsin2 hsin1
    have hcos' : Real.cos ((2 * (m : ℝ) + 1) * θ) =
        -Real.sin ((2 * (m : ℝ) + 1) * θ - Real.pi / 2) := by
      rw [← Real.cos_add_pi_div_two, sub_add_cancel]
    have hpy := Real.sin_sq_add_cos_sq ((2 * (m : ℝ) + 1) * θ)
    rw [hcos', neg_sq] at hpy
    linarith

/-- **`Theorem2`**: BHMT Theorem 2 with the program's query counts. -/
theorem theorem2_proof : Theorem2 := by
  intro n a θ ha hs hθ0 hθ1
  exact ⟨calls_aaProgram_A_fwd _, calls_aaProgram_A_inv _, calls_aaProgram_chi_fwd _,
    queries_aaProgram _, fun U χ hU hA => theorem2_bound ha hs hθ0 hθ1 hU χ hA⟩

end

end QCertBench.AA
