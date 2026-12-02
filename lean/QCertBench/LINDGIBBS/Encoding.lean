import QCertBench.LINDGIBBS.Basic

/-!
# LINDGIBBS: (3.10), the block-encoding of the Lindblad operators

Lemma III.1's proof (p. 26), one instruction at a time, on the column `|0⟩|0̄⟩|0^c⟩|y⟩`:
1. `Prep_f` puts `f(t̄)` on `|t̄⟩` (`IsPrep`);
2. `e^{−it̄H}` acts on the system (`step_evolveMinus`);
3. `V_jump`, projected on `⟨0^b|`, gives `|a⟩ ⊗ A^a` (3.7) (`step_jump`);
4. `e^{it̄H}` completes `A^a(t̄) = e^{it̄H}A^a e^{−it̄H}` (`step_evolvePlus`);
5. `QFT_N` sums `(1/√N) e^{−iω̄t̄}` over `t̄` (`step_qft`);
6. `W`, projected on `⟨0|`, multiplies by `⟨0|Y_{1−γ(ω̄)}|0⟩ = √γ(ω̄)` (`step_filter`).
The result is `√γ(ω̄) Â_f^a(ω̄)`, with `Â_f` of (A1) (`blockEncoding`).
-/

namespace QCertBench.LINDGIBBS

open Matrix

noncomputable section

variable {N : ℕ} [NeZero N] {B J X : Type} [Fintype B] [DecidableEq B] [Zero B] [Fintype J]
  [DecidableEq J] [Zero J] [Fintype X] [DecidableEq X]
  (t₀ : ℝ) (H : Matrix X X ℂ) (γ : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
  (V : Matrix ((B × J) × X) ((B × J) × X) ℂ)

omit [NeZero N] [Zero B] [Zero J] in
theorem circuitU_eq : circuitU t₀ H γ P V =
    sem t₀ H γ P V .filter * (sem t₀ H γ P V .qft * (sem t₀ H γ P V (.evolve true) *
      (sem t₀ H γ P V .jump * (sem t₀ H γ P V (.evolve false) * sem t₀ H γ P V .prep)))) := by
  simp only [circuitU, run, circuit, Matrix.one_mul, Matrix.mul_assoc]

/-! ## Each instruction on a row -/

section Rows

variable {T : Type*}

omit [NeZero N] [Zero B] [Zero J] in
theorem filter_mul_apply (K : Matrix (Reg N B J X) T ℂ) (q : Fin 2) (b : B) (k : Fin N) (a : J)
    (x : X) (c : T) :
    (sem t₀ H γ P V .filter * K) (((q, b), (k, a)), x) c =
      ∑ q', yRot (γ k) q q' * K (((q', b), (k, a)), x) c := by
  simp only [sem]
  rw [lift_mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q' _ => ?_
  simp [wGate, eFilter, ite_mul]

omit [NeZero N] [Zero B] [Zero J] in
theorem qft_mul_apply (K : Matrix (Reg N B J X) T ℂ) (q : Fin 2) (b : B) (k : Fin N) (a : J)
    (x : X) (c : T) :
    (sem t₀ H γ P V .qft * K) (((q, b), (k, a)), x) c =
      ∑ j, qftN N t₀ k j * K (((q, b), (j, a)), x) c := by
  simp only [sem]
  rw [lift_mul_apply]
  simp [eFreq]

omit [NeZero N] [Zero B] [Zero J] in
theorem evolve_mul_apply (plus : Bool) (K : Matrix (Reg N B J X) T ℂ) (q : Fin 2) (b : B)
    (k : Fin N) (a : J) (x : X) (c : T) :
    (sem t₀ H γ P V (.evolve plus) * K) (((q, b), (k, a)), x) c =
      ∑ z, evolve H (if plus then -tbar N t₀ k else tbar N t₀ k) x z *
        K (((q, b), (k, a)), z) c := by
  simp only [sem]
  rw [lift_mul_apply, Fintype.sum_prod_type]
  simp [ctrlEvolve, eEvolve, ite_mul]

omit [NeZero N] [Zero B] [Zero J] in
theorem jump_mul_apply (K : Matrix (Reg N B J X) T ℂ) (q : Fin 2) (b : B) (k : Fin N) (a : J)
    (x : X) (c : T) :
    (sem t₀ H γ P V .jump * K) (((q, b), (k, a)), x) c =
      ∑ b', ∑ a', ∑ z, V ((b, a), x) ((b', a'), z) * K (((q, b'), (k, a')), z) c := by
  simp only [sem]
  rw [lift_mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [eJump]

omit [NeZero N] [Zero B] [Zero J] in
theorem prep_apply (q q' : Fin 2) (b b' : B) (j j' : Fin N) (a a' : J) (z y : X) :
    sem t₀ H γ P V .prep (((q, b), (j, a)), z) (((q', b'), (j', a')), y) =
      P j j' * if q = q' ∧ b = b' ∧ a = a' ∧ z = y then 1 else 0 := by
  simp only [sem]
  rw [lift_apply]
  simp [eFreq, one_apply, and_assoc]

end Rows

/-! ## The column `|0⟩|0̄⟩|0^c⟩|y⟩`, step by step -/

section Steps

variable (y : X)

/-- The column index `|0⟩ ⊗ |0̄⟩ ⊗ |0^c⟩ ⊗ |y⟩`. -/
abbrev c0 : Reg N B J X := (((0, 0), (0, 0)), y)

/-- After `Prep_f` and `e^{−it̄H}`. -/
theorem step_evolveMinus (q : Fin 2) (b : B) (j : Fin N) (a : J) (z : X) :
    (sem t₀ H γ P V (.evolve false) * sem t₀ H γ P V .prep) (((q, b), (j, a)), z) (c0 y) =
      if q = 0 ∧ b = 0 ∧ a = 0 then evolve H (tbar N t₀ j) z y * P j 0 else 0 := by
  rw [evolve_mul_apply]
  by_cases h : q = 0 ∧ b = 0 ∧ a = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [prep_apply]
  · have hn : ∀ z', ¬ (q = 0 ∧ b = 0 ∧ a = 0 ∧ z' = y) :=
      fun z' h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    simp [prep_apply, hn, h]

/-- After `V_jump`, on the rows with `0^b`. -/
theorem step_jump (A : J → Matrix X X ℂ) (hV : IsLindEncoding V A) (q : Fin 2) (j : Fin N)
    (a : J) (x : X) :
    (sem t₀ H γ P V .jump * (sem t₀ H γ P V (.evolve false) * sem t₀ H γ P V .prep))
        (((q, 0), (j, a)), x) (c0 y) =
      if q = 0 then (A a * evolve H (tbar N t₀ j)) x y * P j 0 else 0 := by
  rw [jump_mul_apply]
  simp only [step_evolveMinus]
  by_cases hq : q = 0
  · subst hq
    rw [Finset.sum_eq_single (0 : B), Finset.sum_eq_single (0 : J)]
    · simp [mul_apply, Finset.sum_mul, hV a x, mul_assoc]
    · intro a' _ ha'
      simp [ha']
    · simp
    · intro b' _ hb'
      simp [hb']
    · simp
  · simp [hq]

/-- After `e^{it̄H}`: the Heisenberg-evolved jump `A^a(t̄)`. -/
theorem step_evolvePlus (A : J → Matrix X X ℂ) (hV : IsLindEncoding V A) (q : Fin 2) (j : Fin N)
    (a : J) (x : X) :
    (sem t₀ H γ P V (.evolve true) * (sem t₀ H γ P V .jump *
        (sem t₀ H γ P V (.evolve false) * sem t₀ H γ P V .prep))) (((q, 0), (j, a)), x) (c0 y) =
      if q = 0 then heis H (A a) (tbar N t₀ j) x y * P j 0 else 0 := by
  rw [evolve_mul_apply]
  simp only [step_jump t₀ H γ P V y A hV]
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte, heis, mul_apply, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm
  · simp [hq]

/-- After `QFT_N`. -/
theorem step_qft (A : J → Matrix X X ℂ) (hV : IsLindEncoding V A) (q : Fin 2) (k : Fin N)
    (a : J) (x : X) :
    (sem t₀ H γ P V .qft * (sem t₀ H γ P V (.evolve true) * (sem t₀ H γ P V .jump *
        (sem t₀ H γ P V (.evolve false) * sem t₀ H γ P V .prep)))) (((q, 0), (k, a)), x) (c0 y) =
      if q = 0 then ∑ j, qftN N t₀ k j * (heis H (A a) (tbar N t₀ j) x y * P j 0) else 0 := by
  rw [qft_mul_apply]
  simp only [step_evolvePlus t₀ H γ P V y A hV]
  by_cases hq : q = 0 <;> simp [hq]

/-- After `W`, projected on `⟨0|`. -/
theorem step_filter (A : J → Matrix X X ℂ) (hV : IsLindEncoding V A) (k : Fin N) (a : J) (x : X) :
    circuitU t₀ H γ P V (((0, 0), (k, a)), x) (c0 y) =
      ((Real.sqrt (γ k) : ℝ) : ℂ) *
        ∑ j, qftN N t₀ k j * (heis H (A a) (tbar N t₀ j) x y * P j 0) := by
  rw [circuitU_eq, filter_mul_apply]
  simp only [step_qft t₀ H γ P V y A hV, Fin.sum_univ_two]
  simp [yRot]

end Steps

/-! ## (3.10) -/

/-- **Lemma III.1, (3.10).** -/
theorem blockEncoding : BlockEncoding := by
  intro N _ B J X _ _ _ _ _ _ _ _ t₀ f γ H A P V hS
  obtain ⟨-, -, -, -, ⟨-, hP⟩, -, hV⟩ := hS
  intro l x y
  obtain ⟨k, a⟩ := l
  change circuitU t₀ H γ P V (((0, 0), (k, a)), x) (c0 y) = _
  rw [step_filter t₀ H γ P V y A hV]
  simp only [Matrix.smul_apply, smul_eq_mul, oft, Matrix.sum_apply, Finset.mul_sum, qftN, of_apply,
    hP]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end

end QCertBench.LINDGIBBS
