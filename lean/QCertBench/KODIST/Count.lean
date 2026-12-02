import QCertBench.KODIST.Statement
import QCertBench.AE.Program

/-!
# KODIST: the samples, counted from the program

* `count_round`: a round calls `Y`, `Y†`, `P†` and `P` once each (its other instructions are
  elementary gates).
* `count_koProgram`: the program calls `P` once and then makes `2^m − 1` rounds.
* `estBits_eq`: `m = n + 3` with `δ = 1/9`.
* `two_pow_precBits_lt`: `2^n < 2 · 12π/(κε)` when `κε ≤ 1`.
* `samples`: the claim `Samples`, with `C = 768π`.
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS

noncomputable section

variable (a g b c : ℕ) (dec : Qubits b → ℝ)

lemma count_round (κ : ℝ) (p : ∀ k, QSym Box (size a g b c) access k → Bool)
    (hp : ∀ k (gt : Gate k), p k (Sum.inl gt) = false) :
    Circuit.count p (round a g b c dec κ) =
      (if p _ (callOn (a := a) (g := g) (b := b) (c := c) Box.Y BoxSym.fwd (yW a g b c)).gate
        then 1 else 0) +
      ((if p _ (callOn (a := a) (g := g) (b := b) (c := c) Box.Y (BoxSym.inv rfl)
          (yW a g b c)).gate then 1 else 0) +
        (if p _ (callOn (a := a) (g := g) (b := b) (c := c) Box.P (BoxSym.inv rfl)
          (codeW a g b c)).gate then 1 else 0)) +
      (if p _ (callOn (a := a) (g := g) (b := b) (c := c) Box.P BoxSym.fwd
        (codeW a g b c)).gate then 1 else 0) := by
  rw [round, AA.count_append, AA.count_append, AA.count_append, AA.count_append,
    AA.count_ofCircuit p hp, AA.count_ofCircuit p hp, AA.count_cons, AA.count_cons,
    AA.count_cons, AA.count_cons]
  have h0 : Circuit.count p ([] : Circuit (QSym Box (size a g b c) access)
      (1 + ((a + g) + (b + c)))) = 0 := rfl
  rw [h0]
  ring

lemma count_powers (κ : ℝ) (p : ∀ k, QSym Box (size a g b c) access k → Bool) (m : ℕ) :
    Circuit.count p (((List.finRange m).map fun j : Fin m =>
      (List.replicate (2 ^ (j : ℕ))
        (Circuit.mapWires (QPE.devWires m ((a + g) + (b + c)) j)
          (round a g b c dec κ))).flatten).flatten) =
      (2 ^ m - 1) * Circuit.count p (round a g b c dec κ) := by
  have hl : ∀ l : List (Fin m), Circuit.count p ((l.map fun j : Fin m =>
      (List.replicate (2 ^ (j : ℕ))
        (Circuit.mapWires (QPE.devWires m ((a + g) + (b + c)) j)
          (round a g b c dec κ))).flatten).flatten) =
      (l.map fun j : Fin m => 2 ^ (j : ℕ)).sum * Circuit.count p (round a g b c dec κ) := by
    intro l
    induction l with
    | nil => simp [Circuit.count]
    | cons j l ih =>
      rw [List.map_cons, List.flatten_cons, AA.count_append, ih, AA.count_flatten_replicate,
        AE.count_mapWires, List.map_cons, List.sum_cons, add_mul]
  rw [hl, AE.sum_two_pow]

lemma count_koProgram (κ ε : ℝ) (p : ∀ k, QSym Box (size a g b c) access k → Bool)
    (hp : ∀ k (gt : Gate k), p k (Sum.inl gt) = false) :
    Circuit.count p (koProgram a g b c dec κ ε) =
      (if p _ (callOn (a := a) (g := g) (b := b) (c := c) Box.P BoxSym.fwd
        (progCodeW (estBits κ ε) a g b c)).gate then 1 else 0) +
        (2 ^ estBits κ ε - 1) * Circuit.count p (round a g b c dec κ) := by
  rw [koProgram, AA.count_append, AA.count_append, AA.count_append, AA.count_ofCircuit p hp,
    AA.count_ofCircuit p hp, count_powers, AA.count_cons]
  have h0 : Circuit.count p ([] : Circuit (QSym Box (size a g b c) access)
      (estBits κ ε + ((a + g) + (b + c)))) = 0 := rfl
  rw [h0]
  ring

/-- `⌈log₂(1/(2 · (1/9)) + 1/2)⌉ = ⌈log₂ 5⌉ = 3`. -/
lemma extraBits_eq : ⌈Real.logb 2 (1 / (2 * (1 / 9 : ℝ)) + 1 / 2)⌉₊ = 3 := by
  have h5 : (1 / (2 * (1 / 9 : ℝ)) + 1 / 2) = 5 := by norm_num
  rw [h5, Nat.ceil_eq_iff (by norm_num)]
  constructor
  · rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num,
      Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num

lemma estBits_eq (κ ε : ℝ) : estBits κ ε = precBits κ ε + 3 := by
  rw [estBits, extraBits_eq]

/-- `2^n < 2x` for `n = ⌈log₂ x⌉` and `x ≥ 1`. -/
lemma two_pow_ceil_logb_lt {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ ⌈Real.logb 2 x⌉₊ < 2 * x := by
  have hl : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hc : (⌈Real.logb 2 x⌉₊ : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one hl
  rw [← Real.rpow_natCast]
  calc (2 : ℝ) ^ (⌈Real.logb 2 x⌉₊ : ℝ) < 2 ^ (Real.logb 2 x + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc
    _ = 2 * x := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
          (by linarith), Real.rpow_one]
        ring

/-- **The claim `Samples`.** -/
theorem samplesClaim : Samples := by
  refine ⟨fun a g b c dec κ ε => ?_, ?_⟩
  · have hpos : 1 ≤ 2 ^ estBits κ ε := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [Program.calls, count_koProgram a g b c dec κ ε _ (fun _ _ => rfl),
        count_round a g b c dec κ _ (fun _ _ => rfl)]
      simp [callOn, BoxSym.call]
      omega
    · rw [Program.calls, count_koProgram a g b c dec κ ε _ (fun _ _ => rfl),
        count_round a g b c dec κ _ (fun _ _ => rfl)]
      simp [callOn, BoxSym.call]
    · rw [Program.calls, count_koProgram a g b c dec κ ε _ (fun _ _ => rfl),
        count_round a g b c dec κ _ (fun _ _ => rfl)]
      simp [callOn, BoxSym.call]
    · rw [Program.calls, count_koProgram a g b c dec κ ε _ (fun _ _ => rfl),
        count_round a g b c dec κ _ (fun _ _ => rfl)]
      simp [callOn, BoxSym.call]
    · rw [Program.calls, count_koProgram a g b c dec κ ε _ (fun _ _ => rfl),
        count_round a g b c dec κ _ (fun _ _ => rfl)]
      cases i <;> simp [callOn, BoxSym.call]
    · rw [Program.calls, count_koProgram a g b c dec κ ε _ (fun _ _ => rfl),
        count_round a g b c dec κ _ (fun _ _ => rfl)]
      cases i <;> simp [callOn, BoxSym.call]
    · rw [samples, Program.queries, count_koProgram a g b c dec κ ε _ (fun _ _ => rfl),
        count_round a g b c dec κ _ (fun _ _ => rfl)]
      simp [callOn]
      omega
  · refine ⟨768 * Real.pi, fun a g b c dec κ ε hκ hε hκε => ?_⟩
    have hq : samples (koProgram a g b c dec κ ε) = 4 * (2 ^ estBits κ ε - 1) + 1 := by
      rw [samples, Program.queries, count_koProgram a g b c dec κ ε _ (fun _ _ => rfl),
        count_round a g b c dec κ _ (fun _ _ => rfl)]
      simp [callOn]
      ring
    have hκε0 : 0 < κ * ε := mul_pos hκ hε
    set x := 12 * Real.pi / (κ * ε) with hx
    have hx1 : 1 ≤ x := by
      rw [hx, le_div_iff₀ hκε0]
      nlinarith [Real.pi_gt_three]
    have hn := two_pow_ceil_logb_lt hx1
    have hle : (samples (koProgram a g b c dec κ ε) : ℝ) ≤ 4 * 2 ^ estBits κ ε := by
      rw [hq]
      have : 1 ≤ 2 ^ estBits κ ε := Nat.one_le_two_pow
      have h' : 4 * (2 ^ estBits κ ε - 1) + 1 ≤ 4 * 2 ^ estBits κ ε := by omega
      exact_mod_cast h'
    have hm : (2 : ℝ) ^ estBits κ ε = 2 ^ precBits κ ε * 2 ^ 3 := by rw [estBits_eq, pow_add]
    have hp : (2 : ℝ) ^ precBits κ ε < 2 * x := hn
    calc (samples (koProgram a g b c dec κ ε) : ℝ) ≤ 4 * 2 ^ estBits κ ε := hle
      _ = 4 * (2 ^ precBits κ ε * 2 ^ 3) := by rw [hm]
      _ ≤ 4 * (2 * x * 2 ^ 3) := by gcongr
      _ = 768 * Real.pi / (κ * ε) := by
        rw [hx]
        field_simp
        ring

end

end QCertBench.KODIST
