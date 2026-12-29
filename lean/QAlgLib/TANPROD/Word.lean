import QAlgLib.TANPROD.Rot
import QAlgLib.FLAGGED.SingleQubitCliffordT

/-!
# TANPROD: single-qubit synthesis as an alternating word (proof)

Tan25 (arXiv:2509.25702v1) p. 7: by Lemma 2.4 each `R_{i,x}` is within `ε/m` of a product `R̃_{i,x}` of
Hadamard and T gates, written as `H^{f_{i,1}(x)} T^{f_{i,2}(x)} ⋯` with `L` Hadamard and `L` T gates,
`L = O(log(m/ε))`. Lemma 2.4 is the flagged hypothesis `FLAGGED.SingleQubitCliffordTApprox`, which
gives `R̃ = ω^j W` with a word `W`.

* `omega_smul_htWord`: `ω^j W` is itself a word, with at most `63` more letters, since `ωI = (TTH)³`.
* `exists_altWord`: a word with at most `L` letters is an alternating word `altWord L u`.
* `exists_approx`: the length `L`, with `1 ≤ L ≤ a log₂(2m/ε)`, and the bits.
-/

namespace QAlgLib.TANPROD

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.FLAGGED
open scoped Matrix.Norms.L2Operator

noncomputable section

lemma htWord_append (v w : List Bool) : htWord (v ++ w) = htWord v * htWord w := by
  rw [htWord, List.map_append, List.prod_append]
  rfl

/-- `(TTH)³ = ωI`. -/
lemma htWord_omega :
    htWord [true, true, false, true, true, false, true, true, false] =
      omega • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : phaseMat (Real.pi / 4) * phaseMat (Real.pi / 4) = phaseMat (Real.pi / 2) := by
    rw [phaseMat_mul]
    exact phaseMat_congr (by ring)
  have e := shCubed
  rw [← h] at e
  simp only [htWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, htLetter, mul_one]
  simp only [Matrix.mul_assoc] at e ⊢
  exact e

lemma omega_pow_eight : omega ^ 8 = 1 := by
  rw [omega, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  ring

/-- `ω^j W` is a word with `9j` more letters. -/
lemma omega_pow_smul_htWord (w : List Bool) :
    ∀ j : ℕ, ∃ v : List Bool, v.length = 9 * j + w.length ∧ htWord v = omega ^ j • htWord w
  | 0 => ⟨w, by omega, by rw [pow_zero, one_smul]⟩
  | j + 1 => by
    obtain ⟨v, h1, h2⟩ := omega_pow_smul_htWord w j
    refine ⟨[true, true, false, true, true, false, true, true, false] ++ v, ?_, ?_⟩
    · rw [List.length_append, h1]
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [htWord_append, htWord_omega, h2, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ']

/-- **`ω^j W` is a word** with at most `63` letters more than `W`. -/
lemma omega_smul_htWord (w : List Bool) (j : ℕ) :
    ∃ v : List Bool, v.length ≤ 63 + w.length ∧ htWord v = omega ^ j • htWord w := by
  obtain ⟨v, h1, h2⟩ := omega_pow_smul_htWord w (j % 8)
  refine ⟨v, by have := Nat.mod_lt j (by norm_num : 0 < 8); omega, ?_⟩
  have h : omega ^ j = omega ^ (j % 8) := by
    conv_lhs => rw [← Nat.div_add_mod j 8, pow_add, pow_mul, omega_pow_eight, one_pow, one_mul]
  rw [h2, h]

/-! ## Alternating words -/

lemma altWord_succ (L : ℕ) (u : Fin (L + 1) × Fin 2 → Fin 2) :
    altWord (L + 1) u = (if u (0, 0) = 1 then hadamardMat else 1) *
      (if u (0, 1) = 1 then phaseMat (Real.pi / 4) else 1) *
        altWord L fun j => u (j.1.succ, j.2) := by
  rw [altWord, List.ofFn_succ, List.prod_cons]
  rfl

/-- One more layer, with the bits `a` (for `H`) and `b` (for `T`). -/
lemma altWord_cons (L : ℕ) (a b : Fin 2) (u : Fin L × Fin 2 → Fin 2) :
    ∃ v : Fin (L + 1) × Fin 2 → Fin 2, altWord (L + 1) v =
      (if a = 1 then hadamardMat else 1) * (if b = 1 then phaseMat (Real.pi / 4) else 1) *
        altWord L u :=
  ⟨fun j => Fin.cases (if j.2 = 0 then a else b) (fun l => u (l, j.2)) j.1, by
    rw [altWord_succ]
    rfl⟩

/-- **A word with at most `L` letters is an alternating word** with `L` Hadamard and `L` T places. -/
lemma exists_altWord : ∀ (L : ℕ) (w : List Bool), w.length ≤ L →
    ∃ u : Fin L × Fin 2 → Fin 2, altWord L u = htWord w
  | 0, w, h => by
    have : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    subst this
    exact ⟨0, by simp [altWord, htWord]⟩
  | L + 1, [], _ => by
    obtain ⟨u, hu⟩ := exists_altWord L [] (Nat.zero_le _)
    obtain ⟨v, hv⟩ := altWord_cons L 0 0 u
    exact ⟨v, by rw [hv, hu]; simp⟩
  | L + 1, false :: w, h => by
    obtain ⟨u, hu⟩ := exists_altWord L w (by simpa using h)
    obtain ⟨v, hv⟩ := altWord_cons L 1 0 u
    exact ⟨v, by rw [hv, hu]; simp [htWord, htLetter]⟩
  | L + 1, true :: w, h => by
    obtain ⟨u, hu⟩ := exists_altWord L w (by simpa using h)
    obtain ⟨v, hv⟩ := altWord_cons L 0 1 u
    exact ⟨v, by rw [hv, hu]; simp [htWord, htLetter]⟩

/-! ## Lemma 2.4 at error `ε/m` -/

/-- **Tan25 p. 7, the words `R̃_{i,x}`**: there is a constant `a ≥ 1` such that for every `m ≥ 1` and
`0 < ε < m` there is a length `1 ≤ L ≤ a log₂(2m/ε)` for which every `R ∈ SU(2)` is within `ε/m` of an
alternating word with `L` Hadamard and `L` T places. -/
theorem exists_approx (hCT : SingleQubitCliffordTApprox) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (m : ℕ) (ε : ℝ), 1 ≤ m → 0 < ε → ε < m →
      ∃ L : ℕ, 1 ≤ L ∧ (L : ℝ) ≤ a * Real.logb 2 (2 * m / ε) ∧
        ∀ R ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ u : Fin L × Fin 2 → Fin 2,
          altWord L u ∈ unitaryGroup (Fin 2) ℂ ∧ ‖R - altWord L u‖ ≤ ε / m := by
  obtain ⟨c, hc⟩ := hCT
  refine ⟨|c| + 64, by linarith [abs_nonneg c], fun m ε hm hε hεm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hε' : 0 < ε / m := div_pos hε hm0
  have hε1 : ε / m < 1 := (div_lt_one hm0).2 hεm
  have hlog : 2 / (ε / m) = 2 * m / ε := by
    field_simp
  set l := Real.logb 2 (2 * m / ε) with hl
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one, le_div_iff₀ hε]
    nlinarith
  have hcl : 0 ≤ |c| * l := mul_nonneg (abs_nonneg c) (by linarith)
  refine ⟨⌈(|c| + 63) * l⌉₊, ?_, ?_, fun R hR => ?_⟩
  · rw [Nat.one_le_ceil_iff]
    nlinarith
  · have := Nat.ceil_lt_add_one (show 0 ≤ (|c| + 63) * l by nlinarith)
    nlinarith
  · obtain ⟨w, j, hw, hSU, hn⟩ := hc (ε / m) hε' hε1 R hR
    rw [hlog] at hw
    obtain ⟨v, hv, hvw⟩ := omega_smul_htWord w j
    have hcw : c * l ≤ |c| * l := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    have hvL : v.length ≤ ⌈(|c| + 63) * l⌉₊ := by
      have h1 : (v.length : ℝ) ≤ 63 + w.length := by exact_mod_cast hv
      have h2 : (v.length : ℝ) ≤ (|c| + 63) * l := by nlinarith
      exact_mod_cast h2.trans (Nat.le_ceil _)
    obtain ⟨u, hu⟩ := exists_altWord _ v hvL
    rw [hvw] at hu
    exact ⟨u, by rw [hu]; exact (mem_specialUnitaryGroup_iff.1 hSU).1, by rw [hu]; exact hn⟩

end

end QAlgLib.TANPROD
