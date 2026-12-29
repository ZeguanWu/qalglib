import QAlgLib.RECURSIVECSD.Step
import QAlgLib.RECURSIVECSD.Tpos

/-!
# RECURSIVECSD: the recursion (Tan25 Theorem 3.5, with the controls carried along)

`recursive`: on `n = c + k` wires, every unitary `U` with `Supp {j ≥ c}` (a `c`-fold controlled
`k`-qubit unitary on the last `k` wires) is `U₁ ⋯ U_{2^k−1}` with each `U_i` unitary and with
`Supp {c + t_k(i) − 1}` (a multi-controlled single-qubit unitary on Tan's qubit `c + t_k(i)`).
Induction on `k`, as Tan's proof (whose base case `n = 2` is the step from `k = 1`):
`U = A · D · B` (`csd_step`), the factors of `A` are `U₁, …, U_{2^{k−1}−1}`, `D` is
`U_{2^{k−1}}` and the factors of `B` are `U_{2^{k−1}+1}, …, U_{2^k−1}`; Proposition 3.4 moves the
targets (`c + 1 + t_{k−1}(i) = c + t_k(i) = c + t_k(i + 2^{k−1})`).

Also the list algebra of `oprod`.
-/

namespace QAlgLib.RECURSIVECSD

open Matrix QAlgLib.CIRCUIT

noncomputable section

/-! ## Ordered products -/

section Oprod

variable {M : Type*} [Monoid M]

@[simp] lemma oprod_zero (F : ℕ → M) (a : ℕ) : oprod F a 0 = 1 := rfl

lemma oprod_succ (F : ℕ → M) (a len : ℕ) : oprod F a (len + 1) = F a * oprod F (a + 1) len := by
  simp [oprod, List.range'_succ]

lemma oprod_one (F : ℕ → M) (a : ℕ) : oprod F a 1 = F a := by
  simp [oprod]

lemma oprod_add (F : ℕ → M) (a l₁ l₂ : ℕ) :
    oprod F a (l₁ + l₂) = oprod F a l₁ * oprod F (a + l₁) l₂ := by
  simp [oprod, ← List.range'_append_1, List.prod_append]

lemma oprod_congr {F G : ℕ → M} {a len : ℕ} (h : ∀ i, a ≤ i → i < a + len → F i = G i) :
    oprod F a len = oprod G a len := by
  unfold oprod
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range'_1] at hi
  exact h i hi.1 hi.2

lemma oprod_shift (F : ℕ → M) (a s len : ℕ) :
    oprod F (s + a) len = oprod (fun i => F (s + i)) a len := by
  unfold oprod
  rw [← List.map_add_range', List.map_map]
  rfl

/-- A property closed under products and holding at `1` holds for every ordered product of
factors that have it. -/
lemma oprod_induction {P : M → Prop} (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b))
    (F : ℕ → M) (a len : ℕ) (hF : ∀ i, a ≤ i → i < a + len → P (F i)) : P (oprod F a len) := by
  induction len generalizing a with
  | zero => exact h1
  | succ len ih =>
    rw [oprod_succ]
    exact hmul _ _ (hF a le_rfl (by omega)) (ih (a + 1) fun i hi hi' => hF i (by omega) (by omega))

/-- **The regrouping of Eq. (4)**: `U₁ ⋯ U_{m·2^k−1} = W₀ ∏_{j=1}^{m−1} (U_{j·2^k} W_j)` with
`W_j = U_{j·2^k+1} ⋯ U_{j·2^k+2^k−1}`. -/
lemma oprod_regroup (F : ℕ → M) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    oprod F 1 (m * 2 ^ k - 1) = oprod F 1 (2 ^ k - 1) *
      oprod (fun j => F (j * 2 ^ k) * oprod F (j * 2 ^ k + 1) (2 ^ k - 1)) 1 (m - 1) := by
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h₁ : (m + 1) * 2 ^ k - 1 = (m * 2 ^ k - 1) + (1 + (2 ^ k - 1)) := by
      have : 2 ^ k ≤ m * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      rw [add_mul, one_mul]; omega
    have h₂ : 1 + (m * 2 ^ k - 1) = m * 2 ^ k := by
      have : 2 ^ k ≤ m * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [h₁, oprod_add, oprod_add, h₂, oprod_one, ih,
      show m + 1 - 1 = (m - 1) + 1 by omega, oprod_add, oprod_one,
      show 1 + (m - 1) = m by omega]
    simp only [mul_assoc]

end Oprod

/-! ## The recursion -/

/-- **Tan25 Theorem 3.5 with the controls carried along.** -/
theorem recursive {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    ∀ c, c + k = n → ∀ U ∈ unitaryGroup (Qubits n) ℂ, Supp (fun j => c ≤ (j : ℕ)) U →
      ∃ F : ℕ → Op n, (∀ i, 1 ≤ i → i < 2 ^ k → F i ∈ unitaryGroup (Qubits n) ℂ ∧
        Supp (fun j => (j : ℕ) = c + tpos k i - 1) (F i)) ∧ U = oprod F 1 (2 ^ k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro c hcn U hU hS
    refine ⟨fun _ => U, fun i hi hi' => ?_, by simp [oprod_one]⟩
    have hi1 : i = 1 := by simp at hi'; omega
    subst hi1
    refine ⟨hU, hS.mono fun j hj => ?_⟩
    have : tpos 1 1 = 1 := by decide
    rw [this]; omega
  | succ k hk ih =>
    intro c hcn U hU hS
    obtain ⟨A, D, B, hA, hD, hB, hSA, hSD, hSB, hADB⟩ := csd_step (by omega) hU hS
    obtain ⟨FA, hFA, hA'⟩ := ih (c + 1) (by omega) A hA hSA
    obtain ⟨FB, hFB, hB'⟩ := ih (c + 1) (by omega) B hB hSB
    have hk2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let F : ℕ → Op n := fun i => if i < 2 ^ k then FA i else if i = 2 ^ k then D else FB (i - 2 ^ k)
    refine ⟨F, fun i hi hi' => ?_, ?_⟩
    · by_cases h₁ : i < 2 ^ k
      · simp only [F, ite_eq_left h₁]
        obtain ⟨hu, hs⟩ := hFA i hi h₁
        refine ⟨hu, hs.mono fun j hj => ?_⟩
        have := (prop34 (k + 1) i hi (by simpa using h₁)).2.1
        rw [← (prop34 (k + 1) i hi (by simpa using h₁)).1] at this
        simp only [Nat.add_sub_cancel] at this
        rw [hj, this]
        have := (tposRange k i hi h₁).1
        omega
      · by_cases h₂ : i = 2 ^ k
        · simp only [F, ite_eq_right h₁, ite_eq_left h₂]
          refine ⟨hD, hSD.mono fun j hj => ?_⟩
          rw [h₂, show 2 ^ k = 2 ^ (k + 1 - 1) by simp, tpos_two_pow (by omega)]
          omega
        · simp only [F, ite_eq_right h₁, ite_eq_right h₂]
          have hi2 : i - 2 ^ k < 2 ^ k := by rw [pow_succ] at hi'; omega
          have hi3 : 1 ≤ i - 2 ^ k := by omega
          obtain ⟨hu, hs⟩ := hFB (i - 2 ^ k) hi3 hi2
          refine ⟨hu, hs.mono fun j hj => ?_⟩
          have := (prop34 (k + 1) (i - 2 ^ k) hi3 (by simpa using hi2)).2.1
          simp only [Nat.add_sub_cancel, Nat.sub_add_cancel (by omega : 2 ^ k ≤ i)] at this
          rw [hj, this]
          have := (tposRange k (i - 2 ^ k) hi3 hi2).1
          omega
    · have hsplit : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (1 + (2 ^ k - 1)) := by
        rw [pow_succ]; omega
      rw [hsplit, oprod_add, oprod_add, oprod_one, show 1 + (2 ^ k - 1) = 2 ^ k by omega,
        hADB, hA', hB']
      have e₁ : oprod F 1 (2 ^ k - 1) = oprod FA 1 (2 ^ k - 1) :=
        oprod_congr fun i _ hi => by simp only [F]; rw [ite_eq_left (by omega)]
      have e₂ : F (2 ^ k) = D := by simp [F]
      have e₃ : oprod F (2 ^ k + 1) (2 ^ k - 1) = oprod FB 1 (2 ^ k - 1) := by
        rw [oprod_shift F 1 (2 ^ k)]
        refine oprod_congr fun i hi _ => ?_
        simp only [F]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rw [e₁, e₂, e₃, mul_assoc]

end

end QAlgLib.RECURSIVECSD
