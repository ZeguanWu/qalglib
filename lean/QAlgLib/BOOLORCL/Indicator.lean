import QAlgLib.BOOLORCL.Rev

/-!
# BOOLORCL: the indicator function (proof)

LKS18 (arXiv:1812.00954v2) App. C, Theorem 1's proof (p. 15), its first two paragraphs, with clean
ancillas: `e^{(n)} : {0,1}^n → {0,1}^{2^n}` is `1` at position `x` and `0` elsewhere. "We divide the
input bits `x` into two halves, `x_hi` and `x_lo`, then recursively compute `e^{(n/2)}(x_hi)` and
`e^{(n/2)}(x_lo)` in ... clean ancillary qubits each. Each output of `e^{(n)}(x)` is the AND of a bit
in `e^{(n/2)}(x_lo)` and a bit in `e^{(n/2)}(x_hi)`", XORed into `y` "with an array of Toffoli gates".
The two half encodings are cleared by running their XOR circuits a second time. The later paragraphs
(dirty ancillas, no ancillas, depth) are not used (issue LKSPREP-3).

* `Maps C y z`: the program `C` maps `|y⟩` to `|z⟩`.
* `maps_array`: an array of gates, each XORing a bit into its target, when no gate reads a target.
* `exists_indicator`: the circuit, with at most `4 · 2^n` Toffoli gates and `2 · 2^n` ancillas.
-/

namespace QAlgLib.BOOLORCL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

variable {N : ℕ}

/-- The program `C` maps the basis state `|y⟩` to `|z⟩`. -/
def Maps (C : Program N) (y z : Qubits N) : Prop :=
  act (progOp C) (ket y) = ket z

lemma Maps.append {C₁ C₂ : Program N} {y z u : Qubits N} (h₁ : Maps C₁ y z) (h₂ : Maps C₂ z u) :
    Maps (C₁ ++ C₂) y u := by
  rw [Maps, progOp_append, AA.act_mul_apply, h₁, h₂]

lemma qubits_add_self (y : Qubits N) : y + y = 0 := by
  funext w
  have : ∀ b : Fin 2, b + b = 0 := by decide
  exact this _

lemma update_eq_add_single (y : Qubits N) (t : Fin N) (b : Fin 2) :
    Function.update y t (y t + b) = y + Pi.single t b := by
  funext w
  by_cases h : w = t
  · subst h
    simp
  · simp [h]

lemma maps_X (t : Fin N) (y : Qubits N) : Maps (ctX t) y (y + Pi.single t 1) := by
  rw [← update_eq_add_single]
  exact actsBy_ctX t y

lemma maps_CNOT {s t : Fin N} (h : s ≠ t) (y : Qubits N) :
    Maps (ctCNOT s t) y (y + Pi.single t (y s)) := by
  rw [← update_eq_add_single]
  exact actsBy_ctCNOT h y

lemma tCount_ctX (a : Fin N) : tCount (ctX a) = 0 := by
  simp [ctX, ctZ, tCount_append, tCount_ct1, isT]

/-! ## Arrays of gates -/

lemma maps_list {ι : Type} (G : ι → Program N) (t : ι → Fin N) (g : ι → Qubits N → Fin 2)
    (hG : ∀ i y, Maps (G i) y (y + Pi.single (t i) (g i y)))
    (hg : ∀ i j y v, g i (y + Pi.single (t j) v) = g i y) :
    ∀ (L : List ι) (y : Qubits N),
      Maps (L.flatMap G) y (y + (L.map fun i => (Pi.single (t i) (g i y) : Qubits N)).sum)
  | [], y => by
    have h := actsBy_nil y
    simpa [Maps] using h
  | i :: L, y => by
    rw [List.flatMap_cons]
    refine (hG i y).append ?_
    have ih := maps_list G t g hG hg L (y + Pi.single (t i) (g i y))
    simp only [hg] at ih
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact ih

/-- The gates `G i`, one after the other. -/
def array {ι : Type} [Fintype ι] (G : ι → Program N) : Program N :=
  (Finset.univ : Finset ι).toList.flatMap G

/-- **An array of gates**: if `G i` XORs the bit `g i y` into the wire `t i`, and no `g i` reads a
target, the array XORs all these bits into their targets. -/
lemma maps_array {ι : Type} [Fintype ι] (G : ι → Program N) (t : ι → Fin N)
    (g : ι → Qubits N → Fin 2) (hG : ∀ i y, Maps (G i) y (y + Pi.single (t i) (g i y)))
    (hg : ∀ i j y v, g i (y + Pi.single (t j) v) = g i y) (y : Qubits N) :
    Maps (array G) y (y + ∑ i, (Pi.single (t i) (g i y) : Qubits N)) := by
  have h := maps_list G t g hG hg (Finset.univ : Finset ι).toList y
  rwa [Finset.sum_map_toList] at h

lemma tCount_array {ι : Type} [Fintype ι] (G : ι → Program N) (c : ℕ)
    (h : ∀ i, tCount (G i) = c) : tCount (array G) = Fintype.card ι * c := by
  have key : ∀ L : List ι, tCount (L.flatMap G) = L.length * c := by
    intro L
    induction L with
    | nil => simp [tCount_nil]
    | cons i L ih => rw [List.flatMap_cons, tCount_append, h, ih, List.length_cons]; ring
  rw [array, key, Finset.length_toList, Finset.card_univ]

/-- **An array of Toffoli gates** with controls `a i`, `b i` and target `t i`. -/
lemma maps_toffArray {ι : Type} [Fintype ι] (a b t : ι → Fin N) (hab : ∀ i, a i ≠ b i)
    (hat : ∀ i j, a i ≠ t j) (hbt : ∀ i j, b i ≠ t j) (y : Qubits N) :
    Maps (array fun i => ctToffoli (a i) (b i) (t i)) y
      (y + ∑ i, (Pi.single (t i) (y (a i) * y (b i)) : Qubits N)) := by
  refine maps_array _ t (fun i y => y (a i) * y (b i)) (fun i y => ?_) (fun i j y v => ?_) y
  · rw [← update_eq_add_single]
    exact actsBy_ctToffoli (hab i) (hat i i) (hbt i i) y
  · simp [hat i j, hbt i j]

/-- **An array of CNOT gates**: a CNOT from `s i` to `t i` for each `i` with `p i = 1`. -/
def cnotArray {ι : Type} [Fintype ι] (s t : ι → Fin N) (p : ι → Fin 2) : Program N :=
  array fun i => if p i = 1 then ctCNOT (s i) (t i) else []

lemma maps_cnotArray {ι : Type} [Fintype ι] (s t : ι → Fin N) (p : ι → Fin 2)
    (hst : ∀ i j, s i ≠ t j) (y : Qubits N) :
    Maps (cnotArray s t p) y (y + ∑ i, (Pi.single (t i) (y (s i) * p i) : Qubits N)) := by
  refine maps_array _ t (fun i y => y (s i) * p i) (fun i y => ?_) (fun i j y v => ?_) y
  · rcases fin2_cases (p i) with h | h
    · have h0 := actsBy_nil y
      simpa [Maps, h] using h0
    · simpa [h] using maps_CNOT (hst i i) y
  · simp [hst i j]

lemma tCount_cnotArray {ι : Type} [Fintype ι] (s t : ι → Fin N) (p : ι → Fin 2) :
    tCount (cnotArray s t p) = 0 := by
  rw [cnotArray, tCount_array _ 0, mul_zero]
  intro i
  split
  · exact tCount_ctCNOT _ _
  · exact tCount_nil

/-! ## The indicator circuit -/

/-- `e^{(n)}` can be XORed into any `2^n` wires with `q` Toffoli gates and the clean ancillas `A`:
on wires given by an injective `w` (input, output, ancillas), the circuit flips the output wire
numbered by the input. -/
def IndicatorCircuit (n : ℕ) (A : Type) (q : ℕ) : Prop :=
  ∀ (N : ℕ) (w : Fin n ⊕ Qubits n ⊕ A → Fin N), Function.Injective w →
    ∃ C : Program N, tCount C = q * 7 ∧ ∀ y : Qubits N, (∀ a, y (w (.inr (.inr a))) = 0) →
      Maps C y (y + Pi.single (w (.inr (.inl fun i => y (w (.inl i))))) 1)

/-- `n = 0`: an `X` gate. -/
lemma indicator_zero : IndicatorCircuit 0 Empty 0 := fun N w _ => by
  refine ⟨ctX (w (.inr (.inl 0))), by rw [tCount_ctX, zero_mul], fun y _ => ?_⟩
  rw [Subsingleton.elim (fun i => y (w (.inl i))) (0 : Qubits 0)]
  exact maps_X _ y

/-- `n = 1`: an `X` gate and two CNOT gates. -/
lemma indicator_one : IndicatorCircuit 1 Empty 0 := fun N w hw => by
  have h0 : w (.inl 0) ≠ w (.inr (.inl 0)) := hw.ne (by simp)
  have h1 : w (.inl 0) ≠ w (.inr (.inl 1)) := hw.ne (by simp)
  refine ⟨ctX (w (.inr (.inl 0))) ++ ctCNOT (w (.inl 0)) (w (.inr (.inl 0))) ++
    ctCNOT (w (.inl 0)) (w (.inr (.inl 1))), ?_, fun y _ => ?_⟩
  · rw [tCount_append, tCount_append, tCount_ctX, tCount_ctCNOT, tCount_ctCNOT]
  have e1 := maps_X (w (.inr (.inl 0))) y
  have e2 := maps_CNOT h0 (y + Pi.single (w (.inr (.inl 0))) 1)
  have e3 := maps_CNOT h1 (y + Pi.single (w (.inr (.inl 0))) 1 +
    Pi.single (w (.inr (.inl 0))) ((y + Pi.single (w (.inr (.inl 0))) 1 : Qubits N) (w (.inl 0))))
  have e := (Maps.append (Maps.append e1 e2) e3)
  convert e using 1
  have hx : (y + Pi.single (w (.inr (.inl 0))) 1 : Qubits N) (w (.inl 0)) = y (w (.inl 0)) := by
    simp [h0]
  rw [hx]
  have hx' : (y + Pi.single (w (.inr (.inl 0))) 1 +
      Pi.single (w (.inr (.inl 0))) (y (w (.inl 0))) : Qubits N) (w (.inl 0)) = y (w (.inl 0)) := by
    simp [h0]
  rw [hx']
  rcases fin2_cases (y (w (.inl 0))) with h | h
  · have : (fun i : Fin 1 => y (w (.inl i))) = 0 := by
      funext i
      rw [Subsingleton.elim i 0, h]
      rfl
    rw [this, h]
    simp
  · have : (fun i : Fin 1 => y (w (.inl i))) = 1 := by
      funext i
      rw [Subsingleton.elim i 0, h]
      rfl
    rw [this, h, add_assoc y, qubits_add_self, add_zero]

/-- **The step**: from the two halves, with `2^a 2^b` Toffoli gates; each half runs twice. -/
lemma indicator_step {a b q₁ q₂ : ℕ} {A₁ A₂ : Type} (h₁ : IndicatorCircuit a A₁ q₁)
    (h₂ : IndicatorCircuit b A₂ q₂) :
    IndicatorCircuit (a + b) (Qubits a ⊕ Qubits b ⊕ A₁ ⊕ A₂)
      (2 * q₁ + 2 * q₂ + 2 ^ a * 2 ^ b) := fun N w hw => by
  -- the wires
  let xh : Fin a → Fin N := fun i => w (.inl (Fin.castAdd b i))
  let xl : Fin b → Fin N := fun i => w (.inl (Fin.natAdd a i))
  let out : Qubits (a + b) → Fin N := fun z => w (.inr (.inl z))
  let e₁ : Qubits a → Fin N := fun p => w (.inr (.inr (.inl p)))
  let e₂ : Qubits b → Fin N := fun p => w (.inr (.inr (.inr (.inl p))))
  let a₁ : A₁ → Fin N := fun p => w (.inr (.inr (.inr (.inr (.inl p)))))
  let a₂ : A₂ → Fin N := fun p => w (.inr (.inr (.inr (.inr (.inr p)))))
  obtain ⟨C₁, t₁, m₁⟩ := h₁ N (Sum.elim xh (Sum.elim e₁ a₁)) (by
    rintro (i | i | i) (j | j | j) h <;> have h := hw h <;> simp_all)
  obtain ⟨C₂, t₂, m₂⟩ := h₂ N (Sum.elim xl (Sum.elim e₂ a₂)) (by
    rintro (i | i | i) (j | j | j) h <;> have h := hw h <;> simp_all)
  simp only [Sum.elim_inl, Sum.elim_inr] at m₁ m₂
  let D : Program N := array fun i : Qubits a × Qubits b =>
    ctToffoli (e₁ i.1) (e₂ i.2) (out (Fin.append i.1 i.2))
  refine ⟨C₁ ++ C₂ ++ D ++ C₂ ++ C₁, ?_, fun y hy => ?_⟩
  · have hD : tCount D = 2 ^ a * 2 ^ b * 7 := by
      rw [tCount_array _ 7 fun i => tCount_ctToffoli _ _ _]
      simp [Qubits]
    simp only [tCount_append, t₁, t₂, hD]
    ring
  set p : Qubits a := fun i => y (xh i) with hp
  set q : Qubits b := fun i => y (xl i) with hq
  have hx : (fun i => y (w (.inl i))) = Fin.append p q := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  rw [hx]
  have ne : ∀ {u v}, u ≠ v → w u ≠ w v := fun h => hw.ne h
  -- the half encodings
  have s1 : Maps C₁ y (y + Pi.single (e₁ p) 1) := m₁ y fun i => hy _
  have s2 : Maps C₂ (y + Pi.single (e₁ p) 1) (y + Pi.single (e₁ p) 1 + Pi.single (e₂ q) 1) := by
    have h := m₂ (y + Pi.single (e₁ p) 1) fun i => by
      simp [a₂, e₁, hw.eq_iff, hy]
    have hq' : (fun i => (y + Pi.single (e₁ p) 1 : Qubits N) (xl i)) = q := by
      funext i
      simp [xl, e₁, hw.eq_iff, hq]
    rwa [hq'] at h
  -- the Toffoli array
  have s3 : Maps D (y + Pi.single (e₁ p) 1 + Pi.single (e₂ q) 1)
      (y + Pi.single (e₁ p) 1 + Pi.single (e₂ q) 1 + Pi.single (out (Fin.append p q)) 1) := by
    have h := maps_toffArray (fun i : Qubits a × Qubits b => e₁ i.1) (fun i => e₂ i.2)
      (fun i => out (Fin.append i.1 i.2)) (fun i => ne (by simp)) (fun i j => ne (by simp))
      (fun i j => ne (by simp)) (y + Pi.single (e₁ p) 1 + Pi.single (e₂ q) 1)
    rw [Finset.sum_eq_single (p, q)] at h
    · simpa [e₁, e₂, hw.eq_iff, Pi.single_apply, hy] using h
    · rintro ⟨p', q'⟩ - hne
      have : ¬ (p' = p ∧ q' = q) := fun h => hne (Prod.ext h.1 h.2)
      by_cases h1 : p' = p
      · have h2 : q' ≠ q := fun h2 => this ⟨h1, h2⟩
        simp [e₁, e₂, hw.eq_iff, Pi.single_apply, hy, h2]
      · simp [e₁, e₂, hw.eq_iff, Pi.single_apply, hy, h1]
    · simp
  -- clearing the half encodings
  have s4 : Maps C₂
      (y + Pi.single (e₁ p) 1 + Pi.single (e₂ q) 1 + Pi.single (out (Fin.append p q)) 1)
      (y + Pi.single (e₁ p) 1 + Pi.single (out (Fin.append p q)) 1) := by
    have h := m₂ (y + Pi.single (e₁ p) 1 + Pi.single (e₂ q) 1 +
      Pi.single (out (Fin.append p q)) 1) fun i => by
        simp [a₂, e₁, e₂, out, hw.eq_iff, hy]
    have hq' : (fun i => (y + Pi.single (e₁ p) 1 + Pi.single (e₂ q) 1 +
        Pi.single (out (Fin.append p q)) 1 : Qubits N) (xl i)) = q := by
      funext i
      simp [xl, e₁, e₂, out, hw.eq_iff, hq]
    rw [hq'] at h
    convert h using 1
    rw [add_right_comm _ (Pi.single (e₂ q) 1), add_assoc _ (Pi.single (e₂ q) 1), qubits_add_self,
      add_zero]
  have s5 : Maps C₁ (y + Pi.single (e₁ p) 1 + Pi.single (out (Fin.append p q)) 1)
      (y + Pi.single (out (Fin.append p q)) 1) := by
    have h := m₁ (y + Pi.single (e₁ p) 1 + Pi.single (out (Fin.append p q)) 1) fun i => by
        simp [a₁, e₁, out, hw.eq_iff, hy]
    have hp' : (fun i => (y + Pi.single (e₁ p) 1 +
        Pi.single (out (Fin.append p q)) 1 : Qubits N) (xh i)) = p := by
      funext i
      simp [xh, e₁, out, hw.eq_iff, hp]
    rw [hp'] at h
    convert h using 1
    rw [add_right_comm _ (Pi.single (e₁ p) 1), add_assoc _ (Pi.single (e₁ p) 1), qubits_add_self,
      add_zero]
  exact (((s1.append s2).append s3).append s4).append s5

lemma toffoli_rec {A B q₁ q₂ : ℕ} (hB : 2 ≤ B) (hAB : A = B ∨ A = 2 * B)
    (h₁ : q₁ + 8 ≤ 4 * A) (h₂ : q₂ + 8 ≤ 4 * B) :
    2 * q₁ + 2 * q₂ + A * B + 8 ≤ 4 * (A * B) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hB
  rcases hAB with rfl | rfl
  · nlinarith [sq_nonneg ((c : ℤ) - 1), Nat.zero_le (c * c), sq_nonneg (3 * (c : ℤ) - 2)]
  · nlinarith [Nat.zero_le (c * c)]

lemma ancilla_rec {A B m₁ m₂ : ℕ} (hB : 2 ≤ B) (hAB : A = B ∨ A = 2 * B)
    (h₁ : m₁ + 4 ≤ 2 * A) (h₂ : m₂ + 4 ≤ 2 * B) :
    A + (B + (m₁ + m₂)) + 4 ≤ 2 * (A * B) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hB
  rcases hAB with rfl | rfl <;> nlinarith [Nat.zero_le (c * c)]

lemma exists_indicator_pos (n : ℕ) : 1 ≤ n → ∃ (A : Type) (_ : Fintype A) (q : ℕ),
    Fintype.card A + 4 ≤ 2 * 2 ^ n ∧ q + 8 ≤ 4 * 2 ^ n ∧ IndicatorCircuit n A q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      exact ⟨Empty, inferInstance, 0, by simp, by norm_num, indicator_one⟩
    obtain ⟨a, b, rfl, hb, hab⟩ : ∃ a b, n = a + b ∧ 1 ≤ b ∧ (a = b ∨ a = b + 1) :=
      ⟨n - n / 2, n / 2, by omega, by omega, by omega⟩
    obtain ⟨A₁, _, q₁, c₁, d₁, i₁⟩ := ih a (by omega) (by omega)
    obtain ⟨A₂, _, q₂, c₂, d₂, i₂⟩ := ih b (by omega) hb
    have hB : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have hAB : 2 ^ a = 2 ^ b ∨ 2 ^ a = 2 * 2 ^ b := by
      rcases hab with rfl | rfl
      · exact .inl rfl
      · exact .inr (by rw [pow_succ]; ring)
    refine ⟨Qubits a ⊕ Qubits b ⊕ A₁ ⊕ A₂, inferInstance, _, ?_, ?_, indicator_step i₁ i₂⟩
    · rw [pow_add]
      have := ancilla_rec hB hAB c₁ c₂
      simpa [Qubits] using this
    · rw [pow_add]
      exact toffoli_rec hB hAB d₁ d₂

/-- **The indicator function** `e^{(n)}`: at most `4 · 2^n` Toffoli gates and at most `2 · 2^n` clean
ancillas besides the output wires (LKS18 App. C, Theorem 1's `O(N)` T gates). -/
theorem exists_indicator (n : ℕ) : ∃ (A : Type) (_ : Fintype A) (q : ℕ),
    Fintype.card A ≤ 2 * 2 ^ n ∧ q ≤ 4 * 2 ^ n ∧ IndicatorCircuit n A q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Empty, inferInstance, 0, by simp, by simp, indicator_zero⟩
  · obtain ⟨A, i, q, h₁, h₂, h₃⟩ := exists_indicator_pos n hn
    exact ⟨A, i, q, by omega, by omega, h₃⟩

end

end QAlgLib.BOOLORCL
