import QCertBench.QROM.Main
import QCertBench.QROM.Sanity
import QCertBench.QUBSIM.Program

/-!
# QROM: checks with the proof

* **Leaves.** `ctrlOn q (embed s V)` is CIRCUIT's `controlled V` on the wires `q, s`, so the leaf
  hypothesis of `SelectCorrect` holds for any elementary `ctrl g` (`ctrlOn_embed`, `ctrl_leaf`).
* **Small `L`.** T-counts and measurements at `L = 1, 2, 3, 4, 5, 8, 11`, the same for any word length
  (`word_length_independent`).
* **Fig. 7 and Fig. 10.** The flag wires of the leaves at `L = 11` and `L = 8`.
* **The removal rule.** `m ≤ 2 ^ rest` in `tree` is the source's rule (i)–(ii) for every `L ≤ 16`.
* **Lookups.** A basis state goes to a basis state (`lookup_ket`); the one-hot register (`one_hot`); the
  pattern count (`patterns_total`).
* **`InRange` cannot be dropped** (`inRange_needed`).
-/

namespace QCertBench.QROM

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU Matrix

noncomputable section

variable {n k w : ℕ}

/-! ## The leaf hypothesis -/

/-- The wires of a controlled operator: the flag, then the system register. -/
def ctrlWires (s : Fin w ↪ Fin n) (q : Fin n) (hq : OffS s q) : Fin (1 + w) ↪ Fin n :=
  ⟨Fin.append (fun _ : Fin 1 => q) s, by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro h
    · rw [Subsingleton.elim i j]
    · exact absurd h.symm (hq _)
    · exact absurd h (hq _)
    · rw [s.injective h]⟩

/-- `ctrlOn` is CIRCUIT's `controlled`, placed on the flag and the system register. -/
theorem ctrlOn_embed (s : Fin w ↪ Fin n) (q : Fin n) (hq : OffS s q) (V : Op w) :
    embed (ctrlWires s q hq) (controlled V) = ctrlOn q (embed s V) := by
  ext x y
  have hc : ∀ i, ctrlWires s q hq (Fin.natAdd 1 i) = s i := fun i => by
    show Fin.append (fun _ : Fin 1 => q) s (Fin.natAdd 1 i) = s i
    rw [Fin.append_right]
  have hc0 : ctrlWires s q hq (Fin.castAdd w 0) = q := by
    show Fin.append (fun _ : Fin 1 => q) s (Fin.castAdd w 0) = q
    rw [Fin.append_left]
  have hA : Agree (ctrlWires s q hq) x y ↔ ∀ t, t ≠ q → (∀ i, s i ≠ t) → x t = y t := by
    constructor
    · intro h t htq hts
      refine h t fun e => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) e
      · rw [Subsingleton.elim i 0, hc0]
        exact fun h' => htq h'.symm
      · rw [hc]
        exact hts i
    · intro h t ht
      exact h t (fun h' => ht (Fin.castAdd w 0) (by rw [hc0, h'])) fun i h' => ht (Fin.natAdd 1 i)
        (by rw [hc, h'])
  have hS : Agree s x y ↔ x q = y q ∧ ∀ t, t ≠ q → (∀ i, s i ≠ t) → x t = y t := by
    constructor
    · intro h
      exact ⟨h q hq, fun t _ hts => h t hts⟩
    · intro h t hts
      by_cases htq : t = q
      · rw [htq]
        exact h.1
      · exact h.2 t htq hts
  have hbs : ∀ z : Qubits n, (fun j : Fin w => (z ∘ ctrlWires s q hq) (Fin.natAdd 1 j)) = z ∘ s :=
    fun z => funext fun j => by
      show z (ctrlWires s q hq (Fin.natAdd 1 j)) = z (s j)
      rw [hc]
  have hb0 : ∀ z : Qubits n, (z ∘ ctrlWires s q hq) (Fin.castAdd w 0) = z q := fun z => by
    show z (ctrlWires s q hq (Fin.castAdd w 0)) = z q
    rw [hc0]
  rw [embed_apply]
  simp only [ctrlOn, of_apply]
  rw [embed_apply]
  by_cases hD : ∀ t, t ≠ q → (∀ i, s i ≠ t) → x t = y t
  · rw [ite_eq_left (hA.2 hD), QUBSIM.controlled_apply, hb0, hb0, hbs, hbs]
    rcases bit_cases (x q) with hx | hx <;> rcases bit_cases (y q) with hy | hy
    · have hS' : ¬ (x q = 1) := by rw [hx]; decide
      have hxy : (x = y) ↔ (x ∘ s = y ∘ s) := by
        constructor
        · rintro rfl
          rfl
        · intro h
          exact eq_of_agree_of_comp_eq (hS.2 ⟨by rw [hx, hy], hD⟩) h
      rw [ite_eq_right hS', hx, hy]
      simp [Matrix.one_apply, hxy]
    · have hne : x ≠ y := fun h => by
        rw [h, hy] at hx
        exact absurd hx (by decide)
      have h1 : (1 : Op n) x y = 0 := by rw [Matrix.one_apply, ite_eq_right hne]
      rw [ite_eq_right (by rw [hx]; decide), hx, hy, h1]
      simp
    · have hne : ¬ Agree s x y := fun h => by
        have := (hS.1 h).1
        rw [hx, hy] at this
        exact absurd this (by decide)
      rw [ite_eq_left hx, ite_eq_right hne, hx, hy]
      simp
    · have hA' : Agree s x y := hS.2 ⟨by rw [hx, hy], hD⟩
      rw [ite_eq_left hx, ite_eq_left hA', hx, hy]
      simp
  · rw [ite_eq_right (fun h => hD (hA.1 h))]
    by_cases hx : x q = 1
    · rw [ite_eq_left hx, ite_eq_right (fun h => hD (hS.1 h).2)]
    · have hne : x ≠ y := fun h => hD fun t _ _ => by rw [h]
      rw [ite_eq_right hx, Matrix.one_apply, ite_eq_right hne]

/-- A single elementary controlled gate meets the leaf hypothesis of `SelectCorrect`, so it is not
limited to X-products. -/
theorem ctrl_leaf (W : IterWires n k w) (g : Gate w) {q : Fin n} (hq : W.IsFlag q) :
    gateOp [⟨Gate.ctrl g, ctrlWires W.sysEmb q fun i => (flag_ne_sys W hq i).symm⟩] =
      ctrlOn q (embed W.sysEmb g.mat) := by
  rw [← ctrlOn_embed W.sysEmb q fun i => (flag_ne_sys W hq i).symm, gateOp, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

/-! ## Small `L` -/

lemma tCount_eq (W : IterWires n (Nat.clog 2 L) w) (d : ℕ → Qubits w) (hL : 1 ≤ L) (bs : List (Fin 2))
    (hbs : bs.length = (unary W L (W.xorLeaf d)).measCount) :
    (unary W L (W.xorLeaf d)).tCount bs = 4 * L - 4 := by
  have := (qrom_cost n L w W d hL).2.1 bs hbs
  omega

example (W : IterWires n (Nat.clog 2 1) w) (d : ℕ → Qubits w) (bs : List (Fin 2))
    (hbs : bs.length = (unary W 1 (W.xorLeaf d)).measCount) :
    (unary W 1 (W.xorLeaf d)).tCount bs = 0 := tCount_eq W d le_rfl bs hbs

example (W : IterWires n (Nat.clog 2 2) w) (d : ℕ → Qubits w) (bs : List (Fin 2))
    (hbs : bs.length = (unary W 2 (W.xorLeaf d)).measCount) :
    (unary W 2 (W.xorLeaf d)).tCount bs = 4 := tCount_eq W d (by norm_num) bs hbs

example (W : IterWires n (Nat.clog 2 3) w) (d : ℕ → Qubits w) (bs : List (Fin 2))
    (hbs : bs.length = (unary W 3 (W.xorLeaf d)).measCount) :
    (unary W 3 (W.xorLeaf d)).tCount bs = 8 := tCount_eq W d (by norm_num) bs hbs

example (W : IterWires n (Nat.clog 2 4) w) (d : ℕ → Qubits w) (bs : List (Fin 2))
    (hbs : bs.length = (unary W 4 (W.xorLeaf d)).measCount) :
    (unary W 4 (W.xorLeaf d)).tCount bs = 12 := tCount_eq W d (by norm_num) bs hbs

example (W : IterWires n (Nat.clog 2 5) w) (d : ℕ → Qubits w) (bs : List (Fin 2))
    (hbs : bs.length = (unary W 5 (W.xorLeaf d)).measCount) :
    (unary W 5 (W.xorLeaf d)).tCount bs = 16 := tCount_eq W d (by norm_num) bs hbs

/-- Fig. 10's `L = 8`: 7 ANDs, T-count 28. -/
example (W : IterWires n (Nat.clog 2 8) w) (d : ℕ → Qubits w) (bs : List (Fin 2))
    (hbs : bs.length = (unary W 8 (W.xorLeaf d)).measCount) :
    (unary W 8 (W.xorLeaf d)).measCount = 7 ∧ (unary W 8 (W.xorLeaf d)).tCount bs = 28 :=
  ⟨(qrom_cost n 8 w W d (by norm_num)).1, tCount_eq W d (by norm_num) bs hbs⟩

/-- Fig. 7's `L = 11`: "Computes 10 AND operations, and so has a T-count of `10 · 4 = 40 = 4L - 4`". -/
example (W : IterWires n (Nat.clog 2 11) w) (d : ℕ → Qubits w) (bs : List (Fin 2))
    (hbs : bs.length = (unary W 11 (W.xorLeaf d)).measCount) :
    (unary W 11 (W.xorLeaf d)).measCount = 10 ∧ (unary W 11 (W.xorLeaf d)).tCount bs = 40 :=
  ⟨(qrom_cost n 11 w W d (by norm_num)).1, tCount_eq W d (by norm_num) bs hbs⟩

/-- The T-count does not depend on the word length, or on the data, or on the outcome pattern. -/
theorem word_length_independent {w' n' L : ℕ} (W : IterWires n (Nat.clog 2 L) w)
    (W' : IterWires n' (Nat.clog 2 L) w') (d : ℕ → Qubits w) (d' : ℕ → Qubits w') (hL : 1 ≤ L)
    (bs : List (Fin 2)) (hbs : bs.length = (unary W L (W.xorLeaf d)).measCount)
    (bs' : List (Fin 2)) (hbs' : bs'.length = (unary W' L (W'.xorLeaf d')).measCount) :
    (unary W L (W.xorLeaf d)).tCount bs = (unary W' L (W'.xorLeaf d')).tCount bs' := by
  rw [tCount_eq W d hL bs hbs, tCount_eq W' d' hL bs' hbs']

/-! ## Figures 7 and 10 -/

/-- Fig. 7, `L = 11`: `X_0, …, X_9` on the ancilla under `ℓ_3` (wire `8`), and `X_10` on the ancilla
under `ℓ_2` (wire `7`), in order. -/
example : (unaryLeaves (stdWires 4 1) 11).map (fun x => (x.1, (x.2 : ℕ))) =
    [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (8, 8), (9, 8), (10, 7)] := by
  decide +kernel

/-- Fig. 10, `L = 8`: all eight words on the ancilla under the last index wire (wire `6`). -/
example : (unaryLeaves (stdWires 3 1) 8).map (fun x => (x.1, (x.2 : ℕ))) =
    [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (7, 6)] := by
  decide +kernel

/-! ## The removal rule -/

/-- The index bits (positions, most significant first) that control each leaf of `tree`, computed on
`rest` remaining levels by the same recursion as `tree`. -/
def ctlBits : ℕ → ℕ → ℕ → List (ℕ × List ℕ)
  | 0, lo, m => if m = 0 then [] else [(lo, [])]
  | r + 1, lo, m =>
    if m ≤ 2 ^ r then ctlBits r lo m
    else (ctlBits r lo (2 ^ r) ++ ctlBits r (lo + 2 ^ r) (m - 2 ^ r)).map fun x => (x.1, r :: x.2)

/-- The source's rule (p. 11): remove the control on bit `b` of `ℓ` when "(i) the `b`'th bit of `L - 1`
isn't set and (ii) setting the `b`'th bit of `ℓ` would change `ℓ` into a value larger than `L - 1`". -/
def keepBit (L ℓ b : ℕ) : Bool :=
  !(!(Nat.testBit (L - 1) b) && decide (L - 1 < ℓ ||| 2 ^ b))

/-- The bits that the source's rule keeps, most significant first. -/
def ruleBits (k L ℓ : ℕ) : List ℕ :=
  (List.range k).reverse.filter (keepBit L ℓ)

/-- For every `L ≤ 16`, the recursion of `tree` keeps exactly the controls of the source's rule. -/
theorem removal_rule :
    ∀ x ∈ [(1, 0), (2, 1), (3, 2), (4, 2), (5, 3), (6, 3), (7, 3), (8, 3),
        (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (14, 4), (15, 4), (16, 4)],
      ctlBits x.2 0 x.1 = (List.range x.1).map fun ℓ => (ℓ, ruleBits x.2 x.1 ℓ) := by
  decide +kernel

/-! ## Lookups -/

/-- A basis state with the control on, the ancillas and the data at `|0⟩` and an in-range index goes to
the basis state with the word on the data register. -/
theorem lookup_ket {L : ℕ} (W : IterWires n (Nat.clog 2 L) w) (d : ℕ → Qubits w) {z₀ : Qubits n}
    (hc : z₀ W.ctrl = 1) (ha : ∀ j, z₀ (W.anc j) = 0) (hr : W.val z₀ < L) (bs : List (Fin 2))
    (hbs : bs.length = (unary W L (W.xorLeaf d)).measCount) :
    (unary W L (W.xorLeaf d)).prob bs (ket z₀) = (1 / 2) ^ (L - 1) ∧
      (unary W L (W.xorLeaf d)).output bs (ket z₀) = ket (W.xorOn (d (W.val z₀)) z₀) := by
  have hanc : W.AncillasZero (ket z₀) := fun j z hz => by
    rw [ket_apply, ite_eq_right]
    rintro rfl
    exact hz (ha j)
  have hin : W.InRange L (ket z₀) := fun z hz => by
    rw [ket_apply, ite_eq_right]
    rintro rfl
    omega
  obtain ⟨h1, h2, _⟩ := xor_output W d (norm_ket z₀) hanc hin bs hbs
  refine ⟨h1, ?_⟩
  ext z
  rw [h2]
  simp only [ket_apply]
  by_cases hz : z = W.xorOn (d (W.val z₀)) z₀
  · subst hz
    have hcz : W.xorOn (d (W.val z₀)) z₀ W.ctrl = 1 := by
      rw [xorOn_off W _ _ fun i => (W.ctrl_sys i).symm, hc]
    rw [ite_eq_left hcz, xorOn_val, xorOn_xorOn, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hz]
    by_cases hcz : z W.ctrl = 1
    · rw [ite_eq_left hcz, ite_eq_right]
      intro h
      apply hz
      have hv : W.val z = W.val z₀ := by rw [← h, xorOn_val]
      rw [hv] at h
      calc z = W.xorOn (d (W.val z₀)) (W.xorOn (d (W.val z₀)) z) := (xorOn_xorOn W _ z).symm
        _ = W.xorOn (d (W.val z₀)) z₀ := by rw [h]
    · rw [ite_eq_right hcz, ite_eq_right]
      rintro rfl
      exact hcz hc

/-- The one-hot register, the source's "one-hot (unary) encoding": on the amplitudes, `|ℓ⟩|0⟩ ↦ |ℓ⟩|e_ℓ⟩`
is the case `d_ℓ = e_ℓ` of `QromLookup`. -/
theorem one_hot {L : ℕ} (W : IterWires n (Nat.clog 2 L) L) {φ : State n} (hn : ‖φ‖ = 1)
    (ha : W.AncillasZero φ) (hr : W.InRange L φ) (hc : ∀ z, z W.ctrl ≠ 1 → φ z = 0)
    (hd : ∀ j, AncillaZero (W.sys j) φ) (bs : List (Fin 2))
    (hbs : bs.length = (unary W L (W.xorLeaf (unitWord L))).measCount) (z : Qubits n) :
    (unary W L (W.xorLeaf (unitWord L))).output bs φ z =
      if ∀ j : Fin L, z (W.sys j) = if (j : ℕ) = W.val z then 1 else 0 then
        φ (W.xorOn (unitWord L (W.val z)) z) else 0 :=
  (qrom_lookup n L L W (unitWord L) φ hn ha hr hc hd bs hbs).2.1 z

/-- All `2 ^ (L - 1)` patterns together have probability `1`. -/
theorem patterns_total (L : ℕ) :
    (Fintype.card (List.Vector (Fin 2) (L - 1)) : ℝ) * (1 / 2) ^ (L - 1) = 1 := by
  rw [card_vector, Fintype.card_fin]
  push_cast
  rw [← mul_pow]
  norm_num

/-! ## `InRange` cannot be dropped -/

lemma tree_congr {leaf leaf' : ℕ → Fin n → Circuit Gate n} (l : List (Fin n × Fin n)) (lo m : ℕ)
    (p : Fin n) (h : ∀ ℓ, lo ≤ ℓ → ℓ < lo + m → leaf ℓ = leaf' ℓ) :
    tree leaf l lo m p = tree leaf' l lo m p := by
  induction l generalizing lo m p with
  | nil =>
    simp only [tree]
    by_cases hm : m = 0
    · rw [ite_eq_left hm, ite_eq_left hm]
    · rw [ite_eq_right hm, ite_eq_right hm, h lo le_rfl (by omega)]
  | cons x r ih =>
    obtain ⟨b, a⟩ := x
    simp only [tree]
    by_cases hc : m ≤ 2 ^ r.length
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ih lo m p h
    · have hp : 1 ≤ 2 ^ r.length := Nat.one_le_two_pow
      rw [ite_eq_right hc, ite_eq_right hc, ih lo _ a fun ℓ h1 h2 => h ℓ h1 (by omega),
        ih _ _ a fun ℓ h1 h2 => h ℓ (by omega) (by omega)]

lemma toNat_ones : ∀ k : ℕ, CIRCUIT.toNat (fun _ : Fin k => (1 : Fin 2)) = 2 ^ k - 1 := by
  intro k
  induction k with
  | zero => simp [CIRCUIT.toNat]
  | succ k ih =>
    rw [toNat_succ, ih]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [Fin.val_one, one_mul, pow_succ]
    omega

/-- The label of `inRange_needed`: the control and all index wires on. -/
def highLabel (k : ℕ) : Qubits (1 + k + k + 1) :=
  fun t => if (t : ℕ) ≤ k then 1 else 0

/-- **`InRange` cannot be dropped.** At `L = 3`, where a two-wire index can hold `3`: if the formula of
`XorCorrect` held on every input, for every data, then the circuit would have to depend on `d_3`, but it
is built from `d_0, d_1, d_2` only. By hand, index `3` gets `d_2`, as the source says for `L = 11`. -/
theorem inRange_needed :
    ¬ ∀ (d : ℕ → Qubits 1) (φ : State (1 + Nat.clog 2 3 + Nat.clog 2 3 + 1)), ‖φ‖ = 1 →
      (stdWires (Nat.clog 2 3) 1).AncillasZero φ →
      ∀ bs : List (Fin 2),
        bs.length = (unary (stdWires (Nat.clog 2 3) 1) 3
          ((stdWires (Nat.clog 2 3) 1).xorLeaf d)).measCount →
        ∀ z, (unary (stdWires (Nat.clog 2 3) 1) 3
            ((stdWires (Nat.clog 2 3) 1).xorLeaf d)).output bs φ z =
          if z (stdWires (Nat.clog 2 3) 1).ctrl = 1 then
            φ ((stdWires (Nat.clog 2 3) 1).xorOn (d ((stdWires (Nat.clog 2 3) 1).val z)) z)
          else φ z := by
  intro H
  set W := stdWires (Nat.clog 2 3) 1 with hW
  set z₀ := highLabel (Nat.clog 2 3) with hz₀
  have hc : z₀ W.ctrl = 1 := by
    simp [hz₀, highLabel, hW, stdWires]
  have hval : 3 ≤ W.val z₀ := by
    have h1 : W.val z₀ = CIRCUIT.toNat (fun _ : Fin (Nat.clog 2 3) => (1 : Fin 2)) := by
      simp only [IterWires.val]
      congr 1
      funext j
      have : (j : ℕ) < Nat.clog 2 3 := j.isLt
      have h2 : 1 + (j : ℕ) ≤ Nat.clog 2 3 := by omega
      simp [hz₀, highLabel, hW, stdWires, h2]
    rw [h1, toNat_ones]
    have : Nat.clog 2 3 = 2 := by norm_num
    rw [this]
    norm_num
  have hanc : W.AncillasZero (ket z₀) := fun j z hz => by
    rw [ket_apply, ite_eq_right]
    rintro rfl
    apply hz
    have h2 : ¬ (1 + Nat.clog 2 3 + (j : ℕ) ≤ Nat.clog 2 3) := by omega
    simp [hz₀, highLabel, hW, stdWires, h2]
  let d₀ : ℕ → Qubits 1 := fun _ => ![0]
  let d₁ : ℕ → Qubits 1 := fun ℓ => if ℓ < 3 then ![0] else ![1]
  have hsame : unary W 3 (W.xorLeaf d₀) = unary W 3 (W.xorLeaf d₁) :=
    tree_congr _ _ _ _ fun ℓ _ hℓ => by
      funext q
      have : d₀ ℓ = d₁ ℓ := by
        simp only [d₀, d₁]
        rw [ite_eq_left (by omega)]
      simp only [IterWires.xorLeaf, this]
  let bs : List (Fin 2) := List.replicate (unary W 3 (W.xorLeaf d₀)).measCount 0
  have hbs₀ : bs.length = (unary W 3 (W.xorLeaf d₀)).measCount := List.length_replicate ..
  have hbs₁ : bs.length = (unary W 3 (W.xorLeaf d₁)).measCount := by rw [← hsame, hbs₀]
  have h₀ := H d₀ (ket z₀) (norm_ket _) hanc bs hbs₀ z₀
  have h₁ := H d₁ (ket z₀) (norm_ket _) hanc bs hbs₁ z₀
  rw [← hsame, h₀, ite_eq_left hc, ite_eq_left hc] at h₁
  have hx₀ : W.xorOn (d₀ (W.val z₀)) z₀ = z₀ := by
    funext t
    simp [IterWires.xorOn, d₀]
  have hx₁ : W.xorOn (d₁ (W.val z₀)) z₀ ≠ z₀ := by
    intro h
    have h3 := congrFun h (W.sys 0)
    rw [xorOn_sys] at h3
    simp only [d₁] at h3
    rw [ite_eq_right (by omega)] at h3
    revert h3
    generalize z₀ (W.sys 0) = p
    revert p
    decide
  rw [hx₀, ket_apply, ket_apply, ite_eq_left rfl, ite_eq_right hx₁] at h₁
  exact one_ne_zero h₁

end

end QCertBench.QROM
