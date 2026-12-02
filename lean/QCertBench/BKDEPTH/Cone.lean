import QCertBench.BKDEPTH.Support

/-!
# BKDEPTH: BK09 Lemma 8.10, the lower bound (proof of `ParityLower`)

BK09's proof (p. 27): "Since the state of the last output qubit depends on every input qubit, and the
circuit has only 1– and 2–qubit gates, the depth of the circuit must be in `Ω(log n)`". Written out
(reading (a), R9):

* **Times.** Run the gates as early as possible: a gate starts one step after the latest gate on its
  wires (`stepTimes`). The time reached on each wire is the number of gates of a path of gates ending
  there, so at most the depth (`finalTimes_le_circDepth`).
* **Backward light cone.** In the Heisenberg picture `U† A U`, going backward through the circuit:
  * a gate whose wires miss the current cone commutes with the operator and drops out;
  * a gate that touches the cone adds its wires (`cone_step`).
* **The count.** With `t` the times before the gate, the weighted count `Σ_{w ∈ cone} 2^{t w}` does
  not increase: a gate at time `T` on at most two wires replaces one or two terms `2^T` by at most two
  terms `2^{T−1}` (`potential_step`). It starts at `2^{time of the last wire}` and ends at the size of
  the cone (`cone_circuit`).
* **Parity.** `U_p† Z_n U_p` is the diagonal `(−1)^{x₁ + ⋯ + x_n}`, which acts on every wire. So the
  final cone is every wire, and `n ≤ 2^depth`.
-/

namespace QCertBench.BKDEPTH

open QCertBench.CIRCUIT

variable {n : ℕ}

/-! ## Times and depth -/

section Times

variable {G : ℕ → Type}

/-- The wires of an instruction. -/
def wiresOf (g : Instr G n) : Finset (Fin n) :=
  Finset.univ.image g.wires

/-- **One gate as early as possible**: it runs one step after the latest time on its wires. -/
def stepTimes (t : Fin n → ℕ) (g : Instr G n) : Fin n → ℕ :=
  fun v => if v ∈ wiresOf g then (wiresOf g).sup t + 1 else t v

/-- The time reached on each wire after the circuit. -/
def finalTimes (C : Circuit G n) : Fin n → ℕ :=
  C.foldl stepTimes fun _ => 0

lemma meets_of_mem {g h : Instr G n} {u : Fin n} (hg : u ∈ wiresOf g) (hh : u ∈ wiresOf h) :
    Instr.Meets g h := by
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hg
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hh
  exact ⟨a, b, ha.trans hb.symm⟩

lemma gatePath_length_le (C : Circuit G n) {π : List (Fin C.length)} (hπ : IsGatePath C π) :
    π.length ≤ C.length := by
  have hc : π.IsChain (· < ·) := hπ.imp fun _ _ h => h.1
  have hnd : π.Nodup := (List.isChain_iff_pairwise.1 hc).imp ne_of_lt
  simpa using hnd.length_le_card

lemma le_circDepth (C : Circuit G n) {π : List (Fin C.length)} (hπ : IsGatePath C π) :
    π.length ≤ circDepth C :=
  le_csSup ⟨C.length, by rintro k ⟨π, hπ, rfl⟩; exact gatePath_length_le C hπ⟩ ⟨π, hπ, rfl⟩

/-- Each time reached is `0` or the number of gates of a path of gates whose last gate is on the
wire. -/
lemma finalTimes_path : ∀ (C : Circuit G n) (v : Fin n), finalTimes C v = 0 ∨
    ∃ π : List (Fin C.length), IsGatePath C π ∧ π.length = finalTimes C v ∧
      ∃ p, π.getLast? = some p ∧ v ∈ wiresOf C[p] := by
  intro C
  induction C using List.reverseRecOn with
  | nil => intro v; left; rfl
  | append_singleton C g ih =>
    intro v
    have hft : finalTimes (C ++ [g]) = stepTimes (finalTimes C) g := by
      simp [finalTimes, List.foldl_append]
    have hlen : (C ++ [g]).length = C.length + 1 := by simp
    let up : Fin C.length → Fin (C ++ [g]).length := fun p => ⟨p.1, by rw [hlen]; omega⟩
    let last : Fin (C ++ [g]).length := ⟨C.length, by rw [hlen]; omega⟩
    have hup : ∀ p, (C ++ [g])[up p] = C[p] := fun p => List.getElem_append_left p.2
    have hlast : (C ++ [g])[last] = g := by simp [last]
    have hlift : ∀ π : List (Fin C.length), IsGatePath C π → IsGatePath (C ++ [g]) (π.map up) := by
      intro π hπ
      refine List.isChain_map_of_isChain up ?_ hπ
      intro p q ⟨hpq, hm⟩
      refine ⟨hpq, ?_⟩
      rw [hup, hup]
      exact hm
    rw [hft]
    by_cases hv : v ∈ wiresOf g
    · right
      obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (wiresOf g) (finalTimes C) ⟨v, hv⟩
      have hsup : (wiresOf g).sup (finalTimes C) = finalTimes C u :=
        le_antisymm (Finset.sup_le hmax) (Finset.le_sup hu)
      simp only [stepTimes, hv, ↓reduceIte, hsup]
      rcases ih u with h0 | ⟨π, hπ, hl, p, hp, hup'⟩
      · refine ⟨[last], List.IsChain.singleton _, by simp [h0], last, rfl, by rw [hlast]; exact hv⟩
      · refine ⟨π.map up ++ [last], ?_, by simp [hl], last, by simp, by rw [hlast]; exact hv⟩
        rw [IsGatePath, List.isChain_append]
        refine ⟨hlift π hπ, List.IsChain.singleton _, ?_⟩
        intro x hx y hy
        rw [List.getLast?_map, hp] at hx
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        refine ⟨by simp [Fin.lt_def, up, last], ?_⟩
        rw [hup, hlast]
        exact meets_of_mem hup' hu
    · simp only [stepTimes, hv, ↓reduceIte]
      rcases ih v with h0 | ⟨π, hπ, hl, p, hp, hvp⟩
      · exact Or.inl h0
      · right
        refine ⟨π.map up, hlift π hπ, by simp [hl], up p, by simp [hp], ?_⟩
        rw [hup]
        exact hvp

/-- **The time reached on a wire is at most the depth.** -/
lemma finalTimes_le_circDepth (C : Circuit G n) (v : Fin n) : finalTimes C v ≤ circDepth C := by
  rcases finalTimes_path C v with h0 | ⟨π, hπ, hl, -⟩
  · rw [h0]
    exact Nat.zero_le _
  · rw [← hl]
    exact le_circDepth C hπ

end Times

/-! ## The backward light cone -/

/-- The cone before a gate: unchanged if the gate misses it, joined with the gate's wires otherwise. -/
def backCone (g : Instr UGate n) (L : Finset (Fin n)) : Finset (Fin n) :=
  if Disjoint (wiresOf g) L then L else L ∪ wiresOf g

lemma cone_step (g : Instr UGate n) {L : Finset (Fin n)} {A : Op n} (hA : SuppOn L A) :
    SuppOn (backCone g L) ((g.eval uGateOp).conjTranspose * A * g.eval uGateOp) := by
  have hU : SuppOn (wiresOf g) (g.eval uGateOp) := suppOn_embed g.wires _
  unfold backCone
  split_ifs with hd
  · have hcomm : g.eval uGateOp * A = A * g.eval uGateOp := commute_of_disjoint hU hA hd
    have hunit : (g.eval uGateOp).conjTranspose * g.eval uGateOp = 1 := by
      have := embed_mem_unitaryGroup g.wires g.gate.2
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this
      exact this
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
    exact hA
  · refine (suppOn_mul (suppOn_mul (suppOn_conjTranspose hU) hA) hU).mono ?_
    intro i hi
    simp only [Finset.mem_union] at hi ⊢
    tauto

/-- **The weighted count of the cone does not increase backward through a gate on at most two
wires.** -/
lemma potential_step (g : Instr UGate n) (hg : g.arity ≤ 2) (t : Fin n → ℕ) (L : Finset (Fin n)) :
    ∑ v ∈ backCone g L, 2 ^ t v ≤ ∑ v ∈ L, 2 ^ stepTimes t g v := by
  unfold backCone
  split_ifs with hd
  · apply le_of_eq
    refine Finset.sum_congr rfl fun v hv => ?_
    have : v ∉ wiresOf g := fun h => Finset.disjoint_left.1 hd h hv
    simp [stepTimes, this]
  · set W := wiresOf g
    set T := W.sup t
    have hW : W.card ≤ 2 := by
      rw [show W = Finset.univ.image g.wires from rfl,
        Finset.card_image_of_injective _ g.wires.injective]
      simpa using hg
    obtain ⟨u, huW, huL⟩ := Finset.not_disjoint_iff.1 hd
    have h1 : ∑ v ∈ L ∪ W, 2 ^ t v = ∑ v ∈ L \ W, 2 ^ t v + ∑ v ∈ W, 2 ^ t v := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
    have h2 : ∑ v ∈ W, 2 ^ t v ≤ 2 ^ (T + 1) := by
      calc ∑ v ∈ W, 2 ^ t v ≤ ∑ _v ∈ W, 2 ^ T :=
            Finset.sum_le_sum fun v hv => Nat.pow_le_pow_right (by norm_num) (Finset.le_sup hv)
        _ = W.card * 2 ^ T := by simp
        _ ≤ 2 * 2 ^ T := Nat.mul_le_mul_right _ hW
        _ = 2 ^ (T + 1) := by ring
    have h3 : ∑ v ∈ L, 2 ^ stepTimes t g v =
        ∑ v ∈ L \ W, 2 ^ t v + ∑ v ∈ L ∩ W, 2 ^ (T + 1) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : L ∩ W ⊆ L)]
      congr 1
      · rw [Finset.sdiff_inter_self_left]
        refine Finset.sum_congr rfl fun v hv => ?_
        have : v ∉ W := (Finset.mem_sdiff.1 hv).2
        simp [stepTimes, W, this]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have : v ∈ W := (Finset.mem_inter.1 hv).2
        simp [stepTimes, W, T, this]
    have h4 : 2 ^ (T + 1) ≤ ∑ v ∈ L ∩ W, 2 ^ (T + 1) :=
      Finset.single_le_sum (f := fun _ => 2 ^ (T + 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_inter.2 ⟨huL, huW⟩)
    rw [h1, h3]
    omega

/-- **The light cone of a circuit**: an operator acting on `L`, conjugated by the circuit, acts on a
cone `L₀` whose weighted count at the starting times is at most that of `L` at the final times. -/
theorem cone_circuit : ∀ (C : Circuit UGate n) (t : Fin n → ℕ) (L : Finset (Fin n)) (A : Op n),
    (∀ g ∈ C, g.arity ≤ 2) → SuppOn L A →
      ∃ L₀, SuppOn L₀ ((C.eval uGateOp).conjTranspose * A * C.eval uGateOp) ∧
        ∑ v ∈ L₀, 2 ^ t v ≤ ∑ v ∈ L, 2 ^ (C.foldl stepTimes t) v
  | [], t, L, A, _, hA => ⟨L, by simpa [Circuit.eval] using hA, le_rfl⟩
  | g :: C, t, L, A, har, hA => by
    obtain ⟨L₁, h₁, hp₁⟩ := cone_circuit C (stepTimes t g) L A
      (fun g' hg' => har g' (List.mem_cons_of_mem _ hg')) hA
    refine ⟨backCone g L₁, ?_, (potential_step g (har g (by simp)) t L₁).trans ?_⟩
    · have h := cone_step g h₁
      have he : Circuit.eval uGateOp (g :: C) = Circuit.eval uGateOp C * g.eval uGateOp := rfl
      rw [he, Matrix.conjTranspose_mul]
      simpa [Matrix.mul_assoc] using h
    · simpa using hp₁

/-! ## Parity -/

/-- `Z` on the last wire, `(−1)^{x_n}`. -/
noncomputable def zLast (m : ℕ) : Op (m + 1) :=
  Matrix.diagonal fun x => (-1 : ℂ) ^ (x (Fin.last m)).val

lemma suppOn_zLast (m : ℕ) : SuppOn {Fin.last m} (zLast m) := by
  refine ⟨fun x y ⟨i, hi, hxy⟩ => ?_, fun x y x' y' hxy hxy' hx hy => ?_⟩
  · have : x ≠ y := fun h => hxy (by rw [h])
    simp [zLast, Matrix.diagonal_apply_ne _ this]
  · have hl : x (Fin.last m) = x' (Fin.last m) := hx _ (by simp)
    have hl' : y (Fin.last m) = y' (Fin.last m) := hy _ (by simp)
    by_cases h : x = y
    · subst h
      have : x' = y' := by
        funext i
        by_cases hi : i = Fin.last m
        · subst hi
          rw [← hl, hl']
        · exact hxy' i (by simpa using hi)
      subst this
      simp [zLast, hl]
    · have h' : x' ≠ y' := by
        intro h'
        apply h
        funext i
        by_cases hi : i = Fin.last m
        · subst hi
          rw [hl, hl', h']
        · exact hxy i (by simpa using hi)
      simp [zLast, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h']

/-- **The diagonal of `E† Z_n E`** for `E = e^{iθ} U_p`: `(−1)^{x₁ + ⋯ + x_n}`. -/
lemma parity_diag (m : ℕ) (θ : ℝ) (x : Qubits (m + 1)) :
    ((Complex.exp (θ * Complex.I) • parityOp (m + 1)).conjTranspose * zLast m *
        (Complex.exp (θ * Complex.I) • parityOp (m + 1))) x x =
      (-1 : ℂ) ^ (∑ j, x j).val := by
  set c := Complex.exp (θ * Complex.I)
  have hc : star c * c = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (parityMap (m + 1) x)]
  · rw [zLast, Matrix.mul_diagonal]
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, parityOp, Matrix.of_apply,
      ↓reduceIte, smul_eq_mul, mul_one]
    have hlast : parityMap (m + 1) x (Fin.last m) = ∑ j, x j := by
      simp [parityMap]
    rw [hlast]
    calc star c * (-1 : ℂ) ^ (∑ j, x j).val * c = (star c * c) * (-1 : ℂ) ^ (∑ j, x j).val := by
          ring
      _ = _ := by rw [hc, one_mul]
  · intro b _ hb
    simp [parityOp, hb]
  · simp

/-- **BK09 Lemma 8.10, the lower bound.** -/
theorem parityLower : ParityLower := by
  intro n C θ har heq
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    obtain ⟨L₀, hsupp, hpot⟩ := cone_circuit C (fun _ => 0) {Fin.last m} (zLast m) har
      (suppOn_zLast m)
    rw [heq] at hsupp
    -- the cone is every wire
    have hall : L₀ = Finset.univ := by
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, i ∉ L₀ := by
        by_contra h
        push Not at h
        exact hne (Finset.eq_univ_of_forall h)
      let x₁ : Qubits (m + 1) := Pi.single i 1
      have h := hsupp.2 0 0 x₁ x₁ (fun _ _ => rfl) (fun _ _ => rfl)
        (fun j hj => by
          have : j ≠ i := fun h => hi (h ▸ hj)
          simp [x₁, this])
        (fun j hj => by
          have : j ≠ i := fun h => hi (h ▸ hj)
          simp [x₁, this])
      rw [parity_diag, parity_diag] at h
      have hs : ∑ j, x₁ j = 1 := by simp [x₁]
      rw [hs] at h
      norm_num at h
    rw [hall] at hpot
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, Finset.sum_singleton] at hpot
    exact hpot.trans (Nat.pow_le_pow_right (by norm_num) (finalTimes_le_circDepth C _))

end QCertBench.BKDEPTH
