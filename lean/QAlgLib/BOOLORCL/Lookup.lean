import QAlgLib.BOOLORCL.Indicator

/-!
# BOOLORCL: the lookup circuit (proof)

LKS18 (arXiv:1812.00954v2) App. C, Theorem 2's proof (p. 16), with clean ancillas. The input of
`f : {0,1}^{h+k} → {0,1}^r` is split into `h` high bits `x_hi` and `k` low bits `x_lo`, and
`f̂(x_hi) = (f(x_hi x_lo))_{x_lo}` (their (32)).

1. `e^{(h)}(x_hi)` is computed by the indicator circuit.
2. Each output bit of `f̂(x_hi)` is the parity of some of its bits: an array of CNOT gates.
3. `e^{(k)}(x_lo)` is computed by the indicator circuit.
4. "All that remains is to return the correct column of `f̂(x_hi)`": the `r` vector products of
   `f̂(x_hi)` with `e^{(k)}(x_lo)`, `2^k` Toffoli gates each, XORed into `y`.
5. Steps 3, 2 and 1 run again and clear the ancillas (each is an XOR of a function of `x`).

The copies of `e^{(h)}(x_hi)` and `e^{(k)}(x_lo)` that the source makes only lower the depth, which
is not claimed, so they are left out.

* `exists_lookup`: the circuit on the wires `w`, with its T-count and ancillas.
-/

namespace QAlgLib.BOOLORCL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-- The ancillas: `e^{(h)}(x_hi)`, `e^{(k)}(x_lo)`, `f̂(x_hi)`, and those of the two indicator
circuits. -/
abbrev LookupAnc (h k r : ℕ) (A₁ A₂ : Type) : Type :=
  Qubits h ⊕ Qubits k ⊕ (Qubits k × Fin r) ⊕ A₁ ⊕ A₂

/-- **The lookup circuit** for `f`, on wires given by an injective `w` (input, output, ancillas):
it XORs `f(x)` into the output wires. -/
theorem exists_lookup {h k r q₁ q₂ N : ℕ} {A₁ A₂ : Type} (i₁ : IndicatorCircuit h A₁ q₁)
    (i₂ : IndicatorCircuit k A₂ q₂) (f : Qubits (h + k) → Qubits r)
    (w : Fin (h + k) ⊕ Fin r ⊕ LookupAnc h k r A₁ A₂ → Fin N) (hw : Function.Injective w) :
    ∃ C : Program N, tCount C = (2 * q₁ + 2 * q₂ + 2 ^ k * r) * 7 ∧
      ∀ y : Qubits N, (∀ a, y (w (.inr (.inr a))) = 0) →
        Maps C y (y + ∑ j, (Pi.single (w (.inr (.inl j))) (f (fun i => y (w (.inl i))) j) :
          Qubits N)) := by
  -- the wires
  let xh : Fin h → Fin N := fun i => w (.inl (Fin.castAdd k i))
  let xl : Fin k → Fin N := fun i => w (.inl (Fin.natAdd h i))
  let out : Fin r → Fin N := fun j => w (.inr (.inl j))
  let e₁ : Qubits h → Fin N := fun p => w (.inr (.inr (.inl p)))
  let e₂ : Qubits k → Fin N := fun p => w (.inr (.inr (.inr (.inl p))))
  let F : Qubits k × Fin r → Fin N := fun p => w (.inr (.inr (.inr (.inr (.inl p)))))
  let a₁ : A₁ → Fin N := fun p => w (.inr (.inr (.inr (.inr (.inr (.inl p))))))
  let a₂ : A₂ → Fin N := fun p => w (.inr (.inr (.inr (.inr (.inr (.inr p))))))
  obtain ⟨C₁, t₁, m₁⟩ := i₁ N (Sum.elim xh (Sum.elim e₁ a₁)) (by
    rintro (i | i | i) (j | j | j) h <;> have h := hw h <;> simp_all)
  obtain ⟨C₂, t₂, m₂⟩ := i₂ N (Sum.elim xl (Sum.elim e₂ a₂)) (by
    rintro (i | i | i) (j | j | j) h <;> have h := hw h <;> simp_all)
  simp only [Sum.elim_inl, Sum.elim_inr] at m₁ m₂
  let P : Program N := cnotArray (fun i : Qubits h × (Qubits k × Fin r) => e₁ i.1)
    (fun i => F i.2) (fun i => f (Fin.append i.1 i.2.1) i.2.2)
  let D : Program N := array fun i : Qubits k × Fin r => ctToffoli (e₂ i.1) (F i) (out i.2)
  refine ⟨C₁ ++ P ++ C₂ ++ D ++ C₂ ++ P ++ C₁, ?_, fun y hy => ?_⟩
  · have hD : tCount D = 2 ^ k * r * 7 := by
      rw [tCount_array _ 7 fun i => tCount_ctToffoli _ _ _]
      simp [Qubits]
    have hP : tCount P = 0 := tCount_cnotArray _ _ _
    simp only [tCount_append, t₁, t₂, hD, hP]
    ring
  have ne : ∀ {u v}, u ≠ v → w u ≠ w v := fun h => hw.ne h
  set p : Qubits h := fun i => y (xh i) with hp
  set q : Qubits k := fun i => y (xl i) with hq
  have hx : (fun i => y (w (.inl i))) = Fin.append p q := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  rw [hx]
  -- what each stage XORs into the register
  set E₁ : Qubits N := Pi.single (e₁ p) 1 with hE₁
  set E₂ : Qubits N := Pi.single (e₂ q) 1 with hE₂
  set T : Qubits N := ∑ i : Qubits k × Fin r, Pi.single (F i) (f (Fin.append p i.1) i.2) with hT
  set O : Qubits N := ∑ j, Pi.single (out j) (f (Fin.append p q) j) with hO
  -- where each of them vanishes, and its values on the ancillas
  have E₁0 : ∀ u, u ≠ .inr (.inr (.inl p)) → E₁ (w u) = 0 := fun u hu =>
    Pi.single_eq_of_ne (ne hu) _
  have E₂0 : ∀ u, u ≠ .inr (.inr (.inr (.inl q))) → E₂ (w u) = 0 := fun u hu =>
    Pi.single_eq_of_ne (ne hu) _
  have T0 : ∀ u, (∀ i, u ≠ .inr (.inr (.inr (.inr (.inl i))))) → T (w u) = 0 := fun u hu => by
    rw [hT, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (ne (hu i)) _
  have O0 : ∀ u, (∀ j, u ≠ .inr (.inl j)) → O (w u) = 0 := fun u hu => by
    rw [hO, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (ne (hu i)) _
  have TF : ∀ i, T (F i) = f (Fin.append p i.1) i.2 := fun i => by
    rw [hT, Finset.sum_apply, Finset.sum_eq_single i]
    · exact Pi.single_eq_same _ _
    · intro j _ hj
      exact Pi.single_eq_of_ne (ne (by simpa using hj.symm)) _
    · simp
  have E₁e : ∀ p', E₁ (e₁ p') = if p' = p then 1 else 0 := fun p' => by
    simp [hE₁, e₁, Pi.single_apply, hw.eq_iff]
  have E₂e : ∀ q', E₂ (e₂ q') = if q' = q then 1 else 0 := fun q' => by
    simp [hE₂, e₂, Pi.single_apply, hw.eq_iff]
  -- the stages, on any register `y + z` whose `z` they do not read
  have S₁ : ∀ z : Qubits N, (∀ i, z (xh i) = 0) → (∀ a, z (a₁ a) = 0) →
      Maps C₁ (y + z) (y + z + E₁) := fun z h1 h2 => by
    have h := m₁ (y + z) fun a => by rw [Pi.add_apply, h2, add_zero]; exact hy _
    have e : (fun i => (y + z) (xh i)) = p := funext fun i => by rw [Pi.add_apply, h1, add_zero]
    rwa [e] at h
  have S₂ : ∀ z : Qubits N, (∀ i, z (xl i) = 0) → (∀ a, z (a₂ a) = 0) →
      Maps C₂ (y + z) (y + z + E₂) := fun z h1 h2 => by
    have h := m₂ (y + z) fun a => by rw [Pi.add_apply, h2, add_zero]; exact hy _
    have e : (fun i => (y + z) (xl i)) = q := funext fun i => by rw [Pi.add_apply, h1, add_zero]
    rwa [e] at h
  have SP : ∀ z : Qubits N, (∀ p', z (e₁ p') = if p' = p then 1 else 0) →
      Maps P (y + z) (y + z + T) := fun z h1 => by
    have h := maps_cnotArray (fun i : Qubits h × (Qubits k × Fin r) => e₁ i.1)
      (fun i => F i.2) (fun i => f (Fin.append i.1 i.2.1) i.2.2) (fun i j => ne (by simp)) (y + z)
    have hv : ∀ p', (y + z) (e₁ p') = if p' = p then 1 else 0 := fun p' => by
      rw [Pi.add_apply, h1, show y (e₁ p') = 0 from hy _, zero_add]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p] at h
    · simpa only [hv, ite_true, one_mul] using h
    · intro p' _ hne
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hv, hne]
    · simp
  have SD : Maps D (y + (E₁ + T + E₂)) (y + (E₁ + T + E₂) + O) := by
    have h := maps_toffArray (fun i : Qubits k × Fin r => e₂ i.1) F (fun i => out i.2)
      (fun i => ne (by simp)) (fun i j => ne (by simp)) (fun i j => ne (by simp))
      (y + (E₁ + T + E₂))
    have hv : ∀ q', (y + (E₁ + T + E₂)) (e₂ q') = if q' = q then 1 else 0 := fun q' => by
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, E₂e, E₁0 _ (by simp), T0 _ (by simp),
        show y (e₂ q') = 0 from hy _]
      simp
    have hF : ∀ i, (y + (E₁ + T + E₂)) (F i) = f (Fin.append p i.1) i.2 := fun i => by
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, TF, E₁0 _ (by simp), E₂0 _ (by simp),
        show y (F i) = 0 from hy _]
      simp
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q] at h
    · simpa only [hv, hF, ite_true, one_mul] using h
    · intro q' _ hne
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hv, hne]
    · simp
  -- the run
  have s1 := S₁ 0 (fun _ => rfl) (fun _ => rfl)
  have s2 := SP E₁ E₁e
  have s3 := S₂ (E₁ + T) (fun i => by rw [Pi.add_apply, E₁0 _ (by simp), T0 _ (by simp), add_zero])
    (fun i => by rw [Pi.add_apply, E₁0 _ (by simp), T0 _ (by simp), add_zero])
  have s5 := S₂ (E₁ + T + E₂ + O)
    (fun i => by simp only [Pi.add_apply]; rw [E₁0 _ (by simp), T0 _ (by simp), E₂0 _ (by simp),
      O0 _ (by simp)]; rfl)
    (fun i => by simp only [Pi.add_apply]; rw [E₁0 _ (by simp), T0 _ (by simp), E₂0 _ (by simp),
      O0 _ (by simp)]; rfl)
  have s6 := SP (E₁ + T + O) (fun p' => by
    simp only [Pi.add_apply]; rw [E₁e, T0 _ (by simp), O0 _ (by simp), add_zero, add_zero])
  have s7 := S₁ (E₁ + O)
    (fun i => by rw [Pi.add_apply, E₁0 _ (by simp), O0 _ (by simp), add_zero])
    (fun i => by rw [Pi.add_apply, E₁0 _ (by simp), O0 _ (by simp), add_zero])
  have r1 : y + 0 + E₁ = y + E₁ := by rw [add_zero]
  have r2 : y + E₁ + T = y + (E₁ + T) := add_assoc _ _ _
  have r3 : y + (E₁ + T) + E₂ = y + (E₁ + T + E₂) := add_assoc _ _ _
  have r4 : y + (E₁ + T + E₂) + O = y + (E₁ + T + E₂ + O) := add_assoc _ _ _
  have r5 : y + (E₁ + T + E₂ + O) + E₂ = y + (E₁ + T + O) := by
    calc _ = y + (E₁ + T + O) + (E₂ + E₂) := by abel
      _ = _ := by rw [qubits_add_self, add_zero]
  have r6 : y + (E₁ + T + O) + T = y + (E₁ + O) := by
    calc _ = y + (E₁ + O) + (T + T) := by abel
      _ = _ := by rw [qubits_add_self, add_zero]
  have r7 : y + (E₁ + O) + E₁ = y + O := by
    calc _ = y + O + (E₁ + E₁) := by abel
      _ = _ := by rw [qubits_add_self, add_zero]
  rw [r1, add_zero] at s1
  rw [r2] at s2
  rw [r3] at s3
  rw [r4] at SD
  rw [r5] at s5
  rw [r6] at s6
  rw [r7] at s7
  exact (((((s1.append s2).append s3).append SD).append s5).append s6).append s7

end

end QAlgLib.BOOLORCL
