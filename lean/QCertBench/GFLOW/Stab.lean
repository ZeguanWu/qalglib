import QCertBench.GFLOW.Statement
import QCertBench.PATTERNSEM.Main
import QCertBench.OPENGRAPH.Main
import QCertBench.GRAPHSTATE.Main

/-!
# GFLOW: the stabilizer of a correcting set

BKMP07 p. 9 completes the corrections of `i` to the stabilizer `K_{g(i)} = ∏_{j∈g(i)} K_j`, which fixes
`E_G N_{I^c}` by Eq. (1) when `g(i) ⊆ I^c`. In coordinates, `K_S = ± X_S Z_{Odd(S)}`:
* `flipSet S b z` flips the bits of `S` when `b = 1` (`X_S^b`); `zSign T z = (-1)^{Σ_{u∈T} z_u}`
  (`Z_T`);
* `entPrep_update`: Eq. (1) at one non-input `a` (item OPENGRAPH's `corrOp_entPrep`), in coordinates;
* `entPrep_flipSet`: for `S ⊆ I^c`, `⟨x ⊕ 1_S|E_G N_{I^c} ψ⟩ = ε (-1)^{Σ_{u∈Odd(S)} x_u}
  ⟨x|E_G N_{I^c} ψ⟩` with a sign `ε` independent of `x` and `ψ` (`ε = (-1)^{#edges inside S}`), by
  induction on `S` with OPENGRAPH's `Odd(K Δ L) = Odd(K) Δ Odd(L)`.
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM
  QCertBench.GRAPHSTATE QCertBench.PAULI QCertBench.CIRCUIT

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### `X_S` and `Z_T` in coordinates -/

/-- `X_S^b` on a basis label: the bits of `S` are flipped when `b = 1`. -/
def flipSet (S : Finset V) (b : Fin 2) (z : VQubits V) : VQubits V :=
  fun a => if a ∈ S then z a + b else z a

/-- `Z_T` on a basis label: the sign `(-1)^{Σ_{u∈T} z_u}`. -/
def zSign (T : Finset V) (z : VQubits V) : ℂ :=
  ∏ u ∈ T, (-1 : ℂ) ^ (z u : ℕ)

omit [Fintype V] in
lemma flipSet_zero (S : Finset V) (z : VQubits V) : flipSet S 0 z = z := by
  funext a
  simp [flipSet]

lemma fin2_add_add (v b : Fin 2) : v + b + b = v := by
  fin_cases v <;> fin_cases b <;> rfl

omit [Fintype V] in
lemma flipSet_flipSet (S : Finset V) (b : Fin 2) (z : VQubits V) :
    flipSet S b (flipSet S b z) = z := by
  funext a
  by_cases ha : a ∈ S <;> simp [flipSet, ha, fin2_add_add]

lemma neg_one_pow_fin2_add_one (v : Fin 2) :
    (-1 : ℂ) ^ ((v + 1 : Fin 2) : ℕ) = -(-1 : ℂ) ^ (v : ℕ) := by
  fin_cases v <;> simp

lemma neg_one_pow_fin2_mul_self (v : Fin 2) :
    (-1 : ℂ) ^ (v : ℕ) * (-1 : ℂ) ^ (v : ℕ) = 1 := by
  fin_cases v <;> simp

omit [Fintype V] [DecidableEq V] in
lemma zSign_mul_self (T : Finset V) (z : VQubits V) : zSign T z * zSign T z = 1 := by
  rw [zSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun u _ => neg_one_pow_fin2_mul_self (z u)

omit [Fintype V] in
/-- `Z_{A Δ B} = Z_A Z_B`. -/
lemma zSign_symmDiff (A B : Finset V) (z : VQubits V) :
    zSign (symmDiff A B) z = zSign A z * zSign B z := by
  have hA : zSign A z = zSign (A \ B) z * zSign (A ∩ B) z := by
    rw [zSign, zSign, zSign, ← Finset.prod_union (Finset.disjoint_sdiff_inter A B),
      Finset.sdiff_union_inter]
  have hB : zSign B z = zSign (B \ A) z * zSign (A ∩ B) z := by
    rw [zSign, zSign, zSign, ← Finset.prod_union, Finset.inter_comm, Finset.sdiff_union_inter]
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter B A
  have hS : zSign (symmDiff A B) z = zSign (A \ B) z * zSign (B \ A) z := by
    rw [zSign, zSign, zSign, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  rw [hA, hB, hS]
  have h := zSign_mul_self (A ∩ B) z
  linear_combination (-(zSign (A \ B) z * zSign (B \ A) z)) * h

omit [Fintype V] in
/-- Flipping the bits of `S` multiplies `Z_T` by `(-1)^{|T ∩ S|}` (for `b = 1`). -/
lemma zSign_flipSet (T S : Finset V) (b : Fin 2) (z : VQubits V) :
    zSign T (flipSet S b z) = (-1 : ℂ) ^ ((b : ℕ) * (T ∩ S).card) * zSign T z := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · simp [flipSet_zero]
  · have : ∀ u ∈ T, (-1 : ℂ) ^ (flipSet S 1 z u : ℕ) =
        (if u ∈ S then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (z u : ℕ) := by
      intro u _
      by_cases hu : u ∈ S
      · simp [flipSet, hu, neg_one_pow_fin2_add_one]
      · simp [flipSet, hu]
    rw [zSign, Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_ite,
      Finset.prod_const_one, mul_one, Finset.prod_const, ← zSign, Finset.filter_mem_eq_inter]
    simp

/-! ### Eq. (1) at one vertex, in coordinates -/

omit [Fintype V] in
lemma corrLabel_entry (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (p q : Fin 2) :
    pauliMat (corrLabel G a b) p q =
      if b = a then (if q = p + 1 then 1 else 0)
      else if G.Adj a b then (if q = p then (-1 : ℂ) ^ (p : ℕ) else 0)
      else (if q = p then 1 else 0) := by
  unfold corrLabel
  split_ifs <;> fin_cases p <;> fin_cases q <;>
    simp_all [pauliMat, pauliXMat, pauliZMat]

/-- `(K_a w)(x) = (-1)^{Σ_{b∼a} x_b} w(x with x_a flipped)`. -/
lemma vact_corrOp_coord (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (w : VState V)
    (x : VQubits V) :
    vact (corrOp G a) w x =
      zSign (G.neighborFinset a) x * w (Function.update x a (x a + 1)) := by
  rw [vact_apply, Finset.sum_eq_single (Function.update x a (x a + 1))]
  · congr 1
    rw [corrOp, VLocal.vPauli_apply, zSign, SimpleGraph.neighborFinset_eq_filter,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [corrLabel_entry]
    by_cases hb : b = a
    · subst hb
      simp
    · simp only [hb, ↓reduceIte, Function.update_of_ne hb]
  · intro z _ hz
    obtain ⟨b, hb⟩ : ∃ b, z b ≠ Function.update x a (x a + 1) b := Function.ne_iff.mp hz
    rw [corrOp, VLocal.vPauli_apply, Finset.prod_eq_zero (Finset.mem_univ b), zero_mul]
    rw [corrLabel_entry]
    by_cases hba : b = a
    · subst hba
      simp only [Function.update_self] at hb
      simp [hb]
    · rw [Function.update_of_ne hba] at hb
      by_cases hab : G.Adj a b <;> simp [hba, hab, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Eq. (1) at a non-input `a`**, in coordinates: flipping the bit of `a` multiplies the amplitude
of `E_G N_{I^c} ψ` by `(-1)^{Σ_{b∼a} x_b}`. -/
lemma entPrep_update (og : OpenGraph V) [DecidableRel og.G.Adj] {a : V} (ha : a ∉ og.I)
    (ψ : VState {a // a ∈ og.I}) (x : VQubits V) :
    entPrep og ψ (Function.update x a (x a + 1)) =
      zSign (og.G.neighborFinset a) x * entPrep og ψ x := by
  have h := congrArg (fun w : VState V => w x) (corrOp_entPrep og a ha ψ)
  simp only [vact_corrOp_coord] at h
  conv_rhs => rw [← h]
  rw [← mul_assoc, zSign_mul_self, one_mul]

/-! ### Eq. (1) on a set: `K_S = ± X_S Z_{Odd(S)}` -/

omit [Fintype V] in
lemma flipSet_insert {a : V} {S : Finset V} (ha : a ∉ S) (b : Fin 2) (z : VQubits V) :
    flipSet (insert a S) b z = Function.update (flipSet S b z) a (flipSet S b z a + b) := by
  funext u
  by_cases hu : u = a
  · subst hu
    simp [flipSet, ha]
  · simp [flipSet, hu]

/-- **The stabilizer of a set of non-inputs** (BKMP07 p. 9, `K_{g(i)} E_G N_{I^c} = E_G N_{I^c}`), in
coordinates: for `S ⊆ I^c` there is a sign `ε`, `|ε| = 1`, with
`⟨x ⊕ 1_S|E_G N_{I^c} ψ⟩ = ε (-1)^{Σ_{u∈Odd(S)} x_u} ⟨x|E_G N_{I^c} ψ⟩` for all `x` and `ψ`. -/
theorem entPrep_flipSet (og : OpenGraph V) [DecidableRel og.G.Adj] :
    ∀ (S : Finset V), (∀ a ∈ S, a ∉ og.I) → ∃ ε : ℂ, ‖ε‖ = 1 ∧
      ∀ (ψ : VState {a // a ∈ og.I}) (x : VQubits V),
        entPrep og ψ (flipSet S 1 x) = ε * zSign (oddNbhd og.G S) x * entPrep og ψ x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, by simp, fun ψ x => ?_⟩
    have : flipSet (∅ : Finset V) 1 x = x := by
      funext a
      simp [flipSet]
    rw [this, oddNbhd_empty]
    simp [zSign]
  | insert a S ha ih =>
    intro hS
    obtain ⟨ε, hε, h⟩ := ih fun b hb => hS b (Finset.mem_insert_of_mem hb)
    have haI : a ∉ og.I := hS a (Finset.mem_insert_self a S)
    refine ⟨ε * (-1 : ℂ) ^ (og.G.neighborFinset a ∩ S).card, ?_, fun ψ x => ?_⟩
    · rw [norm_mul, hε, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hins : insert a S = symmDiff {a} S := by
      ext u
      by_cases hu : u = a
      · subst hu
        simp [ha, Finset.mem_symmDiff]
      · simp [hu, Finset.mem_symmDiff]
    rw [flipSet_insert ha 1, entPrep_update og haI, h, zSign_flipSet, hins, oddNbhd_symmDiff,
      oddNbhd_singleton, zSign_symmDiff]
    simp only [Fin.isValue, Fin.val_one, one_mul]
    ring

end

end QCertBench.GFLOW
