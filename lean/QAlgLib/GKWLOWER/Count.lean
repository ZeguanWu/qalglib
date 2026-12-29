import QAlgLib.GKWLOWER.Statement
import QAlgLib.GKWCOUNT.TheoremA2
import QAlgLib.DIAMOND.TraceNorm
import QAlgLib.DENSITY.Sanity
import QAlgLib.QPE.Run

/-!
# GKWLOWER: the counting argument of Proposition 4.13 (GKW24 p. 28)

Item `GKWLOWER` (`items/GKWLOWER/ITEM.md`, R10). The proof of Proposition 4.13 applies "the same
counting argument used in the proof of Proposition 4.12", that is, the one of Proposition 4.6
(p. 25): by Lemma 4.8 every circuit of Proposition 4.13 has a canonical form, Eq. (70),
`|φ⟩|0^t⟩ ∝ C M_t ⋯ M_1 |0^{2n}⟩|T⟩^{⊗t}`, and two unitaries of the packing of Fact 4.16 cannot share
a canonical form. This file proves the steps that do not use the number of Clifford unitaries:

* `canon`, `canon_eq`: the state `|φ⟩⟨φ|` is a function of the canonical form (Eq. (70) fixes `|φ⟩`
  up to a phase);
* `card_le_of_bad`: if every unitary of a family `3ε`-separated in trace distance has a circuit
  with fewer than `T` magic states at trace distance at most `ε`, then the family is no larger than
  the set `Code S n T` of canonical forms with fewer than `T` magic states whose Clifford unitary is
  a scalar multiple of an element of `S`; each circuit has its own number of magic states (R10);
* `card_code`, `card_code_le`: the size of that set, `∑_{t<T} |S(2n+t)| (2 · 4^{2n+t})^t`, and its
  bound `2^{T + c₀(2n+T)² + (1+2(2n+T))T}` when `|S(K)| ≤ 2^{c₀K²}` ("`2 · 4^{n+t}` choices for each
  Hermitian Pauli `P_j`", p. 25).

The sets `S` and the bound `|S(K)| ≤ 2^{c₀K²}` are hypotheses of these lemmas; they come from
`CliffordCount` in `Main.lean`, where the results that use them are recorded as local results under
an extra condition.
-/

namespace QAlgLib.GKWLOWER

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open QAlgLib.PAULI (UOp cliffordGroup PauliIndex)
open QAlgLib.GKWCOUNT (mProd lemma48)

noncomputable section

/-! ## The trace distance -/

/-- The trace distance is symmetric. -/
theorem traceDist_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    traceDist ρ σ = traceDist σ ρ := by
  rw [traceDist, traceDist, DIAMOND.traceNorm_sub_comm]

/-- The triangle inequality for the trace distance. -/
theorem traceDist_triangle {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ τ : Matrix ι ι ℂ) :
    traceDist ρ τ ≤ traceDist ρ σ + traceDist σ τ := by
  have h := DIAMOND.traceNorm_add_le (ρ - σ) (σ - τ)
  rw [sub_add_sub_cancel] at h
  simp only [traceDist]
  linarith

/-! ## A canonical form fixes the state up to a phase -/

/-- `u ⊗ |0^t⟩` determines `u`. -/
theorem tensor_ket_zero_inj {K t : ℕ} {u u' : State K}
    (h : tensor u (ket (0 : Qubits t)) = tensor u' (ket 0)) : u = u' := by
  ext x
  have hx := congrArg (fun f : State (K + t) => f (Fin.append x (0 : Qubits t))) h
  simpa [QPE.tensor_apply_append, ket_apply] using hx

/-- Two unit vectors `φ, ψ` with `φ ⊗ |0^t⟩` and `ψ ⊗ |0^t⟩` both multiples of the same `v` have the
same projector `|φ⟩⟨φ| = |ψ⟩⟨ψ|`. -/
theorem ketbra_eq_of_tensor {K t : ℕ} {v : State (K + t)} {φ ψ : State K} {w w' : ℂ}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) (h : tensor φ (ket (0 : Qubits t)) = w • v)
    (h' : tensor ψ (ket (0 : Qubits t)) = w' • v) : ketbra ψ = ketbra φ := by
  have hw : w ≠ 0 := by
    rintro rfl
    have hn := congrArg norm h
    rw [norm_tensor, norm_ket, hφ, zero_smul, norm_zero] at hn
    norm_num at hn
  have hv : v = w⁻¹ • tensor φ (ket (0 : Qubits t)) := by
    rw [h, smul_smul, inv_mul_cancel₀ hw, one_smul]
  have hψφ : ψ = (w' * w⁻¹) • φ := by
    apply tensor_ket_zero_inj (t := t)
    rw [h', hv, smul_smul, tensor_smul_left]
  have hc : ‖w' * w⁻¹‖ = 1 := by
    have hn := congrArg norm hψφ
    rw [hψ, norm_smul, hφ, mul_one] at hn
    exact hn.symm
  rw [hψφ, ketbra_smul, hc]
  simp

open Classical in
/-- **The projector of a canonical form.** For a vector `v` on `K + t` qubits: `|φ⟩⟨φ|` for a unit
vector `|φ⟩` on `K` qubits with `|φ⟩|0^t⟩ ∝ v`, and `0` if there is none. By `canon_eq` it does not
depend on the choice of `|φ⟩`. -/
def canon {K t : ℕ} (v : State (K + t)) : Op K :=
  if h : ∃ φ : State K, ‖φ‖ = 1 ∧ ∃ w : ℂ, tensor φ (ket (0 : Qubits t)) = w • v then
    ketbra (Classical.choose h)
  else 0

/-- If `|φ⟩|0^t⟩ = w v` for a unit vector `|φ⟩`, then `canon v = |φ⟩⟨φ|`. -/
theorem canon_eq {K t : ℕ} {v : State (K + t)} {φ : State K} {w : ℂ} (hφ : ‖φ‖ = 1)
    (h : tensor φ (ket (0 : Qubits t)) = w • v) : canon v = ketbra φ := by
  have hex : ∃ ψ : State K, ‖ψ‖ = 1 ∧ ∃ w : ℂ, tensor ψ (ket (0 : Qubits t)) = w • v :=
    ⟨φ, hφ, w, h⟩
  rw [canon, dite_eq_left hex]
  obtain ⟨hψ, w', hw'⟩ := Classical.choose_spec hex
  exact ketbra_eq_of_tensor hφ hψ h hw'

/-! ## The set of canonical forms -/

/-- **Canonical forms with fewer than `T` magic states** (GKW24 Eq. (70); p. 25: "there are
`2 · 4^{n+t}` choices for each Hermitian Pauli `P_j`"): the number `t < T` of magic states, an
element `D` of `S (2n + t)` (a representative of the Clifford unitary up to a scalar), and the
Hermitian Paulis `P_1, …, P_t` on `2n + t` qubits, each given by its sign and its string. -/
abbrev Code (S : (K : ℕ) → Finset (UOp K)) (n T : ℕ) : Type :=
  Σ t : Fin T, ↥(S (n + n + t)) × (Fin t → Fin 2 × PauliIndex (n + n + t))

/-- The Hermitian Pauli `± P'` of a sign and a string. -/
def toHerm {N : ℕ} (p : Fin 2 × PauliIndex N) : HermPauli N := ⟨p.1, p.2⟩

/-- **The projector of a canonical form**: `|φ⟩⟨φ|` for `|φ⟩|0^t⟩ ∝ D M_t ⋯ M_1 |0^{2n}⟩|T⟩^{⊗t}`
with `M_j = I + P_j`. -/
def codeProj {S : (K : ℕ) → Finset (UOp K)} {n T : ℕ} (c : Code S n T) : Op (n + n) :=
  canon (t := c.1) (act (((c.2.1 : UOp (n + n + c.1)) : Op (n + n + c.1)) *
    mProd c.1 (fun j => toHerm (c.2.2 j))) (tensor (ket (0 : Qubits (n + n))) (magic c.1)))

/-- **The counting step** (GKW24 p. 25, used again on p. 28). Let `ρ_1, …, ρ_N` be pairwise at trace
distance at least `3ε`, and suppose each `ρ_j` has a Clifford circuit with Pauli postselection, `2n`
input qubits and `t_j < T` magic states (Proposition 4.13's hypotheses) whose output `|φ_j⟩` is at
trace distance at most `ε` from `ρ_j`. If every Clifford unitary on `K` qubits is a scalar multiple
of an element of `S K`, then `N` is at most the number of canonical forms `Code S n T`. -/
theorem card_le_of_bad {n N T : ℕ} (S : (K : ℕ) → Finset (UOp K))
    (hS : ∀ K, ∀ C ∈ cliffordGroup K, ∃ D ∈ S K, ∃ z : ℂ, (C : Op K) = z • (D : Op K))
    (ρ : Fin N → Op (n + n)) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ j k, j ≠ k → 3 * ε ≤ traceDist (ρ j) (ρ k))
    (hbad : ∀ j, ∃ (t a : ℕ) (𝒞 : PostCircuit (n + n + t + a)) (φ : State (n + n)),
      ‖φ‖ = 1 ∧ 𝒞.Maps (ket 0) φ ∧ traceDist (ketbra φ) (ρ j) ≤ ε ∧ t < T) :
    N ≤ Fintype.card (Code S n T) := by
  choose t a 𝒞 φ hφ hM hd ht using hbad
  choose C P hC z hz using fun j => lemma48 (n + n) (t j) (a j) (𝒞 j) (φ j) (hφ j) (hM j)
  choose D hD z' hz' using fun j => hS _ (C j) (hC j)
  let code : Fin N → Code S n T := fun j =>
    ⟨⟨t j, ht j⟩, ⟨D j, hD j⟩, fun i => ((P j i).sign, (P j i).string)⟩
  have hcode : ∀ j, codeProj (code j) = ketbra (φ j) := by
    intro j
    apply canon_eq (hφ j) (w := z j * z' j)
    show tensor (φ j) (ket (0 : Qubits (t j))) = (z j * z' j) •
      act (((D j : UOp (n + n + t j)) : Op (n + n + t j)) * mProd (t j) (P j))
        (tensor (ket (0 : Qubits (n + n))) (magic (t j)))
    rw [hz j, hz' j, smul_mul_assoc, act_smul, _root_.smul_apply, smul_smul]
  have hinj : Function.Injective code := by
    intro j k hjk
    have h := congrArg codeProj hjk
    rw [hcode j, hcode k] at h
    by_contra hne
    have e1 : traceDist (ρ j) (ketbra (φ j)) = traceDist (ketbra (φ j)) (ρ j) :=
      traceDist_symm _ _
    have e2 : traceDist (ketbra (φ j)) (ρ k) = traceDist (ketbra (φ k)) (ρ k) := by rw [h]
    linarith [hd j, hd k, hsep j k hne, traceDist_triangle (ρ j) (ketbra (φ j)) (ρ k)]
  have hcard := Fintype.card_le_of_injective code hinj
  rwa [Fintype.card_fin] at hcard

/-- **The number of canonical forms**: `∑_{t<T} |S(2n+t)| · (2 · 4^{2n+t})^t`. -/
theorem card_code (S : (K : ℕ) → Finset (UOp K)) (n T : ℕ) :
    Fintype.card (Code S n T) =
      ∑ t : Fin T, (S (n + n + t)).card * (2 * 4 ^ (n + n + t)) ^ (t : ℕ) := by
  simp [Code, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
    PauliIndex]

/-- `2 · 4^K = 2^{1 + 2K}`. -/
theorem two_mul_four_pow (K : ℕ) : (2 : ℝ) * 4 ^ K = 2 ^ (1 + 2 * K) := by
  rw [pow_add, pow_one, pow_mul]
  norm_num

/-- One term of the count, for `t ≤ T`: `|S(2n+t)| (2 · 4^{2n+t})^t ≤ 2^{c₀(2n+T)²} 2^{(1+2(2n+T))T}`. -/
theorem term_le {c0 : ℝ} (hc0 : 0 ≤ c0) (S : (K : ℕ) → Finset (UOp K))
    (hS : ∀ K : ℕ, ((S K).card : ℝ) ≤ (2 : ℝ) ^ (c0 * (K : ℝ) ^ 2)) {n T t : ℕ} (ht : t ≤ T) :
    ((S (n + n + t)).card : ℝ) * ((2 : ℝ) * 4 ^ (n + n + t)) ^ t ≤
      (2 : ℝ) ^ (c0 * (2 * n + T : ℝ) ^ 2) * (2 : ℝ) ^ ((1 + 2 * (2 * n + T : ℝ)) * T) := by
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · refine (hS _).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    apply mul_le_mul_of_nonneg_left _ hc0
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
    have hK : ((n + n + t : ℕ) : ℝ) ≤ 2 * n + T := by
      push_cast
      linarith
    exact pow_le_pow_left₀ (by positivity) hK 2
  · have h1 : ((2 : ℝ) * 4 ^ (n + n + t)) ^ t = (2 : ℝ) ^ ((1 + 2 * (n + n + t)) * t) := by
      rw [two_mul_four_pow, ← pow_mul]
    have h2 : (1 + 2 * (n + n + t)) * t ≤ (1 + 2 * (2 * n + T)) * T :=
      Nat.mul_le_mul (by omega) ht
    rw [h1, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    exact_mod_cast h2

/-- **The bound on the number of canonical forms**: if `|S(K)| ≤ 2^{c₀K²}` for every `K`, then
`|Code S n T| ≤ 2^{T + c₀(2n+T)² + (1+2(2n+T))T}` (the sum over `t < T` costs the factor `T ≤ 2^T`). -/
theorem card_code_le {c0 : ℝ} (hc0 : 0 ≤ c0) (S : (K : ℕ) → Finset (UOp K))
    (hS : ∀ K : ℕ, ((S K).card : ℝ) ≤ (2 : ℝ) ^ (c0 * (K : ℝ) ^ 2)) (n T : ℕ) :
    (Fintype.card (Code S n T) : ℝ) ≤
      (2 : ℝ) ^ ((T : ℝ) + c0 * (2 * n + T : ℝ) ^ 2 + (1 + 2 * (2 * n + T : ℝ)) * T) := by
  have hT : (T : ℝ) ≤ (2 : ℝ) ^ (T : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (@Nat.lt_two_pow_self T).le
  calc (Fintype.card (Code S n T) : ℝ)
      = ∑ t : Fin T, ((S (n + n + t)).card : ℝ) * ((2 : ℝ) * 4 ^ (n + n + t)) ^ (t : ℕ) := by
        rw [card_code]
        push_cast
        rfl
    _ ≤ ∑ _t : Fin T, (2 : ℝ) ^ (c0 * (2 * n + T : ℝ) ^ 2) *
          (2 : ℝ) ^ ((1 + 2 * (2 * n + T : ℝ)) * T) :=
        Finset.sum_le_sum fun t _ => term_le hc0 S hS t.isLt.le
    _ = T * ((2 : ℝ) ^ (c0 * (2 * n + T : ℝ) ^ 2) *
          (2 : ℝ) ^ ((1 + 2 * (2 * n + T : ℝ)) * T)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (T : ℝ) * ((2 : ℝ) ^ (c0 * (2 * n + T : ℝ) ^ 2) *
          (2 : ℝ) ^ ((1 + 2 * (2 * n + T : ℝ)) * T)) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by
        rw [Real.rpow_add two_pos, Real.rpow_add two_pos]
        ring

end

end QAlgLib.GKWLOWER
