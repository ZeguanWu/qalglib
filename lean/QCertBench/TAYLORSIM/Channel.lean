import QCertBench.TAYLORSIM.Statement
import QCertBench.DENSITY.Basic
import QCertBench.DIAMOND.Channel
import QCertBench.LCUEXACT.Basic

/-!
# TAYLORSIM: segments with the ancillas re-initialized

The channel of one segment, `ρ ↦ Tr_anc(A(|0⟩⟨0| ⊗ ρ)A†)`, and BCCKS15's "using subadditivity" (p. 3):
* `segChannel_eq_sum`: its Kraus form `∑_x K_x ρ K_x†`, `K_x = (⟨x| ⊗ I)A(|0⟩ ⊗ I)`, with `∑_x K_x†K_x = I`
  for unitary `A` (`sum_kraus`);
* `traceNorm_segChannel_le`: it does not increase the trace norm (item DIAMOND's `traceNorm_kraus_le`);
* `isDensity_segChannel`, `segChannel_ketbra`: it maps states to states, and `|ψ⟩⟨ψ|` to
  `Tr_anc |A(|0⟩|ψ⟩)⟩⟨A(|0⟩|ψ⟩)|`, the form of item ROAA's Eq. (16);
* `foldl_error`: the errors of the segments add up (the edge to `hybrid`, for channels on pure inputs).
-/

namespace QCertBench.TAYLORSIM

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.TRACEDIST
open scoped ComplexOrder

noncomputable section

variable {m n : ℕ}

/-! ## `|x⟩ ⊗ I` -/

lemma inA_apply (x x' : Qubits m) (y y' : Qubits n) :
    inA (n := n) x (Fin.append x' y') y = if x' = x ∧ y' = y then 1 else 0 := by
  simp only [inA, of_apply, append_inj]

lemma star_inA (x : Qubits m) (z : Qubits (m + n)) (y : Qubits n) :
    star (inA (n := n) x z y) = inA (n := n) x z y := by
  simp only [inA, of_apply]
  split_ifs <;> simp

lemma inA_conjTranspose_mul_inA (x : Qubits m) : (inA (n := n) x)ᴴ * inA (n := n) x = 1 := by
  ext y y'
  rw [mul_apply, sum_qubits_add, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp only [conjTranspose_apply, star_inA, inA_apply, true_and, one_apply]
    by_cases h : y = y' <;> simp [h]
  · intro c _ hc
    simp only [conjTranspose_apply, star_inA, inA_apply]
    simp [hc]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [conjTranspose_apply, star_inA, inA_apply]
    simp [ha]
  · simp

lemma sum_inA_mul_conjTranspose : ∑ x : Qubits m, inA (n := n) x * (inA (n := n) x)ᴴ = 1 := by
  refine op_ext_append fun x x' y y' => ?_
  rw [Matrix.sum_apply, Finset.sum_eq_single x, mul_apply, Finset.sum_eq_single y]
  · simp only [conjTranspose_apply, star_inA, inA_apply, true_and, one_apply, append_inj]
    by_cases h : x = x' ∧ y = y'
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : ¬(x' = x ∧ y' = y) := fun h'' => h ⟨h''.1.symm, h''.2.symm⟩
      simp [h, h']
  · intro c _ hc
    simp only [conjTranspose_apply, star_inA, inA_apply]
    simp [Ne.symm hc]
  · simp
  · intro a _ ha
    rw [mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [conjTranspose_apply, star_inA, inA_apply]
    simp [Ne.symm ha]
  · simp

/-- `A(|0⟩ ⊗ I)` is an isometry for unitary `A`. -/
lemma isometry_inA {A : Op (m + n)} (hA : A ∈ unitaryGroup (Qubits (m + n)) ℂ) :
    (A * inA (n := n) (0 : Qubits m))ᴴ * (A * inA (n := n) (0 : Qubits m)) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ← star_eq_conjTranspose A,
    (mem_unitaryGroup_iff').1 hA, Matrix.one_mul, inA_conjTranspose_mul_inA]

/-! ## The Kraus form -/

/-- `|0⟩⟨0| ⊗ ρ = (|0⟩ ⊗ I)ρ(⟨0| ⊗ I)`. -/
lemma kron_ketbra_zero (ρ : Op n) :
    kron (ketbra (ket (0 : Qubits m))) ρ = inA (n := n) (0 : Qubits m) * ρ * (inA (n := n) (0 : Qubits m))ᴴ := by
  refine op_ext_append fun x x' y y' => ?_
  rw [kron_apply, ketbra_apply, ket_apply, ket_apply, mul_apply, Finset.sum_eq_single y']
  · rw [mul_apply, Finset.sum_eq_single y]
    · simp only [conjTranspose_apply, star_inA, inA_apply, and_true]
      by_cases hx : x = 0 <;> by_cases hx' : x' = 0 <;> simp [hx, hx']
    · intro u _ hu
      simp only [inA_apply]
      simp [Ne.symm hu]
    · simp
  · intro v _ hv
    simp only [conjTranspose_apply, star_inA, inA_apply]
    simp [Ne.symm hv]
  · simp

/-- `|0⟩⟨0| ⊗ |ψ⟩⟨ψ| = |0⟩|ψ⟩⟨ψ|⟨0|`. -/
lemma kron_ketbra_ketbra (ψ : State n) :
    kron (ketbra (ket (0 : Qubits m))) (ketbra ψ) = ketbra (tensor (ket (0 : Qubits m)) ψ) := by
  refine op_ext_append fun x x' y y' => ?_
  rw [kron_apply, ketbra_apply, ketbra_apply, ketbra_apply, LCUEXACT.tensor_append,
    LCUEXACT.tensor_append, star_mul']
  ring

/-- The Kraus operators of a segment, `K_x = (⟨x| ⊗ I)A(|0⟩ ⊗ I)`. -/
def kraus (A : Op (m + n)) (x : Qubits m) : Op n :=
  (inA (n := n) x)ᴴ * (A * inA (n := n) (0 : Qubits m))

/-- **The Kraus form of a segment.** -/
lemma segChannel_eq_sum (A : Op (m + n)) (ρ : Op n) :
    segChannel A ρ = ∑ x : Qubits m, kraus A x * ρ * (kraus A x)ᴴ := by
  rw [segChannel, kron_ketbra_zero, trA_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [kraus, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma sum_kraus {A : Op (m + n)} (hA : A ∈ unitaryGroup (Qubits (m + n)) ℂ) :
    ∑ x : Qubits m, (kraus A x)ᴴ * kraus A x = 1 := by
  have h : ∀ x : Qubits m, (kraus A x)ᴴ * kraus A x =
      (A * inA (n := n) (0 : Qubits m))ᴴ * (inA (n := n) x * (inA (n := n) x)ᴴ) *
        (A * inA (n := n) (0 : Qubits m)) := by
    intro x
    simp only [kraus, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [h]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_inA_mul_conjTranspose, Matrix.mul_one, isometry_inA hA]

/-- **A segment does not increase the trace norm.** -/
theorem traceNorm_segChannel_le {A : Op (m + n)} (hA : A ∈ unitaryGroup (Qubits (m + n)) ℂ)
    (X : Op n) : traceNorm (segChannel A X) ≤ traceNorm X := by
  rw [segChannel_eq_sum]
  exact DIAMOND.traceNorm_kraus_le (kraus A) (sum_kraus hA) X

lemma segChannel_sub (A : Op (m + n)) (X Y : Op n) :
    segChannel A X - segChannel A Y = segChannel A (X - Y) := by
  simp only [segChannel_eq_sum, ← Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul]

/-- **A segment maps states to states.** -/
theorem isDensity_segChannel {A : Op (m + n)} (hA : A ∈ unitaryGroup (Qubits (m + n)) ℂ) {ρ : Op n}
    (hρ : IsDensity ρ) : IsDensity (segChannel A ρ) := by
  set B := A * inA (n := n) (0 : Qubits m) with hB
  have e : A * kron (ketbra (ket (0 : Qubits m))) ρ * Aᴴ = B * ρ * Bᴴ := by
    rw [kron_ketbra_zero, hB]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [segChannel, e]
  refine IsDensity.trA ⟨hρ.1.mul_mul_conjTranspose_same B, ?_⟩
  rw [trace_mul_comm, ← Matrix.mul_assoc, isometry_inA hA, Matrix.one_mul, hρ.2]

/-- **On a pure state**, a segment is `Tr_anc |A(|0⟩|ψ⟩)⟩⟨A(|0⟩|ψ⟩)|`. -/
theorem segChannel_ketbra (A : Op (m + n)) (ψ : State n) :
    segChannel A (ketbra ψ) = trA (ketbra (act A (tensor (ket (0 : Qubits m)) ψ))) := by
  rw [ketbra_act, segChannel, kron_ketbra_ketbra]

/-! ## The errors add up -/

lemma traceDist_triangle (ρ σ τ : Op n) : traceDist ρ τ ≤ traceDist ρ σ + traceDist σ τ := by
  simp only [traceDist]
  have := DIAMOND.traceNorm_add_le (ρ - σ) (σ - τ)
  rw [sub_add_sub_cancel] at this
  linarith

/-- **The segment errors add up**: for pairs `(A_j, U_j)` of unitaries where each segment channel maps every
pure state `|φ⟩⟨φ|` within `e` of `|U_jφ⟩⟨U_jφ|`, the segments in order map a state `ρ` to a state within
`D(ρ, |φ⟩⟨φ|) + (number of segments)·e` of the ideal pure state. -/
theorem foldl_error {e : ℝ} :
    ∀ (Ps : List (Op (m + n) × Op n)),
      (∀ p ∈ Ps, p.1 ∈ unitaryGroup (Qubits (m + n)) ℂ ∧ p.2 ∈ unitaryGroup (Qubits n) ℂ ∧
        ∀ φ : State n, ‖φ‖ = 1 → traceDist (segChannel p.1 (ketbra φ)) (ketbra (act p.2 φ)) ≤ e) →
      ∀ (ρ : Op n) (φ : State n), IsDensity ρ → ‖φ‖ = 1 →
        IsDensity (Ps.foldl (fun σ p => segChannel p.1 σ) ρ) ∧
        traceDist (Ps.foldl (fun σ p => segChannel p.1 σ) ρ) (ketbra (Ps.foldl (fun χ p => act p.2 χ) φ)) ≤
          traceDist ρ (ketbra φ) + Ps.length * e
  | [], _, ρ, φ, hρ, _ => by simpa using hρ
  | p :: Ps, h, ρ, φ, hρ, hφ => by
    obtain ⟨hA, hU, he⟩ := h p List.mem_cons_self
    have hφ' : ‖act p.2 φ‖ = 1 := by rw [LCUEXACT.norm_act_of_mem hU, hφ]
    obtain ⟨hd, hb⟩ := foldl_error Ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (segChannel p.1 ρ) (act p.2 φ) (isDensity_segChannel hA hρ) hφ'
    refine ⟨hd, hb.trans ?_⟩
    have h1 : traceDist (segChannel p.1 ρ) (ketbra (act p.2 φ)) ≤ traceDist ρ (ketbra φ) + e := by
      refine (traceDist_triangle _ (segChannel p.1 (ketbra φ)) _).trans (add_le_add ?_ (he φ hφ))
      simp only [traceDist]
      rw [segChannel_sub]
      exact div_le_div_of_nonneg_right (traceNorm_segChannel_le hA _) (by norm_num)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end

end QCertBench.TAYLORSIM
