import QCertBench.QROM.Statement

/-!
# QROM: the hypotheses can hold together

For every `L` and word length the wires exist, on `1 + k + k + w` wires; a unit vector with the
control on, the ancillas and the data at `|0⟩` and an in-range index exists for `L = 1`, with a real
superposition over two index values for `L ≥ 2`; and the leaf hypothesis of `SelectCorrect` holds.
`Nat.clog 2 L` is the printed `⌈log L⌉` at small `L`.
-/

namespace QCertBench.QROM

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU

noncomputable section

example : Nat.clog 2 1 = 0 := by simp
example : Nat.clog 2 2 = 1 := by norm_num
example : Nat.clog 2 3 = 2 := by norm_num
example : Nat.clog 2 4 = 2 := by norm_num
example : Nat.clog 2 5 = 3 := by norm_num
example : Nat.clog 2 11 = 4 := by norm_num

/-- Wires exist for every `k` and `w`: the control, then the index, the ancillas and the system. -/
def stdWires (k w : ℕ) : IterWires (1 + k + k + w) k w where
  ctrl := ⟨0, by omega⟩
  idx := fun j => ⟨1 + j, by omega⟩
  anc := fun j => ⟨1 + k + j, by omega⟩
  sys := fun j => ⟨1 + k + k + j, by omega⟩
  idx_inj := fun i j h => by simpa [Fin.ext_iff] using h
  anc_inj := fun i j h => by simpa [Fin.ext_iff] using h
  sys_inj := fun i j h => by simpa [Fin.ext_iff] using h
  ctrl_idx := fun j => by simp only [ne_eq, Fin.ext_iff]; omega
  ctrl_anc := fun j => by simp only [ne_eq, Fin.ext_iff]; omega
  ctrl_sys := fun j => by simp only [ne_eq, Fin.ext_iff]; omega
  idx_anc := fun i j => by simp only [ne_eq, Fin.ext_iff]; omega
  idx_sys := fun i j => by simp only [ne_eq, Fin.ext_iff]; omega
  anc_sys := fun i j => by simp only [ne_eq, Fin.ext_iff]; omega

/-- The label with the control on, the last index wire of `k` at `b`, and all other wires at `0`. -/
def label (k w : ℕ) (b : Fin 2) : Qubits (1 + k + k + w) :=
  fun t => if (t : ℕ) = 0 then 1 else if (t : ℕ) = k then b else 0

/-- On `k + 1` index wires, the label `label (k + 1) w b` has index `b`. -/
lemma val_label (k w : ℕ) (b : Fin 2) :
    (stdWires (k + 1) w).val (label (k + 1) w b) = (b : ℕ) := by
  show CIRCUIT.toNat (fun j : Fin (k + 1) => label (k + 1) w b ⟨1 + (j : ℕ), by omega⟩) = (b : ℕ)
  rw [CIRCUIT.toNat, Finset.sum_eq_single (Fin.last k)]
  · simp [label, add_comm 1 k]
  · intro i _ hi
    have h1 : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    have h2 : 1 + (i : ℕ) ≠ k + 1 := by omega
    simp [label, h2]
  · simp

/-- For `L = 1` (no index wires, no ancillas), the hypotheses hold of a unit vector. -/
example (w : ℕ) :
    ‖(ket (label 0 w 1) : State (1 + 0 + 0 + w))‖ = 1 ∧
      (stdWires 0 w).AncillasZero (ket (label 0 w 1)) ∧
      (stdWires 0 w).InRange 1 (ket (label 0 w 1)) := by
  refine ⟨norm_ket _, fun j => j.elim0, fun z hz => ?_⟩
  have h : (stdWires 0 w).val z = 0 := by simp [IterWires.val, CIRCUIT.toNat]
  omega

/-- The real superposition `(|ℓ = 0⟩ + |ℓ = 1⟩)/√2` over two index values, with the control on, the
ancillas and the data at `|0⟩`. -/
def twoIdx (k w : ℕ) : State (1 + (k + 1) + (k + 1) + w) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket (label (k + 1) w 0) + ket (label (k + 1) w 1))

lemma label_ne (k w : ℕ) : label (k + 1) w 0 ≠ label (k + 1) w 1 := by
  intro h
  have h1 := congrFun h ⟨k + 1, by omega⟩
  simp [label] at h1

lemma twoIdx_norm (k w : ℕ) : ‖twoIdx k w‖ = 1 := by
  have horth : inner ℂ (ket (label (k + 1) w 0)) (ket (label (k + 1) w 1)) = 0 := by
    simp [ket, EuclideanSpace.inner_single_left, label_ne k w]
  have h : ‖(ket (label (k + 1) w 0) + ket (label (k + 1) w 1) : State _)‖ ^ 2 = 2 := by
    rw [@norm_add_sq ℂ, horth, norm_ket, norm_ket]
    norm_num
  have h2 : ‖(ket (label (k + 1) w 0) + ket (label (k + 1) w 1) : State _)‖ = Real.sqrt 2 := by
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  rw [twoIdx, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), h2]
  exact inv_mul_cancel₀ (by positivity)

lemma twoIdx_apply (k w : ℕ) (z : Qubits (1 + (k + 1) + (k + 1) + w)) :
    twoIdx k w z = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      ((if z = label (k + 1) w 0 then 1 else 0) + (if z = label (k + 1) w 1 then 1 else 0)) := by
  simp only [twoIdx, ket_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]

/-- A wire other than the control and the last index wire is at `0` in `label`. -/
lemma label_eq_zero {k w : ℕ} (b : Fin 2) (t : Fin (1 + (k + 1) + (k + 1) + w)) (h0 : (t : ℕ) ≠ 0)
    (h1 : (t : ℕ) ≠ k + 1) : label (k + 1) w b t = 0 := by
  simp [label, h0, h1]

/-- For every `L ≥ 2` with `k + 1` index wires, the hypotheses hold of a superposition of two index
values, with the control on and the data at `|0⟩`. -/
lemma twoIdx_hyps (k w L : ℕ) (hL : 2 ≤ L) :
    ‖twoIdx k w‖ = 1 ∧ (stdWires (k + 1) w).AncillasZero (twoIdx k w) ∧
      (stdWires (k + 1) w).InRange L (twoIdx k w) ∧
      (∀ z, z (stdWires (k + 1) w).ctrl ≠ 1 → twoIdx k w z = 0) ∧
      (∀ j, AncillaZero ((stdWires (k + 1) w).sys j) (twoIdx k w)) := by
  refine ⟨twoIdx_norm k w, fun j z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun j z hz => ?_⟩
  · rw [twoIdx_apply]
    have hn : ∀ b, z ≠ label (k + 1) w b := by
      rintro b rfl
      refine hz (label_eq_zero b _ ?_ ?_) <;> simp only [stdWires] <;> omega
    simp [hn]
  · rw [twoIdx_apply]
    have hn : ∀ b, z ≠ label (k + 1) w b := by
      rintro b rfl
      rw [val_label] at hz
      have := b.isLt
      omega
    simp [hn]
  · rw [twoIdx_apply]
    have hn : ∀ b, z ≠ label (k + 1) w b := by
      rintro b rfl
      exact hz (by simp [stdWires, label])
    simp [hn]
  · rw [twoIdx_apply]
    have hn : ∀ b, z ≠ label (k + 1) w b := by
      rintro b rfl
      refine hz (label_eq_zero b _ ?_ ?_) <;> simp only [stdWires] <;> omega
    simp [hn]

/-- The leaf hypothesis of `SelectCorrect` holds for the identity family with empty leaves. The
nontrivial families are shown with the proof, in `QROM/Sanity2.lean`. -/
example {n k w : ℕ} (W : IterWires n k w) (ℓ : ℕ) (q : Fin n) :
    gateOp ([] : Circuit Gate n) = ctrlOn q (embed W.sysEmb ((fun _ => 1 : ℕ → Op w) ℓ)) := by
  rw [embed_one]
  ext x y
  simp [ctrlOn, gateOp]

end

end QCertBench.QROM
