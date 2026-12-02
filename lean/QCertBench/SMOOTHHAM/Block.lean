import QCertBench.SMOOTHHAM.Statement
import QCertBench.BLOCKENC.Basic
import QCertBench.DENSITY.Basic
import QCertBench.CIRCUIT.Gates

/-!
# SMOOTHHAM: blocks of the circuit

The circuit lives on `1 + (a + (N + s))` qubits (the rotation qubit, `V`'s ancillas, the `N = J + 1` index qubits, the
system), regrouped as `(1 + (a + N)) + s` (`regroup`). Its block over `1 + (a + N)` qubits is the block over `N` of
the block over `a` of the block over `1` (`block_regroup`).

* `block_kron_left`: the block over one qubit of `R ⊗ X` is `R₀₀ X` (the rotation, AGGW17 p. 53).
* `block_kron_one`: the block of `(I ⊗ X) M (I ⊗ Z)` is `X · block(M) · Z` (`V`'s ancillas, Lemma 39).
-/

namespace QCertBench.SMOOTHHAM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DENSITY
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The identity map of wires `Fin n ≃ Fin n'` for `n = n'`. -/
def castW {n n' : ℕ} (h : n = n') : Fin n ↪ Fin n' :=
  (finCongr h).toEmbedding

lemma agree_castW {n n' : ℕ} (h : n = n') (z z' : Qubits n') : Agree (castW h) z z' := by
  intro j hj
  exact absurd (show castW h (Fin.cast h.symm j) = j from Fin.ext rfl) (hj _)

lemma regroup_eq (a N s : ℕ) : 1 + (a + (N + s)) = (1 + (a + N)) + s := by
  omega

/-- The circuit's wires `1 + (a + (N + s))` as `(1 + (a + N)) + s`. -/
def regroup (a N s : ℕ) : Fin (1 + (a + (N + s))) ↪ Fin ((1 + (a + N)) + s) :=
  castW (regroup_eq a N s)

lemma agree_regroup {a N s : ℕ} (z z' : Qubits ((1 + (a + N)) + s)) : Agree (regroup a N s) z z' :=
  agree_castW _ z z'

lemma append_zero_regroup {a N s : ℕ} (x : Qubits s) :
    (Fin.append (0 : Qubits (1 + (a + N))) x) ∘ regroup a N s =
      Fin.append (0 : Qubits 1) (Fin.append (0 : Qubits a) (Fin.append (0 : Qubits N) x)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · have hj : regroup a N s (Fin.castAdd (a + (N + s)) j) = Fin.castAdd s (Fin.castAdd (a + N) j) :=
      Fin.ext rfl
    simp only [Function.comp_apply, hj, Fin.append_left, Pi.zero_apply]
  · refine Fin.addCases (fun l => ?_) (fun m => ?_) k
    · have hl : regroup a N s (Fin.natAdd 1 (Fin.castAdd (N + s) l)) =
          Fin.castAdd s (Fin.natAdd 1 (Fin.castAdd N l)) := Fin.ext rfl
      simp only [Function.comp_apply, hl, Fin.append_left, Fin.append_right, Pi.zero_apply]
    · refine Fin.addCases (fun p => ?_) (fun q => ?_) m
      · have hp : regroup a N s (Fin.natAdd 1 (Fin.natAdd a (Fin.castAdd s p))) =
            Fin.castAdd s (Fin.natAdd 1 (Fin.natAdd a p)) := Fin.ext rfl
        simp only [Function.comp_apply, hp, Fin.append_left, Fin.append_right, Pi.zero_apply]
      · have hq : regroup a N s (Fin.natAdd 1 (Fin.natAdd a (Fin.natAdd N q))) =
            Fin.natAdd (1 + (a + N)) q := Fin.ext (by simp [regroup, castW]; omega)
        simp only [Function.comp_apply, hq, Fin.append_right]

/-- The block over `1 + (a + N)` qubits of the regrouped circuit is the nested block. -/
lemma block_regroup {a N s : ℕ} (M : Op (1 + (a + (N + s)))) :
    block (a := 1 + (a + N)) (s := s) (embed (regroup a N s) M) =
      block (a := N) (s := s) (block (a := a) (s := N + s) (block (a := 1) (s := a + (N + s)) M)) := by
  ext x y
  rw [block_apply, block_apply, block_apply, block_apply, embed_apply,
    ite_eq_left (agree_regroup _ _), append_zero_regroup, append_zero_regroup]

/-! ## Linearity -/

lemma block_sub {n m : ℕ} (M M' : Op (n + m)) : block (M - M') = block M - block M' := by
  simp only [block, Matrix.mul_sub, Matrix.sub_mul]

lemma block_smul {n m : ℕ} (c : ℂ) (M : Op (n + m)) : block (c • M) = c • block M := by
  simp only [block, Matrix.mul_smul, Matrix.smul_mul]

/-! ## One qubit in front -/

lemma block_kron_left {n : ℕ} (R : Op 1) (X : Op n) :
    block (a := 1) (s := n) (kron R X) = R 0 0 • X := by
  ext x y
  rw [block_apply, kron_apply, Matrix.smul_apply, smul_eq_mul]

/-! ## Operators on the system only -/

lemma append_split {a n : ℕ} (z : Qubits (a + n)) :
    z = Fin.append (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd a j)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

lemma zeroIn_ct_kron_one {a n : ℕ} (X : Op n) :
    (zeroIn a n)ᴴ * kron (1 : Op a) X = X * (zeroIn a n)ᴴ := by
  ext y z
  rw [zeroIn_conjTranspose_mul_apply]
  rw [append_split z, kron_apply, one_apply]
  simp only [mul_apply, zeroIn_conjTranspose_apply]
  set u : Qubits a := fun i => z (Fin.castAdd n i)
  set v : Qubits n := fun j => z (Fin.natAdd a j)
  have hiff : ∀ w : Qubits n, (Fin.append u v = Fin.append (0 : Qubits a) w ↔ u = 0 ∧ v = w) :=
    fun w => ⟨fun h => ⟨funext fun i => by simpa using congrFun h (Fin.castAdd n i),
      funext fun j => by simpa using congrFun h (Fin.natAdd a j)⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  simp only [hiff, mul_ite, mul_one, mul_zero]
  by_cases hu : u = 0
  · simp only [hu, true_and, ite_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hu, Ne.symm hu]

lemma kron_one_zeroIn {a n : ℕ} (Z : Op n) :
    kron (1 : Op a) Z * zeroIn a n = zeroIn a n * Z := by
  have h := congrArg conjTranspose (zeroIn_ct_kron_one (a := a) Zᴴ)
  simpa [conjTranspose_mul, kron_conjTranspose] using h

/-- Operators on the system pass through the block over `a` ancillas. -/
lemma block_kron_one {a n : ℕ} (X : Op n) (M : Op (a + n)) (Z : Op n) :
    block (a := a) (kron (1 : Op a) X * M * kron (1 : Op a) Z) = X * block M * Z := by
  simp only [block]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, zeroIn_ct_kron_one, Matrix.mul_assoc _ _ (zeroIn a n),
    kron_one_zeroIn]
  simp only [Matrix.mul_assoc]

/-! ## Unitaries -/

lemma kron_mem {m n : ℕ} {A : Op m} {B : Op n} (hA : A ∈ unitaryGroup (Qubits m) ℂ)
    (hB : B ∈ unitaryGroup (Qubits n) ℂ) : kron A B ∈ unitaryGroup (Qubits (m + n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, kron_conjTranspose, kron_mul_kron,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hA,
    mem_unitaryGroup_iff.1 hB, kron_one_one]

lemma norm_le_one_of_mem {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) : ‖U‖ ≤ 1 :=
  HYBRID.norm_le_one_of_mem_unitaryGroup hU

end

end QCertBench.SMOOTHHAM
