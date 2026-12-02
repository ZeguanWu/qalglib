import QCertBench.QSP.Circuit
import QCertBench.QUBITIZATION.Basic

/-!
# QSP: postselection on `⟨+|` and the operator estimates (Eqs. (6), (8))

* `plusBlock_diagSum`: `⟨+|V̂|+⟩ = ∑_λ ⟨+|V̂(θ_λ)|+⟩ |u_λ⟩⟨u_λ|`, Eq. (6);
* `measProj_preMeasure`: the outcome `0` of the ancilla after a Hadamard is `⟨+|` (block `measure`);
* `norm_sq_act_diag`: on the eigenbasis the norm is a sum of squares, which gives the worst-case
  forms of the success probability and of Eq. (8).
-/

namespace QCertBench.QSP

open Matrix QCertBench.CIRCUIT QCertBench.QUBITIZATION
open scoped InnerProductSpace Kronecker

noncomputable section

variable {k : ℕ}

lemma act_injective {n : ℕ} {A B : Op n} (h : ∀ v, act A v = act B v) : A = B :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)).injective (ContinuousLinearMap.ext h)

lemma act_anc_tensor (A : Matrix (Fin 2) (Fin 2) ℂ) (D : Op k) (p : State 1) (w : State k) :
    act (anc A D) (tensor p w) = tensor (act (op1 A) p) (act D w) :=
  act_reindex_kronecker _ _ _ _

/-- `⟨+|(M ⊗ D)|+⟩ = ⟨+|M|+⟩ D`. -/
lemma plusBlock_anc (M : Matrix (Fin 2) (Fin 2) ℂ) (D : Op k) :
    plusBlock (anc M D) = plusEntry M • D := by
  apply act_injective
  intro v
  rw [plusBlock, act_sig, act_anc_tensor, mv_ancIn_conjTranspose_tensor, act_smul]
  rfl

lemma plusBlock_sum {ι : Type*} (s : Finset ι) (f : ι → Op (1 + k)) :
    plusBlock (∑ l ∈ s, f l) = ∑ l ∈ s, plusBlock (f l) := by
  simp only [plusBlock, QUBITIZATION.sig, Matrix.mul_sum, Matrix.sum_mul]

variable (u : OrthonormalBasis (Qubits k) ℂ (State k))

/-- **Eq. (6)**. -/
lemma plusBlock_diagSum (M : Qubits k → Matrix (Fin 2) (Fin 2) ℂ) :
    plusBlock (diagSum u M) = ∑ l, plusEntry (M l) • SVD.outer (u l) (u l) := by
  rw [diagSum, plusBlock_sum]
  exact Finset.sum_congr rfl fun l _ => plusBlock_anc _ _

lemma act_diagSum_tensor (M : Qubits k → Matrix (Fin 2) (Fin 2) ℂ) (p : State 1) (w : State k) :
    act (diagSum u M) (tensor p w) =
      ∑ l, tensor (act (op1 (M l)) p) (act (SVD.outer (u l) (u l)) w) := by
  rw [diagSum, act_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun l _ => act_anc_tensor _ _ _ _

/-- A one-qubit state in the basis `|0⟩, |1⟩`. -/
lemma state1_eq (v : State 1) : v = v ![0] • ket ![0] + v ![1] • ket ![1] := by
  ext x
  rw [qubits1_eq x]
  generalize x 0 = a
  fin_cases a <;> simp [ket_apply]

lemma inner_ket_left (a : Qubits 1) (v : State 1) : ⟪(ket a : State 1), v⟫_ℂ = v a := by
  rw [ket, EuclideanSpace.inner_single_left]
  simp

/-- `|0⟩⟨0| H v = ⟨+|v⟩ |0⟩`: outcome `0` after a Hadamard is `⟨+|`. -/
lemma act_proj_H (v : State 1) :
    act (proj ![0]) (act Gate.H.mat v) = ⟪ketPlus, v⟫_ℂ • ket ![0] := by
  have hv := state1_eq v
  have hc : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp
  have hin : ⟪ketPlus, v⟫_ℂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v ![0] + v ![1]) := by
    rw [ketPlus_eq, inner_smul_left, inner_add_left, inner_ket_left, inner_ket_left, hc]
  rw [hin]
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, KICKBACK.act_H_ket0,
    KICKBACK.act_H_ket1]
  simp only [map_add, map_sub, map_smul, act_proj_ket]
  simp only [vec1_inj, ↓reduceIte, Fin.isValue, one_ne_zero, add_zero, sub_zero, smul_smul,
    ← add_smul]
  congr 1
  ring

/-- **Postselection on `⟨+|`** (block `measure`). -/
lemma measProj_preMeasure (M : Qubits k → Matrix (Fin 2) (Fin 2) ℂ) (ψ : State k) :
    measProj (ancWire k) ![0] (preMeasure (diagSum u M) ψ) =
      tensor (ket ![0]) (act (plusBlock (diagSum u M)) ψ) := by
  have h1 : ∀ (p : State 1) (w : State k),
      measProj (ancWire k) ![0] (act (embed (ancWire k) Gate.H.mat) (tensor p w)) =
        ⟪ketPlus, p⟫_ℂ • tensor (ket ![0]) w := by
    intro p w
    rw [KICKBACK.act_H_first, measProj_eq, ancWire, embed_castAddEmb, act_reindex_kronecker,
      act_one, act_proj_H, tensor_smul_left]
    rfl
  rw [preMeasure, act_diagSum_tensor, map_sum, map_sum, plusBlock_diagSum]
  simp only [h1]
  have hsum : ∀ f : Qubits k → State k, tensor (ket ![0]) (∑ l, f l) =
      ∑ l, tensor (ket (![0] : Qubits 1)) (f l) :=
    fun f => map_sum (KICKBACK.tensorRight (ket (![0] : Qubits 1))) f Finset.univ
  rw [act_sum, _root_.sum_apply, hsum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [act_smul, _root_.smul_apply, tensor_smul_right]
  rfl

/-! ## The operator estimates -/

/-- `∑_l d_l |u_l⟩⟨u_l|` on `ψ`. -/
lemma act_sum_outer (d : Qubits k → ℂ) (ψ : State k) :
    act (∑ l, d l • SVD.outer (u l) (u l)) ψ = ∑ l, (d l * ⟪u l, ψ⟫_ℂ) • u l := by
  rw [act_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [act_smul, _root_.smul_apply, act_outer, smul_smul]

lemma inner_act_sum_outer (d : Qubits k → ℂ) (ψ : State k) (m : Qubits k) :
    ⟪u m, act (∑ l, d l • SVD.outer (u l) (u l)) ψ⟫_ℂ = d m * ⟪u m, ψ⟫_ℂ := by
  rw [act_sum_outer, inner_sum]
  simp only [inner_smul_right, OrthonormalBasis.inner_eq_ite]
  simp

/-- On the eigenbasis the squared norm is a sum of squares. -/
lemma norm_sq_act_diag (d : Qubits k → ℂ) (ψ : State k) :
    ‖act (∑ l, d l • SVD.outer (u l) (u l)) ψ‖ ^ 2 = ∑ l, ‖d l‖ ^ 2 * ‖⟪u l, ψ⟫_ℂ‖ ^ 2 := by
  rw [← OrthonormalBasis.sum_sq_norm_inner_right u]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_act_sum_outer, norm_mul, mul_pow]

/-- The worst-case lower bound (the source's `p = min_θ …`). -/
lemma le_norm_sq_act_diag {d : Qubits k → ℂ} {ψ : State k} (hψ : ‖ψ‖ = 1) {s : ℝ}
    (h : ∀ l, s ≤ ‖d l‖ ^ 2) : s ≤ ‖act (∑ l, d l • SVD.outer (u l) (u l)) ψ‖ ^ 2 := by
  rw [norm_sq_act_diag]
  have h1 : ∑ l, ‖⟪u l, ψ⟫_ℂ‖ ^ 2 = 1 := by
    rw [OrthonormalBasis.sum_sq_norm_inner_right u, hψ, one_pow]
  calc s = ∑ l, s * ‖⟪u l, ψ⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum, h1, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h l) (sq_nonneg _)

/-- The upper bound (Eq. (8)). -/
lemma norm_act_diag_le {d : Qubits k → ℂ} {ψ : State k} (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l, ‖d l‖ ≤ t) : ‖act (∑ l, d l • SVD.outer (u l) (u l)) ψ‖ ≤ t := by
  have h1 : ∑ l, ‖⟪u l, ψ⟫_ℂ‖ ^ 2 = 1 := by
    rw [OrthonormalBasis.sum_sq_norm_inner_right u, hψ, one_pow]
  have h2 : ‖act (∑ l, d l • SVD.outer (u l) (u l)) ψ‖ ^ 2 ≤ t ^ 2 := by
    rw [norm_sq_act_diag]
    calc ∑ l, ‖d l‖ ^ 2 * ‖⟪u l, ψ⟫_ℂ‖ ^ 2 ≤ ∑ l, t ^ 2 * ‖⟪u l, ψ⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h l) 2) (sq_nonneg _)
      _ = t ^ 2 := by rw [← Finset.mul_sum, h1, mul_one]
  exact (abs_le_of_sq_le_sq' h2 ht).2

end

end QCertBench.QSP
