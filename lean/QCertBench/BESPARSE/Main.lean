import QCertBench.BESPARSE.Statement
import QCertBench.BESPARSE.Oracles
import QCertBench.BESPARSE.Wires
import QCertBench.BEGRAM.Main
import QCertBench.BLOCKENC.Basic

/-!
# BESPARSE: the proof of GSLW Lemma 48

GSLW's construction (pp. 43–44), on the wires of `Wires.lean`:
* `V_R = O_c(D_{s_c} ⊗ I)` (`psi`/`phi` below), then the entry: `O_A` writes `a_ij` on the work
  register, the rotation `|0⟩ → a_ij|0⟩ + √(1 − |a_ij|²)|1⟩` acts on the rotation qubit, and `O_A†`
  erases the work register. On every input whose work register is `|0^b⟩` these three steps act as
  `W`, the rotation controlled by the index wires `i, j` (`act_segment`), the uncomputation of
  UNCOMPUTE's `UncomputeControlled` on wires that are not adjacent;
* `U_L† = (O_r(I ⊗ D_{s_r})SWAP)†`.
So the algorithm acts as `U = U_L†U_R` with `U_R = W(I_1 ⊗ V_R)`, and returns the work register
(`act_prog`). The block of `U` is the Gram matrix of `ψ_i = U_L|0⟩|i⟩` and `φ_j = U_R|0⟩|j⟩`
(BEGRAM's `block_eq_gram`, the Lemma 47 step, reading R14), and `⟨ψ_i|φ_j⟩ = a_ij/√(s_r s_c)`
(`inner_psi_phi`): GSLW's "It is easy to see" with the rotation's amplitude `a_ij`.
-/

namespace QCertBench.BESPARSE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.Sparse QCertBench.BLOCKENC
  Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {w b : ℕ}

/-! ## The algorithm -/

lemma conjTranspose_mem_unitaryGroup {k : ℕ} {V : Op k} (h : V ∈ unitaryGroup (Qubits k) ℂ) :
    Vᴴ ∈ unitaryGroup (Qubits k) ℂ := by
  rw [← star_eq_conjTranspose]
  exact Unitary.star_mem h

/-- The rotation controlled by the work register: `|c⟩|t⟩ ↦ |c⟩ rotGate(dec c)|t⟩`. -/
def rotOp (dec : Qubits b → ℂ) : Op (b + 1) :=
  KICKBACK.condOp fun c => rotGate (dec c)

lemma rotOp_mem_unitaryGroup (dec : Qubits b → ℂ) : rotOp dec ∈ unitaryGroup (Qubits (b + 1)) ℂ :=
  KICKBACK.condOp_mem_unitaryGroup fun _ => rotGate_mem_unitaryGroup _

/-- **The algorithm**, in time order: `D_{s_c}` on the first index register, `O_c` on both index
registers (`V_R`); `O_A` on the entry's index wires and the work register, the controlled rotation,
`O_A†` (the entry); `O_r†`, `D_{s_r}†` on the second index register and the swap of the index
registers (`U_L†`). -/
def prog (w sr sc b : ℕ) (dec : Qubits b → ℂ) : QAlg Box (size w b) access (w + 3 + w + b) :=
  [⟨Sum.inl ⟨prepOp (1 + w) sc, prepOp_mem_unitaryGroup _ _⟩, (e1 w).trans (Fin.castAddEmb b)⟩,
    ⟨Sum.inr ⟨Box.col, BoxSym.fwd⟩, (e12 w).trans (Fin.castAddEmb b)⟩,
    ⟨Sum.inr ⟨Box.entry, BoxSym.fwd⟩, eA w b⟩,
    ⟨Sum.inl ⟨rotOp dec, rotOp_mem_unitaryGroup dec⟩, eR w b⟩,
    ⟨Sum.inr ⟨Box.entry, BoxSym.inv rfl⟩, eA w b⟩,
    ⟨Sum.inr ⟨Box.row, BoxSym.inv rfl⟩, (e12 w).trans (Fin.castAddEmb b)⟩,
    ⟨Sum.inl ⟨(prepOp (1 + w) sr)ᴴ,
      conjTranspose_mem_unitaryGroup (prepOp_mem_unitaryGroup _ _)⟩, (e2 w).trans (Fin.castAddEmb b)⟩,
    ⟨Sum.inl ⟨(swapOp (1 + w))ᴴ,
      conjTranspose_mem_unitaryGroup (swapOp_mem_unitaryGroup _)⟩, (e12 w).trans (Fin.castAddEmb b)⟩]

lemma calls_prog (w sr sc b : ℕ) (dec : Qubits b → ℂ) (i : Box) (c : Call) :
    calls i c (prog w sr sc b dec) = lemma48Calls i c := by
  cases i <;> cases c <;> rfl

lemma queries_prog (w sr sc b : ℕ) (dec : Qubits b → ℂ) : (prog w sr sc b dec).queries = 4 :=
  rfl

lemma eval_prog (w sr sc b : ℕ) (dec : Qubits b → ℂ) (Or Oc : Op ((1 + w) + (1 + w)))
    (OA : Op (w + w + b)) :
    (prog w sr sc b dec).eval (boxes Or Oc OA) =
      1 * embed ((e12 w).trans (Fin.castAddEmb b)) (swapOp (1 + w))ᴴ *
        embed ((e2 w).trans (Fin.castAddEmb b)) (prepOp (1 + w) sr)ᴴ *
        embed ((e12 w).trans (Fin.castAddEmb b)) Orᴴ * embed (eA w b) OAᴴ *
        embed (eR w b) (rotOp dec) * embed (eA w b) OA *
        embed ((e12 w).trans (Fin.castAddEmb b)) Oc *
        embed ((e1 w).trans (Fin.castAddEmb b)) (prepOp (1 + w) sc) :=
  rfl

/-! ## The operators on the block-encoding's wires -/

/-- `W`: the rotation by the entry `A_ij`, controlled by the index wires `i`, `j`. -/
def Wop (A : Op w) : Op (w + 3 + w) :=
  embed (eW w) (KICKBACK.condOp fun ls : Qubits (w + w) => rotGate (A (lft ls) (rgt ls)))

/-- `U_L = I_1 ⊗ V_L`, `V_L = O_r(I ⊗ D_{s_r})SWAP`. -/
def UL (sr : ℕ) (Or : Op ((1 + w) + (1 + w))) : Op (w + 3 + w) :=
  embed (e12 w) Or * embed (e2 w) (prepOp (1 + w) sr) * embed (e12 w) (swapOp (1 + w))

/-- `U_R = W(I_1 ⊗ V_R)`, `V_R = O_c(D_{s_c} ⊗ I)`. -/
def UR (sc : ℕ) (A : Op w) (Oc : Op ((1 + w) + (1 + w))) : Op (w + 3 + w) :=
  Wop A * embed (e12 w) Oc * embed (e1 w) (prepOp (1 + w) sc)

lemma Wop_mem_unitaryGroup (A : Op w) : Wop A ∈ unitaryGroup (Qubits (w + 3 + w)) ℂ :=
  embed_mem_unitaryGroup _ (KICKBACK.condOp_mem_unitaryGroup fun _ => rotGate_mem_unitaryGroup _)

lemma act_Wop_lab (A : Op w) (r : Fin 2) (x y : Qubits (1 + w)) :
    act (Wop A) (ket (lab r x y)) =
      ∑ t : Qubits 1, rotGate (A (tl x) (tl y)) t ![r] • ket (lab (t 0) x y) := by
  have h : act (KICKBACK.condOp fun ls : Qubits (w + w) => rotGate (A (lft ls) (rgt ls)))
      (ket (lab r x y ∘ eW w)) =
      ∑ t : Qubits 1, rotGate (A (tl x) (tl y)) t ![r] •
        ket (Fin.append (Fin.append (tl x) (tl y)) t) := by
    rw [lab_comp_eW, act_condOp_ket, lft_append, rgt_append]
  rw [Wop, act_embed_eq_sum (eW w) _ _ h]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : Fin.append (Fin.append (tl x) (tl y)) t = Fin.append (Fin.append (tl x) (tl y)) ![t 0] := by
    rw [← qubits1_eq]
  rw [ht, fill_eW]

/-! ## The entry: `O_A`, the rotation, `O_A†` -/

section Entry

variable {dec : Qubits b → ℂ} {A : Op w} {OA : Op (w + w + b)} {cA : Qubits w → Qubits w → Qubits b}

/-- On a basis label with the work register in `|0^b⟩`, the entry steps act as `W` and return the
work register. -/
lemma act_segment_lab (hOA : OA ∈ unitaryGroup (Qubits (w + w + b)) ℂ)
    (hdec : ∀ i j, dec (cA i j) = A i j)
    (hact : ∀ i j, act OA (ket (Fin.append (Fin.append i j) 0)) =
      ket (Fin.append (Fin.append i j) (cA i j)))
    (r : Fin 2) (x y : Qubits (1 + w)) :
    act (embed (eA w b) OAᴴ) (act (embed (eR w b) (rotOp dec))
      (act (embed (eA w b) OA) (ket (Fin.append (lab r x y) 0)))) =
      tensor (act (Wop A) (ket (lab r x y))) (ket (0 : Qubits b)) := by
  set c := cA (tl x) (tl y) with hc
  have h3' : act OA (ket (Fin.append (lab r x y) 0 ∘ eA w b)) =
      ket (Fin.append (Fin.append (tl x) (tl y)) c) := by
    rw [lab_append_comp_eA, hact]
  have h3 : act (embed (eA w b) OA) (ket (Fin.append (lab r x y) 0)) =
      ket (Fin.append (lab r x y) c) := by
    rw [GR.act_embed_one _ h3', fill_eA]
  have h4' : act (rotOp dec) (ket (Fin.append (lab r x y) c ∘ eR w b)) =
      ∑ t : Qubits 1, rotGate (dec c) t ![r] • ket (Fin.append c t) := by
    rw [lab_append_comp_eR, rotOp, act_condOp_ket]
  have h4 : act (embed (eR w b) (rotOp dec)) (ket (Fin.append (lab r x y) c)) =
      ∑ t : Qubits 1, rotGate (dec c) t ![r] • ket (Fin.append (lab (t 0) x y) c) := by
    rw [act_embed_eq_sum (eR w b) _ _ h4']
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht : Fin.append c t = Fin.append c ![t 0] := by rw [← qubits1_eq]
    rw [ht, fill_eR]
  have h5 : ∀ r' : Fin 2, act (embed (eA w b) OAᴴ) (ket (Fin.append (lab r' x y) c)) =
      ket (Fin.append (lab r' x y) 0) := by
    intro r'
    have h5' : act OAᴴ (ket (Fin.append (lab r' x y) c ∘ eA w b)) =
        ket (Fin.append (Fin.append (tl x) (tl y)) 0) := by
      rw [lab_append_comp_eA]
      exact GR.act_adjoint_of_act hOA (hact _ _)
    rw [GR.act_embed_one _ h5', fill_eA]
  rw [h3, h4, map_sum]
  simp_rw [map_smul, h5]
  rw [act_Wop_lab, KICKBACK.tensor_sum_left]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [tensor_smul_left, tensor_ket, hc, hdec]

/-- **The entry steps act as `W` on every state**, and return the work register to `|0^b⟩`. -/
lemma act_segment (hOA : OA ∈ unitaryGroup (Qubits (w + w + b)) ℂ)
    (hdec : ∀ i j, dec (cA i j) = A i j)
    (hact : ∀ i j, act OA (ket (Fin.append (Fin.append i j) 0)) =
      ket (Fin.append (Fin.append i j) (cA i j)))
    (v : State (w + 3 + w)) :
    act (embed (eA w b) OAᴴ) (act (embed (eR w b) (rotOp dec))
      (act (embed (eA w b) OA) (tensor v (ket (0 : Qubits b))))) =
      tensor (act (Wop A) v) (ket (0 : Qubits b)) := by
  conv_lhs => rw [← UNCOMPUTE.sum_smul_ket v]
  conv_rhs => rw [← UNCOMPUTE.sum_smul_ket v]
  rw [KICKBACK.tensor_sum_left, map_sum, map_sum, map_sum, map_sum, KICKBACK.tensor_sum_left]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tensor_smul_left, map_smul, map_smul, map_smul, map_smul, tensor_smul_left, tensor_ket]
  congr 1
  rw [eq_lab z]
  exact act_segment_lab hOA hdec hact _ _ _

end Entry

/-- An operator on the block-encoding's wires, placed on the whole register, leaves the work register
alone. -/
lemma act_small {k : ℕ} (e : Fin k ↪ Fin (w + 3 + w)) (V : Op k) (v : State (w + 3 + w))
    (u : State b) :
    act (embed (e.trans (Fin.castAddEmb b)) V) (tensor v u) = tensor (act (embed e V) v) u := by
  rw [embed_trans_castAdd, act_reindex_kronecker, act_one]
  rfl

/-- **The algorithm acts as `U_L†U_R` and returns the work register**. -/
lemma act_prog {dec : Qubits b → ℂ} {A : Op w} {sr sc : ℕ} {Or Oc : Op ((1 + w) + (1 + w))}
    {OA : Op (w + w + b)} {cA : Qubits w → Qubits w → Qubits b}
    (hOA : OA ∈ unitaryGroup (Qubits (w + w + b)) ℂ) (hdec : ∀ i j, dec (cA i j) = A i j)
    (hact : ∀ i j, act OA (ket (Fin.append (Fin.append i j) 0)) =
      ket (Fin.append (Fin.append i j) (cA i j)))
    (x : State (w + 3 + w)) :
    act ((prog w sr sc b dec).eval (boxes Or Oc OA)) (tensor x (ket (0 : Qubits b))) =
      tensor (act ((UL sr Or)ᴴ * UR sc A Oc) x) (ket (0 : Qubits b)) := by
  rw [eval_prog]
  simp only [KICKBACK.act_mul_apply, act_one]
  rw [act_small, act_small, act_segment hOA hdec hact, act_small, act_small, act_small]
  simp only [UL, UR, conjTranspose_mul, ← embed_conjTranspose, KICKBACK.act_mul_apply]
  rfl

/-! ## The prepared states and their overlaps -/

section States

variable {A : Op w} {sr sc : ℕ}

/-- `ψ_i = U_L|0⟩|i⟩ = ∑_{κ ∈ [s_r]} |0⟩|i⟩|r_iκ⟩/√s_r`. -/
lemma act_UL {Or : Op ((1 + w) + (1 + w))} (h1 : 1 ≤ sr) (h2 : sr < 2 ^ (1 + w))
    {ρ : Qubits w → Qubits (1 + w) → Qubits (1 + w)}
    (hρ : ∀ i κ, κ ∈ kset (1 + w) sr →
      act Or (ket (Fin.append (idx i) κ)) = ket (Fin.append (idx i) (ρ i κ)))
    (i : Qubits w) :
    act (UL sr Or) (tensor (ket 0) (ket i)) =
      ∑ κ, unif (1 + w) sr κ • ket (lab 0 (idx i) (ρ i κ)) := by
  rw [tensor_ket, append_zero_eq_lab, UL, KICKBACK.act_mul_apply, KICKBACK.act_mul_apply]
  have hs : act (swapOp (1 + w)) (ket (lab 0 0 (idx i) ∘ e12 w)) = ket (Fin.append (idx i) 0) := by
    rw [lab_comp_e12, act_swapOp]
  have hd : act (prepOp (1 + w) sr) (ket (lab 0 (idx i) 0 ∘ e2 w)) =
      ∑ κ, unif (1 + w) sr κ • ket ((fun κ => κ) κ) := by
    rw [lab_comp_e2, act_prepOp_zero h1 h2]
  rw [GR.act_embed_one _ hs, fill_e12, act_embed_eq_sum (e2 w) _ _ hd, map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [map_smul, fill_e2]
  by_cases hκ : κ ∈ kset (1 + w) sr
  · have ho : act Or (ket (lab 0 (idx i) κ ∘ e12 w)) = ket (Fin.append (idx i) (ρ i κ)) := by
      rw [lab_comp_e12, hρ i κ hκ]
    rw [GR.act_embed_one _ ho, fill_e12]
  · rw [unif, if_neg hκ, zero_smul, zero_smul]

/-- `φ_j = U_R|0⟩|j⟩ = ∑_{κ ∈ [s_c]} rotGate(a_{c_κj, j})|0⟩|c_κj⟩|j⟩/√s_c`. -/
lemma act_UR {Oc : Op ((1 + w) + (1 + w))} (h1 : 1 ≤ sc) (h2 : sc < 2 ^ (1 + w))
    {σ : Qubits w → Qubits (1 + w) → Qubits (1 + w)}
    (hσ : ∀ j κ, κ ∈ kset (1 + w) sc →
      act Oc (ket (Fin.append κ (idx j))) = ket (Fin.append (σ j κ) (idx j)))
    (j : Qubits w) :
    act (UR sc A Oc) (tensor (ket 0) (ket j)) =
      ∑ κ, unif (1 + w) sc κ •
        ∑ t : Qubits 1, rotGate (A (tl (σ j κ)) j) t ![0] • ket (lab (t 0) (σ j κ) (idx j)) := by
  rw [tensor_ket, append_zero_eq_lab, UR, KICKBACK.act_mul_apply, KICKBACK.act_mul_apply]
  have hd : act (prepOp (1 + w) sc) (ket (lab 0 0 (idx j) ∘ e1 w)) =
      ∑ κ, unif (1 + w) sc κ • ket ((fun κ => κ) κ) := by
    rw [lab_comp_e1, act_prepOp_zero h1 h2]
  rw [act_embed_eq_sum (e1 w) _ _ hd, map_sum, map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [map_smul, map_smul, fill_e1]
  by_cases hκ : κ ∈ kset (1 + w) sc
  · have ho : act Oc (ket (lab 0 κ (idx j) ∘ e12 w)) = ket (Fin.append (σ j κ) (idx j)) := by
      rw [lab_comp_e12, hσ j κ hκ]
    rw [GR.act_embed_one _ ho, fill_e12, act_Wop_lab, tl_idx]
  · rw [unif, if_neg hκ, zero_smul, zero_smul]

lemma lab_inj {r r' : Fin 2} {x x' y y' : Qubits (1 + w)} :
    lab r x y = lab r' x' y' ↔ r = r' ∧ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ rfl⟩
  · have := congrFun h ⟨0, by omega⟩
    rwa [lab_apply_zero, lab_apply_zero] at this
  · rw [← lab_comp_e1 r x y, h, lab_comp_e1]
  · rw [← lab_comp_e2 r x y, h, lab_comp_e2]

lemma star_unif (n s : ℕ) (κ : Qubits n) : star (unif n s κ) = unif n s κ := by
  rw [unif]
  split_ifs
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · exact star_zero _

/-- The rotation qubit picks `a_ij`: only the term `t = 0` meets `⟨0|⟨i|⟨r_iκ|`. -/
lemma sum_rot (hA : ∀ i j, ‖A i j‖ ≤ 1) (i j : Qubits w) (p q : Qubits (1 + w)) :
    ∑ t : Qubits 1, rotGate (A (tl q) j) t ![0] *
        (if lab 0 (idx i) p = lab (t 0) q (idx j) then 1 else 0) =
      if p = idx j ∧ q = idx i then A i j else 0 := by
  rw [Finset.sum_eq_single ![0]]
  · simp only [Matrix.cons_val_fin_one, lab_inj, true_and]
    by_cases h : p = idx j ∧ q = idx i
    · rw [if_pos ⟨h.2.symm, h.1⟩, if_pos h, mul_one, h.2, tl_idx, rotGate_zero_zero (hA i j)]
    · rw [if_neg (fun h' => h ⟨h'.2, h'.1.symm⟩), if_neg h, mul_zero]
  · intro t _ ht
    have h0 : t 0 ≠ 0 := fun h => ht (by rw [qubits1_eq t, h])
    rw [if_neg (fun h => h0 (lab_inj.1 h).1.symm), mul_zero]
  · simp

lemma inner_ket_left {n : ℕ} (p : Qubits n) (v : State n) : inner ℂ (ket p) v = v p := by
  simp [ket, EuclideanSpace.inner_single_left]

lemma conj_unif (n s : ℕ) (κ : Qubits n) : (starRingEnd ℂ) (unif n s κ) = unif n s κ :=
  star_unif n s κ

/-- `φ_j` read at the label `|0⟩|i⟩|ρ⟩`: only `t = 0` and `c_κj = i` contribute. -/
lemma phi_apply (hA : ∀ i j, ‖A i j‖ ≤ 1) (σ : Qubits w → Qubits (1 + w) → Qubits (1 + w))
    (i j : Qubits w) (p : Qubits (1 + w)) :
    (∑ l, unif (1 + w) sc l • ∑ t : Qubits 1, rotGate (A (tl (σ j l)) j) t ![0] •
      ket (lab (t 0) (σ j l) (idx j))) (lab 0 (idx i) p) =
      ∑ l, unif (1 + w) sc l * (if p = idx j ∧ σ j l = idx i then A i j else 0) := by
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_rot hA i j p (σ j l)]

/-- **`⟨ψ_i|φ_j⟩ = a_ij · (∑_κ [r_iκ = j]/√s_r)(∑_κ [c_κj = i]/√s_c)`**. -/
lemma inner_psi_phi (hA : ∀ i j, ‖A i j‖ ≤ 1) (ρ σ : Qubits w → Qubits (1 + w) → Qubits (1 + w))
    (i j : Qubits w) :
    inner ℂ (∑ κ, unif (1 + w) sr κ • ket (lab 0 (idx i) (ρ i κ)))
        (∑ κ, unif (1 + w) sc κ •
          ∑ t : Qubits 1, rotGate (A (tl (σ j κ)) j) t ![0] • ket (lab (t 0) (σ j κ) (idx j))) =
      A i j * ((∑ κ, unif (1 + w) sr κ * (if ρ i κ = idx j then 1 else 0)) *
        (∑ κ, unif (1 + w) sc κ * (if σ j κ = idx i then 1 else 0))) := by
  rw [sum_inner, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [inner_smul_left, inner_ket_left, conj_unif, phi_apply hA σ i j, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ite_and]
  split_ifs <;> ring

end States

/-! ## GSLW Lemma 48 -/

/-- **GSLW Lemma 48**, with its query counts and without its gate count (issue BE-2). -/
theorem lemma48 : Lemma48 := by
  intro w sr sc b dec hsr hsc
  refine ⟨prog w sr sc b dec, calls_prog w sr sc b dec, queries_prog w sr sc b dec, ?_⟩
  intro A Or Oc OA hA hrs hcs hOr hOc hOA
  obtain ⟨ρ, hρ, hρu⟩ := rowOracle_spec hrs hOr
  obtain ⟨σ, hσ, hσu⟩ := colOracle_spec hcs hOc
  have hsr2 := lt_of_rowOracle hOr hsr
  have hsc2 := lt_of_colOracle hOc hsc
  obtain ⟨hOAu, hOAact⟩ := hOA
  choose cA hcA using hOAact
  have hULu : UL sr Or ∈ unitaryGroup (Qubits (w + 3 + w)) ℂ :=
    mul_mem (mul_mem (embed_mem_unitaryGroup _ hOr.1)
      (embed_mem_unitaryGroup _ (prepOp_mem_unitaryGroup _ _)))
      (embed_mem_unitaryGroup _ (swapOp_mem_unitaryGroup _))
  have hURu : UR sc A Oc ∈ unitaryGroup (Qubits (w + 3 + w)) ℂ :=
    mul_mem (mul_mem (Wop_mem_unitaryGroup A) (embed_mem_unitaryGroup _ hOc.1))
      (embed_mem_unitaryGroup _ (prepOp_mem_unitaryGroup _ _))
  have hpos : 0 < Real.sqrt ((sr : ℝ) * sc) :=
    Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hsr) (by exact_mod_cast hsc))
  refine ⟨(UL sr Or)ᴴ * UR sc A Oc, ⟨mul_mem (conjTranspose_mem_unitaryGroup hULu) hURu, hpos,
    le_rfl, ?_⟩, fun x => act_prog hOAu (fun i j => (hcA i j).1) (fun i j => (hcA i j).2) x⟩
  have hg : BEGRAM.gram (fun i => act (UL sr Or) (tensor (ket 0) (ket i)))
      (fun j => act (UR sc A Oc) (tensor (ket 0) (ket j))) =
      ((Real.sqrt ((sr : ℝ) * sc) : ℝ) : ℂ)⁻¹ • A := by
    ext i j
    rw [BEGRAM.gram, of_apply, act_UL hsr hsr2 hρ, act_UR hsc hsc2 hσ, inner_psi_phi hA ρ σ i j,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hij : A i j = 0
    · rw [hij, zero_mul, mul_zero]
    · obtain ⟨κ₀, hκ₀, hρ0, hρu0⟩ := hρu i j hij
      obtain ⟨l₀, hl₀, hσ0, hσu0⟩ := hσu i j hij
      rw [sum_unif_unique (fun κ => ρ i κ = idx j) hκ₀ hρ0 hρu0,
        sum_unif_unique (fun κ => σ j κ = idx i) hl₀ hσ0 hσu0,
        Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
      ring
  have hne : ((Real.sqrt ((sr : ℝ) * sc) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  rw [BEGRAM.block_eq_gram (fun i => rfl) (fun j => rfl), hg, smul_smul, mul_inv_cancel₀ hne,
    one_smul, sub_self, norm_zero]

/-- The statement of item `BESPARSE`. -/
theorem statement : Statement :=
  lemma48

end

end QCertBench.BESPARSE
