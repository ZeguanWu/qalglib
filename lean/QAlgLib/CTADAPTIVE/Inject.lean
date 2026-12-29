import QAlgLib.CTADAPTIVE.Post
import QAlgLib.APPROXREFL.Program
import QAlgLib.ARITH.Basic
import QAlgLib.MBU.Basic
import QAlgLib.PAULI.Theorem1

/-!
# CTADAPTIVE: gate injection (the second half of the proof of Claim 4.5)

A word of Clifford+T gates and projectors with `t` T gates, run on a state `v`, becomes a Clifford
circuit with Pauli postselections that uses `t` magic states (`compile`). GKW24 p. 24:
* a projector `|b⟩⟨b|` on a qubit is the postselection of `(−1)^b Z` there (`one_add_zPauli`);
* a T gate on qubit `q` is a CNOT from `q` to a magic state `|T⟩` and then the postselection of `Z`
  on it (footnote 28: `(I ⊗ ⟨0|) CNOT |ψ⟩|T⟩ = 2^{-1/2} T|ψ⟩`), which leaves the magic qubit in `|0⟩`
  (`act_inject`).

`reg e f v J` is the state with `v` on the wires `e`, and on the wires `f` the magic state `|T⟩` at
the unused places `J` and `|0⟩` at the others.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open QAlgLib.PAULI (UOp cliffordGroup CliffordGate cliffordMat pauliString zAt)

noncomputable section

variable {N M t : ℕ}

/-! ### Diagonal and permuting operators, pointwise -/

/-- An operator that scales each basis state acts pointwise. -/
lemma act_of_diag {U : Op M} (s : Qubits M → ℂ) (hU : ∀ y, act U (ket y) = s y • ket y)
    (φ : State M) (z : Qubits M) : act U φ z = s z * φ z := by
  rw [MBU.act_eq_sum_ket]
  have h : ∀ y, (act U (ket y)) z = if z = y then s y else 0 := fun y => by
    rw [hU]
    change s y * ket y z = _
    rw [ket_apply, mul_ite, mul_one, mul_zero]
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- An operator that permutes the basis states by an involution `σ` acts by `φ(z) ↦ φ(σ z)`. -/
lemma act_of_perm {U : Op M} {σ : Qubits M → Qubits M} (hU : ∀ y, act U (ket y) = ket (σ y))
    (hσ : ∀ y, σ (σ y) = y) (φ : State M) (z : Qubits M) : act U φ z = φ (σ z) := by
  rw [MBU.act_eq_sum_ket]
  have h : ∀ y, (act U (ket y)) z = if σ z = y then 1 else 0 := fun y => by
    have h2 : (z = σ y) ↔ σ z = y := ⟨fun h => by rw [h, hσ], fun h => by rw [← h, hσ]⟩
    rw [hU, ket_apply]
    simp only [h2]
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The projector of outcome `b` on qubit `p` keeps the amplitudes with `z p = b`. -/
lemma act_meas (p : Fin M) (b : Fin 2) (φ : State M) (z : Qubits M) :
    act (embed (AA.wire p) (proj ![b])) φ z = if z p = b then φ z else 0 := by
  rw [act_of_diag (fun z => if z p = b then 1 else 0) (fun y => ?_) φ z, ite_mul, one_mul, zero_mul]
  refine AA.act_embed_ket_of_diag (AA.wire p) (fun u => if u 0 = b then 1 else 0) (fun u => ?_) y
  have h : u = ![b] ↔ u 0 = b := ⟨fun h => by rw [h]; rfl, fun h => by rw [qubits1_eq u, h]⟩
  rw [act_proj_ket, ite_smul, one_smul, zero_smul]
  simp only [h]

/-- `T` on qubit `p` multiplies by `ω^{z p}`. -/
lemma act_T (p : Fin 1 ↪ Fin M) (φ : State M) (z : Qubits M) :
    act (embed p (ctMat 1 .T)) φ z = ω ^ (z (p 0) : ℕ) * φ z := by
  refine act_of_diag (fun z => ω ^ (z (p 0) : ℕ)) (fun y => ?_) φ z
  refine AA.act_embed_ket_of_diag p (fun u => ω ^ (u 0 : ℕ)) (fun u => ?_) y
  refine (MBU.act_phase_ket1 (Real.pi / 4) u).trans ?_
  congr 1
  rcases fin2_cases (u 0) with h | h <;> rw [h] <;> simp [MBU.pv, ω]

/-- `CNOT` from qubit `p` to qubit `q` adds `z p` to `z q`. -/
lemma act_cnot {p q : Fin M} (h : p ≠ q) (φ : State M) (z : Qubits M) :
    act (embed ⟨![p, q], ARITH.injective_vec2 h⟩ Gate.CNOT.mat) φ z =
      φ (Function.update z q (z q + z p)) := by
  refine act_of_perm (σ := fun z => Function.update z q (z q + z p)) (fun y => ?_) (fun y => ?_) φ z
  · exact ARITH.act_embed_update ⟨![p, q], ARITH.injective_vec2 h⟩ 1 _ ARITH.act_cnot_ket y
  · have h2 : y q + y p + y p = y q := by
      generalize y q = u
      generalize y p = v
      revert u v
      decide
    change Function.update (Function.update y q (y q + y p)) q
      (Function.update y q (y q + y p) q + Function.update y q (y q + y p) p) = y
    rw [Function.update_self, Function.update_of_ne h, h2, Function.update_idem,
      Function.update_eq_self]

/-! ### The steps of the postselected circuit -/

/-- `(−1)^b Z` on qubit `p`. -/
def zPauli (p : Fin M) (b : Fin 2) : HermPauli M :=
  ⟨b, zAt p⟩

/-- `I + (−1)^b Z = 2 |b⟩⟨b|`. -/
lemma one_add_zPauli (p : Fin M) (b : Fin 2) :
    1 + (zPauli p b).op = (2 : ℂ) • embed (AA.wire p) (proj ![b]) := by
  have h := PAULI.embed_proj_wire p b
  rw [show AA.wire p = PAULI.wire p from rfl, h, smul_smul]
  norm_num
  rfl

/-- A Clifford letter on wires of the register, as a step. -/
def cliffStep (i : Instr CliffordGate M) : PostStep M :=
  .cliff ⟨⟨i.eval cliffordMat, PAULI.instr_mem i⟩, PAULI.instr_mem_cliffordGroup _ i rfl⟩

lemma op_cliffStep (i : Instr CliffordGate M) : (cliffStep i).op = i.eval cliffordMat :=
  rfl

/-! ### The register with unused magic states -/

/-- The amplitude of a magic qubit: `|T⟩` if unused, `|0⟩` if used. -/
def magicAmp (unused : Prop) [Decidable unused] (b : Fin 2) : ℂ :=
  if unused then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ω ^ (b : ℕ) else if b = 0 then 1 else 0

/-- `v` on the wires `e`, `|T⟩` on the magic wires `f j` with `j ∈ J`, `|0⟩` on the others. -/
def reg (e : Fin N ↪ Fin M) (f : Fin t ↪ Fin M) (v : State N) (J : Finset (Fin t)) : State M :=
  WithLp.toLp 2 fun z => v (z ∘ e) * ∏ j, magicAmp (j ∈ J) (z (f j))

variable {e : Fin N ↪ Fin M} {f : Fin t ↪ Fin M}

/-- An operator on the wires `e` acts on `v`. -/
lemma act_embed_reg (hef : ∀ i j, e i ≠ f j) (A : Op N) (v : State N) (J : Finset (Fin t)) :
    act (embed e A) (reg e f v J) = reg e f (act A v) J :=
  APPROXREFL.act_embed_factor e A v _ fun w w' h =>
    Finset.prod_congr rfl fun j _ => by rw [h (f j) fun i => hef i j]

/-- **Gate injection** (footnote 28): a CNOT from qubit `q` to an unused magic state, and the
outcome `0` there, apply `T` to `q` and use the magic state up. -/
lemma act_inject (hef : ∀ i j, e i ≠ f j) (p : Fin 1 ↪ Fin N) {J : Finset (Fin t)} {j : Fin t}
    (hj : j ∈ J) (v : State N) :
    act (embed (AA.wire (f j)) (proj ![0]))
        (act (embed ⟨![e (p 0), f j], ARITH.injective_vec2 (hef (p 0) j)⟩ Gate.CNOT.mat)
          (reg e f v J)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • reg e f (act (embed p (ctMat 1 .T)) v) (J.erase j) := by
  ext z
  rw [act_meas, act_cnot (hef (p 0) j)]
  change (if z (f j) = 0 then v (Function.update z (f j) (z (f j) + z (e (p 0))) ∘ e) *
      ∏ i, magicAmp (i ∈ J) (Function.update z (f j) (z (f j) + z (e (p 0))) (f i)) else 0) =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (act (embed p (ctMat 1 .T)) v (z ∘ e) *
      ∏ i, magicAmp (i ∈ J.erase j) (z (f i)))
  have hc : Function.update z (f j) (z (f j) + z (e (p 0))) ∘ e = z ∘ e := by
    funext i
    exact Function.update_of_ne (hef i j) _ _
  have hprod : ∏ i ∈ Finset.univ.erase j,
      magicAmp (i ∈ J) (Function.update z (f j) (z (f j) + z (e (p 0))) (f i)) =
        ∏ i ∈ Finset.univ.erase j, magicAmp (i ∈ J.erase j) (z (f i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.1 hi).1
    rw [Function.update_of_ne fun h => hij (f.injective h)]
    simp only [Finset.mem_erase, hij, ne_eq, not_false_eq_true, true_and]
  rw [hc, act_T, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hprod, Function.update_self]
  simp only [magicAmp, hj, Finset.notMem_erase, ite_true, ite_false, Function.comp_apply]
  by_cases h0 : z (f j) = 0
  · rw [ite_eq_left h0, ite_eq_left h0, h0, zero_add]
    ring
  · rw [ite_eq_right h0, ite_eq_right h0]
    ring

/-! ### Compiling a word -/

/-- **A word becomes a Clifford circuit with Pauli postselections** (GKW24 p. 24). Every T gate uses
one magic state; the word uses all of `J`. -/
theorem compile (hef : ∀ i j, e i ≠ f j) : ∀ (w : List (Step N)) (J : Finset (Fin t)),
    J.card = stepsT w → ∃ (𝒞 : PostCircuit M) (c : ℂ), c ≠ 0 ∧
      ∀ v : State N, act (opOf 𝒞) (reg e f v J) = c • reg e f (act (stepsOp w) v) ∅
  | [], J, hJ => by
    refine ⟨[], 1, one_ne_zero, fun v => ?_⟩
    rw [Finset.card_eq_zero.1 hJ, one_smul, opOf, stepsOp, act_one, act_one]
    rfl
  | .meas q b :: w, J, hJ => by
    obtain ⟨𝒞, c, hc, h⟩ := compile hef w J hJ
    refine ⟨.post (zPauli (e q) b) :: 𝒞, c * 2, mul_ne_zero hc two_ne_zero, fun v => ?_⟩
    have h1 : act (1 + (zPauli (e q) b).op) (reg e f v J) =
        (2 : ℂ) • reg e f (act (embed (AA.wire q) (proj ![b])) v) J := by
      rw [one_add_zPauli, act_smul, ← act_embed_reg hef, ← AE.embed_trans]
      rfl
    rw [opOf, AA.act_mul_apply, stepsOp, AA.act_mul_apply]
    change act (opOf 𝒞) (act (1 + (zPauli (e q) b).op) (reg e f v J)) = _
    rw [h1, map_smul, h, smul_smul, mul_comm]
    rfl
  | .gate ⟨.H, p⟩ :: w, J, hJ => by
    obtain ⟨𝒞, c, hc, h⟩ := compile hef w J hJ
    refine ⟨cliffStep ⟨.H, p.trans e⟩ :: 𝒞, c, hc, fun v => ?_⟩
    rw [opOf, AA.act_mul_apply, stepsOp, AA.act_mul_apply, ← h, ← act_embed_reg hef]
    change _ = act (opOf 𝒞) (act (embed e (embed p Gate.H.mat)) _)
    rw [← AE.embed_trans]
    rfl
  | .gate ⟨.S, p⟩ :: w, J, hJ => by
    obtain ⟨𝒞, c, hc, h⟩ := compile hef w J hJ
    refine ⟨cliffStep ⟨.P, p.trans e⟩ :: 𝒞, c, hc, fun v => ?_⟩
    rw [opOf, AA.act_mul_apply, stepsOp, AA.act_mul_apply, ← h, ← act_embed_reg hef]
    change _ = act (opOf 𝒞) (act (embed e (embed p MBU.S.mat)) _)
    rw [← AE.embed_trans]
    rfl
  | .gate ⟨.CNOT, p⟩ :: w, J, hJ => by
    obtain ⟨𝒞, c, hc, h⟩ := compile hef w J hJ
    refine ⟨cliffStep ⟨.CNOT, p.trans e⟩ :: 𝒞, c, hc, fun v => ?_⟩
    rw [opOf, AA.act_mul_apply, stepsOp, AA.act_mul_apply, ← h, ← act_embed_reg hef]
    change _ = act (opOf 𝒞) (act (embed e (embed p Gate.CNOT.mat)) _)
    rw [← AE.embed_trans]
    rfl
  | .gate ⟨.T, p⟩ :: w, J, hJ => by
    have hJ' : J.card = stepsT w + 1 := hJ.trans (List.countP_cons_of_pos rfl)
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by rw [hJ']; exact Nat.succ_pos _)
    obtain ⟨𝒞, c, hc, h⟩ := compile hef w (J.erase j) (by rw [Finset.card_erase_of_mem hj, hJ']; rfl)
    refine ⟨cliffStep ⟨.CNOT, ⟨![e (p 0), f j], ARITH.injective_vec2 (hef (p 0) j)⟩⟩ ::
      .post (zPauli (f j) 0) :: 𝒞, c * (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹), ?_, fun v => ?_⟩
    · refine mul_ne_zero hc (mul_ne_zero two_ne_zero (inv_ne_zero ?_))
      exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    · rw [opOf, AA.act_mul_apply, opOf, AA.act_mul_apply, stepsOp, AA.act_mul_apply]
      change act (opOf 𝒞) (act (1 + (zPauli (f j) 0).op)
        (act (embed ⟨![e (p 0), f j], ARITH.injective_vec2 (hef (p 0) j)⟩ Gate.CNOT.mat)
          (reg e f v J))) = _ • reg e f (act (stepsOp w) (act (embed p (ctMat 1 .T)) v)) ∅
      rw [one_add_zPauli, act_smul]
      change act (opOf 𝒞) ((2 : ℂ) • act (embed (AA.wire (f j)) (proj ![0])) _) = _
      rw [act_inject hef p hj, map_smul, map_smul, h, smul_smul, smul_smul]
      congr 1
      ring

end

end QAlgLib.CTADAPTIVE
