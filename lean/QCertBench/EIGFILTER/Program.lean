import QCertBench.EIGFILTER.Encode
import QCertBench.QSVT.Main

/-!
# EIGFILTER: Theorem 1′ on Figure A1's encoding — the circuit of Theorem 3

Theorem 1′ for an even polynomial is GSLW Corollary 18 in Lemma 19's circuit (items `QSVT`, `QEVT`): the
program `QSVT.prog Φ` of Figure 1d for the encoding `V` of `σH̃` and `Π = Π̃ = |0⟩⟨0|^{⊗(1+m)} ⊗ I`, between two
Hadamard gates on its ancilla. Here `V` is Figure A1, so every `U` of `QSVT.prog` becomes Figure A1 (one
controlled `U_H`) and every `U†` its reverse (one controlled `U_H†`), by `subst`:
* `eval_fsub`: the symbols of `QSVT.prog` then mean `V`, `V†`, `C_ΠNOT`, `C_ΠNOT`, `e^{−iφσ_z}`;
* `block_filterCirc`: the circuit's block over its `1 + (1 + m)` ancillas is `½∑_b ⟨0|U_{(−1)^bΦ}|0⟩`,
  item `QEVT`'s `avgBlock`, through Lemma 19 (`QSVT.lemma19`);
* `queries_filterCirc`, `size_filterCirc`: for `n` phases, `⌈n/2⌉ + ⌊n/2⌋ = n` queries (`⌈n/2⌉` controlled
  `U_H`, `⌊n/2⌋` controlled `U_H†`) and `7n + 2` instructions when `n` is even.
-/

namespace QCertBench.EIGFILTER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QEVT (ketZ inner_ket_act compress avgBlock)
open scoped InnerProductSpace Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {m s : ℕ}

/-- The substitution: `U` ↦ Figure A1, `U†` ↦ its reverse, both boxes ↦ `C_ΠNOT`, `e^{−iφσ_z}` ↦ itself. -/
def fsub (θ φ : ℝ) : ∀ k, QSVT.Sym (1 + m + s) k → Circuit (Sym m s) k
  | _, .U => Circuit.mapWires (assocEmb 1 m s) (figA1 θ φ)
  | _, .Udag => Circuit.mapWires (assocEmb 1 m s) (figA1inv θ φ)
  | _, .cPi => [⟨Sym.cPi, Function.Embedding.refl _⟩]
  | _, .cPit => [⟨Sym.cPi, Function.Embedding.refl _⟩]
  | _, .rz φ' => [⟨Sym.rz φ', Function.Embedding.refl _⟩]

/-- The substituted circuits mean `V`, `V†`, `C_ΠNOT`, `C_ΠNOT`, `e^{−iφσ_z}`. -/
theorem eval_fsub (U : Op (m + s)) (θ φ : ℝ) :
    (fun k g => Circuit.eval (Sym.mat U) (fsub θ φ k g)) =
      QSVT.Sym.mat (encV U θ φ) (QSVT.cNot (zeroProj (1 + m) s)) (QSVT.cNot (zeroProj (1 + m) s)) := by
  funext k g
  cases g with
  | U => rw [fsub, AE.eval_mapWires]; rfl
  | Udag => rw [fsub, AE.eval_mapWires, eval_figA1inv, embed_conjTranspose]; rfl
  | cPi => simp only [fsub, Circuit.eval_cons, Circuit.eval_nil, Instr.eval, Sym.mat, embed_refl, one_mul]; rfl
  | cPit => simp only [fsub, Circuit.eval_cons, Circuit.eval_nil, Instr.eval, Sym.mat, embed_refl, one_mul]; rfl
  | rz φ' => simp only [fsub, Circuit.eval_cons, Circuit.eval_nil, Instr.eval, Sym.mat, embed_refl, one_mul]; rfl

/-- The Hadamard gate on the ancilla of Theorem 1′, wire `0`. -/
def hInstr (m s : ℕ) : Instr (Sym m s) (1 + (1 + m + s)) :=
  ⟨Sym.gate Gate.H, Fin.castAddEmb (1 + m + s)⟩

/-- `H`, the substituted Figure 1d program, `H`, on `1 + ((1 + m) + s)` qubits. -/
def core (θ φ : ℝ) {n : ℕ} (Φ : Fin n → ℝ) : Circuit (Sym m s) (1 + (1 + m + s)) :=
  hInstr m s :: (subst (fsub θ φ) (QSVT.prog (s := 1 + m + s) Φ) ++ [hInstr m s])

/-- **The circuit of Theorem 3** on `1 + (1 + m) + s` qubits. -/
def filterCirc (θ φ : ℝ) {n : ℕ} (Φ : Fin n → ℝ) : Circuit (Sym m s) (1 + (1 + m) + s) :=
  Circuit.mapWires (assocEmb 1 (1 + m) s) (core θ φ Φ)

theorem signPhases_zero {n : ℕ} (Φ : Fin n → ℝ) : QSVT.signPhases 0 Φ = Φ := by
  funext j
  simp [QSVT.signPhases]

theorem signPhases_one {n : ℕ} (Φ : Fin n → ℝ) : QSVT.signPhases 1 Φ = fun j => -Φ j := by
  funext j
  simp [QSVT.signPhases]

/-- **The block of the circuit** is `avgBlock`: `½(⟨0|U_Φ|0⟩ + ⟨0|U_{−Φ}|0⟩)` for `V`. -/
theorem block_filterCirc {U : Op (m + s)} (hU : U ∈ unitaryGroup (Qubits (m + s)) ℂ) (θ φ : ℝ) {n : ℕ}
    (Φ : Fin n → ℝ) :
    block (Circuit.eval (Sym.mat U) (filterCirc θ φ Φ)) = avgBlock (act (encV U θ φ)) Φ := by
  have hV : encV U θ φ ∈ unitaryGroup (Qubits (1 + m + s)) ℂ :=
    embed_mem_unitaryGroup _ (Circuit.eval_mem_unitaryGroup _ (sym_unitary hU) _)
  obtain ⟨-, -, h19⟩ := QSVT.lemma19 (1 + m + s) (encV U θ φ) (zeroProj (1 + m) s) (zeroProj (1 + m) s) hV
    QEVT.isProjOp_zeroProj QEVT.isProjOp_zeroProj
  have hact := (h19 n Φ).1
  have h2 := inv_sqrt_two_mul_self
  ext y y'
  rw [filterCirc, AE.eval_mapWires, block_embed_assoc, zero_qubits_one, core, Circuit.eval_cons,
    Circuit.eval_append, eval_subst, eval_fsub]
  simp only [Circuit.eval_cons, Circuit.eval_nil, one_mul, Instr.eval, hInstr, Sym.mat, act_mul_apply]
  rw [act_first, ← QSVT.ketPlus, QEVT.ketPlus_eq, tensor_add_left, tensor_smul_left, tensor_smul_left,
    map_add, map_smul, map_smul, hact 0, hact 1, map_add, map_smul, map_smul, act_first, act_first,
    inner_add_right, inner_smul_right, inner_smul_right, QUBITIZATION.inner_tensor,
    QUBITIZATION.inner_tensor, QEVT.inner_H_ket, QEVT.inner_H_ket, signPhases_zero, signPhases_one]
  simp only [avgBlock, Matrix.smul_apply, Matrix.add_apply, compress, Matrix.of_apply, smul_eq_mul,
    QEVT.Qp]
  linear_combination
    (⟪(ketZ y : State (1 + m + s)), QSVT.Uphi (act (encV U θ φ)) (act (zeroProj (1 + m) s))
        (act (zeroProj (1 + m) s)) Φ (ketZ y')⟫_ℂ +
      ⟪(ketZ y : State (1 + m + s)), QSVT.Uphi (act (encV U θ φ)) (act (zeroProj (1 + m) s))
        (act (zeroProj (1 + m) s)) (fun j => -Φ j) (ketZ y')⟫_ℂ) * h2

/-- The circuit is unitary. -/
theorem filterCirc_mem_unitaryGroup {U : Op (m + s)} (hU : U ∈ unitaryGroup (Qubits (m + s)) ℂ)
    (θ φ : ℝ) {n : ℕ} (Φ : Fin n → ℝ) :
    Circuit.eval (Sym.mat U) (filterCirc θ φ Φ) ∈ unitaryGroup (Qubits (1 + (1 + m) + s)) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (sym_unitary hU) _

/-! ### Counts -/

theorem queries_subst_fsub (θ φ : ℝ) (C : Circuit (QSVT.Sym (1 + m + s)) (1 + (1 + m + s))) :
    queries (subst (fsub θ φ) C) = QSVT.countU C + QSVT.countUdag C := by
  rw [queries, count_subst]
  induction C with
  | nil => rfl
  | cons i C ih =>
    obtain ⟨g, w⟩ := i
    cases g <;>
      simp [List.map_cons, List.sum_cons, QSVT.countU, QSVT.countUdag, Circuit.count,
        fsub, figA1, figA1inv, Circuit.mapWires] at ih ⊢ <;> omega

theorem size_subst_fsub (θ φ : ℝ) (C : Circuit (QSVT.Sym (1 + m + s)) (1 + (1 + m + s))) :
    Circuit.size (subst (fsub θ φ) C) =
      4 * (QSVT.countU C + QSVT.countUdag C) + QSVT.countPi C + QSVT.countPit C + QSVT.countRz C := by
  rw [size_subst]
  induction C with
  | nil => rfl
  | cons i C ih =>
    obtain ⟨g, w⟩ := i
    cases g <;>
      simp [List.map_cons, List.sum_cons, QSVT.countU, QSVT.countUdag, QSVT.countPi,
        QSVT.countPit, QSVT.countRz, Circuit.count, Circuit.size, fsub, figA1, figA1inv,
        Circuit.mapWires] at ih ⊢ <;> omega

theorem prog_counts {n : ℕ} (Φ : Fin n → ℝ) :
    QSVT.countU (QSVT.prog (s := 1 + m + s) Φ) + QSVT.countUdag (QSVT.prog (s := 1 + m + s) Φ) = n ∧
      QSVT.countPi (QSVT.prog (s := 1 + m + s) Φ) + QSVT.countPit (QSVT.prog (s := 1 + m + s) Φ) +
        QSVT.countRz (QSVT.prog (s := 1 + m + s) Φ) = 3 * n := by
  have hc := QSVT.counts_progL (s := 1 + m + s) (List.ofFn Φ)
  simp only [List.length_ofFn] at hc
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hc
  rw [QSVT.prog_eq_progL, h1, h2, h3, h4, h5]
  omega

theorem queries_append {n : ℕ} (C₁ C₂ : Circuit (Sym m s) n) :
    queries (C₁ ++ C₂) = queries C₁ + queries C₂ := by
  simp only [queries, Circuit.count, List.countP_append]

theorem core_eq (θ φ : ℝ) {n : ℕ} (Φ : Fin n → ℝ) :
    core (m := m) (s := s) θ φ Φ =
      [hInstr m s] ++ (subst (fsub θ φ) (QSVT.prog (s := 1 + m + s) Φ) ++ [hInstr m s]) := rfl

theorem queries_core (θ φ : ℝ) {n : ℕ} (Φ : Fin n → ℝ) :
    queries (core (m := m) (s := s) θ φ Φ) = n := by
  have hp := (prog_counts (m := m) (s := s) Φ).1
  have h0 : queries [hInstr m s] = 0 := by simp [queries, Circuit.count, hInstr]
  rw [core_eq, queries_append, queries_append, queries_subst_fsub, hp, h0]
  omega

theorem size_core (θ φ : ℝ) {n : ℕ} (Φ : Fin n → ℝ) :
    Circuit.size (core (m := m) (s := s) θ φ Φ) = 7 * n + 2 := by
  have hp := prog_counts (m := m) (s := s) Φ
  have hs := size_subst_fsub (m := m) (s := s) θ φ (QSVT.prog Φ)
  simp only [core_eq, Circuit.size, List.length_append, List.length_cons, List.length_nil] at hs ⊢
  omega

/-- **The counts of Theorem 3's circuit**: `n` queries and `7n + 2` instructions for `n` phases. -/
theorem queries_filterCirc (θ φ : ℝ) {n : ℕ} (Φ : Fin n → ℝ) :
    queries (filterCirc (m := m) (s := s) θ φ Φ) = n := by
  rw [filterCirc, queries, AE.count_mapWires, ← queries, queries_core]

theorem size_filterCirc (θ φ : ℝ) {n : ℕ} (Φ : Fin n → ℝ) :
    Circuit.size (filterCirc (m := m) (s := s) θ φ Φ) = 7 * n + 2 := by
  rw [filterCirc, Circuit.size, Circuit.mapWires, List.length_map, ← Circuit.size, size_core]

end

end QCertBench.EIGFILTER
