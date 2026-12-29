import QAlgLib.YZZUSYN.Basic
import QAlgLib.YZZUSYN.Wires
import QAlgLib.YZZUSYN.Bridge
import QAlgLib.YZZUSYN.Sequence
import QAlgLib.YZZUSYN.Errors
import QAlgLib.BLOCKDIL.Main
import QAlgLib.EXACTAMP.Main
import QAlgLib.TANPROD.Rot

/-!
# YZZUSYN: the Clifford+T circuit for the block-flattened unitary `V` (p. 8, (99)–(105))

For `n = r + k` with `r, k ≥ 1`, a block-flattened unitary `V` and `0 < ε < 1/2` (`vCircuit`):
1. `c = 1/ρ` (67); Lemma V.2 (item `EXACTAMP`) at `c` gives `Q`, the response `P` and the angles `Φ`, with
   `ρ ≤ Q ≤ πρ/2 + 2` (A3);
2. `δ = ε²/(36Q²)` (100); Lemma IV.2 (item `BLOCKDIL`) gives the Clifford+T circuit `W̃` with `m₁` work qubits and
   `‖J†W̃J − V/ρ‖ ≤ δ` (99);
3. the wires of `W̃` are renamed so that the data come first (`Wires.lean`); then `J` is `|x⟩ ↦ |x⟩|0^a⟩` with
   `a = r + 1 + m₁` (p. 6, "`a := r + 1 + a_work`");
4. Lemma V.2 for `𝒲 = W̃` (as operators, `Bridge.lean`): the sequence (72) with exact signal rotations implements
   `V` with error `ε/2`;
5. Lemma V.3 (item `EXACTAMP`) with `η = ε/2`: the same sequence with Clifford+T programs for the `Q` rotations
   implements the ideal sequence with error `ε/2`, using `m₂ ≤ C a` more ancillas;
6. the two errors add (`implementsWithin_regroup`, item `LIUQSVTSIM`): error `ε`. The calls to `W̃†` are the inverse
   program of `W̃` (item `TANPROD`), with the same T-count, and the whole sequence is one program
   (`Sequence.lean`).
The T-count is `Q · T(W̃)` for the calls plus the rotations' `C · Q(a + log₂(Q/η))` (96); the ancillas are the
`a` signal ancillas and the rotations' `m₂`.
-/

namespace QAlgLib.YZZUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

/-- An inverse program is the adjoint. -/
lemma progOp_inv_eq_star {N : ℕ} {C D : Program N} (h : progOp D * progOp C = 1) :
    progOp D = star (progOp C) := by
  have hu := progOp_mem_unitaryGroup C
  calc progOp D = progOp D * (progOp C * star (progOp C)) := by
        rw [Unitary.mul_star_self_of_mem hu, mul_one]
    _ = star (progOp C) := by rw [← mul_assoc, h, one_mul]

/-- **The circuit for `V`** (p. 8, (99)–(105)), with the two constants of Lemmas IV.2 and V.3 chosen first. -/
theorem vCircuit (hCT : FLAGGED.SingleQubitCliffordTApprox) :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ r k : ℕ, 1 ≤ r → 1 ≤ k → ∀ V : Op (r + k), BLOCKDIL.IsBlockFlat V →
        ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          ∃ (Q : ℕ) (P : Polynomial ℂ) (m₁ m : ℕ) (C : Program ((r + k) + m)),
            EXACTAMP.IsResponse (BLOCKDIL.rho r k)⁻¹ Q P ∧
            (m₁ : ℝ) ≤ C₂ * BLOCKDIL.dilCost (r + k) k (ε ^ 2 / (36 * (Q : ℝ) ^ 2)) ∧
            ImplementsWithin (progOp C) V ε ∧
            (tCount C : ℝ) ≤ Q * (C₂ * BLOCKDIL.dilCost (r + k) k (ε ^ 2 / (36 * (Q : ℝ) ^ 2))) +
              C₃ * (Q * (((r + 1 + m₁ : ℕ) : ℝ) + Real.logb 2 (Q / (ε / 2)))) ∧
            (m : ℝ) ≤ (1 + C₃) * ((r + 1 + m₁ : ℕ) : ℝ) := by
  obtain ⟨C₂, hC₂⟩ := BLOCKDIL.lemmaIV2 hCT
  obtain ⟨C₃, hC₃⟩ := EXACTAMP.lemmaV3 hCT
  refine ⟨|C₂|, |C₃|, abs_nonneg _, abs_nonneg _, ?_⟩
  intro r k hr hk V hV ε hε hε2
  -- (67): `c = 1/ρ`, and Lemma V.2 at `c`
  have hρ2 : 2 ≤ BLOCKDIL.rho r k := BLOCKDIL.two_le_rho hr
  have hc0 : 0 < (BLOCKDIL.rho r k)⁻¹ := inv_pos.2 (by linarith)
  have hc1 : (BLOCKDIL.rho r k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨Q, P, Φ, hresp, -, halt, hcalls, hangles, hmain⟩ := EXACTAMP.lemmaV2.{0} _ hc0 hc1
  have hQρ : BLOCKDIL.rho r k ≤ Q := by
    have h := hresp.2.1
    rwa [one_div, inv_inv] at h
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  -- (100): `δ = ε²/(36Q²)`
  obtain ⟨hδ0, hδ1, hδc, hQδ⟩ := delta_facts hε hε2 (by linarith : (1 : ℝ) ≤ BLOCKDIL.rho r k) hQρ
  set δ := ε ^ 2 / (36 * (Q : ℝ) ^ 2) with hδ
  -- (99): Lemma IV.2 with error `δ`
  obtain ⟨m₁, Wt, -, hWtT, hWtm, hWt65⟩ := hC₂ r k hr hk V hV δ hδ0 hδ1
  -- the wires of `W̃` renamed, the data first; `a = r + 1 + m₁`
  set Wt' : Program ((r + k) + ((r + 1) + m₁)) :=
    Circuit.mapWires (sigmaE r k m₁).toEmbedding Wt with hWt'
  have h65 : ‖(J (r + k) ((r + 1) + m₁))ᴴ * progOp Wt' * J (r + k) ((r + 1) + m₁) -
      ((BLOCKDIL.rho r k : ℝ) : ℂ)⁻¹ • V‖ ≤ δ := by
    rw [hWt', progOp_mapWires, conj_relabel]
    exact hWt65
  -- Lemma V.2 for the operators of `W̃`, `J` and `V`: the ideal sequence has error `ε/2`
  have hWu := progOp_mem_unitaryGroup Wt'
  obtain ⟨-, hA2, hA3, -, -⟩ := hmain (EuclideanSpace ℂ (Qubits (r + k)))
    (EuclideanSpace ℂ (Qubits ((r + k) + ((r + 1) + m₁)))) (toC (progOp Wt'))
    (toC (J (r + k) ((r + 1) + m₁))) (toC V) δ (toC_mem_unitary hWu)
    (adjoint_toC_comp_toC (J_conj_mul_J _ _)) (toC_mem_unitary hV.1)
    (by rw [norm_conj_sub_toC, Complex.ofReal_inv]; exact h65) hδc
  rw [ampOp_toC] at hA2 hA3
  have hideal : ImplementsWithin
      (EXACTAMP.seqOp (progOp Wt') (EXACTAMP.signalRot (r + k) ((r + 1) + m₁)) (EXACTAMP.ampWord Φ))
      V (ε / 2) :=
    implementsWithin_of_toC (hA3.trans (amp_err (norm_nonneg _) (hA2.trans hQδ.le) hε hε2))
  -- Lemma V.3 with `η = ε/2`
  obtain ⟨m₂, R, hm₂, hRT, hRimpl⟩ := hC₃ (r + k) ((r + 1) + m₁) Q (EXACTAMP.ampWord Φ) (ε / 2)
    (by omega) (by exact_mod_cast hQ1) halt hangles (by linarith) (by linarith)
  have hreg := LIUQSVTSIM.implementsWithin_regroup (hRimpl (progOp Wt') hWu) hideal
  -- `W̃†` is the inverse program
  obtain ⟨Wi, hWiT, hWiinv⟩ := TANPROD.exists_inverse Wt'
  have hdil := dilCost_nonneg (r + k) k hδ0 (by linarith)
  have hlog : 0 ≤ Real.logb 2 ((Q : ℝ) / (ε / 2)) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
  refine ⟨Q, P, m₁, ((r + 1) + m₁) + m₂,
    Circuit.mapWires (LIUQSVTSIM.assocW (r + k) ((r + 1) + m₁) m₂)
      (seqProg (Nat.le_add_right _ m₂) Wt' Wi R (EXACTAMP.ampWord Φ)), hresp,
    hWtm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hdil), ?_, ?_, ?_⟩
  · rw [progOp_mapWires, progOp_seqProg _ _ _ _ (progOp_inv_eq_star hWiinv)]
    rwa [add_halves] at hreg
  · rw [tCount_mapWires, tCount_seqProg _ _ _ _ hWiT, hcalls, hWt', tCount_mapWires, Nat.cast_add,
      Nat.cast_mul]
    have h1 : (tCount Wt : ℝ) ≤ |C₂| * BLOCKDIL.dilCost (r + k) k δ :=
      hWtT.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hdil)
    have h2 := hRT.trans (mul_le_mul_of_nonneg_right (le_abs_self C₃)
      (mul_nonneg (Nat.cast_nonneg Q) (add_nonneg (Nat.cast_nonneg _) hlog)))
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q)
    linarith
  · rw [Nat.cast_add, add_mul, one_mul]
    have h := mul_le_mul_of_nonneg_right (le_abs_self C₃) (Nat.cast_nonneg ((r + 1) + m₁))
    linarith

end

end QAlgLib.YZZUSYN
