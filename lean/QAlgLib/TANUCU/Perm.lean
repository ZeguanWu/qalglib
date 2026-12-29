import QAlgLib.TANUCU.Statement
import QAlgLib.TANPROD.Main

/-!
# TANUCU: Lemma 4.1 for targets among the last qubits

Tan25 (arXiv:2509.25702v1) prints Lemma 4.1 for targets among the **first** `k` qubits (item
`TANPROD`'s `TanLemma41`). The proof of Lemma 4.3 (p. 10) applies it on `n + 1` qubits to targets
among the **last** `k + 1`. Renaming the wires takes one to the other and costs no gate, so the bound
is the same (`lemma41_last`; issue USYN-6, `items/TANUCU/ITEM.md`).

* `MC n` is a multi-controlled single-qubit gate as data: a target wire and its blocks. `MC.op` is its
  operator, item `TANPROD`'s `mcOne`. Lists of such gates stand for the products in the paper.
* `MC.map e` is the gate with its wires renamed by the bijection `e` (`MC.embed_op`).
-/

namespace QAlgLib.TANUCU

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **A multi-controlled single-qubit gate** on `n` wires, as data: the target wire `t`, and the block
`V x` for each content `x` of the other wires. -/
structure MC (n : ℕ) where
  /-- The target wire. -/
  t : Fin n
  /-- The blocks. -/
  V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ

namespace MC

variable {n n' : ℕ}

/-- **The operator `∑_x |x⟩⟨x| ⊗ [V_x]_t`** of the gate. -/
def op (g : MC n) : Op n :=
  TANPROD.mcOne g.t g.V

/-- Every block is in `SU(2)`. -/
def IsSU (g : MC n) : Prop :=
  ∀ x, g.V x ∈ specialUnitaryGroup (Fin 2) ℂ

/-- The gate with its wires renamed by `e`. -/
def map (e : Fin n ≃ Fin n') (g : MC n) : MC n' where
  t := e g.t
  V x := g.V fun j => x ⟨e j.1, fun h => j.2 (e.injective h)⟩

/-- **Renaming the wires of the gate renames the wires of its operator.** -/
lemma embed_op (e : Fin n ≃ Fin n') (g : MC n) : embed e.toEmbedding g.op = (g.map e).op := by
  ext x y
  have hA : Agree e.toEmbedding x y := fun j hj => absurd (e.apply_symm_apply j) (hj _)
  have h : (∀ j, j ≠ g.t → (x ∘ e.toEmbedding) j = (y ∘ e.toEmbedding) j) ↔
      ∀ j, j ≠ (g.map e).t → x j = y j := by
    refine ⟨fun h j hj => ?_, fun h j hj => h (e j) fun h' => hj (e.injective h')⟩
    have h1 := h (e.symm j) fun h' => hj (by rw [← e.apply_symm_apply j, h']; rfl)
    simpa using h1
  rw [embed_apply, ite_eq_left hA]
  exact ite_congr (propext h) (fun _ => rfl) fun _ => rfl

end MC

/-- **Tan25 Lemma 4.1 for targets among the last `k` of `c + k` qubits**, `c ≥ 1`, for a list of gates:
some unitary `Ũ` is within `ε` of the product of the list and has an exact Clifford+T implementation
within Lemma 4.1's bound, with Lemma 4.1's constant. -/
theorem lemma41_last (H : TANPROD.TanLemma41) :
    ∃ C : ℝ, ∀ (c k : ℕ) (l : List (MC (c + k))), 1 ≤ c → 1 ≤ k → l ≠ [] →
      (∀ g ∈ l, c ≤ (g.t : ℕ) ∧ g.IsSU) → ∀ ε : ℝ, 0 < ε → ε < l.length →
        ∃ Ut ∈ unitaryGroup (Qubits (c + k)) ℂ, ‖(l.map MC.op).prod - Ut‖ ≤ ε ∧
          ∃ ℓ M : ℕ, HasExactImpl Ut ℓ M ∧
            (ℓ : ℝ) ≤ C * TANPROD.tanBound (c + k) l.length k ε ∧
              (M : ℝ) ≤ C * TANPROD.tanBound (c + k) l.length k ε := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun c k l hc hk hl hg ε hε hεl => ?_⟩
  -- rename the wires: the last `k` become the first `k`
  let e : Fin (c + k) ≃ Fin (k + c) := finAddFlip
  obtain ⟨l', hl'⟩ : ∃ l', l' = l.map (MC.map e) := ⟨_, rfl⟩
  have hlen : l'.length = l.length := by rw [hl', List.length_map]
  have hgood : ∀ g ∈ l', (g.t : ℕ) < k ∧ g.IsSU := by
    intro g' hg'
    rw [hl', List.mem_map] at hg'
    obtain ⟨g, hgl, rfl⟩ := hg'
    refine ⟨?_, fun x => (hg g hgl).2 _⟩
    have ht : e g.t = ⟨(g.t : ℕ) - c, by omega⟩ := finAddFlip_apply_mk_right (hg g hgl).1 g.t.2
    show ((e g.t : Fin (k + c)) : ℕ) < k
    rw [ht]
    show (g.t : ℕ) - c < k
    omega
  have hpos : 1 ≤ l'.length := by
    rw [hlen]
    exact List.length_pos_iff.2 hl
  -- Lemma 4.1
  obtain ⟨Ut, hUt, hn, ℓ, M, hE, hℓ, hM⟩ := hC (k + c) l'.length k hpos hk (by omega)
    (fun i => (l'.get i).t) (fun i => (hgood _ (List.get_mem l' i)).1)
    (fun i => (l'.get i).V) (fun i => (hgood _ (List.get_mem l' i)).2) ε hε (by rwa [hlen])
  rw [hlen, Nat.add_comm k c] at hℓ hM
  -- rename them back
  have hprod : (l.map MC.op).prod = embed e.symm.toEmbedding
      (List.ofFn fun i => TANPROD.mcOne (l'.get i).t (l'.get i).V).prod := by
    have h1 : (List.ofFn fun i => TANPROD.mcOne (l'.get i).t (l'.get i).V) = l'.map MC.op := by
      conv_rhs => rw [← List.ofFn_get l', List.map_ofFn]
      rfl
    have h2 : l'.map MC.op = (l.map MC.op).map (embedHom e.toEmbedding) := by
      rw [hl', List.map_map, List.map_map]
      exact List.map_congr_left fun g _ => (MC.embed_op e g).symm
    have h3 : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl (Fin (c + k)) := by
      ext i
      simp
    rw [h1, h2, ← map_list_prod]
    show _ = embed e.symm.toEmbedding (embed e.toEmbedding _)
    rw [← AE.embed_trans, h3, embed_refl]
  refine ⟨embed e.symm.toEmbedding Ut, embed_mem_unitaryGroup _ hUt, ?_, ℓ, M,
    (relabel_claim.2.2 (k + c) (c + k) M M e.symm.toEmbedding Ut 0 ℓ le_rfl).2 hE, hℓ, hM⟩
  rw [hprod, ← embed_sub]
  exact (norm_embed_le _ _).trans hn

end

end QAlgLib.TANUCU
