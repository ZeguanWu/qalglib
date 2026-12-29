import QAlgLib.RECURSIVECSD.Statement

/-!
# RECURSIVECSD: sanity checks for the statement

AGENTS.md §3 step 2.3 and §4 ("Well-formedness"). The claims' only hypotheses are that `U` is
unitary (Theorem 3.5, Eqs. (3)–(4)) or that `W` is a multi-controlled `k`-qubit unitary on the last
`k` qubits (the converse), with `n ≥ 2` or `c, k ≥ 1`. The checks below show:

* `hyps_theorem35`, `hyps_grouping`, `hyps_converse`: the hypotheses hold together for every
  parameter in range (`U = 1`, `W = 1`), so no claim is vacuous;
* `tpos_three`, `tpos_four_one`, `tpos_five_one`, `tpos_four_fourteen`, `tpos_five_thirty`:
  `tpos` reproduces the examples printed after Definition 3.3 (`t₃(1..7) = 3, 2, 3, 1, 3, 2, 3`;
  `t_n(1) = n` at `n = 3, 4, 5`; `t_n(2ⁿ − 2) = n − 1` at `n = 3, 4, 5`; `tpos_five_one` added
  2026-12-08);
* `ucOp_apply`: the entries of `ucOp V` are those of `∑_x |x⟩⟨x| ⊗ V_x`;
  `mcOne_apply_of_agree`, `mcOne_apply_of_not_agree`: unfolding lemmas for `mcOne`'s entries;
* `mcOne_last`: for the target the last wire, `mcOne` is the unpermuted sum `ucOp` with `k = 1`
  (Definition 3.1's "up to a permutation of qubits" is the identity there);
* `mcOne_eq_sum_embed` (added 2026-12-08): for every target wire `t`, `mcOne t V` is
  `∑_c |c⟩⟨c| ⊗ [V_c]_t` with item `CIRCUIT`'s gate placement `embed` (Tan's notation of p. 7),
  so `mcOne` is Definition 3.1 at `k = 1` with the permutation that moves the target last;
* `isMCSingle_one`: the identity is a multi-controlled single-qubit unitary on every qubit, so
  the predicate can hold; `not_isMCSingle_xx`: `X ⊗ X` on two qubits is not one on any qubit, so
  the predicate is a real restriction and the conclusions are not trivial.
-/

namespace QAlgLib.RECURSIVECSD

open Matrix QAlgLib.CIRCUIT
open scoped Kronecker

/-! ## The hypotheses can hold -/

/-- The hypotheses of `TanTheorem35` hold together for every `n ≥ 2`. -/
theorem hyps_theorem35 (n : ℕ) (_hn : 2 ≤ n) : ∃ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ :=
  ⟨1, one_mem _⟩

/-- The hypotheses of `Grouping` hold together for every `c, k ≥ 1`. -/
theorem hyps_grouping (c k : ℕ) (_hc : 1 ≤ c) (_hk : 1 ≤ k) :
    ∃ U : Op (c + k), U ∈ unitaryGroup (Qubits (c + k)) ℂ :=
  ⟨1, one_mem _⟩

/-! ## The entries of `ucOp` and `mcOne` -/

/-- The entries of `∑_x |x⟩⟨x| ⊗ V_x`: `V_p (a, b)` between `|p⟩|a⟩` and `|q⟩|b⟩` if `p = q`, and
`0` otherwise. -/
theorem ucOp_apply {c k : ℕ} (V : Qubits c → Op k) (p q : Qubits c) (a b : Qubits k) :
    ucOp V (Fin.appendEquiv c k (p, a)) (Fin.appendEquiv c k (q, b)) =
      if p = q then V p a b else 0 := by
  simp only [ucOp, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
    kroneckerMap_apply, proj, single_apply]
  rw [Finset.sum_eq_single p]
  · by_cases h : p = q <;> simp [h]
  · intro x _ hx
    simp [hx]
  · simp

/-- The hypotheses of `Converse` hold together for every `c, k ≥ 1`: the identity is
`∑_x |x⟩⟨x| ⊗ I`. -/
theorem hyps_converse (c k : ℕ) (_hc : 1 ≤ c) (_hk : 1 ≤ k) : IsMCLast c k 1 := by
  refine ⟨fun _ => 1, fun _ => one_mem _, ?_⟩
  ext x y
  obtain ⟨⟨p, a⟩, rfl⟩ := (Fin.appendEquiv c k).surjective x
  obtain ⟨⟨q, b⟩, rfl⟩ := (Fin.appendEquiv c k).surjective y
  simp only [ucOp_apply, one_apply, (Fin.appendEquiv c k).injective.eq_iff, Prod.mk.injEq]
  by_cases h : p = q <;> simp [h]

theorem mcOne_apply_of_agree {n : ℕ} (t : Fin n)
    (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) {x y : Qubits n}
    (h : ∀ j, j ≠ t → x j = y j) : mcOne t V x y = V (fun j => x j.1) (x t) (y t) := by
  simp only [mcOne, of_apply, ite_eq_left h]

theorem mcOne_apply_of_not_agree {n : ℕ} (t : Fin n)
    (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) {x y : Qubits n}
    (h : ¬ ∀ j, j ≠ t → x j = y j) : mcOne t V x y = 0 := by
  simp only [mcOne, of_apply, ite_eq_right h]

/-- **Definition 3.1 with the target last.** For the target the last wire, `mcOne` is the
unpermuted `∑_{x ∈ {0,1}^c} |x⟩⟨x| ⊗ V_x` on `c + 1` wires (`op1` reads a `2 × 2` matrix as a
one-qubit operator). -/
theorem mcOne_last (c : ℕ)
    (V : ({j : Fin (c + 1) // j ≠ Fin.last c} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    mcOne (Fin.last c) V =
      ucOp (c := c) (k := 1) fun x => op1 (V fun j => x (j.1.castPred j.2)) := by
  ext x y
  obtain ⟨⟨p, a⟩, rfl⟩ := (Fin.appendEquiv c 1).surjective x
  obtain ⟨⟨q, b⟩, rfl⟩ := (Fin.appendEquiv c 1).surjective y
  rw [ucOp_apply]
  have hl : Fin.last c = Fin.natAdd c (0 : Fin 1) := Fin.ext (by simp)
  have hlast : ∀ (u : Qubits c) (v : Qubits 1), Fin.appendEquiv c 1 (u, v) (Fin.last c) = v 0 := by
    intro u v; rw [hl, Fin.appendEquiv_apply, Fin.append_right]
  have hcast : ∀ (u : Qubits c) (v : Qubits 1) (j : Fin (c + 1)) (hj : j ≠ Fin.last c),
      Fin.appendEquiv c 1 (u, v) j = u (j.castPred hj) := by
    intro u v j hj
    rw [Fin.appendEquiv_apply]
    have : j = Fin.castAdd 1 (j.castPred hj) := Fin.ext (by simp)
    conv_lhs => rw [this]
    rw [Fin.append_left]
  have hv : ∀ v : Qubits 1, v = fun _ => v 0 := fun v => funext fun i => by
    rw [Subsingleton.elim i 0]
  by_cases h : p = q
  · subst h
    rw [ite_eq_left rfl, mcOne_apply_of_agree]
    · simp only [op1, of_apply, hlast]
      congr 1
      funext j
      exact hcast p a j.1 j.2
    · intro j hj
      rw [hcast p a j hj, hcast p b j hj]
  · rw [ite_eq_right h, mcOne_apply_of_not_agree]
    intro hagree
    apply h
    funext i
    have := hagree (Fin.castSucc i) (Fin.castSucc_ne_last i)
    rwa [hcast p a _ (Fin.castSucc_ne_last i), hcast q b _ (Fin.castSucc_ne_last i),
      Fin.castPred_castSucc] at this

/-! ## Definition 3.1 at `k = 1` for every target wire (added 2026-12-08)

Tan's notation (p. 7): `U_i = ∑_{x ∈ {0,1}^{n−1}} |x⟩⟨x| ⊗ [V_{i,x}]_{t(i)}`, where `[A]_{t(i)}`
"indicates that `A` actually acts on the qubit indexed by `t(i)` and the control qubits are
indexed by `[n] \ {t(i)}`". With item `CIRCUIT`'s gate placement `embed`, `mcOne t V` is exactly
this sum, for every wire `t` (`mcOne_eq_sum_embed`), not only for the last one (`mcOne_last`).
The identity was found and first proved by the semantics checker of the internal pre-review of
2026-12-08. -/

/-- Wire `t` as a one-wire placement for `embed`. -/
def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

/-- `|c⟩⟨c|` on the wires other than `t` (the identity on wire `t`): the projector onto "the
wires other than `t` hold `c`". -/
def ctlProj {n : ℕ} (t : Fin n) (c : {j : Fin n // j ≠ t} → Fin 2) : Op n :=
  Matrix.diagonal fun x => if (fun j : {j : Fin n // j ≠ t} => x j.1) = c then (1 : ℂ) else 0

/-- **`mcOne t V = ∑_c |c⟩⟨c| ⊗ [V_c]_t`** for every wire `t`. -/
theorem mcOne_eq_sum_embed {n : ℕ} (t : Fin n)
    (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    mcOne t V = ∑ c, ctlProj t c * embed (wire1 t) (op1 (V c)) := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  simp only [ctlProj, diagonal_mul]
  have hemb : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, embed (wire1 t) (op1 A) x y =
      if ∀ j, j ≠ t → x j = y j then A (x t) (y t) else 0 := by
    intro A
    simp only [embed, of_apply, op1, Function.comp_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (fun j hj => h1 j (fun i e => hj (e.symm.trans (wire1_apply t i)))) h2
    · exact absurd (fun j hj => h2 j (fun e => hj 0 ((wire1_apply t 0).trans e.symm))) h1
    · rfl
  simp only [hemb]
  rw [Finset.sum_eq_single (fun j : {j : Fin n // j ≠ t} => x j.1)]
  · simp only [ite_true, one_mul]
    rfl
  · intro c _ hc
    rw [ite_eq_right (Ne.symm hc), zero_mul]
  · simp

/-! ## The examples of Definition 3.3 -/

theorem tpos_three : (List.range' 1 7).map (tpos 3) = [3, 2, 3, 1, 3, 2, 3] := by
  decide

theorem tpos_four_one : tpos 4 1 = 4 := by decide

/-- Added 2026-12-08: the example `t_n(1) = n` at `n = 5` as well. -/
theorem tpos_five_one : tpos 5 1 = 5 := by decide

theorem tpos_four_fourteen : tpos 4 (2 ^ 4 - 2) = 4 - 1 := by decide

theorem tpos_five_thirty : tpos 5 (2 ^ 5 - 2) = 5 - 1 := by decide

/-! ## The predicate `IsMCSingle` holds sometimes, not always -/

/-- The identity is an `(n − 1)`-fold controlled single-qubit unitary on every qubit `q ∈ [n]`. -/
theorem isMCSingle_one (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) : IsMCSingle q (1 : Op n) := by
  refine ⟨⟨q - 1, by omega⟩, by simp; omega, fun _ => 1, fun _ => one_mem _, ?_⟩
  ext x y
  by_cases h : ∀ j, j ≠ (⟨q - 1, by omega⟩ : Fin n) → x j = y j
  · rw [mcOne_apply_of_agree _ _ h, one_apply, one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : x ⟨q - 1, by omega⟩ ≠ y ⟨q - 1, by omega⟩ := by
        intro he; apply hxy; funext j
        by_cases hj : j = ⟨q - 1, by omega⟩
        · subst hj; exact he
        · exact h j hj
      simp [hxy, this]
  · rw [mcOne_apply_of_not_agree _ _ h, one_apply]
    have : x ≠ y := fun hxy => h fun j _ => by rw [hxy]
    simp [this]

/-- `X ⊗ X` on two qubits: entry `1` between bit strings that differ on both wires. -/
def xx : Op 2 := Matrix.of fun x y => if x 0 ≠ y 0 ∧ x 1 ≠ y 1 then 1 else 0

/-- `X ⊗ X` is not a multi-controlled single-qubit operator on any qubit. -/
theorem not_isMCSingle_xx (q : ℕ) : ¬ IsMCSingle q xx := by
  rintro ⟨t, -, V, -, hV⟩
  have h := congrFun (congrFun hV ![0, 0]) ![1, 1]
  have hne : ¬ ∀ j, j ≠ t → (![0, 0] : Qubits 2) j = ![1, 1] j := by
    intro hall
    fin_cases t
    · exact absurd (hall 1 (by decide)) (by decide)
    · exact absurd (hall 0 (by decide)) (by decide)
  rw [mcOne_apply_of_not_agree _ _ hne] at h
  simp [xx] at h

end QAlgLib.RECURSIVECSD
