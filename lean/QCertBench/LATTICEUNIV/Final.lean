import QCertBench.LATTICEUNIV.Steps

/-!
# LATTICEUNIV: the final state is the target on the output set

When the unmeasured qubits are exactly `e(Fin n)` and the graph restricted to them is `H` through `e`,
`zstate G M = c · pad e |H⟩` (`zstate_pad`): on labels that are `0` on `M`, both sides are `(−1)^{#edges labelled 1, 1}`
times a power of `1/√2`, and the edges with an end in `M` do not count (item PAULIYZ's `pairCount`).
-/

namespace QCertBench.LATTICEUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE
  QCertBench.PAULIYZ

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A tensor product of diagonal one-site matrices is diagonal. -/
lemma siteProd_diagonal (d : V → Fin 2 → ℂ) :
    (siteProd fun b => Matrix.diagonal (d b)) = Matrix.diagonal fun x => ∏ b, d b (x b) := by
  ext x y
  rw [siteProd_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    obtain ⟨b, hb⟩ : ∃ b, x b ≠ y b := Function.ne_iff.1 hxy
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by rw [Matrix.diagonal_apply, ite_eq_right hb])

/-- `P_{z,+}^M` is the diagonal projection on the labels that are `0` on `M`. -/
lemma onSet_P0 (M : Finset V) :
    onSet M P0 = Matrix.diagonal fun x : VQubits V => if ∀ b ∈ M, x b = 0 then 1 else 0 := by
  have h : onSet M P0 = siteProd fun b => Matrix.diagonal fun i : Fin 2 => if b ∈ M ∧ i ≠ 0 then 0 else 1 := by
    rw [onSet]
    refine siteProd_congr fun b => ?_
    by_cases hb : b ∈ M
    · rw [ite_eq_left hb, P0, pauliProj_three]
      congr 1
      funext i
      fin_cases i <;> simp [hb]
    · rw [ite_eq_right hb, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [hb]
  rw [h, siteProd_diagonal]
  congr 1
  funext x
  by_cases hx : ∀ b ∈ M, x b = 0
  · rw [ite_eq_left hx]
    exact Finset.prod_eq_one fun b _ => by
      by_cases hb : b ∈ M
      · simp [hb, hx b hb]
      · simp [hb]
  · rw [ite_eq_right hx]
    obtain ⟨b, hb, hxb⟩ : ∃ b ∈ M, x b ≠ 0 := by
      by_contra hc
      exact hx fun b hb => by_contra fun h => hc ⟨b, hb, h⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb, hxb])

lemma zstate_apply (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) (x : VQubits V) :
    zstate G M x = if ∀ b ∈ M, x b = 0 then graphState G x else 0 := by
  rw [zstate_eq, onSet_P0, VLocal.vact_diagonal_apply]
  split_ifs <;> simp

/-- **The final state**: if the qubits outside `M` are `e(Fin n)` and `G` restricted to them is `H` through `e`, then
`P_{z,+}^M|G⟩` is a multiple of `|H⟩` on `e(Fin n)` with `|0⟩` on `M`. -/
theorem zstate_pad {n N : ℕ} (G : SimpleGraph (Fin N)) (M : Finset (Fin N)) (e : Fin n ↪ Fin N)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hM : ∀ j, j ∈ M ↔ ∀ i, e i ≠ j)
    (hG : ∀ i i', G.Adj (e i) (e i') ↔ H.Adj i i') :
    ∃ c : ℂ, zstate G M = c • pad e (graphState H) := by
  classical
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hnN : n ≤ N := by simpa using Fintype.card_le_of_embedding e
  have hpow : s ^ N = s ^ (N - n) * s ^ n := by rw [← pow_add, Nat.sub_add_cancel hnN]
  refine ⟨s ^ (N - n), ?_⟩
  ext x
  rw [zstate_apply, PiLp.smul_apply, smul_eq_mul, pad_apply]
  have hcond : (∀ b ∈ M, x b = 0) ↔ ∀ j, (∀ i, e i ≠ j) → x j = 0 :=
    ⟨fun h j hj => h j ((hM j).2 hj), fun h b hb => h b ((hM b).1 hb)⟩
  by_cases hx : ∀ b ∈ M, x b = 0
  · rw [ite_eq_left hx, ite_eq_left (hcond.1 hx), graphState_pairCount, graphState_pairCount,
      Fintype.card_fin, Fintype.card_fin]
    have hpc : pairCount G x = pairCount H (x ∘ e) := by
      have hout : ∀ u, u ∉ Set.range e → x u = 0 := fun u hu =>
        hx u ((hM u).2 fun i hi => hu ⟨i, hi⟩)
      unfold pairCount
      symm
      refine Fintype.sum_of_injective e e.injective _ _ (fun u hu => ?_) (fun i => ?_)
      · refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]
        rintro ⟨-, h1, -⟩
        rw [hout u hu] at h1
        exact zero_ne_one h1
      · refine Fintype.sum_of_injective e e.injective _ _ (fun v hv => ?_) (fun i' => ?_)
        · rw [ite_eq_right]
          rintro ⟨-, -, h1⟩
          rw [hout v hv] at h1
          exact zero_ne_one h1
        · simp only [Function.comp_apply, hG]
    rw [hpc, hpow]
    ring
  · rw [ite_eq_right hx, ite_eq_right fun h => hx (hcond.2 h), mul_zero]

end

end QCertBench.LATTICEUNIV
