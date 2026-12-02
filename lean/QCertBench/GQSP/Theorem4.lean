import QCertBench.GQSP.Theorem3
import QCertBench.FEJERRIESZ.Statement

/-!
# GQSP: Theorem 4 and Corollary 5, from item FEJERRIESZ

MW23 (arXiv:2308.01501v2) Theorem 4 as its proof supports it, and Corollary 5. "⟸: This is
trivial" is `bounded_of_onCircle`; "⟹" is item FEJERRIESZ's `Complement` (with `deg Q ≤ deg P`)
and `ComplementExact` (with `deg Q = deg P` when `|P|² < 1` somewhere on `𝕋`), passed here as
arguments (`theorem4_of`, `theorem4Exact_of`, `corollary5_of`) and supplied in `Main` by item
FEJERRIESZ's theorems. Corollary 5: `Q` from `Complement`, then Theorem 3's reverse direction; the
top-left block of a first block column `(A, B)` is `A` (`sig_of_column`).
-/

namespace QCertBench.GQSP

open Matrix Polynomial QCertBench.CIRCUIT
open scoped InnerProductSpace

noncomputable section

/-- Theorem 4, "⟸": `|P|² + |Q|² = 1` on `𝕋` gives `|P|² ≤ 1` there. -/
theorem bounded_of_onCircle {P Q : ℂ[X]} (h : OnCircle P Q) : BoundedOnCircle P := by
  intro z hz
  have := h z hz
  nlinarith [sq_nonneg ‖Q.eval z‖]

/-- **MW23 Theorem 4, as its proof supports it**, from item FEJERRIESZ's `Complement`. -/
theorem theorem4_of (hC : FEJERRIESZ.Complement) : Theorem4 := by
  intro P
  constructor
  · intro hP
    exact hC P hP
  · rintro ⟨Q, -, h⟩
    exact bounded_of_onCircle h

/-- **Theorem 4 with `deg(P) = deg(Q)`, where it holds**, from item FEJERRIESZ's
`ComplementExact`. -/
theorem theorem4Exact_of (hE : FEJERRIESZ.ComplementExact) : Theorem4Exact := by
  intro P hlt
  constructor
  · intro hP
    exact hE P hP hlt
  · rintro ⟨Q, -, h⟩
    exact bounded_of_onCircle h

lemma mv_add {m n : Type*} [Fintype n] (B : Matrix m n ℂ) (x y : EuclideanSpace ℂ n) :
    QUBITIZATION.mv B (x + y) = QUBITIZATION.mv B x + QUBITIZATION.mv B y := by
  ext i
  simp only [QUBITIZATION.mv_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- The top-left block of an operator with first block column `(A, B)` is `A`. -/
lemma sig_of_column {k : ℕ} {M : Op (1 + k)} {A B : Op k} (h : FirstColumn M A B) :
    QUBITIZATION.sig (ket ![0]) M = A := by
  apply QSP.act_injective
  intro v
  rw [QUBITIZATION.act_sig, h v, mv_add, QUBITIZATION.mv_ancIn_conjTranspose_tensor,
    QUBITIZATION.mv_ancIn_conjTranspose_tensor, QSP.inner_ket_left, QSP.inner_ket_left, ket_apply,
    ket_apply, if_pos rfl, if_neg qubit_ne, one_smul, zero_smul, add_zero]

/-- **MW23 Corollary 5**, from item FEJERRIESZ's `Complement` and Theorem 3. -/
theorem corollary5_of (hC : FEJERRIESZ.Complement) : Corollary5 := by
  intro d P hd hP
  obtain ⟨Q, hQ, h⟩ := hC P hP
  obtain ⟨θ, φ, lam, hcol⟩ := (theorem3 d P Q).mpr ⟨hd.le, hQ.trans hd.le, h⟩
  exact ⟨θ, φ, lam, fun k U hU => sig_of_column (hcol k U hU)⟩

end

end QCertBench.GQSP
