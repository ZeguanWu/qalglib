import QCertBench.CIRCTOPATTERN.Rewrite
import QCertBench.CIRCTOPATTERN.Flow

/-!
# CIRCTOPATTERN: the main theorem

BK09 Definitions 7.1–7.2, Proposition 7.3 and Proposition 7.4's qubit and measurement counts, with
the flow theorem (`QCertBench.CIRCTOPATTERN.Statement`).
-/

namespace QCertBench.CIRCTOPATTERN

open QCertBench.CIRCUIT QCertBench.JUNIV

/-- **`G_C` has `n + G₂` vertices and `n` outputs.** -/
theorem graphShape : GraphShape := fun n C =>
  ⟨by rw [gcVerts, next_run],
    by rw [gcOut, Finset.card_image_of_injective _ (inv_run C).cur_inj, Finset.card_univ,
      Fintype.card_fin]⟩

/-- **Item CIRCTOPATTERN.** -/
theorem statement : Statement :=
  ⟨graphShape, translation, wireFlow, flowDeterminism⟩

end QCertBench.CIRCTOPATTERN
