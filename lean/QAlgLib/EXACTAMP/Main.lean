import QAlgLib.EXACTAMP.LemmaV2
import QAlgLib.EXACTAMP.Rotations

/-!
# EXACTAMP: the main theorem

Lemma A.1 and Lemma V.1 (`Response.lean`), Lemma V.2 (`Amplify.lean`, `Markov.lean`, `LemmaV2.lean`)
and Lemma V.3 under the flagged hypothesis (`Rotations.lean`).
-/

namespace QAlgLib.EXACTAMP

universe u

/-- **The frozen statement of item `EXACTAMP`**: YZZ26 Lemmas A.1, V.1, V.2 and V.3. -/
theorem statement : Statement.{u} := ⟨lemmaA1, lemmaV1, lemmaV2, lemmaV3⟩

end QAlgLib.EXACTAMP
