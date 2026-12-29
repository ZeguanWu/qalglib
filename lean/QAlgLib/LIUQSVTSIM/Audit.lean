import QAlgLib.LIUQSVTSIM.Main

/-!
# LIUQSVTSIM: axiom audit

Each line must report only `propext`, `Classical.choice`, `Quot.sound`.
-/

-- The statement
#print axioms QAlgLib.LIUQSVTSIM.statement
#print axioms QAlgLib.LIUQSVTSIM.lemma3

-- GSLW Lemma 23, Theorem 28, and the three-step case used in Theorem 58
#print axioms QAlgLib.LIUQSVTSIM.lemma23_of_achieves
#print axioms QAlgLib.LIUQSVTSIM.theorem28
#print axioms QAlgLib.LIUQSVTSIM.amplify_three

-- From block-encoding error to full-output error (Liu26 p. 4)
#print axioms QAlgLib.LIUQSVTSIM.norm_output_le

-- GSLW Lemmas 57 and 59: the polynomials and the number of steps
#print axioms QAlgLib.LIUQSVTSIM.exists_polys
#print axioms QAlgLib.LIUQSVTSIM.queries_le

-- The circuit, its operator and its counts
#print axioms QAlgLib.LIUQSVTSIM.exists_base
#print axioms QAlgLib.LIUQSVTSIM.norm_amp_output_le
#print axioms QAlgLib.LIUQSVTSIM.cleanImpl_ampC
#print axioms QAlgLib.LIUQSVTSIM.counts_ampC
#print axioms QAlgLib.LIUQSVTSIM.exists_circuit

-- Imperfect queries
#print axioms QAlgLib.LIUQSVTSIM.exists_word
#print axioms QAlgLib.LIUQSVTSIM.implements_of_carriesOut

-- Sanity checks of the statement
#print axioms QAlgLib.LIUQSVTSIM.hyps
#print axioms QAlgLib.LIUQSVTSIM.swap_hyps
#print axioms QAlgLib.LIUQSVTSIM.doing_nothing_fails
#print axioms QAlgLib.LIUQSVTSIM.carriesOut_exact
