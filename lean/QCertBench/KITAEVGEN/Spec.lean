import QCertBench.KITAEVGEN.Statement
import QCertBench.KITAEVCHAIN.Main

/-!
# KITAEVGEN: patterns known by their qubits, edges, inputs and outputs

Item KITAEVCHAIN's claims `Gluing` and `Transport`, restated for patterns given only by what is known
of them (`OSpec`: the set of qubits, the set of edges, and the values of the inputs and outputs), so
that a pattern built by many gluings can be followed by these four data:
* `glue_spec`: gluing, with the edges' disjointness from the shared qubits being inputs of `B`;
* `map_spec`: a pattern placed along a map injective on its qubits;
* `realizes_of_spec`: a pattern with the same data realizes the same gate;
* `realizes_of_smul`: a nonzero factor of the gate.
-/

namespace QCertBench.KITAEVGEN

open Matrix QCertBench.CIRCUIT QCertBench.KITAEVCHAIN

noncomputable section

universe u v

section

variable {Q : Type u} [DecidableEq Q] {n : ℕ}

/-- **What is known of a pattern**: its qubits `C`, its edges `E`, and its inputs and outputs. -/
def OSpec (P : OPat Q n) (C : Finset Q) (E : Finset (Sym2 Q)) (inp out : Fin n → Q) : Prop :=
  P.C = C ∧ P.E = E ∧ (∀ i, (P.inp i : Q) = inp i) ∧ ∀ i, (P.out i : Q) = out i

/-- Realizing `c • U` with `c ≠ 0` is realizing `U`. -/
lemma realizes_of_smul {P : OPat Q n} {r : Q → EuclideanSpace ℝ (Fin 3)} {s : Q → Fin 2} {U : Op n}
    {c : ℂ} (hc : c ≠ 0) (h : P.Realizes r s (c • U)) : P.Realizes r s U := by
  obtain ⟨μ, hμ, hout⟩ := h
  refine ⟨fun y => c * μ y, fun h0 => hμ (funext fun y => ?_), fun ψ x => ?_⟩
  · have := congrFun h0 y
    simpa [hc] using this
  · rw [hout, act_smul]
    show μ _ * (c • act U ψ) _ = c * μ _ * act U ψ _
    rw [PiLp.smul_apply, smul_eq_mul]
    ring

lemma realizes_congr {P : OPat Q n} {r : Q → EuclideanSpace ℝ (Fin 3)} {s : Q → Fin 2} {U V : Op n}
    (hUV : U = V) (h : P.Realizes r s U) : P.Realizes r s V :=
  hUV ▸ h

/-- **Disjoint edges**: if every qubit `B` shares with `A` is an input of `B`, and `B` has no edge between
two inputs, then the edge sets are disjoint. -/
lemma disjoint_of_inputs {k : ℕ} (A : OPat Q n) (B : OPat Q k)
    (hov : ∀ a ∈ A.C, a ∈ B.C → ∃ i, (B.inp i : Q) = a)
    (hB : ∀ i i', s((B.inp i : Q), (B.inp i' : Q)) ∉ B.E) : Disjoint A.E B.E := by
  rw [Finset.disjoint_left]
  intro e heA heB
  have hA := Finset.mem_sym2_iff.1 (A.edges_sub heA)
  have hB' := Finset.mem_sym2_iff.1 (B.edges_sub heB)
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨i, hi⟩ := hov a (hA a (Sym2.mem_mk_left a b)) (hB' a (Sym2.mem_mk_left a b))
    obtain ⟨i', hi'⟩ := hov b (hA b (Sym2.mem_mk_right a b)) (hB' b (Sym2.mem_mk_right a b))
    exact hB i i' (by rw [hi, hi']; exact heB)

/-- **Gluing, by the data** (item KITAEVCHAIN's `Gluing`): `B` on the wires `σ`, its inputs `A`'s outputs
there, sharing with `A` only its inputs, with no edge between two of its inputs. The glued pattern has
the unions of the qubits and edges, `A`'s inputs, and the outputs `out'` (`B`'s on the wires of `σ`,
`A`'s elsewhere). -/
theorem glue_spec {k : ℕ} {A : OPat Q n} {B : OPat Q k} (σ : Fin k ↪ Fin n)
    {CA CB : Finset Q} {EA EB : Finset (Sym2 Q)} {inA outA : Fin n → Q} {inB outB : Fin k → Q}
    (hA : OSpec A CA EA inA outA) (hB : OSpec B CB EB inB outB)
    (hio : ∀ i, outA (σ i) = inB i) (hov : ∀ a ∈ CA, a ∈ CB → ∃ i, inB i = a)
    (hBE : ∀ i i', s(inB i, inB i') ∉ EB) (out' : Fin n → Q)
    (h1 : ∀ i, out' (σ i) = outB i) (h2 : ∀ j, (¬ ∃ i, σ i = j) → out' j = outA j)
    {r : Q → EuclideanSpace ℝ (Fin 3)} {s : Q → Fin 2} {UA : Op n} {UB : Op k}
    (hrA : A.Realizes r s UA) (hrB : B.Realizes r s UB) :
    ∃ P : OPat Q n, OSpec P (CA ∪ CB) (EA ∪ EB) inA out' ∧ P.Realizes r s (embed σ UB * UA) := by
  obtain ⟨hCA, hEA, hiA, hoA⟩ := hA
  obtain ⟨hCB, hEB, hiB, hoB⟩ := hB
  have hov' : ∀ a ∈ A.C, a ∈ B.C → ∃ i, (A.out (σ i) : Q) = a := by
    intro a ha hb
    obtain ⟨i, hi⟩ := hov a (hCA ▸ ha) (hCB ▸ hb)
    exact ⟨i, by rw [hoA, hio, hi]⟩
  have hdisj : Disjoint A.E B.E := by
    refine disjoint_of_inputs A B (fun a ha hb => ?_) (fun i i' => ?_)
    · obtain ⟨i, hi⟩ := hov a (hCA ▸ ha) (hCB ▸ hb)
      exact ⟨i, by rw [hiB, hi]⟩
    · rw [hiB, hiB, hEB]
      exact hBE i i'
  refine ⟨A.glue B σ hov', ⟨?_, ?_, fun i => ?_, fun j => ?_⟩,
    gluing Q n k A B σ hov' r s UA UB (fun i => by rw [hoA, hiB, hio]) hdisj hrA hrB⟩
  · show A.C ∪ B.C = _
    rw [hCA, hCB]
  · show A.E ∪ B.E = _
    rw [hEA, hEB]
  · exact hiA i
  · by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [glue_out_σ, hoB, h1]
    · rw [glue_out_off _ _ _ _ _ hj, hoA, h2 j hj]

/-- **The same data, the same gate** (item KITAEVCHAIN's `Transport` along the identity). -/
theorem realizes_of_spec {P P' : OPat Q n} {C : Finset Q} {E : Finset (Sym2 Q)} {inp out : Fin n → Q}
    (hP : OSpec P C E inp out) (hP' : OSpec P' C E inp out) {r : Q → EuclideanSpace ℝ (Fin 3)}
    {s : Q → Fin 2} {U : Op n} (h : P.Realizes r s U) : P'.Realizes r s U := by
  obtain ⟨hC, hE, hi, ho⟩ := hP
  obtain ⟨hC', hE', hi', ho'⟩ := hP'
  refine transport Q Q n P P' id r s r s U (Set.injOn_id _) (by rw [Finset.image_id, hC, hC'])
    (fun a _ b _ => by rw [hE, hE']; rfl) (fun i => by rw [hi, hi']; rfl) (fun i => by rw [ho, ho']; rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) h

end

section Map

variable {Q : Type u} [DecidableEq Q] {Q' : Type v} [DecidableEq Q'] {n : ℕ}

/-- **A pattern placed along `f`** (injective on its qubits; item KITAEVCHAIN's `Transport`), by the
data: the images of the qubits, edges, inputs and outputs. -/
theorem map_spec {P : OPat Q n} {C : Finset Q} {E : Finset (Sym2 Q)} {inp out : Fin n → Q}
    (hP : OSpec P C E inp out) (f : Q → Q') (hf : Set.InjOn f C)
    {r : Q → EuclideanSpace ℝ (Fin 3)} {s : Q → Fin 2} {r' : Q' → EuclideanSpace ℝ (Fin 3)}
    {s' : Q' → Fin 2} {U : Op n} (hr : ∀ a ∈ C, r' (f a) = r a) (hs : ∀ a ∈ C, s' (f a) = s a)
    (h : P.Realizes r s U) :
    ∃ P' : OPat Q' n, OSpec P' (C.image f) (E.image (Sym2.map f)) (fun i => f (inp i))
      (fun i => f (out i)) ∧ P'.Realizes r' s' U := by
  obtain ⟨hC, hE, hi, ho⟩ := hP
  subst hC hE
  refine ⟨P.map f hf, ⟨rfl, rfl, fun i => by show f _ = f _; rw [hi], fun i => by show f _ = f _; rw [ho]⟩,
    transport Q Q' n P (P.map f hf) f r s r' s' U hf rfl (fun a ha b hb => ?_) (fun _ => rfl)
      (fun _ => rfl) hr hs h⟩
  constructor
  · intro hab
    obtain ⟨e, he, hfe⟩ := Finset.mem_image.1 hab
    have hin := Finset.mem_sym2_iff.1 (P.edges_sub he)
    induction e using Sym2.ind with
    | h c d =>
      have hc := hin c (Sym2.mem_mk_left c d)
      have hd := hin d (Sym2.mem_mk_right c d)
      rw [Sym2.map_mk, Sym2.eq_iff] at hfe
      rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← hf hc ha h1, ← hf hd hb h2]
      · rw [← hf hc hb h1, ← hf hd ha h2]
        rwa [Sym2.eq_swap]
  · intro hab
    exact Finset.mem_image.2 ⟨s(a, b), hab, rfl⟩

end Map

end

end QCertBench.KITAEVGEN
