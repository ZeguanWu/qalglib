import QCertBench.STANDARD.Statement

/-!
# STANDARD: Newman's lemma

DKP07's proof of Theorem 3 (p. 17): "Since the rewriting system is terminating, confluence follows
from local confluence by Newman's lemma, see, for example, [Bar84]"; the uniqueness of the standard
form follows. Mathlib v4.35.0 has `Relation.church_rosser` but not Newman's
lemma, so it is proved here (the usual well-founded induction), with the unique normal form.
-/

namespace QCertBench.STANDARD

open Relation

variable {α : Type*} {r : α → α → Prop}

/-- **Newman's lemma**: a terminating, locally confluent relation is confluent. -/
theorem newman (wf : WellFounded (fun b a => r a b))
    (lc : ∀ a b c, r a b → r a c → ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d) :
    ∀ a b c, ReflTransGen r a b → ReflTransGen r a c →
      ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d := by
  intro a
  refine WellFounded.induction (C := fun a => ∀ b c, ReflTransGen r a b → ReflTransGen r a c →
    ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d) wf a ?_
  intro a ih b c hab hac
  rcases hab.cases_head with rfl | ⟨b₁, hab₁, hb₁b⟩
  · exact ⟨c, hac, .refl⟩
  rcases hac.cases_head with rfl | ⟨c₁, hac₁, hc₁c⟩
  · exact ⟨b, .refl, .head hab₁ hb₁b⟩
  obtain ⟨d, hb₁d, hc₁d⟩ := lc a b₁ c₁ hab₁ hac₁
  obtain ⟨e, hbe, hde⟩ := ih b₁ hab₁ b d hb₁b hb₁d
  obtain ⟨f, hcf, hef⟩ := ih c₁ hac₁ c e hc₁c (hc₁d.trans hde)
  exact ⟨f, hbe.trans hef, hcf⟩

/-- A normal form reaches only itself. -/
lemma eq_of_normal {a b : α} (ha : ∀ c, ¬ r a c) (h : ReflTransGen r a b) : a = b := by
  rcases h.cases_head with rfl | ⟨c, hac, -⟩
  · rfl
  · exact absurd hac (ha c)

/-- **The unique normal form** of a terminating, confluent relation. -/
theorem existsUnique_normal (wf : WellFounded (fun b a => r a b))
    (conf : ∀ a b c, ReflTransGen r a b → ReflTransGen r a c →
      ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d) (a : α) :
    ∃! b, ReflTransGen r a b ∧ ∀ c, ¬ r b c := by
  have ex : ∃ b, ReflTransGen r a b ∧ ∀ c, ¬ r b c := by
    refine WellFounded.induction (C := fun a => ∃ b, ReflTransGen r a b ∧ ∀ c, ¬ r b c) wf a ?_
    intro a ih
    by_cases h : ∃ c, r a c
    · obtain ⟨c, hc⟩ := h
      obtain ⟨b, hcb, hb⟩ := ih c hc
      exact ⟨b, .head hc hcb, hb⟩
    · exact ⟨a, .refl, fun c hc => h ⟨c, hc⟩⟩
  obtain ⟨b, hab, hb⟩ := ex
  refine ⟨b, ⟨hab, hb⟩, fun b' ⟨hab', hb'⟩ => ?_⟩
  obtain ⟨d, hbd, hb'd⟩ := conf a b b' hab hab'
  rw [eq_of_normal hb' hb'd, ← eq_of_normal hb hbd]

end QCertBench.STANDARD
