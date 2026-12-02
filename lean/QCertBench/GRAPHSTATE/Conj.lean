import QCertBench.GRAPHSTATE.Gate

/-!
# GRAPHSTATE: HDERVB06 Eqs. (25)–(26)

The claim `EdgeConjugation`, the step of HDERVB06's proof of Proposition 2: for `a ≠ b`,
`U_ab K_a U_ab† = σ_z^b K_a`, `U_ab K_b U_ab† = σ_z^a K_b`, `U_ab K_c U_ab† = K_c` for the other `c`,
so conjugation by `U_ab` turns the `K_c` of `G` into those of `G` with the edge `{a, b}` toggled.

The computation is by entries. `U_ab` is diagonal, so `(U K U†)(x, y) = u(x) K(x, y) u(y)`. An entry
of a Pauli string with `σ_x` at `a` and `1` or `σ_z` at `b` vanishes unless `x_a ≠ y_a` and
`x_b = y_b`, and then `u(x) u(y) = (-1)^{x_b}`: the source's `σ_x P_{z,±} = P_{z,∓} σ_x`.
-/

namespace QCertBench.GRAPHSTATE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG VLocal

noncomputable section

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Conjugating a Pauli string by `U_ab` -/

lemma cz_conj_apply (a b : V) (M : VOp V) (x y : VQubits V) :
    (cz a b * M * (cz a b)ᴴ) x y = czSign a b x * M x y * czSign a b y := by
  rw [cz_conjTranspose, cz_eq_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma sign_flip (p q r : Fin 2) (h : p ≠ q) :
    (if p = 1 ∧ r = 1 then (-1 : ℂ) else 1) * (if q = 1 ∧ r = 1 then -1 else 1) =
      if r = 1 then -1 else 1 := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp_all

/-- The labels of a Pauli string with `1` and `σ_z` exchanged at `b`. -/
def toggleAt (s : V → Fin 4) (b : V) : V → Fin 4 :=
  Function.update s b (if s b = 3 then 0 else 3)

lemma toggleAt_ne (s : V → Fin 4) {b c : V} (h : c ≠ b) : toggleAt s b c = s c :=
  Function.update_of_ne h _ _

lemma toggleAt_at {s : V → Fin 4} {b : V} (hb : s b = 0 ∨ s b = 3) :
    (s b = 0 ∧ toggleAt s b b = 3) ∨ (s b = 3 ∧ toggleAt s b b = 0) := by
  rcases hb with h | h <;> simp [toggleAt, h]

/-- Exchanging `1` and `σ_z` at `b` is multiplying by `σ_z^b`. -/
lemma vPauli_toggleAt {s : V → Fin 4} {b : V} (hb : s b = 0 ∨ s b = 3) :
    vPauli (toggleAt s b) = onSite b pauliZMat * vPauli s :=
  vPauli_toggle (fun _ hc => toggleAt_ne s hc) (toggleAt_at hb)

/-- **HDERVB06 Eq. (25)** for a Pauli string: `σ_x` at `a` and `1` or `σ_z` at `b ≠ a`; conjugation by
`U_ab` exchanges `1` and `σ_z` at `b`. -/
theorem cz_conj_toggleAt {a b : V} (_hab : a ≠ b) {s : V → Fin 4} (ha : s a = 1)
    (hsb : s b = 0 ∨ s b = 3) :
    cz a b * vPauli s * (cz a b)ᴴ = vPauli (toggleAt s b) := by
  ext x y
  rw [cz_conj_apply, vPauli_toggle_apply (fun _ hc => toggleAt_ne s hc) (toggleAt_at hsb)]
  by_cases hK : vPauli s x y = 0
  · rw [hK]
    ring
  · have hxb := eq_of_vPauli_ne_zero hK hsb
    have hxa := ne_of_vPauli_ne_zero hK ha
    have hsign : czSign a b x * czSign a b y = if x b = 1 then -1 else 1 := by
      unfold czSign
      rw [← hxb]
      exact sign_flip _ _ _ hxa
    calc czSign a b x * vPauli s x y * czSign a b y
        = (czSign a b x * czSign a b y) * vPauli s x y := by ring
      _ = _ := by rw [hsign]

/-- `U_ab` commutes with a Pauli string that has `1` or `σ_z` at both `a` and `b`. -/
theorem cz_conj_fix {a b : V} {s : V → Fin 4} (hsa : s a = 0 ∨ s a = 3)
    (hsb : s b = 0 ∨ s b = 3) :
    cz a b * vPauli s * (cz a b)ᴴ = vPauli s := by
  ext x y
  rw [cz_conj_apply]
  by_cases hK : vPauli s x y = 0
  · rw [hK]
    ring
  · have hxa := eq_of_vPauli_ne_zero hK hsa
    have hxb := eq_of_vPauli_ne_zero hK hsb
    have hxy : czSign a b x = czSign a b y := by
      unfold czSign
      rw [hxa, hxb]
    have h2 := czSign_mul_self a b y
    calc czSign a b x * vPauli s x y * czSign a b y
        = vPauli s x y * (czSign a b y * czSign a b y) := by rw [hxy]; ring
      _ = _ := by rw [h2, mul_one]

/-! ## The labels of `K_c` -/

section Labels

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma corrLabel_self (a : V) : corrLabel G a a = 1 := by
  simp [corrLabel]

lemma corrLabel_of_ne {a c : V} (h : c ≠ a) : corrLabel G a c = 0 ∨ corrLabel G a c = 3 := by
  unfold corrLabel
  rw [ite_eq_right h]
  split_ifs <;> simp

lemma corrLabel_of_ne' {a c : V} (h : c ≠ a) :
    corrLabel G a c = if G.Adj a c then 3 else 0 := by
  simp [corrLabel, h]

end Labels

/-- Adjacency in `G` with the edge `{a, b}` toggled. -/
lemma toggle_adj {G G' : SimpleGraph V} {a b : V}
    (h : G'.edgeSet = symmDiff G.edgeSet {s(a, b)}) (c d : V) :
    G'.Adj c d ↔ (G.Adj c d ∧ s(c, d) ≠ s(a, b) ∨ s(c, d) = s(a, b) ∧ ¬ G.Adj c d) := by
  rw [← SimpleGraph.mem_edgeSet, h, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
    Set.mem_singleton_iff]

section Toggle

variable {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {a b : V}

/-- In the toggled graph, `K_a` has `1` and `σ_z` exchanged at `b`. -/
lemma corrLabel_toggle_left (hab : a ≠ b) (h : G'.edgeSet = symmDiff G.edgeSet {s(a, b)}) :
    corrLabel G' a = toggleAt (corrLabel G a) b := by
  funext d
  by_cases hdb : d = b
  · subst hdb
    have hadj : G'.Adj a d ↔ ¬ G.Adj a d := by
      rw [toggle_adj h]
      simp
    rw [toggleAt, Function.update_self, corrLabel_of_ne' G' (Ne.symm hab),
      corrLabel_of_ne' G (Ne.symm hab)]
    by_cases hG : G.Adj a d
    · simp [hG, hadj]
    · simp [hG, hadj.2 hG]
  · rw [toggleAt_ne _ hdb]
    by_cases hda : d = a
    · subst hda
      rw [corrLabel_self, corrLabel_self]
    · rw [corrLabel_of_ne' G' hda, corrLabel_of_ne' G hda]
      have hne : s(a, d) ≠ s(a, b) := by
        rw [Ne, Sym2.eq_iff]
        rintro (⟨-, h1⟩ | ⟨h1, -⟩)
        · exact hdb h1
        · exact hab h1
      have hadj : G'.Adj a d ↔ G.Adj a d := by
        rw [toggle_adj h]
        constructor
        · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · exact h1
          · exact absurd h1 hne
        · exact fun h1 => Or.inl ⟨h1, hne⟩
      simp only [hadj]

/-- In the toggled graph, the `K_c` with `c ∉ {a, b}` do not change. -/
lemma corrLabel_toggle_other (h : G'.edgeSet = symmDiff G.edgeSet {s(a, b)}) {c : V}
    (hca : c ≠ a) (hcb : c ≠ b) : corrLabel G' c = corrLabel G c := by
  funext d
  by_cases hdc : d = c
  · subst hdc
    rw [corrLabel_self, corrLabel_self]
  · rw [corrLabel_of_ne' G' hdc, corrLabel_of_ne' G hdc]
    have hne : s(c, d) ≠ s(a, b) := by
      rw [Ne, Sym2.eq_iff]
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hca h1
      · exact hcb h1
    have hadj : G'.Adj c d ↔ G.Adj c d := by
      rw [toggle_adj h]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact h1
        · exact absurd h1 hne
      · exact fun h1 => Or.inl ⟨h1, hne⟩
    simp only [hadj]

end Toggle

/-! ## The claim -/

section Claim

variable (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V}

/-- **HDERVB06 Eq. (25)**: `U_ab K_a U_ab† = σ_z^b K_a`. -/
theorem cz_conj_corrOp_left (hab : a ≠ b) :
    cz a b * corrOp G a * (cz a b)ᴴ = onSite b pauliZMat * corrOp G a := by
  have hsb := corrLabel_of_ne G (Ne.symm hab)
  rw [corrOp, cz_conj_toggleAt hab (corrLabel_self G a) hsb, vPauli_toggleAt hsb]

/-- **HDERVB06 Eq. (26)**: `U_ab K_b U_ab† = σ_z^a K_b`. -/
theorem cz_conj_corrOp_right (hab : a ≠ b) :
    cz a b * corrOp G b * (cz a b)ᴴ = onSite a pauliZMat * corrOp G b := by
  rw [cz_comm a b]
  exact cz_conj_corrOp_left G (Ne.symm hab)

/-- "`K_c` commutes with `U_ab`" for `c ∉ {a, b}`. -/
theorem cz_conj_corrOp_other {c : V} (hca : c ≠ a) (hcb : c ≠ b) :
    cz a b * corrOp G c * (cz a b)ᴴ = corrOp G c := by
  rw [corrOp]
  exact cz_conj_fix (corrLabel_of_ne G (Ne.symm hca)) (corrLabel_of_ne G (Ne.symm hcb))

/-- Conjugation by `U_ab` turns the `K_c` of `G` into those of `G` with the edge `{a, b}`
toggled. -/
theorem cz_conj_corrOp_toggle (G' : SimpleGraph V) [DecidableRel G'.Adj] (hab : a ≠ b)
    (h : G'.edgeSet = symmDiff G.edgeSet {s(a, b)}) (c : V) :
    cz a b * corrOp G c * (cz a b)ᴴ = corrOp G' c := by
  by_cases hca : c = a
  · subst hca
    rw [corrOp, corrOp, corrLabel_toggle_left hab h,
      cz_conj_toggleAt hab (corrLabel_self G c) (corrLabel_of_ne G (Ne.symm hab))]
  · by_cases hcb : c = b
    · subst hcb
      have h' : G'.edgeSet = symmDiff G.edgeSet {s(c, a)} := by rw [h, Sym2.eq_swap]
      rw [cz_comm a c, corrOp, corrOp, corrLabel_toggle_left (Ne.symm hab) h',
        cz_conj_toggleAt (Ne.symm hab) (corrLabel_self G c) (corrLabel_of_ne G hab)]
    · rw [cz_conj_corrOp_other G hca hcb, corrOp, corrOp, corrLabel_toggle_other h hca hcb]

end Claim

theorem edgeConjugation : EdgeConjugation.{u} := by
  intro V _ _ G _ a b hab
  exact ⟨cz_conj_corrOp_left G hab, cz_conj_corrOp_right G hab,
    fun c hca hcb => cz_conj_corrOp_other G hca hcb,
    fun G' _ h c => cz_conj_corrOp_toggle G G' hab h c⟩

end

end QCertBench.GRAPHSTATE
