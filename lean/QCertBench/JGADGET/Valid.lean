import QCertBench.JGADGET.Branch

/-!
# JGADGET: both patterns are valid

Proof module. Item `PATTERN`'s `Valid` (`OnSpace`, (D0)–(D3), `PrepFresh`) for `𝔍(α)` and `𝓗` on any
two distinct qubits, checked command by command: `𝔍(α)` runs `E_ij`, `M_i^{-α}`, `X_j^{s_i}` with
`j` prepared at the start; `𝓗` runs `N_j`, `E_ij`, `M_i^0`, `X_j^{s_i}`. Only `i` is measured, and
`X_j^{s_i}` comes after its measurement.
-/

namespace QCertBench.JGADGET

open QCertBench.PATTERN

variable {Q : Type*} [DecidableEq Q] {i j : Q} (h : i ≠ j)

lemma jPattern_cmds (α : ℝ) :
    (jPattern i j h α).cmds = [.E i j h, .M i .XY (-α) .zero .zero, .X j (.out i)] :=
  rfl

lemma hPattern_cmds :
    (hPattern i j h).cmds = [.N j, .E i j h, .M i .XY 0 .zero .zero, .X j (.out i)] :=
  rfl

/-- **`𝔍(α)` is valid.** -/
theorem jPattern_valid (α : ℝ) : (jPattern i j h α).Valid := by
  have hc := jPattern_cmds h α
  have hm : measuredIn (jPattern i j h α).cmds = {i} := by
    rw [measuredIn, show List.filterMap Cmd.measOf (jPattern i j h α).cmds = [i] from rfl,
      List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
  have hip := implicitPrep_jPattern h α
  refine ⟨⟨by simp, by simp, fun c hcm => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hc] at hcm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
    rcases hcm with rfl | rfl | rfl <;> simp [Cmd.qubits, Finset.subset_iff]
  · intro k hk
    match k, hk with
    | 0, _ => simp [Cmd.dom, Signal.zero]
    | 1, _ => simp [Cmd.dom, Signal.zero]
    | 2, _ => simp [Cmd.dom, Signal.out, Pattern.measuredBefore, measuredIn, Cmd.measOf]
    | n + 3, hk => exact absurd hk (by simp)
  · intro k hk
    match k, hk with
    | 0, _ => simp [Pattern.measuredBefore, measuredIn]
    | 1, _ => simp [Pattern.measuredBefore, measuredIn, Cmd.measOf]
    | 2, _ => simp [Cmd.qubits, Pattern.measuredBefore, measuredIn, Cmd.measOf, h]
    | n + 3, hk => exact absurd hk (by simp)
  · intro k hk _
    match k, hk with
    | 0, _ => simp [Cmd.qubits, Pattern.preparedBefore, hip]
    | 1, _ => simp [Cmd.qubits]
    | 2, _ => simp [Cmd.qubits, Pattern.preparedBefore, hip]
    | n + 3, hk => exact absurd hk (by simp)
  · intro q hq
    rw [hm]
    change q ∈ ({i, j} : Finset Q) at hq
    change q ∈ ({i} : Finset Q) ↔ q ∉ ({j} : Finset Q)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl
    · simp [h]
    · simp [h.symm]
  · intro k hk q hq
    match k, hk with
    | 0, _ => simp [Cmd.prepOf] at hq
    | 1, _ => simp [Cmd.prepOf] at hq
    | 2, _ => simp [Cmd.prepOf] at hq
    | n + 3, hk => exact absurd hk (by simp)

/-- **`𝓗` is valid.** -/
theorem hPattern_valid : (hPattern i j h).Valid := by
  have hc := hPattern_cmds h
  have hm : measuredIn (hPattern i j h).cmds = {i} := by
    rw [measuredIn, show List.filterMap Cmd.measOf (hPattern i j h).cmds = [i] from rfl,
      List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
  have hip := implicitPrep_hPattern h
  refine ⟨⟨by simp, by simp, fun c hcm => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hc] at hcm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
    rcases hcm with rfl | rfl | rfl | rfl <;> simp [Cmd.qubits, Finset.subset_iff]
  · intro k hk
    match k, hk with
    | 0, _ => simp [Cmd.dom]
    | 1, _ => simp [Cmd.dom]
    | 2, _ => simp [Cmd.dom, Signal.zero]
    | 3, _ => simp [Cmd.dom, Signal.out, Pattern.measuredBefore, measuredIn, Cmd.measOf]
    | n + 4, hk => exact absurd hk (by simp)
  · intro k hk
    match k, hk with
    | 0, _ => simp [Pattern.measuredBefore, measuredIn]
    | 1, _ => simp [Pattern.measuredBefore, measuredIn, Cmd.measOf]
    | 2, _ => simp [Pattern.measuredBefore, measuredIn, Cmd.measOf]
    | 3, _ => simp [Cmd.qubits, Pattern.measuredBefore, measuredIn, Cmd.measOf, h]
    | n + 4, hk => exact absurd hk (by simp)
  · intro k hk hn
    match k, hk with
    | 0, _ => simp [Cmd.prepOf] at hn
    | 1, _ => simp [Cmd.qubits, Pattern.preparedBefore, hip, preparedIn, Cmd.prepOf]
    | 2, _ => simp [Cmd.qubits]
    | 3, _ => simp [Cmd.qubits, Pattern.preparedBefore, hip, preparedIn, Cmd.prepOf]
    | n + 4, hk => exact absurd hk (by simp)
  · intro q hq
    rw [hm]
    change q ∈ ({i, j} : Finset Q) at hq
    change q ∈ ({i} : Finset Q) ↔ q ∉ ({j} : Finset Q)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl
    · simp [h]
    · simp [h.symm]
  · intro k hk q hq
    match k, hk with
    | 0, _ =>
      have hq' : some j = some q := hq
      cases Option.some_inj.1 hq'
      show j ∉ ({i} : Finset Q) ∧ j ∉ preparedIn []
      exact ⟨by simpa using h.symm, by simp [preparedIn]⟩
    | 1, _ => simp [Cmd.prepOf] at hq
    | 2, _ => simp [Cmd.prepOf] at hq
    | 3, _ => simp [Cmd.prepOf] at hq
    | n + 4, hk => exact absurd hk (by simp)

end QCertBench.JGADGET
