import QCertBench.BBQRAM.Route
import QCertBench.QROM.Main

/-!
# BBQRAM: the main theorem

Proves `QCertBench.BBQRAM.Statement`, claim by claim, from the branch runs of
`QCertBench.BBQRAM.Route`: every program's operator is the matrix of its run on basis labels
(`progOp_eq`), so each claim about states follows from the run on one label, by linearity.
-/

namespace QCertBench.BBQRAM

open QCertBench.CIRCUIT (Qubits toNat State act)

theorem encodingU_claim : EncodingU := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, uLocal_involutive f⟩ <;> fin_cases f <;> decide

theorem unitary_claim : Unitary := by
  intro n w f D P
  induction P with
  | nil =>
    rw [progOp]
    exact one_mem _
  | cons s P ih =>
    rw [progOp]
    exact mul_mem ih (permOp_mem_unitary (Step.fn_involutive f D s))

theorem qramMap_claim : QramMap := by
  intro n w f D
  refine ⟨fun a x => ?_, fun ψ => ?_⟩
  · rw [cact_progOp_cket, run_bb]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, cact_progOp_cket, run_bb, zero_add]

theorem steps_claim : Steps := by
  intro n w f D a x
  exact ⟨fun k hk => load_step f D a x k hk, bus_step f D a x, fun k hk => unload_step f D a x k hk,
    absorbed_zero a f, carvedUpTo_zero a, absorbed_self a f⟩

theorem routing_claim : Routing := by
  intro n a m hm
  exact ⟨fun k hk => route_carved a m hm k hk, fun h => route_carved_stop a m h, prefixOf_self a⟩

theorem routedState_claim : RoutedState := by
  intro n w f D x ψ
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, cact_progOp_cket, run_loads f D a x n le_rfl, absorbed_self]

theorem activeSwitches_claim : ActiveSwitches := by
  intro n w f D a x
  exact ⟨active_bb f D a x, card_path a⟩

theorem entangle_claim : Entangle := by
  intro n w f D S φ hφ
  refine ⟨fun m c hc => ?_, ?_⟩
  · rw [progOp_eq, cact_apply] at hc
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    by_cases hcy : c = run f D ((bbProgram n).take m) y
    · have hφy : φ y ≠ 0 := right_ne_zero_of_mul hy
      obtain ⟨ht, hS⟩ := hφ y hφy
      have hy' : y = ⟨y.addr, allWait, y.bus⟩ := Config.ext rfl ht rfl
      have hact : active f D (bbProgram n) y = Finset.univ.image (pathNode y.addr) := by
        have := active_bb f D y.addr y.bus
        rwa [← hy'] at this
      rw [hcy]
      calc nonWait (run f D ((bbProgram n).take m) y).tree
          ⊆ active f D (bbProgram n) y := nonWait_run_take_subset f D _ y m
        _ = Finset.univ.image (pathNode y.addr) := hact
        _ ⊆ S.biUnion fun a => Finset.univ.image (pathNode a) :=
          Finset.subset_biUnion_of_mem (fun a => Finset.univ.image (pathNode a)) hS
    · exfalso
      apply hy
      simp [permOp, hcy]
  · calc (S.biUnion fun a => Finset.univ.image (pathNode a)).card
        ≤ ∑ a ∈ S, (Finset.univ.image (pathNode a)).card := Finset.card_biUnion_le
      _ = S.card * n := by simp [card_path]

theorem conventional_claim : Conventional := by
  intro n w f D
  refine ⟨fun a x => ?_, fun x ψ => ?_, fun a x => active_fan f D a x, card_node n⟩
  · rw [cact_progOp_cket, run_fan]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, cact_progOp_cket, run_fans f D a x n le_rfl, fannedUpTo_self]

/-! ## The query interface -/

section Query

variable {n w : ℕ}

lemma embedWait_apply (φ : State (n + w)) (c : Config n w) :
    embedWait φ c = if c.tree = allWait then φ (Fin.append c.addr c.bus) else 0 := rfl

lemma norm_embedWait (φ : State (n + w)) : ‖embedWait (n := n) (w := w) φ‖ = ‖φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  calc ∑ c : Config n w, ‖embedWait φ c‖ ^ 2
      = ∑ p : Qubits n × Tree n × Qubits w, ‖embedWait φ (Config.equiv.symm p)‖ ^ 2 :=
        Fintype.sum_equiv Config.equiv _ _ fun _ => rfl
    _ = ∑ p : Qubits n × Tree n × Qubits w,
          if p.2.1 = allWait then ‖φ (Fin.append p.1 p.2.2)‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        change ‖(if p.2.1 = allWait then φ (Fin.append p.1 p.2.2) else 0)‖ ^ 2 = _
        split_ifs <;> simp
    _ = ∑ a : Qubits n, ∑ x : Qubits w, ‖φ (Fin.append a x)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = ∑ y : Qubits (n + w), ‖φ y‖ ^ 2 := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Fin.appendEquiv n w) _ _ fun p => rfl

lemma wordFlip_append (D : ℕ → Qubits w) (a : Qubits n) (x : Qubits w) :
    QROM.wordFlip D (Fin.append a x) = Fin.append a (x + D (toNat a)) := by
  have h : (fun i => Fin.append a x (Fin.castAdd w i)) = a := funext fun i => Fin.append_left a x i
  funext t
  refine Fin.addCases (fun i => ?_) (fun j => ?_) t
  · rw [QROM.first_wordFlip, Fin.append_left, Fin.append_left]
  · rw [QROM.second_wordFlip, Fin.append_right, Fin.append_right, Pi.add_apply, h]

lemma act_wordOracle_apply (D : ℕ → Qubits w) (φ : State (n + w)) (z : Qubits (n + w)) :
    act (QROM.wordOracle D) φ z = φ (QROM.wordFlip D z) := by
  rw [CIRCUIT.act_apply]
  have h : ∀ y, (z = QROM.wordFlip D y) ↔ (y = QROM.wordFlip D z) := fun y =>
    ⟨fun h => by rw [h, QROM.wordFlip_wordFlip], fun h => by rw [h, QROM.wordFlip_wordFlip]⟩
  simp only [QROM.wordOracle, Matrix.of_apply, ite_mul, one_mul, zero_mul, h]
  simp

lemma run_bb_bijective (f : Fin 2) (D : ℕ → Qubits w) :
    Function.Bijective (run (n := n) f D (bbProgram n)) :=
  run_bijective f D _ fun s _ => Step.fn_involutive f D s

end Query

theorem queryInterface_claim : QueryInterface := by
  intro n w f D φ
  refine ⟨norm_embedWait φ, ?_⟩
  let e : Config n w ≃ Config n w := Equiv.ofBijective _ (run_bb_bijective f D)
  have hop : progOp f D (bbProgram n) = permOp e := progOp_eq f D _
  ext c
  rw [hop, cact_permOp_equiv]
  by_cases hc : c.tree = allWait
  · have hs : e.symm c = ⟨c.addr, allWait, c.bus + D (toNat c.addr)⟩ := by
      rw [Equiv.symm_apply_eq]
      change c = run f D (bbProgram n) ⟨c.addr, allWait, c.bus + D (toNat c.addr)⟩
      rw [run_bb, qubits_add_add]
      exact Config.ext rfl hc rfl
    rw [hs, embedWait_apply, embedWait_apply, if_pos rfl, if_pos hc, act_wordOracle_apply,
      wordFlip_append]
  · have hs : (e.symm c).tree ≠ allWait := by
      intro h
      apply hc
      have hc' : c = e (e.symm c) := (e.apply_symm_apply c).symm
      have hy : e.symm c = ⟨(e.symm c).addr, allWait, (e.symm c).bus⟩ := Config.ext rfl h rfl
      rw [hc']
      change (run f D (bbProgram n) (e.symm c)).tree = allWait
      rw [hy, run_bb]
    rw [embedWait_apply, embedWait_apply, if_neg hs, if_neg hc]

/-- **The main theorem of item `BBQRAM`.** -/
theorem statement : Statement :=
  ⟨encodingU_claim, unitary_claim, qramMap_claim, steps_claim, routing_claim, routedState_claim,
    activeSwitches_claim, entangle_claim, conventional_claim, queryInterface_claim⟩

end QCertBench.BBQRAM
