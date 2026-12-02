import QCertBench.BBQRAM.Basic

/-!
# BBQRAM: routing, the steps and their runs

* `route_path`: when the switches on the route of `a` point along `a` down to level `m`, a signal
  follows `a` down to level `m`; `route_congr`: the route to level `k` reads only the switches above
  level `k`.
* The steps are involutions (`encodeAt_involutive`, `fanAt_involutive`, `busCall_involutive`).
* The bucket brigade on one branch: `load_step`, `bus_step`, `unload_step`, and the runs
  `run_loads`, `run_unloads`, `run_bb`; its active switches (`active_bb`).
* The conventional design on one branch: `fan_step`, `run_fans`, `run_unfans`, `run_fan`, and its
  active switches (`active_fan`).
-/

namespace QCertBench.BBQRAM

open QCertBench.CIRCUIT (Qubits toNat State act)

variable {n w : ℕ}

/-! ## Switch values -/

lemma Trit.dir_ofBit (b : Fin 2) : (Trit.ofBit b).dir = some b := by
  fin_cases b <;> rfl

lemma Trit.ofBit_ne_wait (b : Fin 2) : Trit.ofBit b ≠ Trit.wait := by
  fin_cases b <;> decide

lemma uLocal_involutive (f : Fin 2) : Function.Involutive (uLocal f) := by
  have h : ∀ (f : Fin 2) (x : Fin 2 × Trit), uLocal f (uLocal f x) = x := by decide
  exact h f

lemma fanLocal_fanLocal (b : Fin 2) (t : Trit) : fanLocal b (fanLocal b t) = t := by
  revert b t
  decide

lemma fin2_add_add (a b : Fin 2) : a + b + b = a := by
  revert a b
  decide

lemma qubits_add_add (x d : Qubits w) : x + d + d = x := by
  funext j
  exact fin2_add_add (x j) (d j)

/-! ## Prefixes and routes -/

lemma mem_nonWait (t : Tree n) (v : Node n) : v ∈ nonWait t ↔ t v ≠ Trit.wait := by
  simp [nonWait]

@[simp] lemma pathNode_fst (a : Qubits n) (k : Fin n) : (pathNode a k).1 = k := rfl

lemma pathNode_injective (a : Qubits n) : Function.Injective (pathNode a) :=
  fun _ _ h => congrArg Sigma.fst h

lemma prefixOf_succ (a : Qubits n) (k : ℕ) (h : k < n) :
    prefixOf a (k + 1) h = Fin.snoc (α := fun _ => Fin 2) (prefixOf a k h.le) (a ⟨k, h⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    exact congrArg a (Fin.ext (by simp))
  · rw [Fin.snoc_castSucc]
    exact congrArg a (Fin.ext (by simp))

lemma prefixOf_self (a : Qubits n) : prefixOf a n le_rfl = a := by
  funext i
  rfl

lemma route_zero (t : Tree n) : route t 0 = some fun i => i.elim0 := rfl

lemma route_succ (t : Tree n) (k : ℕ) :
    route t (k + 1) = (route t k).bind fun s =>
      if h : k < n then (t ⟨⟨k, h⟩, s⟩).dir.map (Fin.snoc (α := fun _ => Fin 2) s) else none :=
  rfl

/-- The route to level `k` reads only the switches above level `k`. -/
lemma route_congr {t t' : Tree n} (k : ℕ) (h : ∀ v : Node n, (v.1 : ℕ) < k → t v = t' v) :
    route t k = route t' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [route_succ, route_succ, ih fun v hv => h v (Nat.lt_succ_of_lt hv)]
    congr 1
    funext s
    split_ifs with hk
    · rw [h ⟨⟨k, hk⟩, s⟩ (Nat.lt_succ_self k)]
    · rfl

/-- A signal follows the route of `a` as far as its switches point along `a`. -/
lemma route_path (t : Tree n) (a : Qubits n) (m : ℕ) (hm : m ≤ n)
    (ht : ∀ (k : ℕ) (hk : k < m), t (pathNode a ⟨k, lt_of_lt_of_le hk hm⟩) =
      Trit.ofBit (a ⟨k, lt_of_lt_of_le hk hm⟩)) :
    ∀ (k : ℕ) (hk : k ≤ m), route t k = some (prefixOf a k (hk.trans hm)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [route_zero]
    congr 1
    funext i
    exact i.elim0
  | succ k ih =>
    intro hk
    have hkm : k < m := hk
    have hkn : k < n := lt_of_lt_of_le hkm hm
    rw [route_succ, ih hkm.le]
    dsimp only [Option.bind]
    rw [dif_pos hkn]
    have e : t ⟨⟨k, hkn⟩, prefixOf a k (hkm.le.trans hm)⟩ = Trit.ofBit (a ⟨k, hkn⟩) := ht k hkm
    rw [e, Trit.dir_ofBit, Option.map_some, prefixOf_succ a k hkn]

/-! ## The carved route -/

lemma carvedUpTo_pathNode (a : Qubits n) (m k : ℕ) (hk : k < n) :
    carvedUpTo a m (pathNode a ⟨k, hk⟩) = if k < m then Trit.ofBit (a ⟨k, hk⟩) else Trit.wait := by
  simp [carvedUpTo]

lemma route_carved (a : Qubits n) (m : ℕ) (hm : m ≤ n) (k : ℕ) (hk : k ≤ m) :
    route (carvedUpTo a m) k = some (prefixOf a k (hk.trans hm)) :=
  route_path _ a m hm (fun i hi => by rw [carvedUpTo_pathNode, if_pos hi]) k hk

lemma route_carved_stop (a : Qubits n) (m : ℕ) (hm : m < n) :
    route (carvedUpTo a m) (m + 1) = none := by
  rw [route_succ, route_carved a m hm.le m le_rfl]
  dsimp only [Option.bind]
  rw [dif_pos hm]
  have e : carvedUpTo a m ⟨⟨m, hm⟩, prefixOf a m (le_rfl.trans hm.le)⟩ = Trit.wait := by
    have := carvedUpTo_pathNode a m m hm
    rw [if_neg (lt_irrefl m)] at this
    exact this
  rw [e]
  rfl

lemma absorbed_zero (a : Qubits n) (f : Fin 2) : absorbed a f 0 = a := by
  funext i
  simp [absorbed]

lemma absorbed_self (a : Qubits n) (f : Fin 2) : absorbed a f n = fun _ => f := by
  funext i
  simp [absorbed, i.2]

lemma carvedUpTo_zero (a : Qubits n) : carvedUpTo a 0 = allWait := by
  funext v
  simp [carvedUpTo, allWait]

lemma absorbed_update (a : Qubits n) (f : Fin 2) (k : ℕ) (hk : k < n) :
    Function.update (absorbed a f k) ⟨k, hk⟩ f = absorbed a f (k + 1) := by
  funext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    simp [absorbed]
  · rw [Function.update_of_ne hi]
    have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    by_cases h' : (i : ℕ) < k
    · simp [absorbed, h', Nat.lt_succ_of_lt h']
    · have h'' : ¬ (i : ℕ) < k + 1 := by omega
      simp [absorbed, h', h'']

lemma carvedUpTo_update (a : Qubits n) (k : ℕ) (hk : k < n) :
    Function.update (carvedUpTo a k) (pathNode a ⟨k, hk⟩) (Trit.ofBit (a ⟨k, hk⟩)) =
      carvedUpTo a (k + 1) := by
  funext v
  by_cases hv : v = pathNode a ⟨k, hk⟩
  · subst hv
    rw [Function.update_self, carvedUpTo_pathNode, if_pos (Nat.lt_succ_self k)]
  · rw [Function.update_of_ne hv]
    have hiff : ((v.1 : ℕ) < k ∧ v = pathNode a v.1) ↔ ((v.1 : ℕ) < k + 1 ∧ v = pathNode a v.1) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact h
        · exact absurd (h2.trans (congrArg (pathNode a) (Fin.ext h))) hv
    simp only [carvedUpTo, hiff]

lemma nonWait_carvedUpTo_subset (a : Qubits n) (m : ℕ) :
    nonWait (carvedUpTo a m) ⊆ Finset.univ.image (pathNode a) := by
  intro v hv
  rw [mem_nonWait] at hv
  simp only [carvedUpTo] at hv
  split_ifs at hv with h
  · exact Finset.mem_image.2 ⟨v.1, Finset.mem_univ _, h.2.symm⟩
  · exact absurd rfl hv

lemma nonWait_carvedUpTo_self (a : Qubits n) :
    nonWait (carvedUpTo a n) = Finset.univ.image (pathNode a) := by
  refine Finset.Subset.antisymm (nonWait_carvedUpTo_subset a n) fun v hv => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
  rw [mem_nonWait]
  have := carvedUpTo_pathNode a n k k.2
  rw [if_pos k.2] at this
  rw [this]
  exact Trit.ofBit_ne_wait _

lemma nonWait_allWait : nonWait (allWait : Tree n) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun v hv => (mem_nonWait _ v).1 hv rfl

lemma card_path (a : Qubits n) : (Finset.univ.image (pathNode a)).card = n := by
  rw [Finset.card_image_of_injective _ (pathNode_injective a), Finset.card_univ, Fintype.card_fin]

/-! ## The steps are involutions -/

lemma applyU_applyU (f : Fin 2) (k : Fin n) (v : Node n) (c : Config n w) :
    applyU f k v (applyU f k v c) = c := by
  have h1 : ((applyU f k v c).addr k, (applyU f k v c).tree v) = uLocal f (c.addr k, c.tree v) := by
    simp [applyU]
  have h2 := uLocal_involutive f (c.addr k, c.tree v)
  apply Config.ext
  · change Function.update (applyU f k v c).addr k
      (uLocal f ((applyU f k v c).addr k, (applyU f k v c).tree v)).1 = c.addr
    rw [h1, h2]
    simp [applyU]
  · change Function.update (applyU f k v c).tree v
      (uLocal f ((applyU f k v c).addr k, (applyU f k v c).tree v)).2 = c.tree
    rw [h1, h2]
    simp [applyU]
  · rfl

lemma encodeAt_of_route (f : Fin 2) (k : ℕ) (hk : k < n) (c : Config n w) (s : Qubits k)
    (hr : route c.tree k = some s) :
    encodeAt f k c = applyU f ⟨k, hk⟩ ⟨⟨k, hk⟩, s⟩ c := by
  simp [encodeAt, hk, hr]

lemma encodeAt_involutive (f : Fin 2) (k : ℕ) :
    Function.Involutive (encodeAt (n := n) (w := w) f k) := by
  intro c
  by_cases hk : k < n
  · cases hr : route c.tree k with
    | none => simp [encodeAt, hk, hr]
    | some s =>
      rw [encodeAt_of_route f k hk c s hr]
      have hr' : route (applyU f ⟨k, hk⟩ ⟨⟨k, hk⟩, s⟩ c).tree k = some s := by
        rw [← hr]
        apply route_congr
        intro u hu
        simp only [applyU]
        refine Function.update_of_ne ?_ _ _
        intro he
        rw [he] at hu
        exact lt_irrefl k hu
      rw [encodeAt_of_route f k hk _ s hr', applyU_applyU]
  · simp [encodeAt, hk]

lemma fanAt_involutive (k : ℕ) : Function.Involutive (fanAt (n := n) (w := w) k) := by
  intro c
  by_cases hk : k < n
  · simp only [fanAt, dif_pos hk]
    apply Config.ext
    · rfl
    · funext v
      by_cases hv : (v.1 : ℕ) = k <;> simp [hv, fanLocal_fanLocal]
    · rfl
  · simp [fanAt, hk]

lemma busCall_involutive (D : ℕ → Qubits w) : Function.Involutive (busCall (n := n) D) := by
  intro c
  cases hr : route c.tree n with
  | none => simp [busCall, hr]
  | some s =>
    have h1 : busCall D c = { c with bus := c.bus + D (toNat s) } := by simp [busCall, hr]
    have h2 : route ({ c with bus := c.bus + D (toNat s) } : Config n w).tree n = some s := hr
    rw [h1]
    simp only [busCall, h2]
    apply Config.ext
    · rfl
    · rfl
    · exact qubits_add_add _ _

lemma Step.fn_involutive (f : Fin 2) (D : ℕ → Qubits w) (s : Step) :
    Function.Involutive (s.fn (n := n) f D) := by
  cases s with
  | load k => exact encodeAt_involutive f k
  | unload k => exact encodeAt_involutive f k
  | fan k => exact fanAt_involutive k
  | unfan k => exact fanAt_involutive k
  | bus => exact busCall_involutive D

/-! ## The bucket brigade on one branch -/

section Bucket

variable (f : Fin 2) (D : ℕ → Qubits w) (a : Qubits n) (x : Qubits w)

lemma load_step (k : ℕ) (hk : k < n) :
    (Step.load k).fn f D (⟨absorbed a f k, carvedUpTo a k, x⟩ : Config n w) =
      ⟨absorbed a f (k + 1), carvedUpTo a (k + 1), x⟩ := by
  have hr := route_carved a k hk.le k le_rfl
  change encodeAt f k (⟨absorbed a f k, carvedUpTo a k, x⟩ : Config n w) = _
  rw [encodeAt_of_route f k hk _ _ hr]
  have hu : uLocal f (absorbed a f k ⟨k, hk⟩, carvedUpTo a k (pathNode a ⟨k, hk⟩)) =
      (f, Trit.ofBit (a ⟨k, hk⟩)) := by
    rw [carvedUpTo_pathNode, if_neg (lt_irrefl k)]
    simp [absorbed, uLocal]
  apply Config.ext
  · change Function.update (absorbed a f k) ⟨k, hk⟩
      (uLocal f (absorbed a f k ⟨k, hk⟩, carvedUpTo a k (pathNode a ⟨k, hk⟩))).1 = _
    rw [hu]
    exact absorbed_update a f k hk
  · change Function.update (carvedUpTo a k) (pathNode a ⟨k, hk⟩)
      (uLocal f (absorbed a f k ⟨k, hk⟩, carvedUpTo a k (pathNode a ⟨k, hk⟩))).2 = _
    rw [hu]
    exact carvedUpTo_update a k hk
  · rfl

lemma unload_step (k : ℕ) (hk : k < n) :
    (Step.unload k).fn f D (⟨absorbed a f (k + 1), carvedUpTo a (k + 1), x⟩ : Config n w) =
      ⟨absorbed a f k, carvedUpTo a k, x⟩ := by
  rw [← load_step f D a x k hk]
  exact encodeAt_involutive f k _

lemma bus_step :
    Step.bus.fn f D (⟨absorbed a f n, carvedUpTo a n, x⟩ : Config n w) =
      ⟨absorbed a f n, carvedUpTo a n, x + D (toNat a)⟩ := by
  have hr := route_carved a n le_rfl n le_rfl
  rw [prefixOf_self] at hr
  simp [Step.fn, busCall, hr]

lemma run_loads (m : ℕ) (hm : m ≤ n) :
    run f D ((List.range m).map Step.load) (⟨a, allWait, x⟩ : Config n w) =
      ⟨absorbed a f m, carvedUpTo a m, x⟩ := by
  induction m with
  | zero => simp [run_nil, absorbed_zero, carvedUpTo_zero]
  | succ m ih =>
    rw [List.range_succ, List.map_append, run_append, ih (Nat.le_of_succ_le hm)]
    simp only [List.map_cons, List.map_nil, run_cons, run_nil]
    exact load_step f D a x m hm

lemma run_unloads (y : Qubits w) (m : ℕ) (hm : m ≤ n) :
    run f D ((List.range m).reverse.map Step.unload) (⟨absorbed a f m, carvedUpTo a m, y⟩ : Config n w) =
      ⟨a, allWait, y⟩ := by
  induction m with
  | zero => simp [run_nil, absorbed_zero, carvedUpTo_zero]
  | succ m ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.map_cons, run_cons]
    rw [unload_step f D a y m hm]
    exact ih (Nat.le_of_succ_le hm)

lemma run_bb :
    run f D (bbProgram n) (⟨a, allWait, x⟩ : Config n w) = ⟨a, allWait, x + D (toNat a)⟩ := by
  rw [bbProgram, run_append, run_loads f D a x n le_rfl, run_cons, bus_step,
    run_unloads f D a (x + D (toNat a)) n le_rfl]

lemma active_loads_subset (m : ℕ) (hm : m ≤ n) :
    active f D ((List.range m).map Step.load) (⟨a, allWait, x⟩ : Config n w) ⊆
      Finset.univ.image (pathNode a) := by
  induction m with
  | zero => simp [active_nil, nonWait_allWait]
  | succ m ih =>
    rw [List.range_succ, List.map_append, active_append, run_loads f D a x m (Nat.le_of_succ_le hm)]
    simp only [List.map_cons, List.map_nil, active_cons, active_nil]
    rw [load_step f D a x m hm]
    exact Finset.union_subset (ih (Nat.le_of_succ_le hm))
      (Finset.union_subset (nonWait_carvedUpTo_subset a m) (nonWait_carvedUpTo_subset a (m + 1)))

lemma active_unloads_subset (y : Qubits w) (m : ℕ) (hm : m ≤ n) :
    active f D ((List.range m).reverse.map Step.unload)
        (⟨absorbed a f m, carvedUpTo a m, y⟩ : Config n w) ⊆ Finset.univ.image (pathNode a) := by
  induction m with
  | zero => simpa [active_nil] using nonWait_carvedUpTo_subset a 0
  | succ m ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.map_cons, active_cons]
    rw [unload_step f D a y m hm]
    exact Finset.union_subset (nonWait_carvedUpTo_subset a (m + 1)) (ih (Nat.le_of_succ_le hm))

lemma active_bb :
    active f D (bbProgram n) (⟨a, allWait, x⟩ : Config n w) = Finset.univ.image (pathNode a) := by
  rw [bbProgram, active_append, run_loads f D a x n le_rfl, active_cons, bus_step]
  refine Finset.Subset.antisymm ?_ ?_
  · exact Finset.union_subset (active_loads_subset f D a x n le_rfl)
      (Finset.union_subset (nonWait_carvedUpTo_subset a n)
        (active_unloads_subset f D a (x + D (toNat a)) n le_rfl))
  · rw [← nonWait_carvedUpTo_self a]
    exact Finset.subset_union_left.trans Finset.subset_union_right

end Bucket

/-! ## The conventional design on one branch -/

/-- The switches after the address bits of levels `< m` have set their levels. -/
def fannedUpTo (a : Qubits n) (m : ℕ) : Tree n :=
  fun v => if (v.1 : ℕ) < m then Trit.ofBit (a v.1) else Trit.wait

lemma fannedUpTo_zero (a : Qubits n) : fannedUpTo a 0 = allWait := by
  funext v
  simp [fannedUpTo, allWait]

lemma fannedUpTo_self (a : Qubits n) : fannedUpTo a n = fanned a := by
  funext v
  simp [fannedUpTo, fanned, v.1.2]

section Conventional

variable (f : Fin 2) (D : ℕ → Qubits w) (a : Qubits n) (x : Qubits w)

lemma fan_step (k : ℕ) (hk : k < n) :
    (Step.fan k).fn f D (⟨a, fannedUpTo a k, x⟩ : Config n w) = ⟨a, fannedUpTo a (k + 1), x⟩ := by
  change fanAt k (⟨a, fannedUpTo a k, x⟩ : Config n w) = _
  simp only [fanAt, dif_pos hk]
  apply Config.ext
  · rfl
  · funext v
    by_cases hv : (v.1 : ℕ) = k
    · have hvk : v.1 = ⟨k, hk⟩ := Fin.ext hv
      simp [fannedUpTo, hv, fanLocal, hvk]
    · have hiff : (v.1 : ℕ) < k ↔ (v.1 : ℕ) < k + 1 := by omega
      simp [fannedUpTo, hv, hiff]
  · rfl

lemma unfan_step (k : ℕ) (hk : k < n) :
    (Step.unfan k).fn f D (⟨a, fannedUpTo a (k + 1), x⟩ : Config n w) = ⟨a, fannedUpTo a k, x⟩ := by
  rw [← fan_step f D a x k hk]
  exact fanAt_involutive k _

lemma fan_bus_step :
    Step.bus.fn f D (⟨a, fannedUpTo a n, x⟩ : Config n w) = ⟨a, fannedUpTo a n, x + D (toNat a)⟩ := by
  have hr := route_path (fannedUpTo a n) a n le_rfl
    (fun k hk => by simp [fannedUpTo, hk]) n le_rfl
  rw [prefixOf_self] at hr
  simp [Step.fn, busCall, hr]

lemma run_fans (m : ℕ) (hm : m ≤ n) :
    run f D ((List.range m).map Step.fan) (⟨a, allWait, x⟩ : Config n w) = ⟨a, fannedUpTo a m, x⟩ := by
  induction m with
  | zero => simp [run_nil, fannedUpTo_zero]
  | succ m ih =>
    rw [List.range_succ, List.map_append, run_append, ih (Nat.le_of_succ_le hm)]
    simp only [List.map_cons, List.map_nil, run_cons, run_nil]
    exact fan_step f D a x m hm

lemma run_unfans (y : Qubits w) (m : ℕ) (hm : m ≤ n) :
    run f D ((List.range m).reverse.map Step.unfan) (⟨a, fannedUpTo a m, y⟩ : Config n w) =
      ⟨a, allWait, y⟩ := by
  induction m with
  | zero => simp [run_nil, fannedUpTo_zero]
  | succ m ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.map_cons, run_cons]
    rw [unfan_step f D a y m hm]
    exact ih (Nat.le_of_succ_le hm)

lemma run_fan :
    run f D (fanProgram n) (⟨a, allWait, x⟩ : Config n w) = ⟨a, allWait, x + D (toNat a)⟩ := by
  rw [fanProgram, run_append, run_fans f D a x n le_rfl, run_cons, fan_bus_step,
    run_unfans f D a (x + D (toNat a)) n le_rfl]

lemma active_fan :
    active f D (fanProgram n) (⟨a, allWait, x⟩ : Config n w) = Finset.univ := by
  refine Finset.eq_univ_of_forall fun v => ?_
  rw [fanProgram, active_append, run_fans f D a x n le_rfl]
  refine Finset.mem_union_right _ (nonWait_subset_active f D _ _ ?_)
  rw [mem_nonWait, fannedUpTo_self]
  exact Trit.ofBit_ne_wait _

end Conventional

lemma card_node (n : ℕ) : Fintype.card (Node n) = 2 ^ n - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

end QCertBench.BBQRAM
