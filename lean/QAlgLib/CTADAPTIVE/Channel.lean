import QAlgLib.CTADAPTIVE.Basic
import QAlgLib.CPTP.Theorems

/-!
# CTADAPTIVE: the channel of an adaptive circuit, Eqs. (49) and (61)

For a circuit that ends with probability one the sum (49) converges and defines a channel.
* On a basis state `|u⟩⟨u|`, `∑_r ∑_x |k_r(x, u)|² = 1`. So the entries of `∑_r k_r |u⟩⟨v| k_r†`
  converge absolutely (`summable_single`), and (49) holds for every operator (`hasSum_map`).
* The Choi operator is a sum of positive operators (`hasSum_choi`), and the trace is
  preserved: it is on states, because the probabilities add up to one, and states span all operators
  (`isTracePreserving`).
* A branch with `p_r(ρ) = 0` contributes nothing to (49), which gives (61) (`hasSum_state`).
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.CPTP
open scoped ComplexOrder

noncomputable section

variable {n a N : ℕ}

/-- A sum of positive operators is positive. -/
lemma posSemidef_of_hasSum {ι κ : Type*} [Fintype κ] {f : ι → Matrix κ κ ℂ} {A : Matrix κ κ ℂ}
    (h : HasSum f A) (hf : ∀ i, (f i).PosSemidef) : A.PosSemidef :=
  Matrix.posSemidef_is_closed.mem_of_tendsto h
    (Filter.Eventually.of_forall fun s => posSemidef_sum s fun i _ => hf i)

/-- `|a⟩⟨b| = ½ (|a + b⟩⟨a + b| + i |a + ib⟩⟨a + ib| − (1 + i)(|a⟩⟨a| + |b⟩⟨b|))`. -/
lemma single_eq_ketbra (x y : Qubits n) :
    (Matrix.single x y 1 : Op n) = (1 / 2 : ℂ) • (ketbra (ket x + ket y) +
      Complex.I • ketbra (ket x + Complex.I • ket y) -
        (1 + Complex.I) • (ketbra (ket x) + ketbra (ket y))) := by
  ext u v
  have hs : ∀ p q : Qubits n, star (ket p q) = ket p q := fun p q => by
    rw [ket_apply, apply_ite star, star_one, star_zero]
  have h1 : (Matrix.single x y 1 : Op n) u v = ket x u * ket y v := by
    rw [ket_apply, ket_apply, single_apply]
    by_cases h : u = x <;> by_cases h' : v = y <;> simp [h, h', Ne.symm]
  have h2 : ∀ c : ℂ, ketbra (ket x + c • ket y) u v =
      (ket x u + c * ket y u) * (ket x v + star c * ket y v) := fun c => by
    rw [ketbra_apply]
    change (ket x u + c * ket y u) * star (ket x v + c * ket y v) = _
    rw [star_add, star_mul', hs, hs]
  have h3 := h2 1
  rw [one_smul, star_one, one_mul, one_mul] at h3
  have h4 := h2 Complex.I
  rw [Complex.star_def, Complex.conj_I] at h4
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, h1, h3, h4,
    ketbra_apply, hs]
  linear_combination (1 / 2) * (ket x u * ket y v - ket y u * ket x v +
    Complex.I * (ket y u * ket y v)) * Complex.I_mul_I

/-- A linear functional that is `1` on every state is the trace. -/
lemma eq_trace_of_density {f : Op n →ₗ[ℂ] ℂ} (h : ∀ ρ, IsDensity ρ → f ρ = 1) (M : Op n) :
    f M = trace M := by
  have hk : ∀ w : State n, f (ketbra w) = trace (ketbra w) := fun w => by
    by_cases hw : w = 0
    · have h0 : ketbra w = 0 := by
        ext x y
        rw [ketbra_apply, hw]
        simp
      rw [h0, map_zero, trace_zero]
    · have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
      have h1 : ‖((‖w‖ : ℂ))⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
      have h2 : ketbra w = ((‖w‖ ^ 2 : ℝ) : ℂ) • ketbra (((‖w‖ : ℂ))⁻¹ • w) := by
        conv_lhs => rw [← smul_inv_smul₀ hn w]
        rw [ketbra_smul, Complex.norm_real, norm_norm]
      rw [h2, map_smul, h _ (isDensity_ketbra h1), trace_smul, (isDensity_ketbra h1).2]
  have hs : ∀ x y : Qubits n, f (Matrix.single x y 1) = trace (Matrix.single x y (1 : ℂ)) :=
    fun x y => by
      rw [single_eq_ketbra]
      simp only [map_smul, map_sub, map_add, hk, trace_smul, trace_sub, trace_add]
  have he : f = traceLinearMap (Qubits n) ℂ ℂ := linearMap_ext_single hs
  rw [he, traceLinearMap_apply]

namespace AdaptiveCircuit

variable {𝒜 : AdaptiveCircuit n a}

/-- `p_r(|u⟩⟨u|) = ∑_x |k_r(x, u)|²`. -/
lemma prob_proj (𝒜 : AdaptiveCircuit n a) (r : List (Fin 2)) (u : Qubits n) :
    𝒜.prob r (proj u) = ∑ x, ‖𝒜.red r x u‖ ^ 2 := by
  rw [prob_eq, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply, proj, mul_single_mul_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma summable_norm_sq (h : 𝒜.Halts) (x : Qubits (n + a)) (u : Qubits n) :
    Summable fun r => ‖𝒜.red r x u‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun r => sq_nonneg _) (fun r => ?_)
    (h (proj u) (isDensity_proj u)).summable
  rw [prob_proj]
  exact Finset.single_le_sum (f := fun x => ‖𝒜.red r x u‖ ^ 2) (fun y _ => sq_nonneg _)
    (Finset.mem_univ x)

lemma summable_entry (h : 𝒜.Halts) (x y : Qubits (n + a)) (u v : Qubits n) :
    Summable fun r => 𝒜.red r x u * star (𝒜.red r y v) := by
  refine Summable.of_norm_bounded ((summable_norm_sq h x u).add (summable_norm_sq h y v))
    fun r => ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖𝒜.red r x u‖ - ‖𝒜.red r y v‖), sq_nonneg ‖𝒜.red r x u‖,
    sq_nonneg ‖𝒜.red r y v‖]

/-- (49) converges on every matrix unit. -/
lemma summable_single (h : 𝒜.Halts) (u v : Qubits n) :
    Summable fun r => 𝒜.red r * Matrix.single u v (1 : ℂ) * (𝒜.red r)ᴴ := by
  refine Pi.summable.2 fun x => Pi.summable.2 fun y => ?_
  simp only [mul_single_mul_apply]
  exact summable_entry h x y u v

/-- (49), with the reduced Kraus operators `k_r`. -/
lemma hasSum_red (h : 𝒜.Halts) (M : Op n) :
    HasSum (fun r => 𝒜.red r * M * (𝒜.red r)ᴴ) (𝒜.map M) := by
  have hm : 𝒜.map M = ∑ u, ∑ v, M u v • ∑' r, 𝒜.red r * Matrix.single u v (1 : ℂ) * (𝒜.red r)ᴴ := by
    change ∑ u, ∑ v, M u v • ∑' r, 𝒜.kraus r * kron (Matrix.single u v 1) (proj (0 : Qubits a)) *
      (𝒜.kraus r)ᴴ = _
    simp only [kraus_conj]
  rw [hm, funext fun r => conj_eq_sum (𝒜.red r) M]
  exact hasSum_sum fun u _ => hasSum_sum fun v _ => (summable_single h u v).hasSum.const_smul _

/-- **Eq. (49)** for every operator. -/
lemma hasSum_map (h : 𝒜.Halts) (M : Op n) :
    HasSum (fun r => 𝒜.kraus r * kron M (proj (0 : Qubits a)) * (𝒜.kraus r)ᴴ) (𝒜.map M) := by
  simp only [kraus_conj]
  exact hasSum_red h M

/-- The output on a state is positive. -/
lemma posSemidef_map (h : 𝒜.Halts) {ρ : Op n} (hρ : ρ.PosSemidef) : (𝒜.map ρ).PosSemidef :=
  posSemidef_of_hasSum (hasSum_red h ρ) fun r => 𝒜.posSemidef_conj r hρ

/-- The output on a state has trace one: the probabilities add up to one. -/
lemma trace_map_density (h : 𝒜.Halts) {ρ : Op n} (hρ : IsDensity ρ) : trace (𝒜.map ρ) = 1 := by
  have h1 : HasSum (fun r => trace (𝒜.red r * ρ * (𝒜.red r)ᴴ)) (trace (𝒜.map ρ)) :=
    (hasSum_red h ρ).map (traceAddMonoidHom (Qubits (n + a)) ℂ) continuous_id.matrix_trace
  have h2 : HasSum (fun r => trace (𝒜.red r * ρ * (𝒜.red r)ᴴ)) 1 := by
    have h3 := Complex.hasSum_ofReal.2 (h ρ hρ)
    simpa only [𝒜.ofReal_prob _ hρ.1, Complex.ofReal_one] using h3
  exact h1.unique h2

lemma isDensity_map (h : 𝒜.Halts) {ρ : Op n} (hρ : IsDensity ρ) : IsDensity (𝒜.map ρ) :=
  ⟨posSemidef_map h hρ.1, trace_map_density h hρ⟩

/-- The trace is preserved. -/
lemma isTracePreserving (h : 𝒜.Halts) : IsTracePreserving 𝒜.map := fun M =>
  eq_trace_of_density (f := (traceLinearMap (Qubits (n + a)) ℂ ℂ).comp 𝒜.map)
    (fun _ hρ => trace_map_density h hρ) M

/-- The Choi operator of `𝒜` is `∑_r vec(k_r) vec(k_r)†`. -/
lemma hasSum_choi (h : 𝒜.Halts) :
    HasSum (fun r => vecMulVec (CPTP.vec (𝒜.red r)) (star (CPTP.vec (𝒜.red r)))) (choi 𝒜.map) := by
  refine Pi.hasSum.2 fun p => Pi.hasSum.2 fun q => ?_
  have h1 := Pi.hasSum.1 (Pi.hasSum.1 (hasSum_red h (Matrix.single p.2 q.2 1)) p.1) q.1
  simp only [mul_single_mul_apply] at h1
  rw [show choi 𝒜.map p q = 𝒜.map (Matrix.single p.2 q.2 1) p.1 q.1 from
    choi_apply 𝒜.map p.1 q.1 p.2 q.2]
  exact h1

/-- **`𝒜` is a channel** (p. 20). -/
theorem isChannel (h : 𝒜.Halts) : IsChannel.{0} 𝒜.map :=
  (isChannel_iff_choi 𝒜.map).2
    ⟨posSemidef_of_hasSum (hasSum_choi h) fun _ => posSemidef_vecMulVec_self_star _,
      (isTracePreserving_iff_traceLeft 𝒜.map).1 (isTracePreserving h)⟩

/-- **Eq. (61)**: a branch of probability zero contributes nothing to (49). -/
lemma hasSum_state (h : 𝒜.Halts) {ρ : Op n} (hρ : IsDensity ρ) :
    HasSum (fun r => (𝒜.prob r ρ : ℂ) • 𝒜.state r ρ) (𝒜.map ρ) := by
  refine (hasSum_map h ρ).congr_fun fun r => ?_
  rw [state]
  by_cases h0 : 𝒜.prob r ρ = 0
  · have ht := 𝒜.ofReal_prob r hρ.1
    rw [h0, Complex.ofReal_zero] at ht
    rw [h0, Complex.ofReal_zero, zero_smul, kraus_conj,
      (𝒜.posSemidef_conj r hρ.1).trace_eq_zero_iff.1 ht.symm]
  · rw [smul_inv_smul₀ (by exact_mod_cast h0)]

end AdaptiveCircuit

/-- **Claim `Eq49`**. -/
theorem eq49 : Eq49 := fun _ _ _ h =>
  ⟨AdaptiveCircuit.isChannel h, AdaptiveCircuit.hasSum_map h,
    fun _ hρ => AdaptiveCircuit.hasSum_state h hρ⟩

end

end QAlgLib.CTADAPTIVE
