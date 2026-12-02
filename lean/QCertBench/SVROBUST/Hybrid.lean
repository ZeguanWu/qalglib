import QCertBench.QSVT.Main

/-!
# SVROBUST: `‖U_Φ − Ū_Φ‖ ≤ n‖U − Ū‖`

GSLW's proof of Lemma 22 (p. 24) uses `‖U_Φ − Ū_Φ‖ ≤ n‖U − Ū‖` without an argument. `U_Φ` (Definition 15,
`QSVT.Uphi`) has `n` factors `U` or `U†`, and the phase operators between them are the same for `U` and
`Ū`; every factor has norm at most `1`. The bound is the telescoping sum (block `hybrid`), written here
for operators on `E`: item `HYBRID` states it for unitary matrices, a different model (AGENTS.md §6).
-/

namespace QCertBench.SVROBUST

open scoped InnerProductSpace
open QCertBench.QSVT

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem norm_le_one_of_mem_unitary {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) : ‖U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_U hU, one_mul]

theorem norm_mul_le_one {a b : E →L[ℂ] E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  (norm_mul_le _ _).trans (by nlinarith [norm_nonneg a, norm_nonneg b])

/-- `‖e^{iφ(2Π−I)}‖ ≤ 1`: by (26), `e^{iφ(2Π−I)}x = e^{iφ}Πx + e^{−iφ}(I−Π)x`, an orthogonal sum. -/
theorem norm_phaseOp_le {P : E →L[ℂ] E} (hP : IsStarProjection P) (φ : ℝ) : ‖phaseOp P φ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [phaseOp_eq P φ hP, one_mul]
  have e : (Complex.exp ((φ : ℂ) * Complex.I) • P + Complex.exp (-((φ : ℂ) * Complex.I)) • (1 - P)) x =
      Complex.exp ((φ : ℂ) * Complex.I) • P x + Complex.exp (-((φ : ℂ) * Complex.I)) • (1 - P) x :=
    rfl
  have h1 : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have h2 : ‖Complex.exp (-((φ : ℂ) * Complex.I))‖ = 1 := by
    rw [show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have horth : ⟪Complex.exp ((φ : ℂ) * Complex.I) • P x,
      Complex.exp (-((φ : ℂ) * Complex.I)) • (1 - P) x⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_proj_compl hP, mul_zero, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth
  rw [norm_smul, norm_smul, h1, h2, one_mul, one_mul] at h
  rw [e]
  refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  rw [norm_sq_split hP x, sq, sq, sq]
  exact h

/-- **The telescoping sum** for products over `List.range m`: if all factors have norm at most `1`
and `‖f_j − g_j‖ ≤ δ`, the products differ by at most `mδ`. -/
theorem norm_listProd_sub_le (f g : ℕ → E →L[ℂ] E) (hf : ∀ j, ‖f j‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1)
    {δ : ℝ} (hδ : ∀ j, ‖f j - g j‖ ≤ δ) : ∀ m : ℕ,
    ‖((List.range m).map f).prod‖ ≤ 1 ∧ ‖((List.range m).map g).prod‖ ≤ 1 ∧
      ‖((List.range m).map f).prod - ((List.range m).map g).prod‖ ≤ m * δ
  | 0 => by
    simp only [List.range_zero, List.map_nil, List.prod_nil, sub_self, norm_zero, Nat.cast_zero,
      zero_mul, le_refl, and_true]
    exact ⟨ContinuousLinearMap.norm_id_le, ContinuousLinearMap.norm_id_le⟩
  | m + 1 => by
    obtain ⟨h1, h2, h3⟩ := norm_listProd_sub_le f g hf hg hδ m
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton]
    set X := ((List.range m).map f).prod
    set Y := ((List.range m).map g).prod
    refine ⟨norm_mul_le_one h1 (hf m), norm_mul_le_one h2 (hg m), ?_⟩
    have e : X * f m - Y * g m = (X - Y) * f m + Y * (f m - g m) := by noncomm_ring
    have hd : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
    rw [e]
    calc ‖(X - Y) * f m + Y * (f m - g m)‖ ≤ ‖X - Y‖ * ‖f m‖ + ‖Y‖ * ‖f m - g m‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ m * δ * 1 + 1 * δ :=
          add_le_add (mul_le_mul h3 (hf m) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hd))
            (mul_le_mul h2 (hδ m) (norm_nonneg _) zero_le_one)
      _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- One factor `e^{iα(2Π−I)}U†e^{iβ(2Π̃−I)}U` of `U_Φ`, for `U` and for `V`. -/
theorem factor_bound {U V Pi Pit : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (hV : V ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (α β : ℝ) :
    ‖phaseOp Pi α * star U * phaseOp Pit β * U‖ ≤ 1 ∧
      ‖phaseOp Pi α * star U * phaseOp Pit β * U - phaseOp Pi α * star V * phaseOp Pit β * V‖ ≤
        2 * ‖U - V‖ := by
  have hu := norm_le_one_of_mem_unitary hU
  have hsu := norm_le_one_of_mem_unitary (Unitary.star_mem hU)
  have hsv := norm_le_one_of_mem_unitary (Unitary.star_mem hV)
  have hp := norm_phaseOp_le hP α
  have hq := norm_phaseOp_le hPt β
  refine ⟨norm_mul_le_one (norm_mul_le_one (norm_mul_le_one hp hsu) hq) hu, ?_⟩
  set p := phaseOp Pi α
  set q := phaseOp Pit β
  have e : p * star U * q * U - p * star V * q * V =
      p * (star U - star V) * (q * U) + p * star V * q * (U - V) := by noncomm_ring
  have hs : ‖star U - star V‖ = ‖U - V‖ := by rw [← star_sub, norm_star]
  rw [e]
  have b1 : ‖p * (star U - star V) * (q * U)‖ ≤ ‖U - V‖ := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul (norm_mul_le _ _) (norm_mul_le_one hq hu) (norm_nonneg _)
      (by positivity)).trans ?_
    rw [hs]
    nlinarith [norm_nonneg p, norm_nonneg (U - V)]
  have b2 : ‖p * star V * q * (U - V)‖ ≤ ‖U - V‖ := by
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_mul_le_one (norm_mul_le_one hp hsv) hq)
  linarith [norm_add_le (p * (star U - star V) * (q * U)) (p * star V * q * (U - V))]

/-- **`‖U_Φ − V_Φ‖ ≤ n‖U − V‖`** for unitaries `U`, `V` and the same `Π`, `Π̃`, `Φ`. -/
theorem norm_Uphi_sub_le {U V Pi Pit : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (hV : V ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    {n : ℕ} (Φ : Fin n → ℝ) :
    ‖Uphi U Pi Pit Φ - Uphi V Pi Pit Φ‖ ≤ n * ‖U - V‖ := by
  rcases Nat.even_or_odd n with hn | hn
  · unfold Uphi
    simp only [hn, ↓reduceIte]
    have h := (norm_listProd_sub_le
      (fun j => phaseOp Pi (phaseAt Φ (2 * (j + 1) - 1)) * star U *
        phaseOp Pit (phaseAt Φ (2 * (j + 1))) * U)
      (fun j => phaseOp Pi (phaseAt Φ (2 * (j + 1) - 1)) * star V *
        phaseOp Pit (phaseAt Φ (2 * (j + 1))) * V)
      (fun j => (factor_bound hU hV hP hPt _ _).1) (fun j => (factor_bound hV hU hP hPt _ _).1)
      (fun j => (factor_bound hU hV hP hPt _ _).2) (n / 2)).2.2
    refine h.trans (le_of_eq ?_)
    have h2 : n / 2 * 2 = n := by rw [mul_comm]; exact Nat.two_mul_div_two_of_even hn
    have h2' : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by exact_mod_cast h2
    calc ((n / 2 : ℕ) : ℝ) * (2 * ‖U - V‖) = ((n / 2 : ℕ) : ℝ) * 2 * ‖U - V‖ := by ring
      _ = n * ‖U - V‖ := by rw [h2']
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    unfold Uphi
    simp only [hne, ↓reduceIte]
    have h := norm_listProd_sub_le
      (fun j => phaseOp Pi (phaseAt Φ (2 * (j + 1))) * star U *
        phaseOp Pit (phaseAt Φ (2 * (j + 1) + 1)) * U)
      (fun j => phaseOp Pi (phaseAt Φ (2 * (j + 1))) * star V *
        phaseOp Pit (phaseAt Φ (2 * (j + 1) + 1)) * V)
      (fun j => (factor_bound hU hV hP hPt _ _).1) (fun j => (factor_bound hV hU hP hPt _ _).1)
      (fun j => (factor_bound hU hV hP hPt _ _).2) ((n - 1) / 2)
    obtain ⟨hX, hY, hXY⟩ := h
    set X := ((List.range ((n - 1) / 2)).map fun j => phaseOp Pi (phaseAt Φ (2 * (j + 1))) *
      star U * phaseOp Pit (phaseAt Φ (2 * (j + 1) + 1)) * U).prod
    set Y := ((List.range ((n - 1) / 2)).map fun j => phaseOp Pi (phaseAt Φ (2 * (j + 1))) *
      star V * phaseOp Pit (phaseAt Φ (2 * (j + 1) + 1)) * V).prod
    have hp := norm_phaseOp_le hPt (phaseAt Φ 1)
    set p := phaseOp Pit (phaseAt Φ 1)
    have hv := norm_le_one_of_mem_unitary hV
    have e : p * U * X - p * V * Y = p * (U - V) * X + p * V * (X - Y) := by noncomm_ring
    rw [e]
    have b1 : ‖p * (U - V) * X‖ ≤ ‖U - V‖ := by
      calc ‖p * (U - V) * X‖ ≤ ‖p‖ * ‖U - V‖ * ‖X‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖U - V‖ * 1 := by gcongr
        _ = ‖U - V‖ := by ring
    have b2 : ‖p * V * (X - Y)‖ ≤ (((n - 1) / 2 : ℕ) : ℝ) * (2 * ‖U - V‖) :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_mul_le_one hp hv)
        |>.trans hXY)
    obtain ⟨k, rfl⟩ := hn
    have hk : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hk] at b2
    calc ‖p * (U - V) * X + p * V * (X - Y)‖ ≤ ‖U - V‖ + (k : ℝ) * (2 * ‖U - V‖) :=
          (norm_add_le _ _).trans (add_le_add b1 b2)
      _ = ((2 * k + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring

end

end QCertBench.SVROBUST
