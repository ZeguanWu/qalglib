import QCertBench.LATTICEUNIV.KagSq

/-!
# LATTICEUNIV: the composite conversions and the overhead

* `triToSq_protocol`, `hexToSq_protocol`: (b) → (c) → (d) and (a) → (b) → (c) → (d), composed with `compose`, from the
  patches of side `2(2d + 2) = 4d + 4`, with depth at most three times `N (N + 2)` for the patch's `N` qubits.
* `density`: the output sites are the sites with `3i − j ≡ 7 (mod 8)`; every row has exactly one in every eight
  consecutive sites.
-/

namespace QCertBench.LATTICEUNIV

open QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE

noncomputable section

/-! ## The claims of the figure, one step each -/

theorem hexToTri : HexToTri := by
  intro d _
  obtain ⟨P, hV, hY, hE, -⟩ := hexToTri_protocol d
  exact ⟨hexB d, hexCoord_hexB d, P, hV, hY, hE⟩

theorem triToKagome : TriToKagome := by
  intro d _
  obtain ⟨P, hV, hY, hE, -⟩ := triToKag_protocol d
  exact ⟨kagInTri d, blockCoord_kagInTri d, P, hV, hY, hE⟩

theorem kagomeToSquare : KagomeToSquare := by
  intro d _
  obtain ⟨P, hV, hY, hE, -⟩ := kagToSq_protocol d
  exact ⟨kagOut d, kagCoord_kagOut, P, hV, hY, hE⟩

/-! ## Composites -/

/-- **(b) → (d)**, from the triangular patch of side `2(2d + 2)`. -/
theorem triToSq_protocol (d : ℕ) :
    ∃ (e : Fin (d * d) ↪ Fin (2 * (2 * d + 2) * (2 * (2 * d + 2)))) (P : Protocol (Fin (2 * (2 * d + 2) * (2 * (2 * d + 2))))),
      (∀ k, blockCoord (2 * (2 * d + 2)) (e k) = outSite (blockCoord d k).1 (blockCoord d k).2) ∧
      P.Valid ∧ IsPauliYZ P ∧ P.Ends (triState (2 * (2 * d + 2))) (pad e (sqState d)) ∧
        pdepth P ≤ 2 * ((2 * (2 * d + 2) * (2 * (2 * d + 2))) * (2 * (2 * d + 2) * (2 * (2 * d + 2)) + 2)) := by
  obtain ⟨P₁, hV₁, hY₁, hE₁, hD₁⟩ := triToKag_protocol (2 * d + 2)
  obtain ⟨P₂, hV₂, hY₂, hE₂, hD₂⟩ := kagToSq_protocol d
  obtain ⟨hE, hV, hY, hD⟩ := compose _ _ _ (kagInTri (2 * d + 2)) (kagOut d) P₁ P₂ hE₁ hE₂
  refine ⟨(kagOut d).trans (kagInTri (2 * d + 2)), _, fun k => ?_, hV hV₁ hV₂, hY hY₁ hY₂, hE, hD.trans ?_⟩
  · rw [Function.Embedding.trans_apply, blockCoord_kagInTri, kagCoord_kagOut]
  · have hN : 3 * ((2 * d + 2) * (2 * d + 2)) ≤ 2 * (2 * d + 2) * (2 * (2 * d + 2)) := by nlinarith
    have h2 := Nat.mul_le_mul hN (Nat.add_le_add_right hN 2)
    omega

/-- **(a) → (d)**, from the hexagonal patch of side `2(2d + 2)`. -/
theorem hexToSq_protocol (d : ℕ) :
    ∃ (e : Fin (d * d) ↪ Fin (2 * (2 * (2 * d + 2) * (2 * (2 * d + 2)))))
      (P : Protocol (Fin (2 * (2 * (2 * d + 2) * (2 * (2 * d + 2)))))),
      (∀ k, hexCoord (2 * (2 * d + 2)) (e k) = (1, outSite (blockCoord d k).1 (blockCoord d k).2)) ∧
      P.Valid ∧ IsPauliYZ P ∧ P.Ends (hexState (2 * (2 * d + 2))) (pad e (sqState d)) ∧
        pdepth P ≤ 3 * ((2 * (2 * (2 * d + 2) * (2 * (2 * d + 2)))) *
          (2 * (2 * (2 * d + 2) * (2 * (2 * d + 2))) + 2)) := by
  obtain ⟨P₁, hV₁, hY₁, hE₁, hD₁⟩ := hexToTri_protocol (2 * (2 * d + 2))
  obtain ⟨e₂, P₂, he₂, hV₂, hY₂, hE₂, hD₂⟩ := triToSq_protocol d
  obtain ⟨hE, hV, hY, hD⟩ := compose _ _ _ (hexB (2 * (2 * d + 2))) e₂ P₁ P₂ hE₁ hE₂
  refine ⟨e₂.trans (hexB _), _, fun k => ?_, hV hV₁ hV₂, hY hY₁ hY₂, hE, hD.trans ?_⟩
  · rw [Function.Embedding.trans_apply, hexCoord_hexB, he₂]
  · have hY : (2 * (2 * d + 2) * (2 * (2 * d + 2))) * (2 * (2 * d + 2) * (2 * (2 * d + 2)) + 2) ≤
        (2 * (2 * (2 * d + 2) * (2 * (2 * d + 2)))) * (2 * (2 * (2 * d + 2) * (2 * (2 * d + 2))) + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

theorem triToSquare : TriToSquare := by
  intro d _
  rw [show 4 * d + 4 = 2 * (2 * d + 2) by ring]
  obtain ⟨e, P, he, hV, hY, hE, -⟩ := triToSq_protocol d
  exact ⟨e, he, P, hV, hY, hE⟩

theorem hexToSquare : HexToSquare := by
  intro d _
  rw [show 4 * d + 4 = 2 * (2 * d + 2) by ring]
  obtain ⟨e, P, he, hV, hY, hE, -⟩ := hexToSq_protocol d
  exact ⟨e, he, P, hV, hY, hE⟩

/-! ## One output site per eight hexagons -/

lemma mem_outSite_iff (i j : ℤ) : (∃ m n : ℤ, outSite m n = (i, j)) ↔ (3 * i - j) % 8 = 7 := by
  constructor
  · rintro ⟨m, n, h⟩
    simp only [outSite, Prod.mk.injEq] at h
    omega
  · intro h
    refine ⟨(3 * i - j - 7) / 8, (3 * j - i - 3) / 8, ?_⟩
    simp only [outSite, Prod.mk.injEq]
    omega

theorem density : Density := by
  intro i₀ j
  simp only [mem_outSite_iff]
  refine ⟨i₀ + (21 + 3 * j - i₀) % 8, ⟨by omega, by omega, by omega⟩, ?_⟩
  rintro i ⟨h1, h2, h3⟩
  omega

end

end QCertBench.LATTICEUNIV
