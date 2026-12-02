import QCertBench.LATTICEUNIV.Compose

/-!
# LATTICEUNIV: from the square lattice to the others (VMDB06 Theorem 2; VDMB07 Theorem 11)

VDMB07 p. 31: once the 2D cluster states are (efficient) universal resources, "all we have to show for other resource
states is that the opposite transformation is also efficiently possible". `universal_of_conv`: a resource from which
every `d × d` cluster state is reached by deterministic LOCC is universal when the square-lattice resource is
(`compose`: first the conversion, then the cluster's protocol on its output set). `effUniversal_of_conv`: the same for
Definition 2 when the member used has at most `A d²` qubits and the conversion has depth at most `(A d²)²`; the
polynomial bounds become `c' n^{2k} + c'`.
-/

namespace QCertBench.LATTICEUNIV

open QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE

noncomputable section

/-! ## Universality -/

theorem universal_of_conv {ι : Type*} (Ψ : ι → Σ N : ℕ, State N)
    (hconv : ∀ d : {d : ℕ // 1 ≤ d}, ∃ i, ∃ (e : Fin (d.1 * d.1) ↪ Fin (Ψ i).1) (P : Protocol (Fin (Ψ i).1)),
      P.Valid ∧ P.Ends (Ψ i).2 (pad e (sqState d.1)))
    (h : IsUniversal sqFamily) : IsUniversal Ψ := by
  intro n hn φ hφ
  obtain ⟨d, e₂, P₂, hV₂, hE₂⟩ := h n hn φ hφ
  obtain ⟨i, e₁, P₁, hV₁, hE₁⟩ := hconv d
  obtain ⟨hE, hV, -, -⟩ := compose _ _ _ e₁ e₂ P₁ P₂ hE₁ hE₂
  exact ⟨i, e₂.trans e₁, _, hV hV₁ hV₂, hE⟩

/-! ## Efficient universality -/

lemma poly_bounds (A c k n M D N : ℕ) (hn : 1 ≤ n) (hM : M ≤ c * n ^ k + c) (hD : D ≤ M) (hN : N ≤ A * M) :
    N ≤ (4 * A * A * c * c + 2 * A * c + 2 * c) * n ^ (2 * k) + (4 * A * A * c * c + 2 * A * c + 2 * c) ∧
      (A * M) * (A * M) + D ≤
        (4 * A * A * c * c + 2 * A * c + 2 * c) * n ^ (2 * k) + (4 * A * A * c * c + 2 * A * c + 2 * c) := by
  have hx1 : 1 ≤ n ^ k := Nat.one_le_pow _ _ hn
  have hx2 : n ^ (2 * k) = n ^ k * n ^ k := by rw [two_mul, pow_add]
  have hcx : c ≤ c * n ^ k := Nat.le_mul_of_pos_right c hx1
  have hM2 : M ≤ 2 * c * n ^ k := by
    calc M ≤ c * n ^ k + c := hM
      _ ≤ c * n ^ k + c * n ^ k := Nat.add_le_add_left hcx _
      _ = 2 * c * n ^ k := by ring
  have hxx : n ^ k ≤ n ^ k * n ^ k := Nat.le_mul_of_pos_right _ hx1
  have hAM : A * M ≤ 2 * A * c * n ^ k := by
    calc A * M ≤ A * (2 * c * n ^ k) := Nat.mul_le_mul_left _ hM2
      _ = 2 * A * c * n ^ k := by ring
  rw [hx2]
  set C := 4 * A * A * c * c + 2 * A * c + 2 * c
  constructor
  · calc N ≤ A * M := hN
      _ ≤ 2 * A * c * n ^ k := hAM
      _ ≤ 2 * A * c * (n ^ k * n ^ k) := Nat.mul_le_mul_left _ hxx
      _ ≤ C * (n ^ k * n ^ k) := Nat.mul_le_mul_right _ (by simp only [C]; omega)
      _ ≤ C * (n ^ k * n ^ k) + C := Nat.le_add_right _ _
  · calc (A * M) * (A * M) + D ≤ (2 * A * c * n ^ k) * (2 * A * c * n ^ k) + 2 * c * n ^ k :=
          Nat.add_le_add (Nat.mul_le_mul hAM hAM) (hD.trans hM2)
      _ ≤ (2 * A * c * n ^ k) * (2 * A * c * n ^ k) + 2 * c * (n ^ k * n ^ k) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (2 * c) hxx) _
      _ = (4 * A * A * c * c + 2 * c) * (n ^ k * n ^ k) := by ring
      _ ≤ C * (n ^ k * n ^ k) := Nat.mul_le_mul_right _ (by simp only [C]; omega)
      _ ≤ C * (n ^ k * n ^ k) + C := Nat.le_add_right _ _

theorem effUniversal_of_conv {ι : Type*} (Ψ : ι → Σ N : ℕ, State N) (A : ℕ)
    (hconv : ∀ d : {d : ℕ // 1 ≤ d}, ∃ i, (Ψ i).1 ≤ A * (d.1 * d.1) ∧
      ∃ (e : Fin (d.1 * d.1) ↪ Fin (Ψ i).1) (P : Protocol (Fin (Ψ i).1)),
        P.Valid ∧ P.Ends (Ψ i).2 (pad e (sqState d.1)) ∧ pdepth P ≤ (A * (d.1 * d.1)) * (A * (d.1 * d.1)))
    (h : IsEffUniversal sqFamily) : IsEffUniversal Ψ := by
  intro φ hφ
  obtain ⟨c, k, hck⟩ := h φ hφ
  refine ⟨4 * A * A * c * c + 2 * A * c + 2 * c, 2 * k, fun n hn => ?_⟩
  obtain ⟨d, hd, e₂, P₂, hV₂, hE₂, hD₂⟩ := hck n hn
  obtain ⟨i, hi, e₁, P₁, hV₁, hE₁, hD₁⟩ := hconv d
  obtain ⟨hE, hV, -, hD⟩ := compose _ _ _ e₁ e₂ P₁ P₂ hE₁ hE₂
  have hd' : d.1 * d.1 ≤ c * n ^ k + c := hd
  obtain ⟨hb1, hb2⟩ := poly_bounds A c k n (c * n ^ k + c) (pdepth P₂) (Ψ i).1 hn le_rfl hD₂
    (hi.trans (Nat.mul_le_mul_left _ hd'))
  have h3 : (A * (d.1 * d.1)) * (A * (d.1 * d.1)) ≤ (A * (c * n ^ k + c)) * (A * (c * n ^ k + c)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hd') (Nat.mul_le_mul_left _ hd')
  refine ⟨i, hb1, e₂.trans e₁, _, hV hV₁ hV₂, hE, ?_⟩
  calc _ ≤ pdepth P₁ + pdepth P₂ := hD
    _ ≤ (A * (c * n ^ k + c)) * (A * (c * n ^ k + c)) + pdepth P₂ := Nat.add_le_add_right (hD₁.trans h3) _
    _ ≤ _ := hb2

/-! ## The three lattices -/

lemma depth_bound (D m N B : ℕ) (hD : D ≤ m * (N * (N + 2))) (hm : m ≤ 3) (h1 : 1 ≤ N) (hN : 3 * N ≤ B) :
    D ≤ B * B := by
  have a : N + 2 ≤ 3 * N := by omega
  calc D ≤ m * (N * (N + 2)) := hD
    _ ≤ 3 * (N * (3 * N)) := Nat.mul_le_mul hm (Nat.mul_le_mul_left _ a)
    _ = (3 * N) * (3 * N) := by ring
    _ ≤ B * B := Nat.mul_le_mul hN hN

/-- The size and depth of the hexagonal conversion, against `384 d²`. -/
lemma hex_conv (d : ℕ) (hd : 1 ≤ d) :
    ∃ i, (hexFamily i).1 ≤ 384 * (d * d) ∧ ∃ (e : Fin (d * d) ↪ Fin (hexFamily i).1)
      (P : Protocol (Fin (hexFamily i).1)), P.Valid ∧ P.Ends (hexFamily i).2 (pad e (sqState d)) ∧
        pdepth P ≤ (384 * (d * d)) * (384 * (d * d)) := by
  obtain ⟨e, P, -, hV, -, hE, hD⟩ := hexToSq_protocol d
  have hN : 3 * (2 * (2 * (2 * d + 2) * (2 * (2 * d + 2)))) ≤ 384 * (d * d) := by nlinarith
  refine ⟨⟨2 * (2 * d + 2), by omega⟩, ?_, e, P, hV, hE, ?_⟩
  · show 2 * (2 * (2 * d + 2) * (2 * (2 * d + 2))) ≤ 384 * (d * d)
    omega
  · exact depth_bound _ 3 _ _ hD le_rfl (by nlinarith) hN

lemma tri_conv (d : ℕ) (hd : 1 ≤ d) :
    ∃ i, (triFamily i).1 ≤ 384 * (d * d) ∧ ∃ (e : Fin (d * d) ↪ Fin (triFamily i).1)
      (P : Protocol (Fin (triFamily i).1)), P.Valid ∧ P.Ends (triFamily i).2 (pad e (sqState d)) ∧
        pdepth P ≤ (384 * (d * d)) * (384 * (d * d)) := by
  obtain ⟨e, P, -, hV, -, hE, hD⟩ := triToSq_protocol d
  have hN : 3 * (2 * (2 * d + 2) * (2 * (2 * d + 2))) ≤ 384 * (d * d) := by nlinarith
  refine ⟨⟨2 * (2 * d + 2), by omega⟩, ?_, e, P, hV, hE, ?_⟩
  · show 2 * (2 * d + 2) * (2 * (2 * d + 2)) ≤ 384 * (d * d)
    omega
  · exact depth_bound _ 2 _ _ hD (by norm_num) (by nlinarith) hN

lemma kag_conv (d : ℕ) (hd : 1 ≤ d) :
    ∃ i, (kagFamily i).1 ≤ 384 * (d * d) ∧ ∃ (e : Fin (d * d) ↪ Fin (kagFamily i).1)
      (P : Protocol (Fin (kagFamily i).1)), P.Valid ∧ P.Ends (kagFamily i).2 (pad e (sqState d)) ∧
        pdepth P ≤ (384 * (d * d)) * (384 * (d * d)) := by
  obtain ⟨P, hV, -, hE, hD⟩ := kagToSq_protocol d
  have hN : 3 * (3 * ((2 * d + 2) * (2 * d + 2))) ≤ 384 * (d * d) := by nlinarith
  refine ⟨⟨2 * d + 2, by omega⟩, ?_, kagOut d, P, hV, hE, ?_⟩
  · show 3 * ((2 * d + 2) * (2 * d + 2)) ≤ 384 * (d * d)
    omega
  · exact depth_bound _ 1 _ _ (by rw [one_mul]; exact hD) (by norm_num) (by nlinarith) hN

/-- **The implication of VMDB06 Theorem 2's proof**, conditional on the cited universality of the square lattice. -/
theorem theorem2FromSquare : Theorem2FromSquare := fun h =>
  ⟨universal_of_conv _ (fun d => let ⟨i, _, e, P, hV, hE, _⟩ := hex_conv d.1 d.2; ⟨i, e, P, hV, hE⟩) h,
    universal_of_conv _ (fun d => let ⟨i, _, e, P, hV, hE, _⟩ := tri_conv d.1 d.2; ⟨i, e, P, hV, hE⟩) h,
    universal_of_conv _ (fun d => let ⟨i, _, e, P, hV, hE, _⟩ := kag_conv d.1 d.2; ⟨i, e, P, hV, hE⟩) h⟩

/-- **The implication of VDMB07 Theorem 11's proof** for the hexagonal, triangular and Kagome lattices, conditional on
the cited efficient universality of the square lattice. -/
theorem theorem11FromSquare : Theorem11FromSquare := fun h =>
  ⟨effUniversal_of_conv _ 384 (fun d => hex_conv d.1 d.2) h,
    effUniversal_of_conv _ 384 (fun d => tri_conv d.1 d.2) h,
    effUniversal_of_conv _ 384 (fun d => kag_conv d.1 d.2) h⟩

end

end QCertBench.LATTICEUNIV
