module

public import Erdos91Nine.Basic
public import Erdos91Nine.Plane
public import Erdos91Nine.SimpleGraph

/-!
# Erdős Problem 91 (`n = 9`): non-uniqueness of optimal 9-point configurations

Establishes the proof-development results used by `Solution.lean` to prove
`Erdos91Nine.erdos_91_nine` (`¬ UniqueMinimizer 9`): `triGrid9Set_card_and_dists`,
`nona9Set_card_and_dists`, `not_dilationEquivSimilar_triGrid9_nona9`,
`four_le_distinctDistances_of_card_nine`, and `minimalDistinctDistances_nine_eq_four`
(`minimalDistinctDistances ℝ² 9 = 4`). `Solution.lean` assembles `IsOptimal triGrid9Set 9`
and `IsOptimal nona9Set 9` from these results to conclude `¬ UniqueMinimizer 9`.
-/

@[expose] public section

open Erdos91Nine.PlaneGeom Erdos91Nine.Graph

namespace Erdos91Nine

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `ℝ²` from Cartesian coordinates. -/
noncomputable def mkPt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

-- ### Section 1: Two non-similar 9-point configurations with ≤ 4 distinct distances

/-- Nine points of the triangular lattice (regular hexagon + center + two outer vertices adjacent to the hexagon). -/
noncomputable def triGrid9 : Fin 9 → Plane
  | ⟨0, _⟩ => mkPt 0 0
  | ⟨1, _⟩ => mkPt 1 0
  | ⟨2, _⟩ => mkPt (-1) 0
  | ⟨3, _⟩ => mkPt (1 / 2) (Real.sqrt 3 / 2)
  | ⟨4, _⟩ => mkPt (-1 / 2) (Real.sqrt 3 / 2)
  | ⟨5, _⟩ => mkPt (1 / 2) (-Real.sqrt 3 / 2)
  | ⟨6, _⟩ => mkPt (-1 / 2) (-Real.sqrt 3 / 2)
  | ⟨7, _⟩ => mkPt (3 / 2) (Real.sqrt 3 / 2)
  | ⟨8, _⟩ => mkPt 0 (Real.sqrt 3)

/-- The 9-point triangular-lattice patch as a `Finset`. -/
noncomputable def triGrid9Set : Finset Plane :=
  Finset.univ.image triGrid9

/-- The `k`-th vertex of the unit regular nonagon in `ℝ²`. -/
noncomputable def nona9 (k : Fin 9) : Plane :=
  mkPt (Real.cos (2 * Real.pi * (k : ℝ) / 9)) (Real.sin (2 * Real.pi * (k : ℝ) / 9))

/-- The 9 vertices of the unit regular nonagon as a `Finset`. -/
noncomputable def nona9Set : Finset Plane :=
  Finset.univ.image nona9

/-- Squared distance between two points constructed by `mkPt`. -/
lemma dist_sq_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [mkPt, Real.dist_eq]

/-- Squared Euclidean norm of `mkPt x y`. -/
lemma norm_sq_mkPt (x y : ℝ) :
    ‖mkPt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← dist_zero_right]
  have h0 : (0 : Plane) = mkPt 0 0 := by
    ext i; fin_cases i <;> simp [mkPt]
  rw [h0, dist_sq_mkPt]
  ring

/-- Integer lattice coordinates `(x_i, y_i)` representing `triGrid9 i` as `(x_i / 2, y_i * √3 / 2)`. -/
def triCoords : Fin 9 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (2, 0)
  | ⟨2, _⟩ => (-2, 0)
  | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (-1, 1)
  | ⟨5, _⟩ => (1, -1)
  | ⟨6, _⟩ => (-1, -1)
  | ⟨7, _⟩ => (3, 1)
  | ⟨8, _⟩ => (0, 2)

/-- Coordinate representation of `triGrid9 i` via `triCoords`. -/
lemma triGrid9_eq_mkPt (i : Fin 9) :
    triGrid9 i = mkPt ((triCoords i).1 / 2 : ℝ) ((triCoords i).2 * Real.sqrt 3 / 2) := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp [triGrid9, triCoords, mkPt]

/-- Exact integer `4 * dist²` between `triGrid9 i` and `triGrid9 j`. -/
def triDistSq (i j : Fin 9) : ℤ :=
  ((triCoords i).1 - (triCoords j).1) ^ 2 + 3 * ((triCoords i).2 - (triCoords j).2) ^ 2

/-- Identity `4 * dist (triGrid9 i) (triGrid9 j) ^ 2 = triDistSq i j`. -/
lemma four_mul_dist_sq_triGrid9 (i j : Fin 9) :
    4 * dist (triGrid9 i) (triGrid9 j) ^ 2 = (triDistSq i j : ℝ) := by
  rw [triGrid9_eq_mkPt i, triGrid9_eq_mkPt j, dist_sq_mkPt]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc 4 * (((triCoords i).1 / 2 - (triCoords j).1 / 2) ^ 2 +
        ((triCoords i).2 * Real.sqrt 3 / 2 - (triCoords j).2 * Real.sqrt 3 / 2) ^ 2)
      = ((triCoords i).1 - (triCoords j).1 : ℝ) ^ 2 +
          Real.sqrt 3 ^ 2 * ((triCoords i).2 - (triCoords j).2 : ℝ) ^ 2 := by ring
    _ = (triDistSq i j : ℝ) := by
      rw [h3]
      simp only [triDistSq]
      push_cast
      ring

/-- `triGrid9Set` has 9 distinct points and determines at most 4 distinct distances. -/
lemma triGrid9Set_card_and_dists :
    triGrid9Set.card = 9 ∧ distinctDistances triGrid9Set ≤ 4 := by
  have hne : ∀ i j : Fin 9, i ≠ j → triDistSq i j ≠ 0 := by decide
  have hvals : ∀ i j : Fin 9, i ≠ j →
      triDistSq i j = 4 ∨ triDistSq i j = 12 ∨ triDistSq i j = 16 ∨ triDistSq i j = 28 := by
    decide
  have hinj : Function.Injective triGrid9 := by
    intro i j hij
    by_contra hne_ij
    have h0 : 4 * dist (triGrid9 i) (triGrid9 j) ^ 2 = 0 := by simp [hij]
    rw [four_mul_dist_sq_triGrid9] at h0
    exact hne i j hne_ij (Int.cast_eq_zero.mp h0)
  constructor
  · rw [triGrid9Set, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  · unfold distinctDistances
    have hsub : distanceSet triGrid9Set ⊆ ({1, Real.sqrt 3, 2, Real.sqrt 7} : Finset ℝ) := by
      intro r hr
      simp only [distanceSet, triGrid9Set, Finset.mem_image, Finset.mem_offDiag] at hr
      rcases hr with ⟨⟨x, y⟩, ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, hxy⟩, rfl⟩
      have hij : i ≠ j := fun h => hxy (congrArg triGrid9 h)
      have h4 := four_mul_dist_sq_triGrid9 i j
      have hd_nn : 0 ≤ dist (triGrid9 i) (triGrid9 j) := dist_nonneg
      rcases hvals i j hij with h | h | h | h
      · rw [h] at h4
        push_cast at h4
        have : dist (triGrid9 i) (triGrid9 j) = 1 := by nlinarith
        simp [this]
      · rw [h] at h4
        push_cast at h4
        have hsq : dist (triGrid9 i) (triGrid9 j) ^ 2 = 3 := by linarith
        have : dist (triGrid9 i) (triGrid9 j) = Real.sqrt 3 := by
          rw [← hsq, Real.sqrt_sq hd_nn]
        simp [this]
      · rw [h] at h4
        push_cast at h4
        have : dist (triGrid9 i) (triGrid9 j) = 2 := by nlinarith
        simp [this]
      · rw [h] at h4
        push_cast at h4
        have hsq : dist (triGrid9 i) (triGrid9 j) ^ 2 = 7 := by linarith
        have : dist (triGrid9 i) (triGrid9 j) = Real.sqrt 7 := by
          rw [← hsq, Real.sqrt_sq hd_nn]
        simp [this]
    calc (distanceSet triGrid9Set).card
        ≤ ({1, Real.sqrt 3, 2, Real.sqrt 7} : Finset ℝ).card := Finset.card_le_card hsub
      _ ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp

/-- Squared distance formula between vertices of the unit regular nonagon. -/
lemma dist_sq_nona9 (i j : Fin 9) :
    dist (nona9 i) (nona9 j) ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 9) := by
  rw [nona9, nona9, dist_sq_mkPt]
  have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * (i : ℝ) / 9)
  have h2 := Real.cos_sq_add_sin_sq (2 * Real.pi * (j : ℝ) / 9)
  have hsub : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 9 =
      2 * Real.pi * (i : ℝ) / 9 - 2 * Real.pi * (j : ℝ) / 9 := by ring
  rw [hsub, Real.cos_sub]
  linarith

/-- For distinct indices `i ≠ j` in `Fin 9`, the nonagon chord squared distance matches step
`m ∈ {1, 2, 3, 4}`. -/
lemma dist_sq_nona9_mem (i j : Fin 9) (hij : i ≠ j) :
    ∃ m ∈ ({1, 2, 3, 4} : Finset ℕ),
      dist (nona9 i) (nona9 j) ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * (m : ℝ) / 9) := by
  have hstep : ∀ d : ℕ, 1 ≤ d → d ≤ 8 →
      ∃ m ∈ ({1, 2, 3, 4} : Finset ℕ),
        Real.cos (2 * Real.pi * (d : ℝ) / 9) = Real.cos (2 * Real.pi * (m : ℝ) / 9) := by
    intro d hd1 hd8
    by_cases hd4 : d ≤ 4
    · refine ⟨d, ?_, rfl⟩
      interval_cases d <;> simp
    · refine ⟨9 - d, ?_, ?_⟩
      · have : 5 ≤ d := by omega
        interval_cases d <;> simp
      · have hm : ((9 - d : ℕ) : ℝ) = 9 - (d : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hangle : 2 * Real.pi * (d : ℝ) / 9 =
            2 * Real.pi - 2 * Real.pi * ((9 - d : ℕ) : ℝ) / 9 := by
          rw [hm]; ring
        rw [hangle, Real.cos_two_pi_sub]
  rw [dist_sq_nona9]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · have hd1 : 1 ≤ (j : ℕ) - (i : ℕ) := by omega
    have hd8 : (j : ℕ) - (i : ℕ) ≤ 8 := by omega
    obtain ⟨m, hm, hcos⟩ := hstep ((j : ℕ) - (i : ℕ)) hd1 hd8
    refine ⟨m, hm, ?_⟩
    have hdiff : ((i : ℝ) - (j : ℝ)) = -(((j : ℕ) - (i : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le]; ring
    have hneg : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 9 =
        -(2 * Real.pi * (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) / 9) := by
      rw [hdiff]; ring
    rw [hneg, Real.cos_neg, hcos]
  · exact absurd (Fin.ext heq) hij
  · have hd1 : 1 ≤ (i : ℕ) - (j : ℕ) := by omega
    have hd8 : (i : ℕ) - (j : ℕ) ≤ 8 := by omega
    obtain ⟨m, hm, hcos⟩ := hstep ((i : ℕ) - (j : ℕ)) hd1 hd8
    refine ⟨m, hm, ?_⟩
    have hdiff : ((i : ℝ) - (j : ℝ)) = (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hgt.le]
    rw [hdiff, hcos]

/-- `nona9Set` has 9 distinct points and determines at most 4 distinct distances. -/
lemma nona9Set_card_and_dists :
    nona9Set.card = 9 ∧ distinctDistances nona9Set ≤ 4 := by
  have hcos_lt : ∀ m ∈ ({1, 2, 3, 4} : Finset ℕ),
      Real.cos (2 * Real.pi * (m : ℝ) / 9) < 1 := by
    intro m hm
    have hm_bounds : 1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> norm_num
    have hpi : 0 < Real.pi := Real.pi_pos
    have hx_pos : 0 < 2 * Real.pi * (m : ℝ) / 9 := by nlinarith
    have hx_lt : 2 * Real.pi * (m : ℝ) / 9 < 2 * Real.pi := by nlinarith
    have hle : Real.cos (2 * Real.pi * (m : ℝ) / 9) ≤ 1 := Real.cos_le_one _
    have hne1 : Real.cos (2 * Real.pi * (m : ℝ) / 9) ≠ 1 := by
      intro hcos
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hx_lt] at hcos
      linarith
    exact lt_of_le_of_ne hle hne1
  have hinj : Function.Injective nona9 := by
    intro i j hij
    by_contra hij_ne
    obtain ⟨m, hm, hsq⟩ := dist_sq_nona9_mem i j hij_ne
    have h0 : dist (nona9 i) (nona9 j) ^ 2 = 0 := by simp [hij]
    rw [hsq] at h0
    linarith [hcos_lt m hm]
  constructor
  · rw [nona9Set, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  · unfold distinctDistances
    let S4 : Finset ℝ := ({1, 2, 3, 4} : Finset ℕ).image
      (fun m : ℕ => Real.sqrt (2 - 2 * Real.cos (2 * Real.pi * (m : ℝ) / 9)))
    have hsub : distanceSet nona9Set ⊆ S4 := by
      intro r hr
      simp only [distanceSet, nona9Set, Finset.mem_image, Finset.mem_offDiag] at hr
      rcases hr with ⟨⟨x, y⟩, ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, hxy⟩, rfl⟩
      have hij : i ≠ j := fun h => hxy (congrArg nona9 h)
      obtain ⟨m, hm, hsq⟩ := dist_sq_nona9_mem i j hij
      refine Finset.mem_image.mpr ⟨m, hm, ?_⟩
      rw [← hsq, Real.sqrt_sq dist_nonneg]
    calc (distanceSet nona9Set).card
        ≤ S4.card := Finset.card_le_card hsub
      _ ≤ ({1, 2, 3, 4} : Finset ℕ).card := Finset.card_image_le
      _ = 4 := by decide

/-- `triGrid9Set` and `nona9Set` are not similar: `triGrid9Set` contains three distinct
metrically collinear points `(-1, 0), (0, 0), (1, 0)`, whereas all points of `nona9Set`
lie on the unit circle. -/
lemma not_dilationEquivSimilar_triGrid9_nona9 :
    ¬ DilationEquivSimilar triGrid9Set nona9Set := by
  rintro ⟨f, hf⟩
  have hmem_tri : ∀ i : Fin 9, triGrid9 i ∈ triGrid9Set := fun i =>
    Finset.mem_image_of_mem triGrid9 (Finset.mem_univ i)
  have hmem_nona : ∀ x ∈ triGrid9Set, f x ∈ nona9Set := by
    intro x hx
    have : f x ∈ (nona9Set : Set Plane) := by
      rw [← hf]
      exact Set.mem_image_of_mem f hx
    exact this
  let a := triGrid9 2
  let b := triGrid9 0
  let c := triGrid9 1
  have hab : a ≠ b := by
    intro h
    have h4 := four_mul_dist_sq_triGrid9 2 0
    have h0 : 4 * dist a b ^ 2 = 0 := by simp [h]
    rw [h4] at h0
    norm_num [triDistSq, triCoords] at h0
  have hbc : b ≠ c := by
    intro h
    have h4 := four_mul_dist_sq_triGrid9 0 1
    have h0 : 4 * dist b c ^ 2 = 0 := by simp [h]
    rw [h4] at h0
    norm_num [triDistSq, triCoords] at h0
  have htri_col : dist a b + dist b c = dist a c := by
    have h1 : dist a b = 1 := by
      have h4 : 4 * dist a b ^ 2 = 4 := by
        simpa [a, b, triDistSq, triCoords] using four_mul_dist_sq_triGrid9 2 0
      nlinarith [dist_nonneg (x := a) (y := b)]
    have h2 : dist b c = 1 := by
      have h4 : 4 * dist b c ^ 2 = 4 := by
        simpa [b, c, triDistSq, triCoords] using four_mul_dist_sq_triGrid9 0 1
      nlinarith [dist_nonneg (x := b) (y := c)]
    have h3 : dist a c = 2 := by
      have h4 : 4 * dist a c ^ 2 = 16 := by
        simpa [a, c, triDistSq, triCoords] using four_mul_dist_sq_triGrid9 2 1
      nlinarith [dist_nonneg (x := a) (y := c)]
    linarith
  have hcol_img : dist (f a) (f b) + dist (f b) (f c) = dist (f a) (f c) := by
    rw [Dilation.dist_eq, Dilation.dist_eq, Dilation.dist_eq, ← mul_add, htri_col]
  have hnorm_nona : ∀ x ∈ nona9Set, ‖x‖ = 1 := by
    intro x hx
    simp only [nona9Set, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨k, rfl⟩
    have hsq : ‖nona9 k‖ ^ 2 = 1 := by
      rw [nona9, norm_sq_mkPt, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (nona9 k)]
  exact not_dist_add_dist_eq_of_norm_eq_one
    (hnorm_nona (f a) (hmem_nona a (hmem_tri 2)))
    (hnorm_nona (f b) (hmem_nona b (hmem_tri 0)))
    (hnorm_nona (f c) (hmem_nona c (hmem_tri 1)))
    (fun h => hab (f.injective h))
    (fun h => hbc (f.injective h))
    hcol_img

/-- Upper bound `minimalDistinctDistances ℝ² 9 ≤ 4`. -/
lemma minimalDistinctDistances_nine_le_four :
    minimalDistinctDistances Plane 9 ≤ 4 := by
  calc minimalDistinctDistances Plane 9
      ≤ distinctDistances triGrid9Set :=
        Nat.sInf_le ⟨triGrid9Set, triGrid9Set_card_and_dists.1, rfl⟩
    _ ≤ 4 := triGrid9Set_card_and_dists.2

-- ### Section 2: Diameter graph dichotomy for 9 points

/-- Explicit triple of pairwise non-adjacent vertices in `C₇` avoiding `a` and `b`. -/
def fin7IndepThree (a b : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  if b - a = 1 ∨ b - a = 5 then (a + 2, a + 4, a + 6)
  else if b - a = 3 then (a + 1, a + 4, a + 6)
  else if b - a = 4 then (a + 1, a + 3, a + 6)
  else (a + 1, a + 3, a + 5)

/-- After forbidding at most two vertices `a, b` of `C₇`, there exist three pairwise
non-adjacent vertices in `Fin 7 \ {a, b}`. -/
lemma fin7_exists_indep_three (a b : Fin 7) :
    ∃ x y z : Fin 7,
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ z ≠ a ∧ z ≠ b ∧
      y ≠ x + 1 ∧ x ≠ y + 1 ∧ z ≠ y + 1 ∧ y ≠ z + 1 ∧ z ≠ x + 1 ∧ x ≠ z + 1 := by
  refine ⟨(fin7IndepThree a b).1, (fin7IndepThree a b).2.1, (fin7IndepThree a b).2.2, ?_⟩
  revert a b
  decide

/-- In any 9-point set `A ⊂ ℝ²` with maximum distance at most `D > 0`, either there is a
5-point subset `Q ⊆ A` with all pairwise distances `< D`, or the 9 points form a diameter
9-cycle `C₉` of edge length `D`. -/
lemma diam_exists_indep_five_or_c9 {A : Finset Plane} {D : ℝ}
    (hcard : A.card = 9) (hD : 0 < D)
    (hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    (∃ Q ⊆ A, Q.card = 5 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y < D) ∨
    (∃ v : Fin 9 → Plane, Function.Injective v ∧ (∀ i, v i ∈ A) ∧
      (∀ i : Fin 9, dist (v i) (v (i + 1)) = D)) := by
  classical
  let G : SimpleGraph Plane :=
    { Adj := fun x y => dist x y = D
      symm := ⟨fun _ _ h => by rwa [dist_comm]⟩
      loopless := ⟨fun x h => by simp only [dist_self] at h; linarith⟩ }
  by_cases hcyc : ∃ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → Plane),
      Function.Injective c ∧ (∀ i, c i ∈ A) ∧
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
  · rcases hcyc with ⟨n, hn3, c, hcinj, hcA, hcadj⟩
    have hn_le : n ≤ 9 := by
      have hsub : (Finset.univ.image c) ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hcA i
      have h1 : (Finset.univ.image c).card = n := by
        rw [Finset.card_image_of_injective Finset.univ hcinj, Finset.card_fin]
      have h2 := Finset.card_le_card hsub
      omega
    have hn_odd : n % 2 = 1 := by
      by_contra hne
      have hev : n % 2 = 0 := by omega
      obtain ⟨k, hnk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      subst hnk
      exact diam_no_even_cycle (by omega : 2 ≤ k) hD hcinj
        (fun i j => hle _ (hcA i) _ (hcA j)) hcadj
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hcadj' : ∀ i : Fin (2 * k + 1), dist (c i) (c (i + 1)) = D := by
      intro i
      have hidx : (i + 1 : Fin (2 * k + 1)) =
          ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
      rw [hidx]
      exact hcadj i
    let C : Finset Plane := Finset.univ.image c
    let U : Finset Plane := A \ C
    have hCA : C ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hcA i
    have hCcard : C.card = 2 * k + 1 := by
      rw [Finset.card_image_of_injective Finset.univ hcinj, Finset.card_fin]
    have hUcard : U.card = 9 - (2 * k + 1) := by
      have hsum : U.card + C.card = A.card := Finset.card_sdiff_add_card_eq_card hCA
      omega
    have hU_not_c : ∀ u ∈ U, ∀ i : Fin (2 * k + 1), u ≠ c i := by
      intro u hu i huc
      have huC : u ∈ C := by
        rw [huc]
        exact Finset.mem_image_of_mem c (Finset.mem_univ i)
      exact (Finset.mem_sdiff.mp hu).2 huC
    have hU_indep : ∀ u ∈ U, ∀ w ∈ U, dist u w < D := by
      intro u hu w hw
      refine lt_of_le_of_ne (hle u (Finset.sdiff_subset hu) w (Finset.sdiff_subset hw)) ?_
      intro heq
      exact diam_odd_cycle_outside_indep hk1 hD
        (hU_not_c u hu) (hU_not_c w hw) hcadj' heq
        (fun i => hle u (Finset.sdiff_subset hu) (c i) (hcA i))
        (fun i => hle w (Finset.sdiff_subset hw) (c i) (hcA i))
    have hU_unique : ∀ u ∈ U, ∀ i j : Fin (2 * k + 1),
        dist u (c i) = D → dist u (c j) = D → i = j := by
      intro u hu i j hi hj
      exact diam_odd_cycle_outside_unique hk1 hD hcinj
        (hU_not_c u hu) (fun a b => hle _ (hcA a) _ (hcA b))
        (fun a => hle u (Finset.sdiff_subset hu) (c a) (hcA a)) hcadj' hi hj
    have hC_nochord : ∀ i j : Fin (2 * k + 1),
        i ≠ j → j ≠ i + 1 → i ≠ j + 1 → dist (c i) (c j) < D := by
      intro i j hij h1 h2
      refine lt_of_le_of_ne (hle _ (hcA i) _ (hcA j)) ?_
      exact diam_odd_cycle_no_chord hk1 hD hcinj
        (fun a b => hle _ (hcA a) _ (hcA b)) hcadj' hij h1 h2
    let B : Finset (Fin (2 * k + 1)) :=
      Finset.univ.filter (fun i => ∃ u ∈ U, dist u (c i) = D)
    have hBcard : B.card ≤ U.card := by
      let f : Fin (2 * k + 1) → Plane := fun i =>
        if h : ∃ u ∈ U, dist u (c i) = D then Classical.choose h else c ⟨0, by omega⟩
      have hf_spec : ∀ i ∈ B, f i ∈ U ∧ dist (f i) (c i) = D := by
        intro i hi
        have h : ∃ u ∈ U, dist u (c i) = D := (Finset.mem_filter.mp hi).2
        simpa [f, h] using Classical.choose_spec h
      have hsub : B.image f ⊆ U := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        exact (hf_spec i hi).1
      have hinj : Set.InjOn f B := by
        intro i hi j hj hfeq
        have h1 := hf_spec i hi
        have h2 := hf_spec j hj
        rw [← hfeq] at h2
        exact hU_unique (f i) h1.1 i j h1.2 h2.2
      calc B.card = (B.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ U.card := Finset.card_le_card hsub
    have hnotB : ∀ i : Fin (2 * k + 1), i ∉ B → ∀ u ∈ U, dist u (c i) < D := by
      intro i hi u hu
      refine lt_of_le_of_ne (hle u (Finset.sdiff_subset hu) (c i) (hcA i)) ?_
      intro heq
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨u, hu, heq⟩⟩)
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · -- `n = 3`: `U.card = 6 ≥ 5`
      obtain ⟨Q, hQU, hQcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ U.card)
      left
      exact ⟨Q, hQU.trans Finset.sdiff_subset, hQcard,
        fun x hx y hy => hU_indep x (hQU hx) y (hQU hy)⟩
    · -- `n = 5`: `U.card = 4`, so some `i : Fin 5` has `i ∉ B`; take `insert (c i) U`
      have hex : ∃ i : Fin 5, i ∉ B := by
        by_contra h
        have hBuniv : B = Finset.univ := by
          ext i
          simp only [Finset.mem_univ, iff_true]
          by_contra hi
          exact h ⟨i, hi⟩
        have h5 : B.card = 5 := by rw [hBuniv]; simp
        omega
      obtain ⟨i, hi⟩ := hex
      left
      refine ⟨insert (c i) U, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact hcA i
        · exact Finset.sdiff_subset hxU
      · rw [Finset.card_insert_of_notMem (fun h => hU_not_c (c i) h i rfl)]
        omega
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hxU <;>
          rcases Finset.mem_insert.mp hy with rfl | hyU
        · simpa [dist_self] using hD
        · rw [dist_comm]; exact hnotB i hi y hyU
        · exact hnotB i hi x hxU
        · exact hU_indep x hxU y hyU
    · -- `n = 7`: `U.card = 2`, so `B.card ≤ 2`; pick 3 non-adjacent vertices in `Fin 7 \ B`
      have hB2 : ∃ a b : Fin 7, ∀ i ∈ B, i = a ∨ i = b := by
        rcases (by omega : B.card = 0 ∨ B.card = 1 ∨ B.card = 2) with h0 | h1 | h2
        · refine ⟨0, 0, fun i hi => ?_⟩
          rw [Finset.card_eq_zero.mp h0] at hi
          exact False.elim (Finset.notMem_empty i hi)
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
          refine ⟨a, a, fun i hi => ?_⟩
          rw [ha, Finset.mem_singleton] at hi
          exact Or.inl hi
        · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
          refine ⟨a, b, fun i hi => ?_⟩
          rw [hab, Finset.mem_insert, Finset.mem_singleton] at hi
          exact hi
      obtain ⟨a, b, hBab⟩ := hB2
      obtain ⟨x, y, z, hxy, hyz, hxz, hxa, hxb, hya, hyb, hza, hzb,
        hxy1, hxy2, hyz1, hyz2, hxz1, hxz2⟩ := fin7_exists_indep_three a b
      have hxB : x ∉ B := fun h => (hBab x h).elim hxa hxb
      have hyB : y ∉ B := fun h => (hBab y h).elim hya hyb
      have hzB : z ∉ B := fun h => (hBab z h).elim hza hzb
      left
      refine ⟨insert (c x) (insert (c y) (insert (c z) U)), ?_, ?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_insert] at hp
        rcases hp with rfl | rfl | rfl | hpU
        · exact hcA x
        · exact hcA y
        · exact hcA z
        · exact Finset.sdiff_subset hpU
      · have hzU : c z ∉ U := fun h => hU_not_c (c z) h z rfl
        have hyU : c y ∉ insert (c z) U := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hyz (hcinj h), fun h => hU_not_c (c y) h y rfl⟩
        have hxU : c x ∉ insert (c y) (insert (c z) U) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hxy (hcinj h), fun h => hxz (hcinj h),
            fun h => hU_not_c (c x) h x rfl⟩
        rw [Finset.card_insert_of_notMem hxU, Finset.card_insert_of_notMem hyU,
          Finset.card_insert_of_notMem hzU]
        omega
      · intro p hp q hq
        simp only [Finset.mem_insert] at hp hq
        rcases hp with rfl | rfl | rfl | hpU <;>
          rcases hq with rfl | rfl | rfl | hqU
        · simpa [dist_self] using hD
        · exact hC_nochord x y hxy hxy1 hxy2
        · exact hC_nochord x z hxz hxz1 hxz2
        · rw [dist_comm]; exact hnotB x hxB q hqU
        · exact hC_nochord y x hxy.symm hxy2 hxy1
        · simpa [dist_self] using hD
        · exact hC_nochord y z hyz hyz1 hyz2
        · rw [dist_comm]; exact hnotB y hyB q hqU
        · exact hC_nochord z x hxz.symm hxz2 hxz1
        · exact hC_nochord z y hyz.symm hyz2 hyz1
        · simpa [dist_self] using hD
        · rw [dist_comm]; exact hnotB z hzB q hqU
        · exact hnotB x hxB p hpU
        · exact hnotB y hyB p hpU
        · exact hnotB z hzB p hpU
        · exact hU_indep p hpU q hqU
    · -- `n = 9`: diameter 9-cycle
      right
      exact ⟨c, hcinj, hcA, hcadj'⟩
  · -- No cycle of length ≥ 3 in `A`: apply `forest_exists_indep_half`
    have hno : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → Plane),
        Function.Injective c → (∀ i, c i ∈ A) →
          (∀ i : Fin n, G.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False := by
      intro n hn c h1 h2 h3
      exact hcyc ⟨n, hn, c, h1, h2, h3⟩
    obtain ⟨I, hIA, hIcard, hIindep⟩ := forest_exists_indep_half G A hno
    obtain ⟨Q, hQI, hQcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ I.card)
    left
    refine ⟨Q, hQI.trans hIA, hQcard, ?_⟩
    intro x hx y hy
    exact lt_of_le_of_ne (hle x (hIA (hQI hx)) y (hIA (hQI hy)))
      (hIindep x (hQI hx) y (hQI hy))

-- ### Section 3: Five-point 2-distance rigidity and non-extendability of the regular pentagon

/-- Adjacency predicate for the 5-cycle `C₅` on `Fin 5`. -/
def isC5Edge (i j : Fin 5) : Prop :=
  j = i + 1 ∨ i = j + 1

instance : DecidableRel isC5Edge := fun i j => by
  unfold isC5Edge; infer_instance

/-- The `k`-th vertex of the unit-circle regular pentagon in `ℝ²`. -/
noncomputable def pentPt (k : Fin 5) : Plane :=
  mkPt (Real.cos (2 * Real.pi * (k : ℝ) / 5)) (Real.sin (2 * Real.pi * (k : ℝ) / 5))

/-- Linear polynomial `a + b * s` over `ℤ`. -/
abbrev Poly1 := ℤ × ℤ

/-- Quadratic polynomial `a + b * s + c * s²` over `ℤ`. -/
abbrev Poly2 := ℤ × ℤ × ℤ

/-- Cubic polynomial `a + b * s + c * s² + d * s³` over `ℤ`. -/
abbrev Poly3 := ℤ × ℤ × ℤ × ℤ

/-- Evaluate a `Poly1` at `s : ℝ`. -/
def eval1 (p : Poly1) (s : ℝ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * s

/-- Evaluate a `Poly2` at `s : ℝ`. -/
def eval2 (p : Poly2) (s : ℝ) : ℝ := (p.1 : ℝ) + (p.2.1 : ℝ) * s + (p.2.2 : ℝ) * s ^ 2

/-- Evaluate a `Poly3` at `s : ℝ`. -/
def eval3 (p : Poly3) (s : ℝ) : ℝ :=
  (p.1 : ℝ) + (p.2.1 : ℝ) * s + (p.2.2.1 : ℝ) * s ^ 2 + (p.2.2.2 : ℝ) * s ^ 3

/-- Encode a Boolean edge weight (`false ↦ 1`, `true ↦ s`) as a `Poly1`. -/
def bitLin (b : Bool) : Poly1 := if b then (0, 1) else (1, 0)

/-- Sum of two `Poly1`s. -/
def add1 (p q : Poly1) : Poly1 := (p.1 + q.1, p.2 + q.2)

/-- Difference of two `Poly1`s. -/
def sub1 (p q : Poly1) : Poly1 := (p.1 - q.1, p.2 - q.2)

/-- Double of a `Poly1`. -/
def double1 (p : Poly1) : Poly1 := (2 * p.1, 2 * p.2)

/-- Product of two `Poly1`s as a `Poly2`. -/
def mul11 (p q : Poly1) : Poly2 := (p.1 * q.1, p.1 * q.2 + p.2 * q.1, p.2 * q.2)

/-- Difference of two `Poly2`s. -/
def sub2 (p q : Poly2) : Poly2 := (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)

/-- Product of a `Poly1` and a `Poly2` as a `Poly3`. -/
def mul12 (p : Poly1) (q : Poly2) : Poly3 :=
  (p.1 * q.1, p.1 * q.2.1 + p.2 * q.1, p.1 * q.2.2 + p.2 * q.2.1, p.2 * q.2.2)

/-- Sum of two `Poly3`s. -/
def add3 (p q : Poly3) : Poly3 :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)

/-- Difference of two `Poly3`s. -/
def sub3 (p q : Poly3) : Poly3 :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2.1 - q.2.2.1, p.2.2.2 - q.2.2.2)

/-- Exact cubic coefficients of `cayleyMengerPoly` for 6 Boolean edge weights (`false ↦ 1`, `true ↦ s`). -/
def cmPoly4 (b01 b02 b03 b12 b13 b23 : Bool) : Poly3 :=
  let d01 := bitLin b01
  let d02 := bitLin b02
  let d03 := bitLin b03
  let d12 := bitLin b12
  let d13 := bitLin b13
  let d23 := bitLin b23
  let g11 := double1 d01
  let g22 := double1 d02
  let g33 := double1 d03
  let g12 := sub1 (add1 d01 d02) d12
  let g13 := sub1 (add1 d01 d03) d13
  let g23 := sub1 (add1 d02 d03) d23
  let t1 := mul12 g11 (sub2 (mul11 g22 g33) (mul11 g23 g23))
  let t2 := mul12 g12 (sub2 (mul11 g12 g33) (mul11 g23 g13))
  let t3 := mul12 g13 (sub2 (mul11 g12 g23) (mul11 g22 g13))
  add3 (sub3 t1 t2) t3

/-- `eval3 (cmPoly4 ...)` matches `cayleyMengerPoly` at `{1, s}`. -/
lemma eval3_cmPoly4 (s : ℝ) (b01 b02 b03 b12 b13 b23 : Bool) :
    eval3 (cmPoly4 b01 b02 b03 b12 b13 b23) s =
      cayleyMengerPoly
        (if b01 then s else 1) (if b02 then s else 1) (if b03 then s else 1)
        (if b12 then s else 1) (if b13 then s else 1) (if b23 then s else 1) := by
  have hbit : ∀ b : Bool, eval1 (bitLin b) s = if b then s else 1 := fun b => by
    cases b <;> simp [eval1, bitLin]
  have hadd1 : ∀ p q, eval1 (add1 p q) s = eval1 p s + eval1 q s := fun p q => by
    simp only [eval1, add1]; push_cast; ring
  have hsub1 : ∀ p q, eval1 (sub1 p q) s = eval1 p s - eval1 q s := fun p q => by
    simp only [eval1, sub1]; push_cast; ring
  have hdouble1 : ∀ p, eval1 (double1 p) s = 2 * eval1 p s := fun p => by
    simp only [eval1, double1]; push_cast; ring
  have hmul11 : ∀ p q, eval2 (mul11 p q) s = eval1 p s * eval1 q s := fun p q => by
    simp only [eval1, eval2, mul11]; push_cast; ring
  have hsub2 : ∀ p q, eval2 (sub2 p q) s = eval2 p s - eval2 q s := fun p q => by
    simp only [eval2, sub2]; push_cast; ring
  have hmul12 : ∀ p q, eval3 (mul12 p q) s = eval1 p s * eval2 q s := fun p q => by
    simp only [eval1, eval2, eval3, mul12]; push_cast; ring
  have hadd3 : ∀ p q, eval3 (add3 p q) s = eval3 p s + eval3 q s := fun p q => by
    simp only [eval3, add3]; push_cast; ring
  have hsub3 : ∀ p q, eval3 (sub3 p q) s = eval3 p s - eval3 q s := fun p q => by
    simp only [eval3, sub3]; push_cast; ring
  simp only [cmPoly4, cayleyMengerPoly, hadd3, hsub3, hmul12, hsub2, hmul11,
    hdouble1, hsub1, hadd1, hbit]

/-- Root class of a 2-colored `K₄` Cayley-Menger polynomial for `s > 1`:
`0` = no root `> 1`, `1` = `s = 2`, `2` = `s = 3`, `3` = `s² - 3s + 1 = 0`, `4` = `s² - 4s + 1 = 0`. -/
def k4RootClass (b01 b02 b03 b12 b13 b23 : Bool) : Fin 5 :=
  match cmPoly4 b01 b02 b03 b12 b13 b23 with
  | (0, 0, 8, -4) => 1
  | (0, 0, 6, -2) => 2
  | (0, 6, -2, 0) => 2
  | (-2, 4, 4, -2) => 3
  | (-2, 8, -2, 0) => 4
  | (0, -2, 8, -2) => 4
  | _ => 0

/-- All 64 Boolean 2-colorings of `K₄` produce one of 11 explicit cubic polynomials. -/
lemma cmPoly4_cases (b01 b02 b03 b12 b13 b23 : Bool) :
    cmPoly4 b01 b02 b03 b12 b13 b23 = (-4, 8, 0, 0) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (-2, 6, 0, 0) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (0, -2, 6, 0) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (0, 0, 0, 4) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (4, 0, 0, 0) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (0, 0, 8, -4) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (0, 0, 6, -2) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (0, 6, -2, 0) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (-2, 4, 4, -2) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (-2, 8, -2, 0) ∨
    cmPoly4 b01 b02 b03 b12 b13 b23 = (0, -2, 8, -2) := by
  cases b01 <;> cases b02 <;> cases b03 <;> cases b12 <;> cases b13 <;> cases b23 <;> decide

/-- If a 2-colored `K₄` has a vanishing Cayley-Menger polynomial at `s > 1`, then `s` satisfies
the root equation corresponding to `k4RootClass`. -/
lemma k4RootClass_spec {s : ℝ} (hs : 1 < s) (b01 b02 b03 b12 b13 b23 : Bool)
    (h0 : eval3 (cmPoly4 b01 b02 b03 b12 b13 b23) s = 0) :
    (k4RootClass b01 b02 b03 b12 b13 b23 = 1 ∧ s = 2) ∨
    (k4RootClass b01 b02 b03 b12 b13 b23 = 2 ∧ s = 3) ∨
    (k4RootClass b01 b02 b03 b12 b13 b23 = 3 ∧ s ^ 2 - 3 * s + 1 = 0) ∨
    (k4RootClass b01 b02 b03 b12 b13 b23 = 4 ∧ s ^ 2 - 4 * s + 1 = 0) := by
  rcases cmPoly4_cases b01 b02 b03 b12 b13 b23 with
    h | h | h | h | h | h | h | h | h | h | h
  · rw [h] at h0; simp only [eval3] at h0; push_cast at h0; nlinarith
  · rw [h] at h0; simp only [eval3] at h0; push_cast at h0; nlinarith
  · rw [h] at h0; simp only [eval3] at h0; push_cast at h0; nlinarith
  · rw [h] at h0; simp only [eval3] at h0; push_cast at h0; nlinarith [sq_nonneg s]
  · rw [h] at h0; simp only [eval3] at h0; push_cast at h0; linarith
  · left
    refine ⟨by simp [k4RootClass, h], ?_⟩
    rw [h] at h0; simp only [eval3] at h0; push_cast at h0
    have hfac : 4 * s ^ 2 * (2 - s) = 0 := by linarith
    have hs2 : 0 < 4 * s ^ 2 := by positivity
    nlinarith
  · right; left
    refine ⟨by simp [k4RootClass, h], ?_⟩
    rw [h] at h0; simp only [eval3] at h0; push_cast at h0
    have hfac : 2 * s ^ 2 * (3 - s) = 0 := by linarith
    have hs2 : 0 < 2 * s ^ 2 := by positivity
    nlinarith
  · right; left
    refine ⟨by simp [k4RootClass, h], ?_⟩
    rw [h] at h0; simp only [eval3] at h0; push_cast at h0
    have hfac : 2 * s * (3 - s) = 0 := by linarith
    nlinarith
  · right; right; left
    refine ⟨by simp [k4RootClass, h], ?_⟩
    rw [h] at h0; simp only [eval3] at h0; push_cast at h0
    have hfac : (-2 * (s + 1)) * (s ^ 2 - 3 * s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exact h2
  · right; right; right
    refine ⟨by simp [k4RootClass, h], ?_⟩
    rw [h] at h0; simp only [eval3] at h0; push_cast at h0
    linarith
  · right; right; right
    refine ⟨by simp [k4RootClass, h], ?_⟩
    rw [h] at h0; simp only [eval3] at h0; push_cast at h0
    have hfac : (-2 * s) * (s ^ 2 - 4 * s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exact h2

/-- Prepend a single least-significant bit `b` to `n`. -/
def consBit (b : Bool) (n : ℕ) : ℕ := 2 * n + if b then 1 else 0

/-- Bit `0` of `consBit b n` is `b`. -/
lemma consBit_testBit_zero (b : Bool) (n : ℕ) : (consBit b n).testBit 0 = b := by
  cases b <;> simp [consBit, Nat.testBit_zero]

/-- Bit `k + 1` of `consBit b n` is bit `k` of `n`. -/
lemma consBit_testBit_succ (b : Bool) (n k : ℕ) :
    (consBit b n).testBit (k + 1) = n.testBit k := by
  cases b <;> simp [consBit, Nat.testBit_succ]
  have : (2 * n + 1) / 2 = n := by omega
  rw [this]

/-- Bit index (in `0..9`) for an unordered pair of distinct vertices in `Fin 5`. -/
def k5EdgeBit (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 0, 4 | 4, 0 => 3
  | 1, 2 | 2, 1 => 4
  | 1, 3 | 3, 1 => 5
  | 1, 4 | 4, 1 => 6
  | 2, 3 | 3, 2 => 7
  | 2, 4 | 4, 2 => 8
  | _, _ => 9

/-- Read edge `(i, j)` of a 2-coloring of `K₅` encoded as `mask : Fin 1024`. -/
def k5Edge (mask : Fin 1024) (i j : Fin 5) : Bool :=
  mask.val.testBit (k5EdgeBit i j)

/-- Combine two 5-bit indices `(hi, lo) : Fin 32 × Fin 32` into `Fin 1024`. -/
def joinMask (hi lo : Fin 32) : Fin 1024 :=
  ⟨hi.val * 32 + lo.val, by omega⟩

/-- Encode a symmetric edge coloring `f : Fin 5 → Fin 5 → Bool` as a `Fin 1024` bitmask. -/
def mkK5Mask (f : Fin 5 → Fin 5 → Bool) : Fin 1024 :=
  ⟨consBit (f 0 1) (consBit (f 0 2) (consBit (f 0 3) (consBit (f 0 4)
    (consBit (f 1 2) (consBit (f 1 3) (consBit (f 1 4)
      (consBit (f 2 3) (consBit (f 2 4) (consBit (f 3 4) 0))))))))), by
    have hlt : ∀ b n m, n < m → consBit b n < 2 * m := fun b n m h => by
      cases b <;> simp [consBit] <;> omega
    exact hlt _ _ 512 (hlt _ _ 256 (hlt _ _ 128 (hlt _ _ 64 (hlt _ _ 32
      (hlt _ _ 16 (hlt _ _ 8 (hlt _ _ 4 (hlt _ _ 2 (hlt _ _ 1 (by omega))))))))))⟩

/-- Reading back from `mkK5Mask f` recovers `f i j` for any symmetric `f` and `i ≠ j`. -/
lemma k5Edge_mkK5Mask (f : Fin 5 → Fin 5 → Bool) (hsym : ∀ i j, f i j = f j i)
    (i j : Fin 5) (hij : i ≠ j) :
    k5Edge (mkK5Mask f) i j = f i j := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    dsimp only [k5Edge, mkK5Mask, k5EdgeBit]
    simp only [consBit_testBit_succ, consBit_testBit_zero]
    first | rfl | exact hsym _ _

/-- `K₄` root class of the 4-tuple `(a, b, c, d)` inside a `K₅` bitmask. -/
def k5QuadClass (mask : Fin 1024) (a b c d : Fin 5) : Fin 5 :=
  k4RootClass (k5Edge mask a b) (k5Edge mask a c) (k5Edge mask a d)
    (k5Edge mask b c) (k5Edge mask b d) (k5Edge mask c d)

/-- Whether all five `K₄` subsets of `K₅` encoded by `mask` have root class `r`. -/
def k5AllClass (mask : Fin 1024) (r : Fin 5) : Bool :=
  k5QuadClass mask 1 2 3 4 == r &&
  k5QuadClass mask 0 2 3 4 == r &&
  k5QuadClass mask 0 1 3 4 == r &&
  k5QuadClass mask 0 1 2 4 == r &&
  k5QuadClass mask 0 1 2 3 == r

/-- No 2-coloring of `K₅` has all five `K₄` subsets in root class `1` (`s = 2`). -/
lemma k5_no_class1 (mask : Fin 1024) : k5AllClass mask 1 = false := by
  have h : ∀ hi lo : Fin 32, k5AllClass (joinMask hi lo) 1 = false := by decide
  have heq : joinMask ⟨mask.val / 32, by omega⟩ ⟨mask.val % 32, by omega⟩ = mask := by
    ext; simp [joinMask]; omega
  rw [← heq]
  exact h _ _

/-- No 2-coloring of `K₅` has all five `K₄` subsets in root class `4` (`s² - 4s + 1 = 0`). -/
lemma k5_no_class4 (mask : Fin 1024) : k5AllClass mask 4 = false := by
  have h : ∀ hi lo : Fin 32, k5AllClass (joinMask hi lo) 4 = false := by decide
  have heq : joinMask ⟨mask.val / 32, by omega⟩ ⟨mask.val % 32, by omega⟩ = mask := by
    ext; simp [joinMask]; omega
  rw [← heq]
  exact h _ _

/-- Every 2-coloring of `K₅` with all five `K₄` subsets in root class `2` (`s = 3`) contains an
equilateral `true`-triangle `(a, b, c)` and two distinct vertices `u ≠ v` joined to `a, b, c` by
`false`-edges. -/
lemma k5_class2_dup (mask : Fin 1024) (hm : k5AllClass mask 2 = true) :
    ∃ a b c u v : Fin 5,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ u ≠ v ∧
      u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
      k5Edge mask a b = true ∧ k5Edge mask a c = true ∧ k5Edge mask b c = true ∧
      k5Edge mask u a = false ∧ k5Edge mask u b = false ∧ k5Edge mask u c = false ∧
      k5Edge mask v a = false ∧ k5Edge mask v b = false ∧ k5Edge mask v c = false := by
  have h : ∀ hi lo : Fin 32, k5AllClass (joinMask hi lo) 2 = true →
      ∃ a b c u v : Fin 5,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ u ≠ v ∧
        u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
        k5Edge (joinMask hi lo) a b = true ∧ k5Edge (joinMask hi lo) a c = true ∧
        k5Edge (joinMask hi lo) b c = true ∧
        k5Edge (joinMask hi lo) u a = false ∧ k5Edge (joinMask hi lo) u b = false ∧
        k5Edge (joinMask hi lo) u c = false ∧
        k5Edge (joinMask hi lo) v a = false ∧ k5Edge (joinMask hi lo) v b = false ∧
        k5Edge (joinMask hi lo) v c = false := by decide
  have heq : joinMask ⟨mask.val / 32, by omega⟩ ⟨mask.val % 32, by omega⟩ = mask := by
    ext; simp [joinMask]; omega
  rw [← heq] at hm ⊢
  exact h _ _ hm

/-- Every 2-coloring of `K₅` with all five `K₄` subsets in root class `3` (`s² - 3s + 1 = 0`)
admits a cyclic ordering `(0, b, c, d, e)` whose `C₅` edges are `false` and diagonals are `true`. -/
lemma k5_class3_c5 (mask : Fin 1024) (hm : k5AllClass mask 3 = true) :
    ∃ b c d e : Fin 5,
      (0 : Fin 5) ≠ b ∧ (0 : Fin 5) ≠ c ∧ (0 : Fin 5) ≠ d ∧ (0 : Fin 5) ≠ e ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      k5Edge mask 0 b = false ∧ k5Edge mask b c = false ∧ k5Edge mask c d = false ∧
      k5Edge mask d e = false ∧ k5Edge mask e 0 = false ∧
      k5Edge mask 0 c = true ∧ k5Edge mask 0 d = true ∧ k5Edge mask b d = true ∧
      k5Edge mask b e = true ∧ k5Edge mask c e = true := by
  have h : ∀ hi lo : Fin 32, k5AllClass (joinMask hi lo) 3 = true →
      ∃ b c d e : Fin 5,
        (0 : Fin 5) ≠ b ∧ (0 : Fin 5) ≠ c ∧ (0 : Fin 5) ≠ d ∧ (0 : Fin 5) ≠ e ∧
        b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
        k5Edge (joinMask hi lo) 0 b = false ∧ k5Edge (joinMask hi lo) b c = false ∧
        k5Edge (joinMask hi lo) c d = false ∧ k5Edge (joinMask hi lo) d e = false ∧
        k5Edge (joinMask hi lo) e 0 = false ∧
        k5Edge (joinMask hi lo) 0 c = true ∧ k5Edge (joinMask hi lo) 0 d = true ∧
        k5Edge (joinMask hi lo) b d = true ∧ k5Edge (joinMask hi lo) b e = true ∧
        k5Edge (joinMask hi lo) c e = true := by decide
  have heq : joinMask ⟨mask.val / 32, by omega⟩ ⟨mask.val % 32, by omega⟩ = mask := by
    ext; simp [joinMask]; omega
  rw [← heq] at hm ⊢
  exact h _ _ hm

/-- Any 5 points in `ℝ²` with pairwise squared distances in `{1, s}` (`s > 1`) satisfy
`s² - 3s + 1 = 0` and can be reordered so that edges of `C₅` have squared distance `1` and
non-edges have squared distance `s`. -/
lemma five_pts_two_dists_pentagon {p : Fin 5 → Plane} {s : ℝ}
    (hs : 1 < s)
    (hdist : ∀ i j : Fin 5, i ≠ j → dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s) :
    s ^ 2 - 3 * s + 1 = 0 ∧
      ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
        (isC5Edge i j → dist (p (σ i)) (p (σ j)) ^ 2 = 1) ∧
        (¬ isC5Edge i j → dist (p (σ i)) (p (σ j)) ^ 2 = s) := by
  classical
  let f : Fin 5 → Fin 5 → Bool := fun i j => decide (dist (p i) (p j) ^ 2 = s)
  have hfsym : ∀ i j, f i j = f j i := fun i j => by simp [f, dist_comm]
  let mask : Fin 1024 := mkK5Mask f
  have hdist_edge : ∀ i j : Fin 5, i ≠ j →
      dist (p i) (p j) ^ 2 = if k5Edge mask i j then s else 1 := by
    intro i j hij
    rw [k5Edge_mkK5Mask f hfsym i j hij]
    simp only [f]
    rcases hdist i j hij with h1 | hs'
    · simp [h1, hs.ne]
    · simp [hs']
  have hquad : ∀ a b c d : Fin 5,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (k5QuadClass mask a b c d = 1 ∧ s = 2) ∨
      (k5QuadClass mask a b c d = 2 ∧ s = 3) ∨
      (k5QuadClass mask a b c d = 3 ∧ s ^ 2 - 3 * s + 1 = 0) ∨
      (k5QuadClass mask a b c d = 4 ∧ s ^ 2 - 4 * s + 1 = 0) := by
    intro a b c d hab hac had hbc hbd hcd
    have hcm := cayleyMengerPoly_eq_zero (p a) (p b) (p c) (p d)
    rw [hdist_edge a b hab, hdist_edge a c hac, hdist_edge a d had,
      hdist_edge b c hbc, hdist_edge b d hbd, hdist_edge c d hcd,
      ← eval3_cmPoly4] at hcm
    exact k4RootClass_spec hs _ _ _ _ _ _ hcm
  have hq0 := hquad 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq1 := hquad 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq2 := hquad 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq3 := hquad 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq4 := hquad 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdisj : ∀ r : Fin 5,
      ((r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s ^ 2 - 3 * s + 1 = 0) ∨
        (r = 4 ∧ s ^ 2 - 4 * s + 1 = 0)) →
      (s = 2 → r = 1) ∧ (s = 3 → r = 2) ∧ (s ^ 2 - 3 * s + 1 = 0 → r = 3) ∧
        (s ^ 2 - 4 * s + 1 = 0 → r = 4) := by
    intro r hr
    rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      first | rfl | nlinarith
  rcases hq0 with ⟨hc0, hs2⟩ | ⟨hc0, hs3⟩ | ⟨hc0, hs_phi⟩ | ⟨hc0, hs4⟩
  · -- `s = 2`: impossible by `k5_no_class1`
    have hall : k5AllClass mask 1 = true := by
      simp only [k5AllClass, hc0, (hdisj _ hq1).1 hs2, (hdisj _ hq2).1 hs2,
        (hdisj _ hq3).1 hs2, (hdisj _ hq4).1 hs2, beq_self_eq_true, Bool.and_self]
    exact absurd hall (by simp [k5_no_class1 mask])
  · -- `s = 3`: impossible by `eq_of_dist_sq_eq_three`
    have hall : k5AllClass mask 2 = true := by
      simp only [k5AllClass, hc0, (hdisj _ hq1).2.1 hs3, (hdisj _ hq2).2.1 hs3,
        (hdisj _ hq3).2.1 hs3, (hdisj _ hq4).2.1 hs3, beq_self_eq_true, Bool.and_self]
    obtain ⟨a, b, c, u, v, hab, hac, hbc, huv, hua, hub, huc, hva, hvb, hvc,
      eab, eac, ebc, eua, eub, euc, eva, evb, evc⟩ := k5_class2_dup mask hall
    have hdet :
        ((p b).ofLp 0 - (p a).ofLp 0) * ((p c).ofLp 1 - (p a).ofLp 1) -
          ((p b).ofLp 1 - (p a).ofLp 1) * ((p c).ofLp 0 - (p a).ofLp 0) ≠ 0 := by
      intro h0
      have hsq := four_mul_plane_det_sq (p a) (p b) (p c)
      rw [h0, hdist_edge a b hab, hdist_edge a c hac, hdist_edge b c hbc,
        eab, eac, ebc, hs3] at hsq
      norm_num at hsq
    have hpu_pv : p u = p v :=
      eq_of_dist_sq_eq_three hdet
        (by rw [hdist_edge u a hua, hdist_edge v a hva, eua, eva])
        (by rw [hdist_edge u b hub, hdist_edge v b hvb, eub, evb])
        (by rw [hdist_edge u c huc, hdist_edge v c hvc, euc, evc])
    have h0 : dist (p u) (p v) ^ 2 = 0 := by simp [hpu_pv]
    rcases hdist u v huv with h1 | h2 <;> linarith
  · -- `s² - 3s + 1 = 0`: `C₅` ordering
    have hall : k5AllClass mask 3 = true := by
      simp only [k5AllClass, hc0, (hdisj _ hq1).2.2.1 hs_phi, (hdisj _ hq2).2.2.1 hs_phi,
        (hdisj _ hq3).2.2.1 hs_phi, (hdisj _ hq4).2.2.1 hs_phi, beq_self_eq_true, Bool.and_self]
    obtain ⟨b, c, d, e, h0b, h0c, h0d, h0e, hbc, hbd, hbe, hcd, hce, hde,
      e0b, ebc, ecd, ede, ee0, e0c, e0d, ebd, ebe, ece⟩ := k5_class3_c5 mask hall
    let g : Fin 5 → Fin 5 := ![0, b, c, d, e]
    have hginj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [g] at hij ⊢ <;>
        first | exact absurd hij h0b | exact absurd hij h0c | exact absurd hij h0d |
          exact absurd hij h0e | exact absurd hij hbc | exact absurd hij hbd |
          exact absurd hij hbe | exact absurd hij hcd | exact absurd hij hce |
          exact absurd hij hde | exact absurd hij.symm h0b | exact absurd hij.symm h0c |
          exact absurd hij.symm h0d | exact absurd hij.symm h0e | exact absurd hij.symm hbc |
          exact absurd hij.symm hbd | exact absurd hij.symm hbe | exact absurd hij.symm hcd |
          exact absurd hij.symm hce | exact absurd hij.symm hde
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    have hsym_e : ∀ x y : Fin 5, k5Edge mask x y = k5Edge mask y x := fun x y => by
      fin_cases x <;> fin_cases y <;> rfl
    have hfalse : ∀ i j : Fin 5, isC5Edge i j → k5Edge mask (g i) (g j) = false := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [isC5Edge] at hij <;>
        try (exfalso; revert hij; decide)
      all_goals
        simp only [g]
        first
          | exact e0b | exact ebc | exact ecd | exact ede | exact ee0
          | (rw [hsym_e]; exact e0b) | (rw [hsym_e]; exact ebc) | (rw [hsym_e]; exact ecd)
          | (rw [hsym_e]; exact ede) | (rw [hsym_e]; exact ee0)
    have htrue : ∀ i j : Fin 5, i ≠ j → ¬ isC5Edge i j → k5Edge mask (g i) (g j) = true := by
      intro i j hij hnc
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact absurd (by decide) hnc
          | (simp only [g]
             first
               | exact e0c | exact e0d | exact ebd | exact ebe | exact ece
               | (rw [hsym_e]; exact e0c) | (rw [hsym_e]; exact e0d) | (rw [hsym_e]; exact ebd)
               | (rw [hsym_e]; exact ebe) | (rw [hsym_e]; exact ece))
    refine ⟨hs_phi, σ, fun i j hij => ?_⟩
    have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
    rw [hdist_edge (σ i) (σ j) hne]
    exact ⟨fun hc => by simp [σ, hfalse i j hc], fun hnc => by simp [σ, htrue i j hij hnc]⟩
  · -- `s² - 4s + 1 = 0`: impossible by `k5_no_class4`
    have hall : k5AllClass mask 4 = true := by
      simp only [k5AllClass, hc0, (hdisj _ hq1).2.2.2 hs4, (hdisj _ hq2).2.2.2 hs4,
        (hdisj _ hq3).2.2.2 hs4, (hdisj _ hq4).2.2.2 hs4, beq_self_eq_true, Bool.and_self]
    exact absurd hall (by simp [k5_no_class4 mask])

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Defining quadratic identity `φ² = φ + 1`. -/
lemma phi_sq : phi ^ 2 = phi + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [phi]
  nlinarith

/-- Lower and upper bounds `1 < φ < 2`. -/
lemma phi_bounds : 1 < phi ∧ phi < 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  simp only [phi]
  constructor <;> nlinarith

/-- Exact value `cos (2π / 5) = (φ - 1) / 2`. -/
lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (phi - 1) / 2 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [phi]
  nlinarith

/-- Exact value `cos (4π / 5) = -φ / 2`. -/
lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -phi / 2 := by
  have h : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]
  simp only [phi]
  ring

/-- `pentPt ⟨n % 5, _⟩` agrees with `(cos (2πn/5), sin (2πn/5))` for every `n : ℕ`. -/
lemma pentPt_natCast (n : ℕ) :
    pentPt ⟨n % 5, Nat.mod_lt n (by omega)⟩ =
      mkPt (Real.cos (2 * Real.pi * (n : ℝ) / 5)) (Real.sin (2 * Real.pi * (n : ℝ) / 5)) := by
  have hdiv : (n : ℝ) = ((n % 5 : ℕ) : ℝ) + 5 * ((n / 5 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n 5).symm.trans (by ring)
  have hang : 2 * Real.pi * (n : ℝ) / 5 =
      2 * Real.pi * ((n % 5 : ℕ) : ℝ) / 5 + ((n / 5 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; ring
  simp only [pentPt, hang, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Every vertex of the unit regular pentagon lies on the unit circle. -/
lemma norm_sq_pentPt (k : Fin 5) : ‖pentPt k‖ ^ 2 = 1 := by
  rw [pentPt, norm_sq_mkPt, Real.cos_sq_add_sin_sq]

/-- Linear relation `pentPt (k + 2) + pentPt (k + 3) + φ • pentPt k = 0` for all `k : Fin 5`. -/
lemma pentPt_linear_rel (k : Fin 5) :
    pentPt (k + 2) + pentPt (k + 3) + phi • pentPt k = 0 := by
  have hk2 : k + 2 = ⟨(k.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; simp [Fin.val_add]
  have hk3 : k + 3 = ⟨(k.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; simp [Fin.val_add]
  rw [hk2, hk3, pentPt_natCast, pentPt_natCast]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / 5
  have h2 : 2 * Real.pi * ((k.val + 2 : ℕ) : ℝ) / 5 = θ + 4 * Real.pi / 5 := by
    push_cast; simp only [θ]; ring
  have h3 : 2 * Real.pi * ((k.val + 3 : ℕ) : ℝ) / 5 = (θ - 4 * Real.pi / 5) + 2 * Real.pi := by
    push_cast; simp only [θ]; ring
  rw [h2, h3, Real.cos_add_two_pi, Real.sin_add_two_pi]
  ext i
  fin_cases i
  · simp [pentPt, mkPt, θ]
    rw [Real.cos_add, Real.cos_sub, cos_four_pi_div_five]
    ring
  · simp [pentPt, mkPt, θ]
    rw [Real.sin_add, Real.sin_sub, cos_four_pi_div_five]
    ring

/-- Expansion of `dist x (pentPt k) ^ 2` via the inner product with `pentPt k`. -/
lemma dist_sq_pentPt_expand (x : Plane) (k : Fin 5) :
    dist x (pentPt k) ^ 2 = ‖x‖ ^ 2 + 1 - 2 * inner ℝ x (pentPt k) := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_sq_pentPt]
  ring

/-- Linear invariant `d(k+2) + d(k+3) + φ d(k) = (2 + φ)(‖x‖² + 1)` for `d(k) = dist x (pentPt k) ^ 2`. -/
lemma pentPt_dist_sq_rel (x : Plane) (k : Fin 5) :
    dist x (pentPt (k + 2)) ^ 2 + dist x (pentPt (k + 3)) ^ 2 + phi * dist x (pentPt k) ^ 2 =
      (2 + phi) * (‖x‖ ^ 2 + 1) := by
  rw [dist_sq_pentPt_expand, dist_sq_pentPt_expand, dist_sq_pentPt_expand]
  have h0 : inner ℝ x (pentPt (k + 2)) + inner ℝ x (pentPt (k + 3)) +
      phi * inner ℝ x (pentPt k) = 0 := by
    calc inner ℝ x (pentPt (k + 2)) + inner ℝ x (pentPt (k + 3)) +
          phi * inner ℝ x (pentPt k)
        = inner ℝ x (pentPt (k + 2) + pentPt (k + 3) + phi • pentPt k) := by
          rw [inner_add_right, inner_add_right, inner_smul_right]
      _ = inner ℝ x 0 := by rw [pentPt_linear_rel]
      _ = 0 := inner_zero_right x
  linarith

/-- Rotation of `ℝ²` by angle `-2π k₀ / 5`, mapping `pentPt (k + k₀)` to `pentPt k`. -/
noncomputable def rotPent (k₀ : Fin 5) (x : Plane) : Plane :=
  let c := Real.cos (2 * Real.pi * (k₀ : ℝ) / 5)
  let s := Real.sin (2 * Real.pi * (k₀ : ℝ) / 5)
  mkPt (c * x.ofLp 0 + s * x.ofLp 1) (-s * x.ofLp 0 + c * x.ofLp 1)

/-- `rotPent k₀` preserves squared Euclidean distances. -/
lemma dist_sq_rotPent (k₀ : Fin 5) (x y : Plane) :
    dist (rotPent k₀ x) (rotPent k₀ y) ^ 2 = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rotPent, mkPt, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  set c := Real.cos (2 * Real.pi * (k₀ : ℝ) / 5)
  set s := Real.sin (2 * Real.pi * (k₀ : ℝ) / 5)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  calc (c * x.ofLp 0 + s * x.ofLp 1 - (c * y.ofLp 0 + s * y.ofLp 1)) ^ 2 +
        (-s * x.ofLp 0 + c * x.ofLp 1 - (-s * y.ofLp 0 + c * y.ofLp 1)) ^ 2
      = (c ^ 2 + s ^ 2) * ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) := by ring
    _ = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by rw [hcs, one_mul]

/-- `rotPent k₀` sends `pentPt (k + k₀)` to `pentPt k`. -/
lemma rotPent_pentPt (k₀ k : Fin 5) : rotPent k₀ (pentPt (k + k₀)) = pentPt k := by
  have hk : k + k₀ = ⟨(k.val + k₀.val) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; simp [Fin.val_add]
  rw [hk, pentPt_natCast]
  set α : ℝ := 2 * Real.pi * (k : ℝ) / 5
  set β : ℝ := 2 * Real.pi * (k₀ : ℝ) / 5
  have hab : 2 * Real.pi * ((k.val + k₀.val : ℕ) : ℝ) / 5 = α + β := by
    push_cast; simp only [α, β]; ring
  rw [hab]
  ext i
  fin_cases i
  · simp [rotPent, pentPt, mkPt, α, β]
    have := Real.cos_sub (α + β) β
    rw [show α + β - β = α by ring] at this
    simp only [α, β] at this
    linarith
  · simp [rotPent, pentPt, mkPt, α, β]
    have := Real.sin_sub (α + β) β
    rw [show α + β - β = α by ring] at this
    simp only [α, β] at this
    linarith

/-- Squared distances from `rotPent k₀ x` to `pentPt k` equal those from `x` to `pentPt (k + k₀)`. -/
lemma dist_sq_rotPent_pentPt (k₀ k : Fin 5) (x : Plane) :
    dist (rotPent k₀ x) (pentPt k) ^ 2 = dist x (pentPt (k + k₀)) ^ 2 := by
  rw [← rotPent_pentPt k₀ k, dist_sq_rotPent]

/-- Equal distances to `pentPt 1` and `pentPt 4` force `x` onto the `x`-axis (`x.ofLp 1 = 0`). -/
lemma pentPt_y_eq_zero_of_dist_one_eq_four {x : Plane}
    (h : dist x (pentPt 1) ^ 2 = dist x (pentPt 4) ^ 2) : x.ofLp 1 = 0 := by
  rw [dist_sq_pentPt_expand, dist_sq_pentPt_expand] at h
  have hinner : inner ℝ x (pentPt 1) = inner ℝ x (pentPt 4) := by linarith
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hinner
  simp only [Real.inner_apply, pentPt, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one] at hinner
  have hv1 : ((1 : Fin 5) : ℝ) = 1 := by norm_num
  have hv4 : ((4 : Fin 5) : ℝ) = 4 := by norm_num
  rw [hv1, hv4] at hinner
  have h1 : 2 * Real.pi * 1 / 5 = 2 * Real.pi / 5 := by ring
  have h4 : 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
  rw [h1, h4, Real.cos_two_pi_sub, Real.sin_two_pi_sub] at hinner
  have hsin : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hmul : 2 * x.ofLp 1 * Real.sin (2 * Real.pi / 5) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h2x | hsin0
  · linarith
  · linarith

/-- Equal distances to `pentPt 0`, `pentPt 1`, and `pentPt 4` force `x = 0`. -/
lemma pentPt_eq_zero_of_dist_eq {x : Plane}
    (h1 : dist x (pentPt 1) ^ 2 = dist x (pentPt 0) ^ 2)
    (h4 : dist x (pentPt 4) ^ 2 = dist x (pentPt 0) ^ 2) : x = 0 := by
  have hy : x.ofLp 1 = 0 := pentPt_y_eq_zero_of_dist_one_eq_four (h1.trans h4.symm)
  rw [dist_sq_pentPt_expand, dist_sq_pentPt_expand] at h1
  have hinner : inner ℝ x (pentPt 1) = inner ℝ x (pentPt 0) := by linarith
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hinner
  simp only [Real.inner_apply, pentPt, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one,
    hy, zero_mul, add_zero] at hinner
  have hv0 : ((0 : Fin 5) : ℝ) = 0 := by norm_num
  have hv1 : ((1 : Fin 5) : ℝ) = 1 := by norm_num
  rw [hv0, hv1] at hinner
  have h0 : 2 * Real.pi * 0 / 5 = 0 := by ring
  have h1' : 2 * Real.pi * 1 / 5 = 2 * Real.pi / 5 := by ring
  rw [h0, h1', Real.cos_zero, cos_two_pi_div_five] at hinner
  have hphi := phi_bounds
  have hx : x.ofLp 0 = 0 := by nlinarith
  ext i
  fin_cases i <;> simp [hx, hy]

/-- Elements of `ℤ[φ]`, where `(p, q)` represents `p + q * φ`. -/
abbrev ZPhi := ℤ × ℤ

/-- Real evaluation of `z : ZPhi`. -/
noncomputable def evalZPhi (z : ZPhi) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * phi

/-- Addition in `ℤ[φ]`. -/
def zphiAdd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)

/-- Subtraction in `ℤ[φ]`. -/
def zphiSub (x y : ZPhi) : ZPhi := (x.1 - y.1, x.2 - y.2)

/-- Negation in `ℤ[φ]`. -/
def zphiNeg (x : ZPhi) : ZPhi := (-x.1, -x.2)

/-- Multiplication in `ℤ[φ]` using `φ² = φ + 1`. -/
def zphiMul (x y : ZPhi) : ZPhi :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- Exact decidable positivity test for `p + q * φ > 0`. -/
def zphiPos (z : ZPhi) : Bool :=
  let A := 2 * z.1 + z.2
  let B := z.2
  if A ≥ 0 ∧ B ≥ 0 then decide (A > 0 ∨ B > 0)
  else if A ≤ 0 ∧ B ≤ 0 then false
  else if A > 0 then decide (A * A > 5 * B * B)
  else decide (5 * B * B > A * A)

/-- Decidable zero test in `ℤ[φ]` derived from `zphiPos`. -/
def zphiIsZero (z : ZPhi) : Bool := !zphiPos z && !zphiPos (zphiNeg z)

/-- Homomorphism laws for `evalZPhi`. -/
lemma evalZPhi_add (x y : ZPhi) : evalZPhi (zphiAdd x y) = evalZPhi x + evalZPhi y := by
  simp only [evalZPhi, zphiAdd]; push_cast; ring

/-- `evalZPhi` preserves subtraction. -/
lemma evalZPhi_sub (x y : ZPhi) : evalZPhi (zphiSub x y) = evalZPhi x - evalZPhi y := by
  simp only [evalZPhi, zphiSub]; push_cast; ring

/-- `evalZPhi` preserves negation. -/
lemma evalZPhi_neg (x : ZPhi) : evalZPhi (zphiNeg x) = -evalZPhi x := by
  simp only [evalZPhi, zphiNeg]; push_cast; ring

/-- `evalZPhi` preserves multiplication. -/
lemma evalZPhi_mul (x y : ZPhi) : evalZPhi (zphiMul x y) = evalZPhi x * evalZPhi y := by
  simp only [evalZPhi, zphiMul]; push_cast
  calc (x.1 : ℝ) * y.1 + x.2 * y.2 + (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) * phi
      = x.1 * y.1 + (x.1 * y.2 + x.2 * y.1) * phi + x.2 * y.2 * (phi + 1) := by ring
    _ = x.1 * y.1 + (x.1 * y.2 + x.2 * y.1) * phi + x.2 * y.2 * phi ^ 2 := by rw [phi_sq]
    _ = (x.1 + x.2 * phi) * (y.1 + y.2 * phi) := by ring

/-- Soundness of `zphiPos = true`: `evalZPhi z > 0`. -/
lemma zphiPos_pos {z : ZPhi} (h : zphiPos z = true) : 0 < evalZPhi z := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  set A : ℤ := 2 * z.1 + z.2
  set B : ℤ := z.2
  have heval : 2 * evalZPhi z = (A : ℝ) + (B : ℝ) * Real.sqrt 5 := by
    simp only [evalZPhi, phi, A, B]; push_cast; ring
  dsimp only [zphiPos] at h
  change (if A ≥ 0 ∧ B ≥ 0 then decide (A > 0 ∨ B > 0)
    else if A ≤ 0 ∧ B ≤ 0 then false
    else if A > 0 then decide (A * A > 5 * B * B)
    else decide (5 * B * B > A * A)) = true at h
  split_ifs at h with h1 h2 h3
  · have h1' : 0 < A ∨ 0 < B := of_decide_eq_true h
    have hA : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast h1.1
    have hB : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h1.2
    rcases h1' with hA' | hB'
    · have : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA'
      nlinarith
    · have : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB'
      nlinarith
  · have hsq : 5 * B * B < A * A := of_decide_eq_true h
    have hsqR : 5 * (B : ℝ) ^ 2 < (A : ℝ) ^ 2 := by
      have : (5 : ℝ) * (B : ℝ) * (B : ℝ) < (A : ℝ) * (A : ℝ) := by exact_mod_cast hsq
      nlinarith
    have hA : (0 : ℝ) < (A : ℝ) := by exact_mod_cast h3
    have hB : (B : ℝ) < 0 := by
      have : B < 0 := by omega
      exact_mod_cast this
    have hdiff : 0 < (A : ℝ) - (B : ℝ) * Real.sqrt 5 := by nlinarith
    have hprod :
        ((A : ℝ) + (B : ℝ) * Real.sqrt 5) * ((A : ℝ) - (B : ℝ) * Real.sqrt 5) =
          (A : ℝ) ^ 2 - 5 * (B : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have hsq : A * A < 5 * B * B := of_decide_eq_true h
    have hsqR : (A : ℝ) ^ 2 < 5 * (B : ℝ) ^ 2 := by
      have : (A : ℝ) * (A : ℝ) < (5 : ℝ) * (B : ℝ) * (B : ℝ) := by exact_mod_cast hsq
      nlinarith
    have hA : (A : ℝ) < 0 := by
      have : A < 0 := by omega
      exact_mod_cast this
    have hB : (0 : ℝ) < (B : ℝ) := by
      have : 0 < B := by omega
      exact_mod_cast this
    have hdiff : 0 < (B : ℝ) * Real.sqrt 5 - (A : ℝ) := by nlinarith
    have hprod :
        ((A : ℝ) + (B : ℝ) * Real.sqrt 5) * ((B : ℝ) * Real.sqrt 5 - (A : ℝ)) =
          5 * (B : ℝ) ^ 2 - (A : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- Soundness of `zphiPos = false`: `evalZPhi z ≤ 0`. -/
lemma zphiPos_nonpos {z : ZPhi} (h : zphiPos z = false) : evalZPhi z ≤ 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  set A : ℤ := 2 * z.1 + z.2
  set B : ℤ := z.2
  have heval : 2 * evalZPhi z = (A : ℝ) + (B : ℝ) * Real.sqrt 5 := by
    simp only [evalZPhi, phi, A, B]; push_cast; ring
  dsimp only [zphiPos] at h
  change (if A ≥ 0 ∧ B ≥ 0 then decide (A > 0 ∨ B > 0)
    else if A ≤ 0 ∧ B ≤ 0 then false
    else if A > 0 then decide (A * A > 5 * B * B)
    else decide (5 * B * B > A * A)) = false at h
  split_ifs at h with h1 h2 h3
  · have h1' : ¬ (0 < A ∨ 0 < B) := of_decide_eq_false h
    have hA0 : (A : ℝ) = 0 := by
      have : A = 0 := by omega
      exact_mod_cast this
    have hB0 : (B : ℝ) = 0 := by
      have : B = 0 := by omega
      exact_mod_cast this
    rw [hA0, hB0] at heval
    linarith
  · have hA : (A : ℝ) ≤ 0 := by exact_mod_cast h2.1
    have hB : (B : ℝ) ≤ 0 := by exact_mod_cast h2.2
    nlinarith
  · have hsq : ¬ (5 * B * B < A * A) := of_decide_eq_false h
    have hsqR : (A : ℝ) ^ 2 ≤ 5 * (B : ℝ) ^ 2 := by
      have : (A : ℝ) * (A : ℝ) ≤ (5 : ℝ) * (B : ℝ) * (B : ℝ) := by
        exact_mod_cast (show A * A ≤ 5 * B * B by omega)
      nlinarith
    have hA : (0 : ℝ) < (A : ℝ) := by exact_mod_cast h3
    have hB : (B : ℝ) < 0 := by
      have : B < 0 := by omega
      exact_mod_cast this
    have hdiff : 0 < (A : ℝ) - (B : ℝ) * Real.sqrt 5 := by nlinarith
    have hprod :
        ((A : ℝ) + (B : ℝ) * Real.sqrt 5) * ((A : ℝ) - (B : ℝ) * Real.sqrt 5) =
          (A : ℝ) ^ 2 - 5 * (B : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have hsq : ¬ (A * A < 5 * B * B) := of_decide_eq_false h
    have hsqR : 5 * (B : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by
      have : (5 : ℝ) * (B : ℝ) * (B : ℝ) ≤ (A : ℝ) * (A : ℝ) := by
        exact_mod_cast (show 5 * B * B ≤ A * A by omega)
      nlinarith
    have hA : (A : ℝ) < 0 := by
      have : A < 0 := by omega
      exact_mod_cast this
    have hB : (0 : ℝ) < (B : ℝ) := by
      have : 0 < B := by omega
      exact_mod_cast this
    have hdiff : 0 < (B : ℝ) * Real.sqrt 5 - (A : ℝ) := by nlinarith
    have hprod :
        ((A : ℝ) + (B : ℝ) * Real.sqrt 5) * ((B : ℝ) * Real.sqrt 5 - (A : ℝ)) =
          5 * (B : ℝ) ^ 2 - (A : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- If `evalZPhi z > 0` then `zphiPos z = true`. -/
lemma zphiPos_of_pos {z : ZPhi} (h : 0 < evalZPhi z) : zphiPos z = true := by
  cases hz : zphiPos z
  · linarith [zphiPos_nonpos hz]
  · rfl

/-- If `evalZPhi z = 0` then `zphiIsZero z = true`. -/
lemma zphiIsZero_of_eq_zero {z : ZPhi} (h : evalZPhi z = 0) : zphiIsZero z = true := by
  have h1 : zphiPos z = false := by
    cases hz : zphiPos z
    · rfl
    · linarith [zphiPos_pos hz]
  have h2 : zphiPos (zphiNeg z) = false := by
    cases hz : zphiPos (zphiNeg z)
    · rfl
    · have := zphiPos_pos hz
      rw [evalZPhi_neg] at this
      linarith
  simp [zphiIsZero, h1, h2]

/-- Coefficient of `T` in `{3 - φ, 2 + φ, T}` indexed by `Fin 3`. -/
def pentValCoef (v : Fin 3) : ZPhi := if v = 2 then (1, 0) else (0, 0)

/-- Constant `ℤ[φ]` part of `{3 - φ, 2 + φ, T}` indexed by `Fin 3`. -/
def pentValConst (v : Fin 3) : ZPhi :=
  if v = 0 then (3, -1) else if v = 1 then (2, 1) else (0, 0)

/-- Coefficient of `T` in `d(k+2) + d(k+3) + φ d(k)` for choice tuple `c : Fin 5 → Fin 3`. -/
def pentLinCoef (c : Fin 5 → Fin 3) (k : Fin 5) : ZPhi :=
  zphiAdd (zphiAdd (pentValCoef (c (k + 2))) (pentValCoef (c (k + 3))))
    (zphiMul (0, 1) (pentValCoef (c k)))

/-- Constant `ℤ[φ]` part of `d(k+2) + d(k+3) + φ d(k)` for choice tuple `c : Fin 5 → Fin 3`. -/
def pentLinConst (c : Fin 5 → Fin 3) (k : Fin 5) : ZPhi :=
  zphiAdd (zphiAdd (pentValConst (c (k + 2))) (pentValConst (c (k + 3))))
    (zphiMul (0, 1) (pentValConst (c k)))

/-- Compatibility of a single linear constraint `P * T = Q` with `T > 2 + φ`. -/
def pentPairCompat (P Q : ZPhi) : Bool :=
  if zphiPos P then zphiPos (zphiSub Q (zphiMul P (2, 1)))
  else if zphiPos (zphiNeg P) then zphiPos (zphiSub (zphiMul P (2, 1)) Q)
  else zphiIsZero Q

/-- Compatibility filter for a 5-tuple `(c0, c1, c2, c3, c4) : Fin 3` against the four equations
`L(0) = L(j)` (`j = 1, 2, 3, 4`) and their six cross-consistency relations. -/
def pentTupleCompat (c0 c1 c2 c3 c4 : Fin 3) : Bool :=
  let c : Fin 5 → Fin 3 := ![c0, c1, c2, c3, c4]
  let P1 := zphiSub (pentLinCoef c 0) (pentLinCoef c 1)
  let Q1 := zphiSub (pentLinConst c 1) (pentLinConst c 0)
  let P2 := zphiSub (pentLinCoef c 0) (pentLinCoef c 2)
  let Q2 := zphiSub (pentLinConst c 2) (pentLinConst c 0)
  let P3 := zphiSub (pentLinCoef c 0) (pentLinCoef c 3)
  let Q3 := zphiSub (pentLinConst c 3) (pentLinConst c 0)
  let P4 := zphiSub (pentLinCoef c 0) (pentLinCoef c 4)
  let Q4 := zphiSub (pentLinConst c 4) (pentLinConst c 0)
  pentPairCompat P1 Q1 && pentPairCompat P2 Q2 &&
  pentPairCompat P3 Q3 && pentPairCompat P4 Q4 &&
  zphiIsZero (zphiSub (zphiMul P1 Q2) (zphiMul P2 Q1)) &&
  zphiIsZero (zphiSub (zphiMul P1 Q3) (zphiMul P3 Q1)) &&
  zphiIsZero (zphiSub (zphiMul P1 Q4) (zphiMul P4 Q1)) &&
  zphiIsZero (zphiSub (zphiMul P2 Q3) (zphiMul P3 Q2)) &&
  zphiIsZero (zphiSub (zphiMul P2 Q4) (zphiMul P4 Q2)) &&
  zphiIsZero (zphiSub (zphiMul P3 Q4) (zphiMul P4 Q3))

/-- Every compatible 5-tuple over `Fin 3` is either constant or a cyclic shift of
`![2, 1, 0, 0, 1]` or `![0, 1, 2, 2, 1]`. -/
lemma pentTupleCompat_classify (c0 c1 c2 c3 c4 : Fin 3)
    (h : pentTupleCompat c0 c1 c2 c3 c4 = true) :
    (c1 = c0 ∧ c4 = c0) ∨
    (∃ k₀ : Fin 5, ∀ k : Fin 5, ![c0, c1, c2, c3, c4] (k + k₀) = ![2, 1, 0, 0, 1] k) ∨
    (∃ k₀ : Fin 5, ∀ k : Fin 5, ![c0, c1, c2, c3, c4] (k + k₀) = ![0, 1, 2, 2, 1] k) := by
  revert c0 c1 c2 c3 c4 h
  decide

/-- Soundness of `pentPairCompat`: if `evalZPhi P * T = evalZPhi Q` with `2 + φ < T`, then
`pentPairCompat P Q = true`. -/
lemma pentPairCompat_of_eq {P Q : ZPhi} {T : ℝ}
    (hT : 2 + phi < T) (heq : evalZPhi P * T = evalZPhi Q) :
    pentPairCompat P Q = true := by
  have hb : evalZPhi (2, 1) = 2 + phi := by simp [evalZPhi]
  unfold pentPairCompat
  split_ifs with hpos hneg
  · have hP : 0 < evalZPhi P := zphiPos_pos hpos
    apply zphiPos_of_pos
    rw [evalZPhi_sub, evalZPhi_mul, hb]
    nlinarith
  · have hP : evalZPhi P < 0 := by
      have := zphiPos_pos hneg
      rw [evalZPhi_neg] at this
      linarith
    apply zphiPos_of_pos
    rw [evalZPhi_sub, evalZPhi_mul, hb]
    nlinarith
  · have hP1 : evalZPhi P ≤ 0 := zphiPos_nonpos (Bool.eq_false_iff.mpr hpos)
    have hP2 : 0 ≤ evalZPhi P := by
      have := zphiPos_nonpos (Bool.eq_false_iff.mpr hneg)
      rw [evalZPhi_neg] at this
      linarith
    have hP0 : evalZPhi P = 0 := le_antisymm hP1 hP2
    apply zphiIsZero_of_eq_zero
    rw [← heq, hP0, zero_mul]

/-- No point in `ℝ²` has squared distances to all five vertices of the unit-circle regular
pentagon lying in `{3 - φ, 2 + φ, T}` for any `T > 2 + φ` (where `φ = (1 + √5) / 2`). -/
lemma no_ext_of_unit_pentagon {T : ℝ}
    (hT : 2 + (1 + Real.sqrt 5) / 2 < T) (x : Plane) :
    ¬ (∀ k : Fin 5,
        dist x (pentPt k) ^ 2 = 3 - (1 + Real.sqrt 5) / 2 ∨
        dist x (pentPt k) ^ 2 = 2 + (1 + Real.sqrt 5) / 2 ∨
        dist x (pentPt k) ^ 2 = T) := by
  intro hall
  have hT' : 2 + phi < T := hT
  let c : Fin 5 → Fin 3 := fun k =>
    if dist x (pentPt k) ^ 2 = 3 - phi then 0
    else if dist x (pentPt k) ^ 2 = 2 + phi then 1
    else 2
  have hc_eq : ∀ k : Fin 5,
      dist x (pentPt k) ^ 2 =
        evalZPhi (pentValCoef (c k)) * T + evalZPhi (pentValConst (c k)) := by
    intro k
    have hk := hall k
    dsimp only [c]
    split_ifs with h0 h1
    · rw [h0]; simp [pentValCoef, pentValConst, evalZPhi]; ring
    · rw [h1]; simp [pentValCoef, pentValConst, evalZPhi]
    · rcases hk with h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · rw [h]; simp [pentValCoef, pentValConst, evalZPhi]
  have hL : ∀ k : Fin 5,
      evalZPhi (pentLinCoef c k) * T + evalZPhi (pentLinConst c k) =
        (2 + phi) * (‖x‖ ^ 2 + 1) := by
    intro k
    have hrel := pentPt_dist_sq_rel x k
    rw [hc_eq (k + 2), hc_eq (k + 3), hc_eq k] at hrel
    have hphi_z : evalZPhi (0, 1) = phi := by simp [evalZPhi]
    simp only [pentLinCoef, pentLinConst, evalZPhi_add, evalZPhi_mul, hphi_z]
    linarith
  have hpair : ∀ j : Fin 5,
      evalZPhi (zphiSub (pentLinCoef c 0) (pentLinCoef c j)) * T =
        evalZPhi (zphiSub (pentLinConst c j) (pentLinConst c 0)) := by
    intro j
    rw [evalZPhi_sub, evalZPhi_sub]
    linarith [hL 0, hL j]
  have hcross : ∀ i j : Fin 5,
      zphiIsZero (zphiSub
        (zphiMul (zphiSub (pentLinCoef c 0) (pentLinCoef c i))
          (zphiSub (pentLinConst c j) (pentLinConst c 0)))
        (zphiMul (zphiSub (pentLinCoef c 0) (pentLinCoef c j))
          (zphiSub (pentLinConst c i) (pentLinConst c 0)))) = true := by
    intro i j
    apply zphiIsZero_of_eq_zero
    rw [evalZPhi_sub, evalZPhi_mul, evalZPhi_mul, ← hpair i, ← hpair j]
    ring
  have hc_vec : c = ![c 0, c 1, c 2, c 3, c 4] := by
    ext k; fin_cases k <;> rfl
  have hcompat : pentTupleCompat (c 0) (c 1) (c 2) (c 3) (c 4) = true := by
    simp only [pentTupleCompat, ← hc_vec]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact pentPairCompat_of_eq hT' (hpair 1)
    · exact pentPairCompat_of_eq hT' (hpair 2)
    · exact pentPairCompat_of_eq hT' (hpair 3)
    · exact pentPairCompat_of_eq hT' (hpair 4)
    · exact hcross 1 2
    · exact hcross 1 3
    · exact hcross 1 4
    · exact hcross 2 3
    · exact hcross 2 4
    · exact hcross 3 4
  have hphi := phi_bounds
  have hpsq := phi_sq
  rcases pentTupleCompat_classify (c 0) (c 1) (c 2) (c 3) (c 4) hcompat with
    ⟨h1, h4⟩ | ⟨k₀, hshift⟩ | ⟨k₀, hshift⟩
  · -- Constant case (`c 1 = c 0` and `c 4 = c 0`) → `x = 0`, contradicting `dist 0 (pentPt 0)² = 1`
    have hd1 : dist x (pentPt 1) ^ 2 = dist x (pentPt 0) ^ 2 := by
      rw [hc_eq 1, hc_eq 0, h1]
    have hd4 : dist x (pentPt 4) ^ 2 = dist x (pentPt 0) ^ 2 := by
      rw [hc_eq 4, hc_eq 0, h4]
    have hx0 : x = 0 := pentPt_eq_zero_of_dist_eq hd1 hd4
    have h0 : dist x (pentPt 0) ^ 2 = 1 := by
      rw [hx0, dist_zero_left, norm_sq_pentPt]
    rcases hall 0 with h | h | h
    · change dist x (pentPt 0) ^ 2 = 3 - phi at h; linarith
    · change dist x (pentPt 0) ^ 2 = 2 + phi at h; linarith
    · linarith
  · -- Orbit of `![2, 1, 0, 0, 1]`: rotate by `-2π k₀ / 5`
    let y : Plane := rotPent k₀ x
    have hy : ∀ k : Fin 5, dist y (pentPt k) ^ 2 =
        evalZPhi (pentValCoef (![2, 1, 0, 0, 1] k)) * T +
          evalZPhi (pentValConst (![2, 1, 0, 0, 1] k)) := by
      intro k
      rw [dist_sq_rotPent_pentPt, hc_eq (k + k₀)]
      have hck : c (k + k₀) = ![2, 1, 0, 0, 1] k := by
        simpa [← hc_vec] using hshift k
      rw [hck]
    have hd0 : dist y (pentPt 0) ^ 2 = T := by
      simpa [pentValCoef, pentValConst, evalZPhi] using hy 0
    have hd1 : dist y (pentPt 1) ^ 2 = 2 + phi := by
      simpa [pentValCoef, pentValConst, evalZPhi] using hy 1
    have hd2 : dist y (pentPt 2) ^ 2 = 3 - phi := by
      have h := hy 2; simp [pentValCoef, pentValConst, evalZPhi] at h; linarith
    have hd3 : dist y (pentPt 3) ^ 2 = 3 - phi := by
      have h := hy 3; simp [pentValCoef, pentValConst, evalZPhi] at h; linarith
    have hd4 : dist y (pentPt 4) ^ 2 = 2 + phi := by
      simpa [pentValCoef, pentValConst, evalZPhi] using hy 4
    have hy1 : y.ofLp 1 = 0 := pentPt_y_eq_zero_of_dist_one_eq_four (hd1.trans hd4.symm)
    have hnorm_y : ‖y‖ ^ 2 = (y.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hy1]
    have hd0_coord : dist y (pentPt 0) ^ 2 = (y.ofLp 0 - 1) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [pentPt, mkPt, Real.dist_eq, hy1]
    have hrel0 := pentPt_dist_sq_rel y 0
    have hrel1 := pentPt_dist_sq_rel y 1
    rw [show (0 : Fin 5) + 2 = 2 by decide, show (0 : Fin 5) + 3 = 3 by decide,
      hd2, hd3, hd0, hnorm_y] at hrel0
    rw [show (1 : Fin 5) + 2 = 3 by decide, show (1 : Fin 5) + 3 = 4 by decide,
      hd3, hd4, hd1, hnorm_y] at hrel1
    have hy0_sq : (y.ofLp 0) ^ 2 = 2 := by
      have hfac : (2 + phi) * ((y.ofLp 0) ^ 2 - 2) = 0 := by
        calc (2 + phi) * ((y.ofLp 0) ^ 2 - 2)
            = (2 + phi) * ((y.ofLp 0) ^ 2 + 1) - 3 * (2 + phi) := by ring
          _ = (3 - phi) + (2 + phi) + phi * (2 + phi) - 3 * (2 + phi) := by rw [← hrel1]
          _ = phi ^ 2 - phi - 1 := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> linarith
    have hT5 : T = 5 := by
      rw [hy0_sq] at hrel0
      have hfac : phi * (T - 5) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> linarith
    have hy0_eq : y.ofLp 0 = -1 := by
      have hexp : (y.ofLp 0 - 1) ^ 2 = (y.ofLp 0) ^ 2 - 2 * y.ofLp 0 + 1 := by ring
      linarith [hd0, hd0_coord, hy0_sq, hT5, hexp]
    rw [hy0_eq] at hy0_sq
    norm_num at hy0_sq
  · -- Orbit of `![0, 1, 2, 2, 1]`: rotate by `-2π k₀ / 5`
    let y : Plane := rotPent k₀ x
    have hy : ∀ k : Fin 5, dist y (pentPt k) ^ 2 =
        evalZPhi (pentValCoef (![0, 1, 2, 2, 1] k)) * T +
          evalZPhi (pentValConst (![0, 1, 2, 2, 1] k)) := by
      intro k
      rw [dist_sq_rotPent_pentPt, hc_eq (k + k₀)]
      have hck : c (k + k₀) = ![0, 1, 2, 2, 1] k := by
        simpa [← hc_vec] using hshift k
      rw [hck]
    have hd0 : dist y (pentPt 0) ^ 2 = 3 - phi := by
      have h := hy 0; simp [pentValCoef, pentValConst, evalZPhi] at h; linarith
    have hd1 : dist y (pentPt 1) ^ 2 = 2 + phi := by
      simpa [pentValCoef, pentValConst, evalZPhi] using hy 1
    have hd2 : dist y (pentPt 2) ^ 2 = T := by
      simpa [pentValCoef, pentValConst, evalZPhi] using hy 2
    have hd3 : dist y (pentPt 3) ^ 2 = T := by
      simpa [pentValCoef, pentValConst, evalZPhi] using hy 3
    have hd4 : dist y (pentPt 4) ^ 2 = 2 + phi := by
      simpa [pentValCoef, pentValConst, evalZPhi] using hy 4
    have hy1 : y.ofLp 1 = 0 := pentPt_y_eq_zero_of_dist_one_eq_four (hd1.trans hd4.symm)
    have hnorm_y : ‖y‖ ^ 2 = (y.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hy1]
    have hd0_coord : dist y (pentPt 0) ^ 2 = (y.ofLp 0 - 1) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [pentPt, mkPt, Real.dist_eq, hy1]
    have hrel1 := pentPt_dist_sq_rel y 1
    have hrel3 := pentPt_dist_sq_rel y 3
    rw [show (1 : Fin 5) + 2 = 3 by decide, show (1 : Fin 5) + 3 = 4 by decide,
      hd3, hd4, hd1, hnorm_y] at hrel1
    rw [show (3 : Fin 5) + 2 = 0 by decide, show (3 : Fin 5) + 3 = 1 by decide,
      hd0, hd1, hd3, hnorm_y] at hrel3
    have hTval : T = 4 + 2 * phi := by
      have hfac : (phi - 1) * (T - (4 + 2 * phi)) = 0 := by
        have hdiff : (3 - phi) + (2 + phi) + phi * T - (T + (2 + phi) + phi * (2 + phi)) = 0 := by
          linarith
        calc (phi - 1) * (T - (4 + 2 * phi))
            = ((3 - phi) + (2 + phi) + phi * T - (T + (2 + phi) + phi * (2 + phi))) -
                (phi ^ 2 - phi - 1) := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> linarith
    have hy0_sq : (y.ofLp 0) ^ 2 = 2 + phi := by
      rw [hTval] at hrel3
      have hfac : (2 + phi) * ((y.ofLp 0) ^ 2 - (2 + phi)) = 0 := by
        calc (2 + phi) * ((y.ofLp 0) ^ 2 - (2 + phi))
            = (2 + phi) * ((y.ofLp 0) ^ 2 + 1) - (2 + phi) * (3 + phi) := by ring
          _ = (3 - phi) + (2 + phi) + phi * (4 + 2 * phi) - (2 + phi) * (3 + phi) := by
              rw [← hrel3]
          _ = phi ^ 2 - phi - 1 := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> linarith
    have hy0_eq : y.ofLp 0 = phi := by
      have hexp : (y.ofLp 0 - 1) ^ 2 = (y.ofLp 0) ^ 2 - 2 * y.ofLp 0 + 1 := by ring
      linarith [hd0, hd0_coord, hy0_sq, hexp]
    rw [hy0_eq] at hy0_sq
    linarith [hpsq, hy0_sq]

/-- Pairwise squared distances of the unit-circle regular pentagon `pentPt`: `3 - φ` along edges
of `C₅` and `2 + φ` along diagonals. -/
lemma dist_sq_pentPt (i j : Fin 5) (hij : i ≠ j) :
    (isC5Edge i j → dist (pentPt i) (pentPt j) ^ 2 = 3 - phi) ∧
    (¬ isC5Edge i j → dist (pentPt i) (pentPt j) ^ 2 = 2 + phi) := by
  have hv0 : ((0 : Fin 5) : ℝ) = 0 := by norm_num
  have hv1 : ((1 : Fin 5) : ℝ) = 1 := by norm_num
  have hv2 : ((2 : Fin 5) : ℝ) = 2 := by norm_num
  have h01 : dist (pentPt 0) (pentPt 1) ^ 2 = 3 - phi := by
    rw [dist_sq_pentPt_expand, norm_sq_pentPt, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Real.inner_apply, pentPt, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hv0, hv1]
    have h0 : 2 * Real.pi * 0 / 5 = 0 := by ring
    have h1 : 2 * Real.pi * 1 / 5 = 2 * Real.pi / 5 := by ring
    rw [h0, h1, Real.cos_zero, Real.sin_zero, cos_two_pi_div_five]
    ring
  have h02 : dist (pentPt 0) (pentPt 2) ^ 2 = 2 + phi := by
    rw [dist_sq_pentPt_expand, norm_sq_pentPt, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Real.inner_apply, pentPt, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hv0, hv2]
    have h0 : 2 * Real.pi * 0 / 5 = 0 := by ring
    have h2 : 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 := by ring
    rw [h0, h2, Real.cos_zero, Real.sin_zero, cos_four_pi_div_five]
    ring
  have hstep1 : ∀ k : Fin 5, dist (pentPt k) (pentPt (k + 1)) ^ 2 = 3 - phi := fun k => by
    have h0k : (0 : Fin 5) + k = k := zero_add k
    have h1k : (1 : Fin 5) + k = k + 1 := add_comm 1 k
    calc dist (pentPt k) (pentPt (k + 1)) ^ 2
        = dist (rotPent k (pentPt (0 + k))) (rotPent k (pentPt (1 + k))) ^ 2 := by
          rw [h0k, h1k, dist_sq_rotPent]
      _ = dist (pentPt 0) (pentPt 1) ^ 2 := by rw [rotPent_pentPt, rotPent_pentPt]
      _ = 3 - phi := h01
  have hstep2 : ∀ k : Fin 5, dist (pentPt k) (pentPt (k + 2)) ^ 2 = 2 + phi := fun k => by
    have h0k : (0 : Fin 5) + k = k := zero_add k
    have h2k : (2 : Fin 5) + k = k + 2 := add_comm 2 k
    calc dist (pentPt k) (pentPt (k + 2)) ^ 2
        = dist (rotPent k (pentPt (0 + k))) (rotPent k (pentPt (2 + k))) ^ 2 := by
          rw [h0k, h2k, dist_sq_rotPent]
      _ = dist (pentPt 0) (pentPt 2) ^ 2 := by rw [rotPent_pentPt, rotPent_pentPt]
      _ = 2 + phi := h02
  constructor
  · rintro (rfl | rfl)
    · exact hstep1 i
    · rw [dist_comm]; exact hstep1 j
  · intro hnc
    have h2 : j = i + 2 ∨ i = j + 2 := by
      revert i j hij hnc
      decide
    rcases h2 with rfl | rfl
    · exact hstep2 i
    · rw [dist_comm]; exact hstep2 j

/-- A planar point set of size `≥ 6` with pairwise distances in `{d₁, d₂, D}` (`0 < d₁ < d₂ < D`)
cannot contain a 5-point subset `Q` with all pairwise distances `< D`. -/
lemma no_six_pts_with_indep_five {A Q : Finset Plane} {d₁ d₂ D : ℝ}
    (hQA : Q ⊆ A) (hQcard : Q.card = 5) (hAcard : 6 ≤ A.card)
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂D : d₂ < D)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d₁ ∨ dist x y = d₂ ∨ dist x y = D)
    (hQindep : ∀ x ∈ Q, ∀ y ∈ Q, dist x y < D) : False := by
  have hAQ_pos : 0 < (A \ Q).card := by
    have := Finset.card_sdiff_add_card_eq_card hQA
    omega
  obtain ⟨y, hyAQ⟩ := Finset.card_pos.mp hAQ_pos
  have hyA : y ∈ A := (Finset.mem_sdiff.mp hyAQ).1
  have hyQ : y ∉ Q := (Finset.mem_sdiff.mp hyAQ).2
  let e : ↥Q ≃ Fin 5 := Q.equivFinOfCardEq hQcard
  let q : Fin 5 → Plane := fun i => (e.symm i).1
  have hqQ : ∀ i, q i ∈ Q := fun i => (e.symm i).2
  have hqA : ∀ i, q i ∈ A := fun i => hQA (hqQ i)
  have hqinj : Function.Injective q := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hqdist : ∀ i j : Fin 5, i ≠ j → dist (q i) (q j) = d₁ ∨ dist (q i) (q j) = d₂ := by
    intro i j hij
    rcases hdist (q i) (hqA i) (q j) (hqA j) (fun h => hij (hqinj h)) with h1 | h2 | hD
    · exact Or.inl h1
    · exact Or.inr h2
    · linarith [hQindep (q i) (hqQ i) (q j) (hqQ j)]
  let p : Fin 5 → Plane := fun i => d₁⁻¹ • q i
  let s : ℝ := (d₂ / d₁) ^ 2
  have hs : 1 < s := by
    have h1 : 1 < d₂ / d₁ := (one_lt_div hd₁).mpr hd₁₂
    nlinarith
  have hpdist_eq : ∀ i j : Fin 5, dist (p i) (p j) = d₁⁻¹ * dist (q i) (q j) := fun i j => by
    simp only [p, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le)]
  have hpdist : ∀ i j : Fin 5, i ≠ j → dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s := by
    intro i j hij
    rw [hpdist_eq]
    rcases hqdist i j hij with h1 | h2
    · left; rw [h1, inv_mul_cancel₀ hd₁.ne', one_pow]
    · right; rw [h2]; simp only [s, div_eq_inv_mul]
  obtain ⟨hs_quad, σ, hσ⟩ := five_pts_two_dists_pentagon hs hpdist
  have hphi := phi_bounds
  have hpsq := phi_sq
  have hs_val : s = phi + 1 := by
    have hfac : (s - (phi + 1)) * (s - (2 - phi)) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  have hqσ : ∀ i j : Fin 5, i ≠ j →
      (isC5Edge i j → dist (q (σ i)) (q (σ j)) = d₁) ∧
      (¬ isC5Edge i j → dist (q (σ i)) (q (σ j)) = d₂) := by
    intro i j hij
    obtain ⟨h1, h2⟩ := hσ i j hij
    have hd_nn : 0 ≤ dist (q (σ i)) (q (σ j)) := dist_nonneg
    have hprod_nn : 0 ≤ d₁⁻¹ * dist (q (σ i)) (q (σ j)) :=
      mul_nonneg (inv_nonneg.mpr hd₁.le) hd_nn
    constructor
    · intro hc
      have hsq := h1 hc
      rw [hpdist_eq] at hsq
      have : d₁⁻¹ * dist (q (σ i)) (q (σ j)) = 1 := by nlinarith
      calc dist (q (σ i)) (q (σ j)) = d₁ * (d₁⁻¹ * dist (q (σ i)) (q (σ j))) := by
            field_simp [hd₁.ne']
        _ = d₁ := by rw [this, mul_one]
    · intro hnc
      have hsq := h2 hnc
      rw [hpdist_eq] at hsq
      have hpos : 0 < d₂ / d₁ := div_pos (by linarith) hd₁
      have : d₁⁻¹ * dist (q (σ i)) (q (σ j)) = d₂ / d₁ := by nlinarith
      calc dist (q (σ i)) (q (σ j)) = d₁ * (d₁⁻¹ * dist (q (σ i)) (q (σ j))) := by
            field_simp [hd₁.ne']
        _ = d₂ := by rw [this]; field_simp [hd₁.ne']
  have h3phi_pos : 0 < 3 - phi := by linarith
  have h2phi_eq : (3 - phi) * s = 2 + phi := by rw [hs_val]; nlinarith
  let c : ℝ := Real.sqrt (3 - phi) / d₁
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr h3phi_pos) hd₁
  have hc_d1 : (c * d₁) ^ 2 = 3 - phi := by
    have : c * d₁ = Real.sqrt (3 - phi) := by simp only [c]; field_simp [hd₁.ne']
    rw [this, Real.sq_sqrt h3phi_pos.le]
  have hc_d2 : (c * d₂) ^ 2 = 2 + phi := by
    have : c * d₂ = Real.sqrt (3 - phi) * (d₂ / d₁) := by simp only [c]; ring
    rw [this, mul_pow, Real.sq_sqrt h3phi_pos.le]
    exact h2phi_eq
  have hd₂ : 0 < d₂ := by linarith
  have hdist_mul : ∀ i j : Fin 5, dist (pentPt i) (pentPt j) = c * dist (q (σ i)) (q (σ j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hnn1 : 0 ≤ dist (pentPt i) (pentPt j) := dist_nonneg
      by_cases hedge : isC5Edge i j
      · have hsq1 := (dist_sq_pentPt i j hij).1 hedge
        have hq1 := (hqσ i j hij).1 hedge
        rw [hq1]
        have hnn2 : 0 ≤ c * d₁ := mul_nonneg hc_pos.le hd₁.le
        nlinarith [hc_d1]
      · have hsq2 := (dist_sq_pentPt i j hij).2 hedge
        have hq2 := (hqσ i j hij).2 hedge
        rw [hq2]
        have hnn2 : 0 ≤ c * d₂ := mul_nonneg hc_pos.le hd₂.le
        nlinarith [hc_d2]
  have hdet :
      ((q (σ 1)).ofLp 0 - (q (σ 0)).ofLp 0) * ((q (σ 2)).ofLp 1 - (q (σ 0)).ofLp 1) -
        ((q (σ 1)).ofLp 1 - (q (σ 0)).ofLp 1) * ((q (σ 2)).ofLp 0 - (q (σ 0)).ofLp 0) ≠ 0 := by
    intro h0
    have hsq := four_mul_plane_det_sq (q (σ 0)) (q (σ 1)) (q (σ 2))
    have hd01 : dist (q (σ 0)) (q (σ 1)) = d₁ := (hqσ 0 1 (by decide)).1 (by decide)
    have hd12 : dist (q (σ 1)) (q (σ 2)) = d₁ := (hqσ 1 2 (by decide)).1 (by decide)
    have hd02 : dist (q (σ 0)) (q (σ 2)) = d₂ := (hqσ 0 2 (by decide)).2 (by decide)
    rw [h0, hd01, hd02, hd12] at hsq
    have hs_eq : d₂ ^ 2 = s * d₁ ^ 2 := by
      simp only [s]; field_simp [hd₁.ne']
    have h4s : 4 - s > 0 := by linarith
    have hpos : 0 < d₂ ^ 2 * d₁ ^ 2 * (4 - s) := by positivity
    nlinarith
  obtain ⟨f, hf⟩ := exists_dilationEquiv_of_dist_mul (fun i => q (σ i)) pentPt
    hc_pos hdist_mul hdet
  have hratio : (Dilation.ratio f : ℝ) = c := by
    have h1 := Dilation.dist_eq f (q (σ 0)) (q (σ 1))
    rw [hf 0, hf 1, hdist_mul 0 1] at h1
    have hd01 : dist (q (σ 0)) (q (σ 1)) = d₁ := (hqσ 0 1 (by decide)).1 (by decide)
    rw [hd01] at h1
    have : ((Dilation.ratio f : ℝ) - c) * d₁ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  let T : ℝ := (c * D) ^ 2
  have hT : 2 + (1 + Real.sqrt 5) / 2 < T := by
    change 2 + phi < (c * D) ^ 2
    rw [← hc_d2]
    have hlt : c * d₂ < c * D := mul_lt_mul_of_pos_left hd₂D hc_pos
    have hpos : 0 < c * d₂ := mul_pos hc_pos hd₂
    nlinarith
  refine no_ext_of_unit_pentagon hT (f y) (fun k => ?_)
  have hyk : y ≠ q (σ k) := fun h => hyQ (h ▸ hqQ (σ k))
  have hfy : dist (f y) (pentPt k) = c * dist y (q (σ k)) := by
    rw [← hf k, Dilation.dist_eq, hratio]
  rcases hdist y hyA (q (σ k)) (hqA (σ k)) hyk with h1 | h2 | hD
  · left; rw [hfy, h1]; exact hc_d1
  · right; left; rw [hfy, h2]; exact hc_d2
  · right; right; rw [hfy, hD]

-- ### Section 4: Ruling out a diameter 9-cycle with ≤ 3 distances

/-- Interior angle sum of a strictly convex 9-gon in `ℝ²` equals `7π`. -/
lemma convex_nona_angle_sum {w : Fin 9 → Plane}
    (hconv : ∀ k j : Fin 9, j ≠ k → j ≠ k + 1 → 0 < planeOrient (w k) (w (k + 1)) (w j)) :
    (∑ k : Fin 9, EuclideanGeometry.angle (w (k - 1)) (w k) (w (k + 1))) = 7 * Real.pi := by
  have hor0 : ∀ k : Fin 9, k ≠ 0 → k ≠ 8 → 0 < planeOrient (w 0) (w k) (w (k + 1)) := by
    intro k hk0 hk8
    rw [planeOrient_cyclic]
    have h0ne : ∀ k : Fin 9, k ≠ 8 → (0 : Fin 9) ≠ k + 1 := by decide
    exact hconv k 0 hk0.symm (h0ne k hk8)
  have htri : ∀ k : Fin 9, k ≠ 0 → k ≠ 8 →
      EuclideanGeometry.angle (w 0) (w k) (w (k + 1)) +
        EuclideanGeometry.angle (w k) (w (k + 1)) (w 0) +
        EuclideanGeometry.angle (w k) (w 0) (w (k + 1)) = Real.pi := by
    intro k hk0 hk8
    have hne : w k ≠ w 0 := (ne_of_planeOrient_pos (hor0 k hk0 hk8)).1.symm
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (w (k + 1)) hne
    rw [EuclideanGeometry.angle_comm (w (k + 1)) (w 0) (w k)] at h
    exact h
  have hsplit : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 8 →
      EuclideanGeometry.angle (w (k - 1)) (w k) (w 0) +
        EuclideanGeometry.angle (w 0) (w k) (w (k + 1)) =
        EuclideanGeometry.angle (w (k - 1)) (w k) (w (k + 1)) := by
    intro k hk0 hk1 hk8
    have h1 : 0 < planeOrient (w k) (w (k + 1)) (w 0) := by
      rw [← planeOrient_cyclic]; exact hor0 k hk0 hk8
    have h2 : 0 < planeOrient (w k) (w 0) (w (k - 1)) := by
      rw [← planeOrient_cyclic]
      have hkm1 : k - 1 + 1 = k := by abel
      have h0ne1 : ∀ k : Fin 9, k ≠ 1 → (0 : Fin 9) ≠ k - 1 := by decide
      have h0ne2 : ∀ k : Fin 9, k ≠ 0 → (0 : Fin 9) ≠ k - 1 + 1 := by decide
      have h := hconv (k - 1) 0 (h0ne1 k hk1) (h0ne2 k hk0)
      rwa [hkm1] at h
    have h3 : 0 < planeOrient (w k) (w (k + 1)) (w (k - 1)) := by
      have hne1 : ∀ k : Fin 9, k - 1 ≠ k := by decide
      have hne2 : ∀ k : Fin 9, k - 1 ≠ k + 1 := by decide
      exact hconv k (k - 1) (hne1 k) (hne2 k)
    have hadd := angle_add_of_planeOrient_pos h1 h2 h3
    rw [EuclideanGeometry.angle_comm (w (k + 1)) (w k) (w 0),
      EuclideanGeometry.angle_comm (w 0) (w k) (w (k - 1)),
      EuclideanGeometry.angle_comm (w (k + 1)) (w k) (w (k - 1))] at hadd
    linarith only [hadd]
  have hfan : ∀ m : Fin 9, m ≠ 0 → m ≠ 1 → m ≠ 8 →
      EuclideanGeometry.angle (w 1) (w 0) (w m) +
        EuclideanGeometry.angle (w m) (w 0) (w (m + 1)) =
        EuclideanGeometry.angle (w 1) (w 0) (w (m + 1)) := by
    intro m hm0 hm1 hm8
    have h1 : 0 < planeOrient (w 0) (w 1) (w m) := hconv 0 m hm0 hm1
    have h2 : 0 < planeOrient (w 0) (w m) (w (m + 1)) := hor0 m hm0 hm8
    have h3 : 0 < planeOrient (w 0) (w 1) (w (m + 1)) := by
      have hne1 : ∀ m : Fin 9, m ≠ 8 → m + 1 ≠ (0 : Fin 9) := by decide
      have hne2 : ∀ m : Fin 9, m ≠ 0 → m + 1 ≠ (1 : Fin 9) := by decide
      exact hconv 0 (m + 1) (hne1 m hm8) (hne2 m hm0)
    exact angle_add_of_planeOrient_pos h1 h2 h3
  have ht1 := htri 1 (by decide) (by decide)
  have ht2 := htri 2 (by decide) (by decide)
  have ht3 := htri 3 (by decide) (by decide)
  have ht4 := htri 4 (by decide) (by decide)
  have ht5 := htri 5 (by decide) (by decide)
  have ht6 := htri 6 (by decide) (by decide)
  have ht7 := htri 7 (by decide) (by decide)
  have hs2 := hsplit 2 (by decide) (by decide) (by decide)
  have hs3 := hsplit 3 (by decide) (by decide) (by decide)
  have hs4 := hsplit 4 (by decide) (by decide) (by decide)
  have hs5 := hsplit 5 (by decide) (by decide) (by decide)
  have hs6 := hsplit 6 (by decide) (by decide) (by decide)
  have hs7 := hsplit 7 (by decide) (by decide) (by decide)
  have hf2 := hfan 2 (by decide) (by decide) (by decide)
  have hf3 := hfan 3 (by decide) (by decide) (by decide)
  have hf4 := hfan 4 (by decide) (by decide) (by decide)
  have hf5 := hfan 5 (by decide) (by decide) (by decide)
  have hf6 := hfan 6 (by decide) (by decide) (by decide)
  have hf7 := hfan 7 (by decide) (by decide) (by decide)
  have hcomm0 : EuclideanGeometry.angle (w 8) (w 0) (w 1) =
      EuclideanGeometry.angle (w 1) (w 0) (w 8) := EuclideanGeometry.angle_comm _ _ _
  have hsum : (∑ k : Fin 9, EuclideanGeometry.angle (w (k - 1)) (w k) (w (k + 1))) =
      EuclideanGeometry.angle (w 8) (w 0) (w 1) +
      EuclideanGeometry.angle (w 0) (w 1) (w 2) +
      EuclideanGeometry.angle (w 1) (w 2) (w 3) +
      EuclideanGeometry.angle (w 2) (w 3) (w 4) +
      EuclideanGeometry.angle (w 3) (w 4) (w 5) +
      EuclideanGeometry.angle (w 4) (w 5) (w 6) +
      EuclideanGeometry.angle (w 5) (w 6) (w 7) +
      EuclideanGeometry.angle (w 6) (w 7) (w 8) +
      EuclideanGeometry.angle (w 7) (w 8) (w 0) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Fin.succ]
    rw [show (-1 : Fin 9) = 8 by decide]
    ring
  simp only [show (1 : Fin 9) + 1 = 2 by decide, show (2 : Fin 9) + 1 = 3 by decide,
    show (3 : Fin 9) + 1 = 4 by decide, show (4 : Fin 9) + 1 = 5 by decide,
    show (5 : Fin 9) + 1 = 6 by decide, show (6 : Fin 9) + 1 = 7 by decide,
    show (7 : Fin 9) + 1 = 8 by decide, show (2 : Fin 9) - 1 = 1 by decide,
    show (3 : Fin 9) - 1 = 2 by decide, show (4 : Fin 9) - 1 = 3 by decide,
    show (5 : Fin 9) - 1 = 4 by decide, show (6 : Fin 9) - 1 = 5 by decide,
    show (7 : Fin 9) - 1 = 6 by decide] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 hs2 hs3 hs4 hs5 hs6 hs7 hf2 hf3 hf4 hf5 hf6 hf7
  linarith only [hsum, hcomm0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, hs2, hs3, hs4, hs5, hs6, hs7,
    hf2, hf3, hf4, hf5, hf6, hf7]

/-- Law of cosines in `ℝ²`. -/
lemma law_cos_plane (x y z : Plane) :
    dist x z ^ 2 = dist x y ^ 2 + dist y z ^ 2 -
      2 * dist x y * dist y z * Real.cos (EuclideanGeometry.angle x y z) := by
  have hsub : x - z = (x - y) - (z - y) := by abel
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (x - y) (z - y)
  have hnyz : ‖y - z‖ = ‖z - y‖ := norm_sub_rev y z
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real, hnyz]
  change ‖x - y‖ ^ 2 - 2 * inner ℝ (x - y) (z - y) + ‖z - y‖ ^ 2 =
    ‖x - y‖ ^ 2 + ‖z - y‖ ^ 2 -
      2 * ‖x - y‖ * ‖z - y‖ * Real.cos (InnerProductGeometry.angle (x - y) (z - y))
  linarith

/-- Four points `(a, b, c, d)` in `ℝ²` with `a, d` strictly on the same side of line `bc` and
all pairwise distances in `{d₁, d₂}` (`0 < d₁ < d₂`) cannot satisfy
`angle a b c + angle b c d > 3π / 2`. -/
lemma no_two_dist_quad_large_adj_angles {a b c d : Plane} {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (hside_a : 0 < planeOrient b c a) (hside_d : 0 < planeOrient b c d)
    (hpair : ∀ x ∈ ({a, b, c, d} : Finset Plane), ∀ y ∈ ({a, b, c, d} : Finset Plane),
      x ≠ y → dist x y = d₁ ∨ dist x y = d₂)
    (hang : 3 * Real.pi / 2 < EuclideanGeometry.angle a b c + EuclideanGeometry.angle b c d) :
    False := by
  set α : ℝ := EuclideanGeometry.angle a b c
  set β : ℝ := EuclideanGeometry.angle b c d
  have hα_nn : 0 ≤ α := EuclideanGeometry.angle_nonneg _ _ _
  have hα_le : α ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have hβ_nn : 0 ≤ β := EuclideanGeometry.angle_nonneg _ _ _
  have hβ_le : β ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have hα_gt : Real.pi / 2 < α := by linarith
  have hβ_gt : Real.pi / 2 < β := by linarith
  have hcosα_neg : Real.cos α < 0 := by
    rw [← Real.cos_pi_div_two]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hα_le hα_gt
  have hcosβ_neg : Real.cos β < 0 := by
    rw [← Real.cos_pi_div_two]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hβ_le hβ_gt
  obtain ⟨hbc, hca, hab⟩ := ne_of_planeOrient_pos hside_a
  obtain ⟨_, hcd, hdb⟩ := ne_of_planeOrient_pos hside_d
  have hmem_a : a ∈ ({a, b, c, d} : Finset Plane) := by simp
  have hmem_b : b ∈ ({a, b, c, d} : Finset Plane) := by simp
  have hmem_c : c ∈ ({a, b, c, d} : Finset Plane) := by simp
  have hmem_d : d ∈ ({a, b, c, d} : Finset Plane) := by simp
  have hd_ab := hpair a hmem_a b hmem_b hab
  have hd_bc := hpair b hmem_b c hmem_c hbc
  have hd_ac := hpair a hmem_a c hmem_c hca.symm
  have hd_cd := hpair c hmem_c d hmem_d hcd
  have hd_bd := hpair b hmem_b d hmem_d hdb.symm
  have hlaw1 := law_cos_plane a b c
  have hlaw2 := law_cos_plane b c d
  have hgt1 : dist a b ^ 2 + dist b c ^ 2 < dist a c ^ 2 := by
    have hpos : 0 < dist a b * dist b c := mul_pos (dist_pos.mpr hab) (dist_pos.mpr hbc)
    nlinarith only [hlaw1, hcosα_neg, hpos]
  have hgt2 : dist b c ^ 2 + dist c d ^ 2 < dist b d ^ 2 := by
    have hpos : 0 < dist b c * dist c d := mul_pos (dist_pos.mpr hbc) (dist_pos.mpr hcd)
    nlinarith only [hlaw2, hcosβ_neg, hpos]
  have hab_eq : dist a b = d₁ := by
    rcases hd_ab with h | h
    · exact h
    · exfalso
      rcases hd_bc with h1 | h1 <;> rcases hd_ac with h2 | h2 <;>
        nlinarith only [hd₁, hd₁₂, hgt1, h, h1, h2]
  have hbc_eq : dist b c = d₁ := by
    rcases hd_bc with h | h
    · exact h
    · exfalso
      rcases hd_ab with h1 | h1 <;> rcases hd_ac with h2 | h2 <;>
        nlinarith only [hd₁, hd₁₂, hgt1, h, h1, h2]
  have hac_eq : dist a c = d₂ := by
    rcases hd_ac with h | h
    · exfalso; nlinarith only [hd₁, hgt1, hab_eq, hbc_eq, h]
    · exact h
  have hcd_eq : dist c d = d₁ := by
    rcases hd_cd with h | h
    · exact h
    · exfalso; rcases hd_bd with h2 | h2 <;> nlinarith only [hd₁, hd₁₂, hgt2, hbc_eq, h, h2]
  have hbd_eq : dist b d = d₂ := by
    rcases hd_bd with h | h
    · exfalso; nlinarith only [hd₁, hgt2, hbc_eq, hcd_eq, h]
    · exact h
  have hcos_eq : Real.cos α = Real.cos β := by
    rw [hab_eq, hbc_eq, hac_eq] at hlaw1
    rw [hbc_eq, hcd_eq, hbd_eq] at hlaw2
    nlinarith only [hlaw1, hlaw2, sq_pos_of_pos hd₁]
  have hαβ : α = β := Real.injOn_cos ⟨hα_nn, hα_le⟩ ⟨hβ_nn, hβ_le⟩ hcos_eq
  have hα_gt23 : 2 * Real.pi / 3 < α := by linarith only [hang, hαβ, Real.pi_pos]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have h23 : 2 * Real.pi / 3 = 2 * (Real.pi / 3) := by ring
    rw [h23, Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  have hcosα_lt : Real.cos α < -(1 / 2) := by
    rw [← hcos23]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith only [Real.pi_pos]) hα_le hα_gt23
  -- Coordinate calculation via Lagrange's identity on `u = c - b`, `v = a - b`, `w = d - c`
  obtain ⟨_, _, hcos_bca, hsin_bca, _, _⟩ := cos_sin_angle_of_planeOrient_pos hside_a
  have hside_cdb : 0 < planeOrient c d b := by rw [← planeOrient_cyclic]; exact hside_d
  obtain ⟨_, _, hcos_cdb, hsin_cdb, _, _⟩ := cos_sin_angle_of_planeOrient_pos hside_cdb
  have hncb : ‖c - b‖ = d₁ := by rw [← dist_eq_norm, dist_comm, hbc_eq]
  have hnab : ‖a - b‖ = d₁ := by rw [← dist_eq_norm, hab_eq]
  have hndc : ‖d - c‖ = d₁ := by rw [← dist_eq_norm, dist_comm, hcd_eq]
  have hnbc : ‖b - c‖ = d₁ := by rw [← dist_eq_norm, hbc_eq]
  have hang_bca : EuclideanGeometry.angle c b a = α := EuclideanGeometry.angle_comm _ _ _
  have hang_cdb : EuclideanGeometry.angle d c b = α := by
    rw [EuclideanGeometry.angle_comm]
    exact hαβ.symm
  rw [hang_bca, hncb, hnab] at hcos_bca hsin_bca
  rw [hang_cdb, hndc, hnbc] at hcos_cdb hsin_cdb
  set u₀ : ℝ := (c - b).ofLp 0
  set u₁ : ℝ := (c - b).ofLp 1
  set v₀ : ℝ := (a - b).ofLp 0
  set v₁ : ℝ := (a - b).ofLp 1
  set w₀ : ℝ := (d - c).ofLp 0
  set w₁ : ℝ := (d - c).ofLp 1
  have hu_sq : u₀ ^ 2 + u₁ ^ 2 = d₁ ^ 2 := by
    have h := norm_sq_plane_eq (c - b); rw [hncb] at h; exact h.symm
  have hd1_sq_ne : d₁ * d₁ ≠ 0 := mul_ne_zero hd₁.ne' hd₁.ne'
  have hd1_mul : d₁ * d₁ = d₁ ^ 2 := by ring
  have huv_dot : u₀ * v₀ + u₁ * v₁ = d₁ ^ 2 * Real.cos α := by
    have h := (eq_div_iff hd1_sq_ne).mp hcos_bca
    rw [hd1_mul] at h
    linarith only [h]
  have huv_det : u₀ * v₁ - u₁ * v₀ = d₁ ^ 2 * Real.sin α := by
    have h := (eq_div_iff hd1_sq_ne).mp hsin_bca
    rw [hd1_mul] at h
    have hdet : planeOrient b c a = u₀ * v₁ - u₁ * v₀ := by
      unfold planeOrient; simp [u₀, u₁, v₀, v₁]
    linarith only [h, hdet]
  have huw_dot : u₀ * w₀ + u₁ * w₁ = -(d₁ ^ 2 * Real.cos α) := by
    have h := (eq_div_iff hd1_sq_ne).mp hcos_cdb
    rw [hd1_mul] at h
    have hbc0 : (b - c).ofLp 0 = -u₀ := by simp [u₀]
    have hbc1 : (b - c).ofLp 1 = -u₁ := by simp [u₁]
    rw [hbc0, hbc1] at h
    linarith only [h]
  have huw_det : u₀ * w₁ - u₁ * w₀ = d₁ ^ 2 * Real.sin α := by
    have h := (eq_div_iff hd1_sq_ne).mp hsin_cdb
    rw [hd1_mul] at h
    have hdet : planeOrient c d b = u₀ * w₁ - u₁ * w₀ := by
      unfold planeOrient; simp [u₀, u₁, w₀, w₁]; ring
    linarith only [h, hdet]
  set z₀ : ℝ := (d - a).ofLp 0
  set z₁ : ℝ := (d - a).ofLp 1
  have hz0 : z₀ = w₀ + u₀ - v₀ := by simp [z₀, w₀, u₀, v₀]
  have hz1 : z₁ = w₁ + u₁ - v₁ := by simp [z₁, w₁, u₁, v₁]
  have huz_dot : u₀ * z₀ + u₁ * z₁ = d₁ ^ 2 * (1 - 2 * Real.cos α) := by
    rw [hz0, hz1]
    have hid : u₀ * (w₀ + u₀ - v₀) + u₁ * (w₁ + u₁ - v₁) =
        (u₀ * w₀ + u₁ * w₁) + (u₀ ^ 2 + u₁ ^ 2) - (u₀ * v₀ + u₁ * v₁) := by ring
    linarith only [hid, huw_dot, hu_sq, huv_dot]
  have huz_det : u₀ * z₁ - u₁ * z₀ = 0 := by
    rw [hz0, hz1]
    have hid : u₀ * (w₁ + u₁ - v₁) - u₁ * (w₀ + u₀ - v₀) =
        (u₀ * w₁ - u₁ * w₀) - (u₀ * v₁ - u₁ * v₀) := by ring
    linarith only [hid, huw_det, huv_det]
  have hz_sq : z₀ ^ 2 + z₁ ^ 2 = dist a d ^ 2 := by
    have h := dist_sq_plane_eq a d
    have hid : (a.ofLp 0 - d.ofLp 0) ^ 2 + (a.ofLp 1 - d.ofLp 1) ^ 2 = z₀ ^ 2 + z₁ ^ 2 := by
      simp [z₀, z₁]; ring
    linarith only [h, hid]
  have hlag : d₁ ^ 2 * dist a d ^ 2 = (d₁ ^ 2 * (1 - 2 * Real.cos α)) ^ 2 := by
    have hid : (u₀ ^ 2 + u₁ ^ 2) * (z₀ ^ 2 + z₁ ^ 2) =
        (u₀ * z₀ + u₁ * z₁) ^ 2 + (u₀ * z₁ - u₁ * z₀) ^ 2 := by ring
    rw [hu_sq, hz_sq, huz_dot, huz_det] at hid
    linarith only [hid]
  have hdad_gt : 2 * d₁ < dist a d := by
    have h1 : 2 < 1 - 2 * Real.cos α := by linarith only [hcosα_lt]
    have hlt : 2 * d₁ < d₁ * (1 - 2 * Real.cos α) := by nlinarith only [hd₁, h1]
    have h2 : (2 * d₁) ^ 2 < (d₁ * (1 - 2 * Real.cos α)) ^ 2 := by nlinarith only [hd₁, hlt]
    have h3 : dist a d ^ 2 = (d₁ * (1 - 2 * Real.cos α)) ^ 2 := by
      have hfac : d₁ ^ 2 * (dist a d ^ 2 - (d₁ * (1 - 2 * Real.cos α)) ^ 2) = 0 := by
        linarith only [hlag, show (d₁ ^ 2 * (1 - 2 * Real.cos α)) ^ 2 =
          d₁ ^ 2 * (d₁ * (1 - 2 * Real.cos α)) ^ 2 by ring]
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact absurd h0 (pow_ne_zero 2 hd₁.ne')
      · linarith only [h0]
    nlinarith only [h2, h3, hd₁, dist_nonneg (x := a) (y := d)]
  have hd2_le : d₂ ≤ 2 * d₁ := by
    have htri := dist_triangle a b c
    linarith only [htri, hab_eq, hbc_eq, hac_eq]
  have had_ne : a ≠ d := by
    intro h; rw [h, dist_self] at hdad_gt; linarith only [hd₁, hdad_gt]
  rcases hpair a hmem_a d hmem_d had_ne with h | h <;>
    linarith only [hd₁₂, hd2_le, hdad_gt, h]

/-- Reflection across the `x`-axis in `ℝ²`. -/
noncomputable def reflectX (p : Plane) : Plane :=
  mkPt (p.ofLp 0) (-(p.ofLp 1))

/-- `reflectX` preserves Euclidean distances. -/
lemma dist_reflectX (p q : Plane) :
    dist (reflectX p) (reflectX q) = dist p q := by
  have hsq : dist (reflectX p) (reflectX q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_plane_eq, dist_sq_plane_eq]
    simp only [reflectX, mkPt]
    norm_num
    ring
  nlinarith [dist_nonneg (x := reflectX p) (y := reflectX q), dist_nonneg (x := p) (y := q)]

/-- `reflectX` negates planar orientation. -/
lemma planeOrient_reflectX (a b c : Plane) :
    planeOrient (reflectX a) (reflectX b) (reflectX c) = -planeOrient a b c := by
  unfold planeOrient reflectX mkPt
  norm_num
  ring

/-- `reflectX` is injective. -/
lemma reflectX_injective : Function.Injective reflectX := by
  intro p q hpq
  have h0 : dist p q = 0 := by rw [← dist_reflectX, hpq, dist_self]
  exact dist_eq_zero.mp h0

/-- A diameter 9-cycle in `ℝ²` cannot have all pairwise distances in `{d₁, d₂, D}`
(`0 < d₁ < d₂ < D`). -/
lemma no_three_dist_c9 {v : Fin 9 → Plane} {d₁ d₂ D : ℝ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂D : d₂ < D)
    (hinj : Function.Injective v)
    (hdist : ∀ i j : Fin 9, i ≠ j →
      dist (v i) (v j) = d₁ ∨ dist (v i) (v j) = d₂ ∨ dist (v i) (v j) = D)
    (hcycle : ∀ i : Fin 9, dist (v i) (v (i + 1)) = D) : False := by
  have hD : 0 < D := by linarith
  have hleD_v : ∀ i j : Fin 9, dist (v i) (v j) ≤ D := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hD.le]
    · rcases hdist i j hij with h | h | h <;> linarith
  -- Reindex by step 2: `u k = v (2 * k)`, so diameter edges are `(u r, u (r + 5))`
  let u : Fin 9 → Plane := fun k => v (2 * k)
  have hmul2_inj : Function.Injective (fun k : Fin 9 => 2 * k) := by decide
  have hu_inj : Function.Injective u := hinj.comp hmul2_inj
  have h2_add5 : ∀ r : Fin 9, 2 * (r + 5) = 2 * r + 1 := by decide
  have hu_edge : ∀ r : Fin 9, dist (u r) (u (r + 5)) = D := by
    intro r; simp only [u, h2_add5]; exact hcycle (2 * r)
  have hu_le : ∀ i j : Fin 9, dist (u i) (u j) ≤ D := fun i j => hleD_v (2 * i) (2 * j)
  -- Check that `planeOrient (u 0) (u 5) (u 1) ≠ 0` and reflect if positive
  have hor0_ne : planeOrient (u 0) (u 5) (u 1) ≠ 0 := by
    have hneg := diam_orient_neg hD
      (hu_inj.ne (by decide : (0 : Fin 9) ≠ 1))
      (hu_inj.ne (by decide : (0 : Fin 9) ≠ 6))
      (hu_inj.ne (by decide : (5 : Fin 9) ≠ 1))
      (hu_inj.ne (by decide : (5 : Fin 9) ≠ 6))
      (hu_edge 0) (hu_edge 1) (hu_le 0 1) (hu_le 0 6) (hu_le 5 1) (hu_le 5 6)
    intro h0; rw [h0, zero_mul] at hneg; linarith
  -- Choose `w` as `u` or `reflectX ∘ u` so that `planeOrient (w 0) (w 5) (w 1) < 0`
  let w : Fin 9 → Plane :=
    if planeOrient (u 0) (u 5) (u 1) < 0 then u else fun k => reflectX (u k)
  have hw_dist : ∀ i j : Fin 9, dist (w i) (w j) = dist (u i) (u j) := by
    intro i j
    dsimp only [w]
    split_ifs
    · rfl
    · exact dist_reflectX _ _
  have hw_inj : Function.Injective w := by
    dsimp only [w]
    split_ifs
    · exact hu_inj
    · exact reflectX_injective.comp hu_inj
  have hw_edge : ∀ r : Fin 9, dist (w r) (w (r + 5)) = D := fun r => by
    rw [hw_dist]; exact hu_edge r
  have hw_le : ∀ i j : Fin 9, dist (w i) (w j) ≤ D := fun i j => by
    rw [hw_dist]; exact hu_le i j
  have hw0_neg : planeOrient (w 0) (w 5) (w 1) < 0 := by
    dsimp only [w]
    split_ifs with h
    · exact h
    · rw [planeOrient_reflectX]
      have hpos : 0 < planeOrient (u 0) (u 5) (u 1) :=
        lt_of_le_of_ne (not_lt.mp h) hor0_ne.symm
      linarith
  -- Along the 7-vertex path disjoint from `(w r, w (r + 5))`, orientation signs strictly alternate
  have halt : ∀ r : Fin 9, planeOrient (w r) (w (r + 5)) (w (r + 1)) < 0 →
      planeOrient (w r) (w (r + 5)) (w (r + 1)) < 0 ∧
      0 < planeOrient (w r) (w (r + 5)) (w (r + 6)) ∧
      planeOrient (w r) (w (r + 5)) (w (r + 2)) < 0 ∧
      0 < planeOrient (w r) (w (r + 5)) (w (r + 7)) ∧
      planeOrient (w r) (w (r + 5)) (w (r + 3)) < 0 ∧
      0 < planeOrient (w r) (w (r + 5)) (w (r + 8)) ∧
      planeOrient (w r) (w (r + 5)) (w (r + 4)) < 0 := by
    intro r h1
    have hstep : ∀ a b : Fin 9,
        a ≠ r → a ≠ r + 5 → b ≠ r → b ≠ r + 5 → dist (w a) (w b) = D →
        planeOrient (w r) (w (r + 5)) (w a) * planeOrient (w r) (w (r + 5)) (w b) < 0 := by
      intro a b har ha5 hbr hb5 hab
      exact diam_orient_neg hD
        (hw_inj.ne har.symm) (hw_inj.ne hbr.symm) (hw_inj.ne ha5.symm) (hw_inj.ne hb5.symm)
        (hw_edge r) hab (hw_le r a) (hw_le r b) (hw_le (r + 5) a) (hw_le (r + 5) b)
    have h16 : planeOrient (w r) (w (r + 5)) (w (r + 1)) *
        planeOrient (w r) (w (r + 5)) (w (r + 6)) < 0 :=
      hstep (r + 1) (r + 6) ((by decide : ∀ r : Fin 9, r + 1 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 1 ≠ r + 5) r)
        ((by decide : ∀ r : Fin 9, r + 6 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 6 ≠ r + 5) r) (by
          rw [← (by decide : ∀ r : Fin 9, r + 1 + 5 = r + 6) r]; exact hw_edge (r + 1))
    have h6 : 0 < planeOrient (w r) (w (r + 5)) (w (r + 6)) := by nlinarith only [h1, h16]
    have h62 : planeOrient (w r) (w (r + 5)) (w (r + 6)) *
        planeOrient (w r) (w (r + 5)) (w (r + 2)) < 0 :=
      hstep (r + 6) (r + 2) ((by decide : ∀ r : Fin 9, r + 6 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 6 ≠ r + 5) r)
        ((by decide : ∀ r : Fin 9, r + 2 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 2 ≠ r + 5) r) (by
          rw [← (by decide : ∀ r : Fin 9, r + 6 + 5 = r + 2) r]; exact hw_edge (r + 6))
    have h2 : planeOrient (w r) (w (r + 5)) (w (r + 2)) < 0 := by nlinarith only [h6, h62]
    have h27 : planeOrient (w r) (w (r + 5)) (w (r + 2)) *
        planeOrient (w r) (w (r + 5)) (w (r + 7)) < 0 :=
      hstep (r + 2) (r + 7) ((by decide : ∀ r : Fin 9, r + 2 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 2 ≠ r + 5) r)
        ((by decide : ∀ r : Fin 9, r + 7 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 7 ≠ r + 5) r) (by
          rw [← (by decide : ∀ r : Fin 9, r + 2 + 5 = r + 7) r]; exact hw_edge (r + 2))
    have h7 : 0 < planeOrient (w r) (w (r + 5)) (w (r + 7)) := by nlinarith only [h2, h27]
    have h73 : planeOrient (w r) (w (r + 5)) (w (r + 7)) *
        planeOrient (w r) (w (r + 5)) (w (r + 3)) < 0 :=
      hstep (r + 7) (r + 3) ((by decide : ∀ r : Fin 9, r + 7 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 7 ≠ r + 5) r)
        ((by decide : ∀ r : Fin 9, r + 3 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 3 ≠ r + 5) r) (by
          rw [← (by decide : ∀ r : Fin 9, r + 7 + 5 = r + 3) r]; exact hw_edge (r + 7))
    have h3 : planeOrient (w r) (w (r + 5)) (w (r + 3)) < 0 := by nlinarith only [h7, h73]
    have h38 : planeOrient (w r) (w (r + 5)) (w (r + 3)) *
        planeOrient (w r) (w (r + 5)) (w (r + 8)) < 0 :=
      hstep (r + 3) (r + 8) ((by decide : ∀ r : Fin 9, r + 3 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 3 ≠ r + 5) r)
        ((by decide : ∀ r : Fin 9, r + 8 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 8 ≠ r + 5) r) (by
          rw [← (by decide : ∀ r : Fin 9, r + 3 + 5 = r + 8) r]; exact hw_edge (r + 3))
    have h8 : 0 < planeOrient (w r) (w (r + 5)) (w (r + 8)) := by nlinarith only [h3, h38]
    have h84 : planeOrient (w r) (w (r + 5)) (w (r + 8)) *
        planeOrient (w r) (w (r + 5)) (w (r + 4)) < 0 :=
      hstep (r + 8) (r + 4) ((by decide : ∀ r : Fin 9, r + 8 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 8 ≠ r + 5) r)
        ((by decide : ∀ r : Fin 9, r + 4 ≠ r) r)
        ((by decide : ∀ r : Fin 9, r + 4 ≠ r + 5) r) (by
          rw [← (by decide : ∀ r : Fin 9, r + 8 + 5 = r + 4) r]; exact hw_edge (r + 8))
    have h4 : planeOrient (w r) (w (r + 5)) (w (r + 4)) < 0 := by nlinarith only [h8, h84]
    exact ⟨h1, h6, h2, h7, h3, h8, h4⟩
  -- Propagate the negative sign from `r` to `r + 4` (since `r' = r + 4` has `r' + 5 = r`)
  have hprop : ∀ r : Fin 9, planeOrient (w r) (w (r + 5)) (w (r + 1)) < 0 →
      planeOrient (w (r + 4)) (w (r + 4 + 5)) (w (r + 4 + 1)) < 0 := by
    intro r hr
    have h4 := (halt r hr).2.2.2.2.2.2
    have heq1 : r + 4 + 5 = r := (by decide : ∀ r : Fin 9, r + 4 + 5 = r) r
    have heq2 : r + 4 + 1 = r + 5 := (by decide : ∀ r : Fin 9, r + 4 + 1 = r + 5) r
    rw [heq1, heq2, planeOrient_cyclic]
    exact h4
  have hr_neg : ∀ r : Fin 9, planeOrient (w r) (w (r + 5)) (w (r + 1)) < 0 := by
    have h0 : planeOrient (w 0) (w (0 + 5)) (w (0 + 1)) < 0 := by simpa using hw0_neg
    have h4 : planeOrient (w 4) (w (4 + 5)) (w (4 + 1)) < 0 := by
      simpa [show (0 : Fin 9) + 4 = 4 by decide] using hprop 0 h0
    have h8 : planeOrient (w 8) (w (8 + 5)) (w (8 + 1)) < 0 := by
      simpa [show (4 : Fin 9) + 4 = 8 by decide] using hprop 4 h4
    have h3 : planeOrient (w 3) (w (3 + 5)) (w (3 + 1)) < 0 := by
      simpa [show (8 : Fin 9) + 4 = 3 by decide] using hprop 8 h8
    have h7 : planeOrient (w 7) (w (7 + 5)) (w (7 + 1)) < 0 := by
      simpa [show (3 : Fin 9) + 4 = 7 by decide] using hprop 3 h3
    have h2 : planeOrient (w 2) (w (2 + 5)) (w (2 + 1)) < 0 := by
      simpa [show (7 : Fin 9) + 4 = 2 by decide] using hprop 7 h7
    have h6 : planeOrient (w 6) (w (6 + 5)) (w (6 + 1)) < 0 := by
      simpa [show (2 : Fin 9) + 4 = 6 by decide] using hprop 2 h2
    have h1 : planeOrient (w 1) (w (1 + 5)) (w (1 + 1)) < 0 := by
      simpa [show (6 : Fin 9) + 4 = 1 by decide] using hprop 6 h6
    have h5 : planeOrient (w 5) (w (5 + 5)) (w (5 + 1)) < 0 := by
      simpa [show (1 : Fin 9) + 4 = 5 by decide] using hprop 1 h1
    intro r; fin_cases r <;> assumption
  -- Strict convexity of `w` via `planeOrient_chord_pos_of_disk`
  have hconv : ∀ k j : Fin 9, j ≠ k → j ≠ k + 1 → 0 < planeOrient (w k) (w (k + 1)) (w j) := by
    intro k j hjk hjk1
    have hOAB : 0 < planeOrient (w (k + 5)) (w k) (w (k + 1)) := by
      rw [planeOrient_swap_left]; linarith [hr_neg k]
    by_cases hjk5 : j = k + 5
    · subst hjk5; rw [planeOrient_cyclic, planeOrient_cyclic]; exact hOAB
    · have hOA : dist (w (k + 5)) (w k) = D := by rw [dist_comm]; exact hw_edge k
      have hOB : dist (w (k + 5)) (w (k + 1)) = D := by
        rw [← (by decide : ∀ k : Fin 9, k + 5 + 5 = k + 1) k]; exact hw_edge (k + 5)
      have hout : planeOrient (w (k + 5)) (w k) (w j) < 0 ∨
          0 < planeOrient (w (k + 5)) (w (k + 1)) (w j) := by
        set t : Fin 9 := j - k
        have hj : j = k + t := by simp [t]
        rw [hj]
        have ht0 : t ≠ 0 := sub_ne_zero.mpr hjk
        have ht1 : t ≠ 1 := fun h => hjk1 (by rw [hj, h])
        have ht5 : t ≠ 5 := fun h => hjk5 (by rw [hj, h])
        have hcases : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 7 ∨ t = 8 :=
          (by decide : ∀ t : Fin 9, t ≠ 0 → t ≠ 1 → t ≠ 5 →
            t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 7 ∨ t = 8) t ht0 ht1 ht5
        have halt_k := halt k (hr_neg k)
        have halt_k5 := halt (k + 5) (hr_neg (k + 5))
        have heq_k5 : k + 5 + 5 = k + 1 := (by decide : ∀ k : Fin 9, k + 5 + 5 = k + 1) k
        rcases hcases with ht | ht | ht | ht | ht | ht
        · right
          rw [ht, (by decide : ∀ k : Fin 9, k + 2 = k + 5 + 6) k, ← heq_k5]
          exact halt_k5.2.1
        · right
          rw [ht, (by decide : ∀ k : Fin 9, k + 3 = k + 5 + 7) k, ← heq_k5]
          exact halt_k5.2.2.2.1
        · right
          rw [ht, (by decide : ∀ k : Fin 9, k + 4 = k + 5 + 8) k, ← heq_k5]
          exact halt_k5.2.2.2.2.2.1
        · left; rw [ht, planeOrient_swap_left]; linarith only [halt_k.2.1]
        · left; rw [ht, planeOrient_swap_left]; linarith only [halt_k.2.2.2.1]
        · left; rw [ht, planeOrient_swap_left]; linarith only [halt_k.2.2.2.2.2.1]
      exact planeOrient_chord_pos_of_disk hOA hOB (hw_le (k + 5) j) hOAB hout
  -- Interior angle sum is `7π`, so some consecutive pair of angles exceeds `3π/2`
  let α : Fin 9 → ℝ := fun k => EuclideanGeometry.angle (w (k - 1)) (w k) (w (k + 1))
  have hsum7 : (∑ k : Fin 9, α k) = 7 * Real.pi := convex_nona_angle_sum hconv
  have hsum_shift1 : (∑ k : Fin 9, α (k + 1)) = 7 * Real.pi := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : Fin 9)) α
    simpa [Equiv.addRight, hsum7] using h
  have hsum_shift2 : (∑ k : Fin 9, α (k + 2)) = 7 * Real.pi := by
    have h := Equiv.sum_comp (Equiv.addRight (2 : Fin 9)) α
    simpa [Equiv.addRight, hsum7] using h
  have hex_k : ∃ k : Fin 9, 3 * Real.pi / 2 < α (k + 1) + α (k + 2) := by
    by_contra h
    have h' : ∀ k : Fin 9, α (k + 1) + α (k + 2) ≤ 3 * Real.pi / 2 :=
      fun k => le_of_not_gt (fun hk => h ⟨k, hk⟩)
    have hle_sum : (∑ k : Fin 9, (α (k + 1) + α (k + 2))) ≤
        ∑ _k : Fin 9, (3 * Real.pi / 2) := Finset.sum_le_sum (fun k _ => h' k)
    rw [Finset.sum_add_distrib, hsum_shift1, hsum_shift2] at hle_sum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_sum
    norm_num at hle_sum
    linarith only [hle_sum, Real.pi_pos]
  obtain ⟨k, hk⟩ := hex_k
  -- Consecutive 4 vertices `w k, w (k+1), w (k+2), w (k+3)` have no diameter edge
  have hno_diam_quad : ∀ i j : Fin 9,
      i ∈ ({k, k + 1, k + 2, k + 3} : Finset (Fin 9)) →
      j ∈ ({k, k + 1, k + 2, k + 3} : Finset (Fin 9)) →
      i ≠ j → dist (w i) (w j) = d₁ ∨ dist (w i) (w j) = d₂ := by
    intro i j hi hj hij
    have hnochord_idx : ∀ a b c : Fin 9,
        (a = c ∨ a = c + 1 ∨ a = c + 2 ∨ a = c + 3) →
        (b = c ∨ b = c + 1 ∨ b = c + 2 ∨ b = c + 3) →
        a ≠ b → 2 * a ≠ 2 * b ∧ 2 * b ≠ 2 * a + 1 ∧ 2 * a ≠ 2 * b + 1 := by
      decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    obtain ⟨hpq, h1, h2⟩ := hnochord_idx i j k hi hj hij
    have hneD : dist (v (2 * i)) (v (2 * j)) ≠ D :=
      diam_odd_cycle_no_chord (k := 4) (by norm_num) hD hinj hleD_v hcycle hpq h1 h2
    rw [hw_dist]
    rcases hdist (2 * i) (2 * j) hpq with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hneD
  have hside_a : 0 < planeOrient (w (k + 1)) (w (k + 2)) (w k) := by
    have : k + 1 + 1 = k + 2 := by abel
    rw [← this]
    exact hconv (k + 1) k ((by decide : ∀ k : Fin 9, k ≠ k + 1) k)
      ((by decide : ∀ k : Fin 9, k ≠ k + 1 + 1) k)
  have hside_d : 0 < planeOrient (w (k + 1)) (w (k + 2)) (w (k + 3)) := by
    have : k + 1 + 1 = k + 2 := by abel
    rw [← this]
    exact hconv (k + 1) (k + 3) ((by decide : ∀ k : Fin 9, k + 3 ≠ k + 1) k)
      ((by decide : ∀ k : Fin 9, k + 3 ≠ k + 1 + 1) k)
  have hpair : ∀ x ∈ ({w k, w (k + 1), w (k + 2), w (k + 3)} : Finset Plane),
      ∀ y ∈ ({w k, w (k + 1), w (k + 2), w (k + 3)} : Finset Plane),
      x ≠ y → dist x y = d₁ ∨ dist x y = d₂ := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hno_diam_quad k (k + 1) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad k (k + 2) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad k (k + 3) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad (k + 1) k (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact absurd rfl hxy
    · exact hno_diam_quad (k + 1) (k + 2) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad (k + 1) (k + 3) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad (k + 2) k (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad (k + 2) (k + 1) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact absurd rfl hxy
    · exact hno_diam_quad (k + 2) (k + 3) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad (k + 3) k (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad (k + 3) (k + 1) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact hno_diam_quad (k + 3) (k + 2) (by simp) (by simp) (fun h => hxy (congrArg w h))
    · exact absurd rfl hxy
  have hang : 3 * Real.pi / 2 <
      EuclideanGeometry.angle (w k) (w (k + 1)) (w (k + 2)) +
      EuclideanGeometry.angle (w (k + 1)) (w (k + 2)) (w (k + 3)) := by
    have hk1m : k + 1 - 1 = k := by abel
    have hk1p : k + 1 + 1 = k + 2 := by abel
    have hk2m : k + 2 - 1 = k + 1 := by abel
    have hk2p : k + 2 + 1 = k + 3 := by abel
    simpa only [α, hk1m, hk1p, hk2m, hk2p] using hk
  exact no_two_dist_quad_large_adj_angles hd₁ hd₁₂ hside_a hside_d hpair hang

-- ### Section 5: Main theorem

/-- Every 9-point set in `ℝ²` determines at least 4 distinct distances. -/
theorem four_le_distinctDistances_of_card_nine {A : Finset Plane} (hcard : A.card = 9) :
    4 ≤ distinctDistances A := by
  by_contra hlt
  have hle : distinctDistances A ≤ 3 := by omega
  let S : Finset ℝ := distanceSet A
  have hScard : S.card ≤ 3 := hle
  have hSpos : ∀ r ∈ S, 0 < r := by
    intro r hr
    simp only [S, distanceSet, Finset.mem_image, Finset.mem_offDiag] at hr
    rcases hr with ⟨⟨x, y⟩, ⟨_, _, hxy⟩, rfl⟩
    exact dist_pos.mpr hxy
  have hSne : S.Nonempty := by
    have h2 : 1 < A.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    exact ⟨dist x y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
  let D : ℝ := S.max' hSne
  have hDmem : D ∈ S := Finset.max'_mem S hSne
  have hDpos : 0 < D := hSpos D hDmem
  have hleD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp [hDpos.le]
    · exact Finset.le_max' S (dist x y)
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  let T : Finset ℝ := S.erase D
  have hTcard : T.card ≤ 2 := by
    have h1 : T.card = S.card - 1 := Finset.card_erase_of_mem hDmem
    omega
  have hTlt : ∀ r ∈ T, 0 < r ∧ r < D := by
    intro r hr
    have hne : r ≠ D := (Finset.mem_erase.mp hr).1
    have hmem : r ∈ S := (Finset.mem_erase.mp hr).2
    exact ⟨hSpos r hmem, lt_of_le_of_ne (Finset.le_max' S r hmem) hne⟩
  have hvals : ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ < d₂ ∧ d₂ < D ∧
      ∀ r ∈ S, r = d₁ ∨ r = d₂ ∨ r = D := by
    rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2) with h0 | h1 | h2
    · refine ⟨D / 3, 2 * D / 3, by linarith, by linarith, by linarith, fun r hr => ?_⟩
      by_cases hrD : r = D
      · exact Or.inr (Or.inr hrD)
      · exfalso
        have : r ∈ T := Finset.mem_erase.mpr ⟨hrD, hr⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact Finset.notMem_empty r this
    · obtain ⟨d₁, hT1⟩ := Finset.card_eq_one.mp h1
      have hd₁T : d₁ ∈ T := by rw [hT1]; exact Finset.mem_singleton_self d₁
      obtain ⟨hd₁pos, hd₁lt⟩ := hTlt d₁ hd₁T
      refine ⟨d₁, (d₁ + D) / 2, hd₁pos, by linarith, by linarith, fun r hr => ?_⟩
      by_cases hrD : r = D
      · exact Or.inr (Or.inr hrD)
      · have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrD, hr⟩
        rw [hT1, Finset.mem_singleton] at hrT
        exact Or.inl hrT
    · obtain ⟨a, b, hab, hT2⟩ := Finset.card_eq_two.mp h2
      have haT : a ∈ T := by rw [hT2]; simp
      have hbT : b ∈ T := by rw [hT2]; simp
      obtain ⟨hapos, halt⟩ := hTlt a haT
      obtain ⟨hbpos, hblt⟩ := hTlt b hbT
      rcases lt_or_gt_of_ne hab with hlt' | hgt'
      · refine ⟨a, b, hapos, hlt', hblt, fun r hr => ?_⟩
        by_cases hrD : r = D
        · exact Or.inr (Or.inr hrD)
        · have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrD, hr⟩
          rw [hT2, Finset.mem_insert, Finset.mem_singleton] at hrT
          rcases hrT with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · refine ⟨b, a, hbpos, hgt', halt, fun r hr => ?_⟩
        by_cases hrD : r = D
        · exact Or.inr (Or.inr hrD)
        · have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrD, hr⟩
          rw [hT2, Finset.mem_insert, Finset.mem_singleton] at hrT
          rcases hrT with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
  obtain ⟨d₁, d₂, hd₁, hd₁₂, hd₂D, hSvals⟩ := hvals
  have hdistA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d₁ ∨ dist x y = d₂ ∨ dist x y = D := by
    intro x hx y hy hxy
    exact hSvals (dist x y)
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  rcases diam_exists_indep_five_or_c9 hcard hDpos hleD with
    ⟨Q, hQA, hQcard, hQindep⟩ | ⟨v, hvinj, hvA, hvcyc⟩
  · exact no_six_pts_with_indep_five hQA hQcard (by omega) hd₁ hd₁₂ hd₂D hdistA hQindep
  · exact no_three_dist_c9 hd₁ hd₁₂ hd₂D hvinj
      (fun i j hij => hdistA (v i) (hvA i) (v j) (hvA j) (hvinj.ne hij)) hvcyc

/-- Lower bound `4 ≤ minimalDistinctDistances ℝ² 9`. -/
lemma minimalDistinctDistances_nine_ge_four :
    4 ≤ minimalDistinctDistances Plane 9 := by
  apply le_csInf
  · exact ⟨distinctDistances triGrid9Set, triGrid9Set, triGrid9Set_card_and_dists.1, rfl⟩
  · rintro m ⟨pts, hcard, rfl⟩
    exact four_le_distinctDistances_of_card_nine hcard

/-- Exact minimum number of distinct distances for 9 points in `ℝ²`:
`minimalDistinctDistances ℝ² 9 = 4`. -/
lemma minimalDistinctDistances_nine_eq_four :
    minimalDistinctDistances Plane 9 = 4 :=
  le_antisymm minimalDistinctDistances_nine_le_four minimalDistinctDistances_nine_ge_four

end Erdos91Nine
