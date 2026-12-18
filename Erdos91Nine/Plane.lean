module

public import Mathlib

/-!
# Planar coordinate geometry, Cayley–Menger determinant, diameter graphs, and orientation

Reusable lemmas on `ℝ²`: orthonormal frames, the 4-point Cayley–Menger determinant,
Heron determinant identity, trilateration uniqueness, similarity extension from distance
matrices, crossing / cycle obstructions for planar diameter graphs, strict convexity of the
unit sphere, and planar orientation / disk-sector / angle-additivity lemmas.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace Erdos91Nine.PlaneGeom

section Plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)]

/-- In a two-dimensional real inner product space, every unit vector `e₁` has a unit vector
`e₂` orthogonal to it, and `e₁, e₂` are coordinates: every vector is
`⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂`. Use it to turn a plane geometry problem into coordinates. -/
theorem exists_plane_coords (e₁ : V) (h₁ : ‖e₁‖ = 1) :
    ∃ e₂ : V, ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ∀ v : V, v = ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂ := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  have hK : finrank ℝ (ℝ ∙ e₁)ᗮ = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₁)
    have hne : e₁ ≠ 0 := by rintro rfl; simp at h₁
    rw [finrank_span_singleton hne, Fact.out (p := finrank ℝ V = 2)] at h
    omega
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (ℝ ∙ e₁)ᗮ, w ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot
    (by intro h; rw [h] at hK; simp at hK)
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  set e₂ := ‖w‖⁻¹ • w with he₂
  have h₂ : ‖e₂‖ = 1 := by rw [he₂, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  have h₁₂ : ⟪e₁, e₂⟫ = 0 := by
    rw [he₂, inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]
  refine ⟨e₂, h₂, h₁₂, fun v => ?_⟩
  have hon : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h₁₂, real_inner_comm e₁ e₂, h₁, h₂]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simp [Fact.out (p := finrank ℝ V = 2)])
  let b := OrthonormalBasis.mk hon hsp.ge
  have := b.sum_repr' v
  simp only [b, OrthonormalBasis.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at this
  rw [real_inner_comm v e₁, real_inner_comm v e₂] at this
  exact this.symm


/-- A homogeneous 2×2 linear system with nonzero determinant has only the zero solution. -/
theorem eq_zero_of_two_linear {α₁ β₁ α₂ β₂ x y : ℝ} (h₁ : α₁ * x + β₁ * y = 0)
    (h₂ : α₂ * x + β₂ * y = 0) (hd : α₁ * β₂ - β₁ * α₂ ≠ 0) : x = 0 ∧ y = 0 := by
  have hx : x * (α₁ * β₂ - β₁ * α₂) = 0 := by linear_combination β₂ * h₁ - β₁ * h₂
  have hy : y * (α₁ * β₂ - β₁ * α₂) = 0 := by linear_combination α₁ * h₂ - α₂ * h₁
  exact ⟨(mul_eq_zero.1 hx).resolve_right hd, (mul_eq_zero.1 hy).resolve_right hd⟩

end Plane

section Frame

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

/-- Cartesian coordinates for plane geometry: for two distinct points `A`, `B` of a Euclidean
plane there are coordinate functions `X`, `Y` with `A = (0, 0)`, `B = (dist A B, 0)` and a chosen
point `Q` in the upper half plane (`0 ≤ Y Q`). Inner products of differences are computed from
coordinates, coordinates are affine along `lineMap`, and a point is determined by its
coordinates. Use it to turn a plane geometry problem with a distinguished segment `AB` into
algebra. -/
theorem exists_plane_frame (A B Q : Pt) (hAB : A ≠ B) :
    ∃ X Y : Pt → ℝ, X A = 0 ∧ Y A = 0 ∧ X B = dist A B ∧ Y B = 0 ∧ 0 ≤ Y Q ∧
      (∀ p q p' q' : Pt, ⟪p -ᵥ q, p' -ᵥ q'⟫ =
        (X p - X q) * (X p' - X q') + (Y p - Y q) * (Y p' - Y q')) ∧
      (∀ (p q : Pt) (τ : ℝ), X (AffineMap.lineMap p q τ) = X p + τ * (X q - X p) ∧
        Y (AffineMap.lineMap p q τ) = Y p + τ * (Y q - Y p)) ∧
      (∀ p q : Pt, X p = X q → Y p = Y q → p = q) := by
  have hd : 0 < dist A B := dist_pos.2 hAB
  set e₁ : V := (dist A B)⁻¹ • (B -ᵥ A) with he₁_def
  have hBA : B -ᵥ A = dist A B • e₁ := by
    rw [he₁_def, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have he₁ : ‖e₁‖ = 1 := by
    rw [he₁_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, ← dist_eq_norm_vsub V,
      dist_comm B A, inv_mul_cancel₀ hd.ne']
  clear_value e₁
  obtain ⟨f₂, hf₂, h1f, hcoF⟩ := exists_plane_coords e₁ he₁
  obtain ⟨e₂, he₂, h12, hco, hQpos⟩ : ∃ e₂ : V, ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      (∀ v : V, v = ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂) ∧ 0 ≤ ⟪Q -ᵥ A, e₂⟫ := by
    rcases le_total 0 ⟪Q -ᵥ A, f₂⟫ with h | h
    · exact ⟨f₂, hf₂, h1f, hcoF, h⟩
    · refine ⟨-f₂, by rw [norm_neg, hf₂], by rw [inner_neg_right, h1f, neg_zero],
        fun v => ?_, by rw [inner_neg_right]; linarith⟩
      rw [inner_neg_right, neg_smul, smul_neg, neg_neg]
      exact hcoF v
  refine ⟨fun p => ⟪p -ᵥ A, e₁⟫, fun p => ⟪p -ᵥ A, e₂⟫, ?_, ?_, ?_, ?_, hQpos, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp only [hBA, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]; ring
  · simp only [hBA, real_inner_smul_left, h12]; ring
  · intro p q p' q'
    have hv : ∀ (p q : Pt) (e : V), ⟪p -ᵥ q, e⟫ = ⟪p -ᵥ A, e⟫ - ⟪q -ᵥ A, e⟫ := fun p q e => by
      rw [← vsub_sub_vsub_cancel_right p q A, inner_sub_left]
    have hinner : ∀ u v : V, ⟪u, v⟫ = ⟪u, e₁⟫ * ⟪v, e₁⟫ + ⟪u, e₂⟫ * ⟪v, e₂⟫ := fun u v => by
      conv_lhs => rw [hco u, hco v]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h12,
        real_inner_comm e₁ e₂, real_inner_self_eq_norm_sq, he₁, he₂, RCLike.conj_to_real]
      ring
    rw [hinner, hv p q, hv p q, hv p' q', hv p' q']
  · intro p q τ
    have hv : ∀ (e : V), ⟪AffineMap.lineMap p q τ -ᵥ A, e⟫ =
        ⟪p -ᵥ A, e⟫ + τ * (⟪q -ᵥ A, e⟫ - ⟪p -ᵥ A, e⟫) := fun e => by
      rw [← vsub_add_vsub_cancel (AffineMap.lineMap p q τ) p A, AffineMap.lineMap_vsub_left,
        inner_add_left, real_inner_smul_left, ← vsub_sub_vsub_cancel_right q p A, inner_sub_left]
      ring
    exact ⟨hv e₁, hv e₂⟩
  · intro p q h1 h2
    rw [← vsub_left_cancel_iff (p := A), hco (p -ᵥ A), hco (q -ᵥ A)]
    simp only at h1 h2
    rw [h1, h2]

end Frame

section DistanceGeometry

/-- The 3×3 Gram determinant (scaled by 8) of four points with pairwise squared distances
`d01, d02, d03, d12, d13, d23`; equivalently (up to sign and constant factor) the 4-point
Cayley–Menger determinant. Use with `cayleyMengerPoly_eq_zero` to obtain a polynomial relation
among the six pairwise squared distances of any four points in `ℝ²`. -/
def cayleyMengerPoly (d01 d02 d03 d12 d13 d23 : ℝ) : ℝ :=
  let g11 := 2 * d01
  let g22 := 2 * d02
  let g33 := 2 * d03
  let g12 := d01 + d02 - d12
  let g13 := d01 + d03 - d13
  let g23 := d02 + d03 - d23
  g11 * (g22 * g33 - g23 * g23) - g12 * (g12 * g33 - g23 * g13) + g13 * (g12 * g23 - g22 * g13)

/-- Planar Cayley–Menger determinant identity: the six pairwise squared distances of any four
points in `ℝ²` satisfy `cayleyMengerPoly = 0`. Use in plane distance geometry (e.g. few-distance
sets or rigidity) to constrain realizable 4-point distance matrices. -/
theorem cayleyMengerPoly_eq_zero (p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2)) :
    cayleyMengerPoly (dist p0 p1 ^ 2) (dist p0 p2 ^ 2) (dist p0 p3 ^ 2)
      (dist p1 p2 ^ 2) (dist p1 p3 ^ 2) (dist p2 p3 ^ 2) = 0 := by
  have hdist : ∀ a b : EuclideanSpace ℝ (Fin 2), dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  dsimp only [cayleyMengerPoly]
  rw [hdist, hdist, hdist, hdist, hdist, hdist]
  set x1 := p1 0 - p0 0
  set y1 := p1 1 - p0 1
  set x2 := p2 0 - p0 0
  set y2 := p2 1 - p0 1
  set x3 := p3 0 - p0 0
  set y3 := p3 1 - p0 1
  have h11 : 2 * ((p0 0 - p1 0) ^ 2 + (p0 1 - p1 1) ^ 2) = 2 * (x1 * x1 + y1 * y1) := by ring
  have h22 : 2 * ((p0 0 - p2 0) ^ 2 + (p0 1 - p2 1) ^ 2) = 2 * (x2 * x2 + y2 * y2) := by ring
  have h33 : 2 * ((p0 0 - p3 0) ^ 2 + (p0 1 - p3 1) ^ 2) = 2 * (x3 * x3 + y3 * y3) := by ring
  have h12 : (p0 0 - p1 0) ^ 2 + (p0 1 - p1 1) ^ 2 + ((p0 0 - p2 0) ^ 2 + (p0 1 - p2 1) ^ 2) -
      ((p1 0 - p2 0) ^ 2 + (p1 1 - p2 1) ^ 2) = 2 * (x1 * x2 + y1 * y2) := by ring
  have h13 : (p0 0 - p1 0) ^ 2 + (p0 1 - p1 1) ^ 2 + ((p0 0 - p3 0) ^ 2 + (p0 1 - p3 1) ^ 2) -
      ((p1 0 - p3 0) ^ 2 + (p1 1 - p3 1) ^ 2) = 2 * (x1 * x3 + y1 * y3) := by ring
  have h23 : (p0 0 - p2 0) ^ 2 + (p0 1 - p2 1) ^ 2 + ((p0 0 - p3 0) ^ 2 + (p0 1 - p3 1) ^ 2) -
      ((p2 0 - p3 0) ^ 2 + (p2 1 - p3 1) ^ 2) = 2 * (x2 * x3 + y2 * y3) := by ring
  rw [h11, h22, h33, h12, h13, h23]
  ring

/-- Squared-distance Heron identity in `ℝ²`: four times the squared 2×2 determinant (twice the
signed area) of a triangle `(a, b, c)` equals
`4 * d(a, b)² * d(a, c)² - (d(a, b)² + d(a, c)² - d(b, c)²)²`.
Use to prove non-collinearity (`det ≠ 0`) directly from pairwise squared distances. -/
theorem four_mul_plane_det_sq (a b c : EuclideanSpace ℝ (Fin 2)) :
    4 * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) ^ 2 =
      4 * (dist a b ^ 2 * dist a c ^ 2) - (dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) ^ 2 := by
  have hsq : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  rw [hsq, hsq, hsq]
  ring

/-- Trilateration uniqueness in `ℝ²`: two points with equal squared distances to three
non-collinear points `a, b, c` (nonzero 2×2 determinant) must coincide.
Use whenever a point in the plane is uniquely determined by its distances to three non-collinear
anchor points. -/
theorem eq_of_dist_sq_eq_three {a b c u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0)
    (ha : dist u a ^ 2 = dist v a ^ 2)
    (hb : dist u b ^ 2 = dist v b ^ 2)
    (hc : dist u c ^ 2 = dist v c ^ 2) :
    u = v := by
  have hsq : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  rw [hsq, hsq] at ha hb hc
  have hlin1 : (b 0 - a 0) * (u 0 - v 0) + (b 1 - a 1) * (u 1 - v 1) = 0 := by
    have hid : 2 * ((b 0 - a 0) * (u 0 - v 0) + (b 1 - a 1) * (u 1 - v 1)) =
        ((u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2) - ((u 0 - b 0) ^ 2 + (u 1 - b 1) ^ 2) -
        ((v 0 - a 0) ^ 2 + (v 1 - a 1) ^ 2) + ((v 0 - b 0) ^ 2 + (v 1 - b 1) ^ 2) := by ring
    linarith
  have hlin2 : (c 0 - a 0) * (u 0 - v 0) + (c 1 - a 1) * (u 1 - v 1) = 0 := by
    have hid : 2 * ((c 0 - a 0) * (u 0 - v 0) + (c 1 - a 1) * (u 1 - v 1)) =
        ((u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2) - ((u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2) -
        ((v 0 - a 0) ^ 2 + (v 1 - a 1) ^ 2) + ((v 0 - c 0) ^ 2 + (v 1 - c 1) ^ 2) := by ring
    linarith
  have ⟨hx, hy⟩ := eq_zero_of_two_linear hlin1 hlin2 hdet
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hx
  · exact sub_eq_zero.mp hy

/-- Planar similarity extension: two indexed families `p, q : ι → ℝ²` with proportional pairwise
distances `dist (q i) (q j) = c * dist (p i) (p j)` (`c > 0`) and three non-collinear points
`p i0, p i1, p i2` (nonzero 2×2 determinant) are related by a global similarity
`f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2)` with `f (p i) = q i` for all `i`.
Use to prove two planar point configurations are similar from their distance matrices. -/
theorem exists_dilationEquiv_of_dist_mul {ι : Type*}
    (p q : ι → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ i j : ι, dist (q i) (q j) = c * dist (p i) (p j))
    {i0 i1 i2 : ι}
    (hdet :
      (p i1 0 - p i0 0) * (p i2 1 - p i0 1) -
      (p i1 1 - p i0 1) * (p i2 0 - p i0 0) ≠ 0) :
    ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2), ∀ i : ι, f (p i) = q i := by
  let p0 := p i0; let p1 := p i1; let p2 := p i2
  let q0 := q i0; let q1 := q i1; let q2 := q i2
  let u1x := p1 0 - p0 0; let u1y := p1 1 - p0 1
  let u2x := p2 0 - p0 0; let u2y := p2 1 - p0 1
  let v1x := q1 0 - q0 0; let v1y := q1 1 - q0 1
  let v2x := q2 0 - q0 0; let v2y := q2 1 - q0 1
  let D := u1x * u2y - u1y * u2x
  let Dv := v1x * v2y - v1y * v2x
  have hD : D ≠ 0 := hdet
  have hsq : ∀ a b : EuclideanSpace ℝ (Fin 2), dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  have hdist_sq : ∀ i j : ι,
      (q i 0 - q j 0) ^ 2 + (q i 1 - q j 1) ^ 2 =
        c ^ 2 * ((p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) := by
    intro i j
    rw [← hsq, ← hsq, hdist i j, mul_pow]
  have hv1 : v1x ^ 2 + v1y ^ 2 = c ^ 2 * (u1x ^ 2 + u1y ^ 2) := hdist_sq i1 i0
  have hv2 : v2x ^ 2 + v2y ^ 2 = c ^ 2 * (u2x ^ 2 + u2y ^ 2) := hdist_sq i2 i0
  have hvdot : v1x * v2x + v1y * v2y = c ^ 2 * (u1x * u2x + u1y * u2y) := by
    have h12 := hdist_sq i1 i2
    have hid_v : 2 * (v1x * v2x + v1y * v2y) =
        (v1x ^ 2 + v1y ^ 2) + (v2x ^ 2 + v2y ^ 2) -
        ((q1 0 - q2 0) ^ 2 + (q1 1 - q2 1) ^ 2) := by
      dsimp only [v1x, v1y, v2x, v2y]; ring
    have hid_u : 2 * (u1x * u2x + u1y * u2y) =
        (u1x ^ 2 + u1y ^ 2) + (u2x ^ 2 + u2y ^ 2) -
        ((p1 0 - p2 0) ^ 2 + (p1 1 - p2 1) ^ 2) := by
      dsimp only [u1x, u1y, u2x, u2y]; ring
    have h2 : 2 * (v1x * v2x + v1y * v2y) = c ^ 2 * (2 * (u1x * u2x + u1y * u2y)) := by
      rw [hid_v, hv1, hv2, h12, hid_u]; ring
    linarith
  have hDv : Dv ≠ 0 := by
    intro h0
    have hlag_v : Dv ^ 2 = (v1x ^ 2 + v1y ^ 2) * (v2x ^ 2 + v2y ^ 2) -
        (v1x * v2x + v1y * v2y) ^ 2 := by
      dsimp only [Dv]; ring
    have hlag_u : D ^ 2 = (u1x ^ 2 + u1y ^ 2) * (u2x ^ 2 + u2y ^ 2) -
        (u1x * u2x + u1y * u2y) ^ 2 := by
      dsimp only [D]; ring
    have hpos : 0 < c ^ 4 * D ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hD)
    have heq : Dv ^ 2 = c ^ 4 * D ^ 2 := by
      rw [hlag_v, hv1, hv2, hvdot, hlag_u]; ring
    rw [h0] at heq
    linarith
  let fFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x =>
    let α := ((x 0 - p0 0) * u2y - (x 1 - p0 1) * u2x) / D
    let β := (u1x * (x 1 - p0 1) - u1y * (x 0 - p0 0)) / D
    WithLp.toLp 2 ![q0 0 + α * v1x + β * v2x, q0 1 + α * v1y + β * v2y]
  let fInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y =>
    let α := ((y 0 - q0 0) * v2y - (y 1 - q0 1) * v2x) / Dv
    let β := (v1x * (y 1 - q0 1) - v1y * (y 0 - q0 0)) / Dv
    WithLp.toLp 2 ![p0 0 + α * u1x + β * u2x, p0 1 + α * u1y + β * u2y]
  have hleft : Function.LeftInverse fInv fFun := by
    intro x
    ext k
    fin_cases k
    · simp only [fInv, fFun, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
    · simp only [fInv, fFun, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
  have hright : Function.RightInverse fInv fFun := by
    intro y
    ext k
    fin_cases k
    · simp only [fInv, fFun, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
    · simp only [fInv, fFun, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
  have hf_dist : ∀ x y : EuclideanSpace ℝ (Fin 2), dist (fFun x) (fFun y) = c * dist x y := by
    intro x y
    have hsq_eq : dist (fFun x) (fFun y) ^ 2 = (c * dist x y) ^ 2 := by
      rw [mul_pow, hsq, hsq]
      set dα := ((x 0 - y 0) * u2y - (x 1 - y 1) * u2x) / D
      set dβ := (u1x * (x 1 - y 1) - u1y * (x 0 - y 0)) / D
      have hfx0 : fFun x 0 - fFun y 0 = dα * v1x + dβ * v2x := by
        simp only [fFun, Fin.isValue, Matrix.cons_val_zero, dα, dβ]
        ring
      have hfx1 : fFun x 1 - fFun y 1 = dα * v1y + dβ * v2y := by
        simp only [fFun, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, dα, dβ]
        ring
      have hux : dα * u1x + dβ * u2x = x 0 - y 0 := by
        simp only [dα, dβ]
        field_simp [hD]
        dsimp only [D]
        ring
      have huy : dα * u1y + dβ * u2y = x 1 - y 1 := by
        simp only [dα, dβ]
        field_simp [hD]
        dsimp only [D]
        ring
      rw [hfx0, hfx1, ← hux, ← huy]
      calc (dα * v1x + dβ * v2x) ^ 2 + (dα * v1y + dβ * v2y) ^ 2
          = dα ^ 2 * (v1x ^ 2 + v1y ^ 2) + 2 * dα * dβ * (v1x * v2x + v1y * v2y) +
            dβ ^ 2 * (v2x ^ 2 + v2y ^ 2) := by ring
        _ = c ^ 2 * (dα ^ 2 * (u1x ^ 2 + u1y ^ 2) + 2 * dα * dβ * (u1x * u2x + u1y * u2y) +
            dβ ^ 2 * (u2x ^ 2 + u2y ^ 2)) := by rw [hv1, hv2, hvdot]; ring
        _ = c ^ 2 * ((dα * u1x + dβ * u2x) ^ 2 + (dα * u1y + dβ * u2y) ^ 2) := by ring
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hc.le dist_nonneg)).mp hsq_eq
  let r : NNReal := ⟨c, hc.le⟩
  have hr : r ≠ 0 := by
    intro h
    have : c = 0 := congrArg NNReal.toReal h
    linarith
  let f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2) :=
    DilationEquiv.mk ⟨fFun, fInv, hleft, hright⟩ ⟨r, hr, fun x y => by
      rw [edist_dist, edist_dist, hf_dist x y, ENNReal.ofReal_mul hc.le]
      congr 1
      exact ENNReal.ofReal_eq_coe_nnreal hc.le⟩
  have hf0 : f p0 = q0 := by
    change fFun p0 = q0
    ext k
    fin_cases k <;> simp [fFun]
  have hf1 : f p1 = q1 := by
    change fFun p1 = q1
    ext k
    fin_cases k
    · change q0 0 + (u1x * u2y - u1y * u2x) / D * v1x + (u1x * u1y - u1y * u1x) / D * v2x = q1 0
      field_simp [hD]
      dsimp only [D, v1x]
      ring
    · change q0 1 + (u1x * u2y - u1y * u2x) / D * v1y + (u1x * u1y - u1y * u1x) / D * v2y = q1 1
      field_simp [hD]
      dsimp only [D, v1y]
      ring
  have hf2 : f p2 = q2 := by
    change fFun p2 = q2
    ext k
    fin_cases k
    · change q0 0 + (u2x * u2y - u2y * u2x) / D * v1x + (u1x * u2y - u1y * u2x) / D * v2x = q2 0
      field_simp [hD]
      dsimp only [D, v2x]
      ring
    · change q0 1 + (u2x * u2y - u2y * u2x) / D * v1y + (u1x * u2y - u1y * u2x) / D * v2y = q2 1
      field_simp [hD]
      dsimp only [D, v2y]
      ring
  refine ⟨f, fun i => ?_⟩
  have hwd : ∀ j : ι, dist (f (p i)) (f (p j)) ^ 2 = dist (q i) (q j) ^ 2 := by
    intro j
    change dist (fFun (p i)) (fFun (p j)) ^ 2 = _
    rw [hf_dist, hdist]
  exact eq_of_dist_sq_eq_three hDv
    (by have h := hwd i0; rw [show f (p i0) = q0 from hf0] at h; exact h)
    (by have h := hwd i1; rw [show f (p i1) = q1 from hf1] at h; exact h)
    (by have h := hwd i2; rw [show f (p i2) = q2 from hf2] at h; exact h)

end DistanceGeometry

section DistanceScalingAndAffine

/-- `cayleyMengerPoly` is homogeneous of degree 3 in all six squared distances:
`cayleyMengerPoly (c * d₀₁) ... = c ^ 3 * cayleyMengerPoly d₀₁ ...`. Use when rescaling all
pairwise distances of a 4-point configuration. -/
theorem cayleyMengerPoly_scale (c d01 d02 d03 d12 d13 d23 : ℝ) :
    cayleyMengerPoly (c * d01) (c * d02) (c * d03) (c * d12) (c * d13) (c * d23) =
      c ^ 3 * cayleyMengerPoly d01 d02 d03 d12 d13 d23 := by
  simp only [cayleyMengerPoly]; ring

/-- Affine squared-distance identity in a real inner product space: if
`q₃ = a • q₀ + b • q₁ + c • q₂` with `a + b + c = 1`, then for every point `p`,
`dist p q₃ ^ 2` equals `a * dist p q₀ ^ 2 + b * dist p q₁ ^ 2 + c * dist p q₂ ^ 2` plus a
constant independent of `p`. Use to derive linear relations among squared distances to four
points from an affine dependence. -/
theorem affine_sq_dist_identity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b c : ℝ} (habc : a + b + c = 1) {q0 q1 q2 q3 : V}
    (hq3 : q3 = a • q0 + b • q1 + c • q2) (p : V) :
    dist p q3 ^ 2 =
      a * dist p q0 ^ 2 + b * dist p q1 ^ 2 + c * dist p q2 ^ 2 +
        (‖q3‖ ^ 2 - a * ‖q0‖ ^ 2 - b * ‖q1‖ ^ 2 - c * ‖q2‖ ^ 2) := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub,
    norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hq3]
  simp only [inner_add_right, inner_smul_right]
  linear_combination -‖p‖ ^ 2 * habc

end DistanceScalingAndAffine

section DiameterGraph

/-- Twice the signed area (2×2 determinant) of three points in `ℝ²`:
`(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)`. Positive iff `(a, b, c)` is
oriented counterclockwise, zero iff `a, b, c` are collinear. -/
def planeOrient (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Cauchy–Binet identity for `planeOrient`: the product of two determinants sharing `(a, b)`
equals the Gram determinant of `(b - a, c - a)` and `(b - a, d - a)`. -/
private lemma planeOrient_mul_eq_inner (a b c d : EuclideanSpace ℝ (Fin 2)) :
    planeOrient a b c * planeOrient a b d =
      inner ℝ (b -ᵥ a) (b -ᵥ a) * inner ℝ (c -ᵥ a) (d -ᵥ a) -
        inner ℝ (b -ᵥ a) (c -ᵥ a) * inner ℝ (b -ᵥ a) (d -ᵥ a) := by
  simp only [planeOrient, vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply,
    PiLp.sub_apply]
  ring

/-- Pure real-algebra core of `diam_orient_neg`: in a frame with `a = (0, 0)` and `b = (D, 0)`,
if `c = (xc, yc)` and `d = (xd, yd)` are distinct from `a, b`, at distance `≤ D` from `a, b`,
and at distance `D` from each other, then `yc * yd < 0`. -/
private lemma diam_frame_y_neg {D xc yc xd yd : ℝ} (hD : 0 < D)
    (hac_pos : 0 < xc ^ 2 + yc ^ 2) (had_pos : 0 < xd ^ 2 + yd ^ 2)
    (hbc_pos : 0 < (D - xc) ^ 2 + yc ^ 2) (hbd_pos : 0 < (D - xd) ^ 2 + yd ^ 2)
    (hac_le : xc ^ 2 + yc ^ 2 ≤ D ^ 2) (had_le : xd ^ 2 + yd ^ 2 ≤ D ^ 2)
    (hbc_le : (D - xc) ^ 2 + yc ^ 2 ≤ D ^ 2) (hbd_le : (D - xd) ^ 2 + yd ^ 2 ≤ D ^ 2)
    (hcd_eq : (xc - xd) ^ 2 + (yc - yd) ^ 2 = D ^ 2) :
    yc * yd < 0 := by
  have hXc_pos : 0 < xc := by nlinarith only [hD, hac_pos, hbc_le]
  have hXc_lt : xc < D := by nlinarith only [hD, hbc_pos, hac_le]
  have hXd_pos : 0 < xd := by nlinarith only [hD, had_pos, hbd_le]
  have hXd_lt : xd < D := by nlinarith only [hD, hbd_pos, had_le]
  by_contra hge
  push Not at hge
  have hy : (yc - yd) ^ 2 ≤ yc ^ 2 ∨ (yc - yd) ^ 2 ≤ yd ^ 2 := by
    rcases le_or_gt yc yd with hcdY | hdcY
    · rcases le_or_gt 0 yc with h0 | h0
      · right; nlinarith only [hcdY, h0]
      · left; nlinarith only [hge, hcdY, h0]
    · rcases le_or_gt 0 yd with h0 | h0
      · left; nlinarith only [hdcY, h0]
      · right; nlinarith only [hge, hdcY, h0]
  rcases hy with hy | hy
  · rcases le_or_gt xc xd with hx | hx
    · nlinarith only [hXc_lt, hXd_lt, hx, hy, hbc_le, hcd_eq]
    · nlinarith only [hXd_pos, hx, hy, hac_le, hcd_eq]
  · rcases le_or_gt xc xd with hx | hx
    · nlinarith only [hXc_pos, hx, hy, had_le, hcd_eq]
    · nlinarith only [hXc_lt, hXd_lt, hx, hy, hbd_le, hcd_eq]

/-- For two vertex-disjoint diameter segments `(a, b)` and `(c, d)` of length `D > 0` in `ℝ²`
with all cross distances `≤ D`, `c` and `d` lie on strictly opposite sides of the line `ab`
(`planeOrient a b c * planeOrient a b d < 0`). Use as the core orientation step for planar
diameter-graph crossing and cycle obstructions. -/
theorem diam_orient_neg {a b c d : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hdab : dist a b = D) (hdcd : dist c d = D)
    (hdac : dist a c ≤ D) (hdad : dist a d ≤ D) (hdbc : dist b c ≤ D) (hdbd : dist b d ≤ D) :
    planeOrient a b c * planeOrient a b d < 0 := by
  have hab : a ≠ b := fun h => by rw [h, dist_self] at hdab; linarith
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨X, Y, hXa, hYa, hXb, hYb, _, hinner, _, _⟩ :=
    exists_plane_frame a b c hab
  have hdist_sq : ∀ p q : EuclideanSpace ℝ (Fin 2), dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := by
    intro p q
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) p q, ← real_inner_self_eq_norm_sq, hinner p q p q]
    ring
  have horient : planeOrient a b c * planeOrient a b d = D ^ 2 * (Y c * Y d) := by
    rw [planeOrient_mul_eq_inner, hinner b a b a, hinner c a d a, hinner b a c a, hinner b a d a,
      hXa, hYa, hXb, hYb, hdab]
    ring
  rw [horient]
  have hac_pos : 0 < X c ^ 2 + Y c ^ 2 := by
    have h := sq_pos_of_pos (dist_pos.mpr hac)
    rw [hdist_sq, hXa, hYa] at h; linarith
  have had_pos : 0 < X d ^ 2 + Y d ^ 2 := by
    have h := sq_pos_of_pos (dist_pos.mpr had)
    rw [hdist_sq, hXa, hYa] at h; linarith
  have hbc_pos : 0 < (D - X c) ^ 2 + Y c ^ 2 := by
    have h := sq_pos_of_pos (dist_pos.mpr hbc)
    rw [hdist_sq, hXb, hYb, hdab] at h; linarith
  have hbd_pos : 0 < (D - X d) ^ 2 + Y d ^ 2 := by
    have h := sq_pos_of_pos (dist_pos.mpr hbd)
    rw [hdist_sq, hXb, hYb, hdab] at h; linarith
  have hac_le : X c ^ 2 + Y c ^ 2 ≤ D ^ 2 := by
    have h : dist a c ^ 2 ≤ D ^ 2 := by nlinarith only [hdac, dist_nonneg (x := a) (y := c)]
    rw [hdist_sq, hXa, hYa] at h; linarith
  have had_le : X d ^ 2 + Y d ^ 2 ≤ D ^ 2 := by
    have h : dist a d ^ 2 ≤ D ^ 2 := by nlinarith only [hdad, dist_nonneg (x := a) (y := d)]
    rw [hdist_sq, hXa, hYa] at h; linarith
  have hbc_le : (D - X c) ^ 2 + Y c ^ 2 ≤ D ^ 2 := by
    have h : dist b c ^ 2 ≤ D ^ 2 := by nlinarith only [hdbc, dist_nonneg (x := b) (y := c)]
    rw [hdist_sq, hXb, hYb, hdab] at h; linarith
  have hbd_le : (D - X d) ^ 2 + Y d ^ 2 ≤ D ^ 2 := by
    have h : dist b d ^ 2 ≤ D ^ 2 := by nlinarith only [hdbd, dist_nonneg (x := b) (y := d)]
    rw [hdist_sq, hXb, hYb, hdab] at h; linarith
  have hcd_eq : (X c - X d) ^ 2 + (Y c - Y d) ^ 2 = D ^ 2 := by
    have h : dist c d ^ 2 = D ^ 2 := by rw [hdcd]
    rw [hdist_sq] at h; exact h
  have hYneg := diam_frame_y_neg hD hac_pos had_pos hbc_pos hbd_pos
    hac_le had_le hbc_le hbd_le hcd_eq
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hD) hYneg

/-- Two vertex-disjoint diameter segments `(a, b)` and `(c, d)` of length `D > 0` in `ℝ²`
(all cross distances `≤ D`) intersect strictly in their interiors. Use to rule out disjoint
non-crossing diameter edges in planar point sets. -/
theorem diam_edges_cross {a b c d : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hdab : dist a b = D) (hdcd : dist c d = D)
    (hdac : dist a c ≤ D) (hdad : dist a d ≤ D) (hdbc : dist b c ≤ D) (hdbd : dist b d ≤ D) :
    ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
      (1 - t) • a + t • b = (1 - u) • c + u • d := by
  have hs := diam_orient_neg hD hac had hbc hbd hdab hdcd hdac hdad hdbc hdbd
  have ho := diam_orient_neg hD hac.symm hbc.symm had.symm hbd.symm hdcd hdab
    (by rw [dist_comm]; exact hdac) (by rw [dist_comm]; exact hdbc)
    (by rw [dist_comm]; exact hdad) (by rw [dist_comm]; exact hdbd)
  set s1 := planeOrient a b c
  set s2 := -planeOrient a b d
  set o1 := planeOrient c d a
  set o2 := -planeOrient c d b
  have hs_pos : 0 < s1 * s2 := by dsimp [s1, s2]; linarith
  have ho_pos : 0 < o1 * o2 := by dsimp [o1, o2]; linarith
  have hfrac : ∀ x y : ℝ, 0 < x * y → x + y ≠ 0 ∧ 0 < x / (x + y) ∧ x / (x + y) < 1 := by
    intro x y hxy
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hxy.ne') with hx | hx
    · have hy : y < 0 := by nlinarith
      refine ⟨by linarith, div_pos_of_neg_of_neg hx (by linarith), ?_⟩
      rw [← neg_div_neg_eq, div_lt_one (by linarith)]
      linarith
    · have hy : 0 < y := by nlinarith
      refine ⟨by linarith, div_pos hx (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]
      linarith
  obtain ⟨hsum_s, hu0, hu1⟩ := hfrac s1 s2 hs_pos
  obtain ⟨hsum_o, ht0, ht1⟩ := hfrac o1 o2 ho_pos
  refine ⟨o1 / (o1 + o2), s1 / (s1 + s2), ht0, ht1, hu0, hu1, ?_⟩
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
    field_simp [hsum_s, hsum_o] <;>
    dsimp only [s1, s2, o1, o2, planeOrient] <;>
    ring

/-- A diameter graph in `ℝ²` has no simple cycle of even length `2 * k ≥ 4`. Use to rule out
even cycles (and hence chords of odd cycles or two neighbors on an odd cycle) in planar
diameter graphs. -/
theorem diam_no_even_cycle {k : ℕ} (hk : 2 ≤ k) {v : Fin (2 * k) → EuclideanSpace ℝ (Fin 2)}
    {D : ℝ} (hD : 0 < D) (hinj : Function.Injective v)
    (hle : ∀ i j, dist (v i) (v j) ≤ D)
    (hcyc : ∀ i : Fin (2 * k),
      dist (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) = D) : False := by
  let v0 := v ⟨0, by omega⟩
  let v1 := v ⟨1, by omega⟩
  let v2 := v ⟨2, by omega⟩
  let vm := v ⟨2 * k - 1, by omega⟩
  have h01 : v0 ≠ v1 := fun h => by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hd01 : dist v0 v1 = D := by
    have h := hcyc ⟨0, by omega⟩
    have hmod : (0 + 1) % (2 * k) = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [v0, v1, hmod] using h
  have hd12 : dist v1 v2 = D := by
    have h := hcyc ⟨1, by omega⟩
    have hmod : (1 + 1) % (2 * k) = 2 := Nat.mod_eq_of_lt (by omega)
    simpa [v1, v2, hmod] using h
  have hdm0 : dist vm v0 = D := by
    have h := hcyc ⟨2 * k - 1, by omega⟩
    have hmod : (2 * k - 1 + 1) % (2 * k) = 0 := by
      have : 2 * k - 1 + 1 = 2 * k := by omega
      rw [this, Nat.mod_self]
    simpa [vm, v0, hmod] using h
  have hstep : ∀ (m : ℕ) (hm : m + 3 < 2 * k),
      planeOrient v0 v1 (v ⟨m + 2, by omega⟩) * planeOrient v0 v1 (v ⟨m + 3, hm⟩) < 0 := by
    intro m hm
    have hne : ∀ (a b : Fin (2 * k)), a.1 ≠ b.1 → v a ≠ v b := fun a b hab h =>
      hab (congrArg Fin.val (hinj h))
    have hdm : dist (v ⟨m + 2, by omega⟩) (v ⟨m + 3, hm⟩) = D := by
      have h := hcyc ⟨m + 2, by omega⟩
      have hmod : (m + 2 + 1) % (2 * k) = m + 3 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using h
    exact diam_orient_neg hD
      (hne _ _ (by dsimp; omega)) (hne _ _ (by dsimp; omega))
      (hne _ _ (by dsimp; omega)) (hne _ _ (by dsimp; omega))
      hd01 hdm (hle _ _) (hle _ _) (hle _ _) (hle _ _)
  have halt : ∀ (m : ℕ) (hm : m + 2 < 2 * k),
      0 < (-1 : ℝ) ^ m * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 2, hm⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 := hstep 0 (by omega)
      have hv2_ne : planeOrient v0 v1 v2 ≠ 0 := by
        intro hz
        dsimp only [v2] at hz
        rw [hz, zero_mul] at h0
        exact lt_irrefl 0 h0
      simp only [pow_zero, one_mul, v2]
      exact mul_self_pos.mpr hv2_ne
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hcur := hstep m hm
      have hm_ne : planeOrient v0 v1 (v ⟨m + 2, by omega⟩) ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hcur; exact lt_irrefl 0 hcur
      have hsq : 0 < planeOrient v0 v1 (v ⟨m + 2, by omega⟩) ^ 2 := sq_pos_of_ne_zero hm_ne
      have hmul :
          0 < ((-1 : ℝ) ^ (m + 1) * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 3, hm⟩))) *
            planeOrient v0 v1 (v ⟨m + 2, by omega⟩) ^ 2 := by
        have hprod :
            ((-1 : ℝ) ^ m * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 2, by omega⟩))) *
              (planeOrient v0 v1 (v ⟨m + 2, by omega⟩) * planeOrient v0 v1 (v ⟨m + 3, hm⟩)) < 0 :=
          mul_neg_of_pos_of_neg hprev hcur
        have heq :
            ((-1 : ℝ) ^ (m + 1) * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 3, hm⟩))) *
              planeOrient v0 v1 (v ⟨m + 2, by omega⟩) ^ 2 =
            - (((-1 : ℝ) ^ m * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 2, by omega⟩))) *
              (planeOrient v0 v1 (v ⟨m + 2, by omega⟩) * planeOrient v0 v1 (v ⟨m + 3, hm⟩))) := by
          rw [pow_succ]; ring
        linarith
      exact pos_of_mul_pos_left hmul hsq.le
  have horient_neg : planeOrient v0 v1 v2 * planeOrient v0 v1 vm < 0 := by
    have hlast := halt (2 * k - 3) (by omega)
    have hodd : (-1 : ℝ) ^ (2 * k - 3) = -1 := by
      have : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    have hidx : (⟨2 * k - 3 + 2, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hodd, hidx] at hlast
    dsimp only [vm]
    linarith
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨X, Y, hX0, hY0, hX1, hY1, _, hinner, _, _⟩ :=
    exists_plane_frame v0 v1 v2 h01
  have hdist_sq : ∀ p q : EuclideanSpace ℝ (Fin 2), dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := by
    intro p q
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) p q, ← real_inner_self_eq_norm_sq, hinner p q p q]
    ring
  have horient_frame : planeOrient v0 v1 v2 * planeOrient v0 v1 vm = D ^ 2 * (Y v2 * Y vm) := by
    rw [planeOrient_mul_eq_inner, hinner v1 v0 v1 v0, hinner v2 v0 vm v0, hinner v1 v0 v2 v0,
      hinner v1 v0 vm v0, hX0, hY0, hX1, hY1, hd01]
    ring
  have hYneg : Y v2 * Y vm < 0 := by
    have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
    rw [horient_frame] at horient_neg
    nlinarith
  have hv20 : v2 ≠ v0 := fun h => by have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hvm1 : vm ≠ v1 := fun h => by have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hd02_pos : 0 < dist v0 v2 ^ 2 := sq_pos_of_pos (dist_pos.mpr hv20.symm)
  have hd1m_pos : 0 < dist v1 vm ^ 2 := sq_pos_of_pos (dist_pos.mpr hvm1.symm)
  have hd12_sq : dist v1 v2 ^ 2 = D ^ 2 := by rw [hd12]
  have hdm0_sq : dist vm v0 ^ 2 = D ^ 2 := by rw [hdm0]
  have hd2m_le : dist v2 vm ^ 2 ≤ D ^ 2 := by
    have h := hle ⟨2, by omega⟩ ⟨2 * k - 1, by omega⟩
    nlinarith [dist_nonneg (x := v2) (y := vm)]
  rw [hdist_sq, hX0, hY0] at hd02_pos hdm0_sq
  rw [hdist_sq, hX1, hY1, hd01] at hd1m_pos hd12_sq
  rw [hdist_sq] at hd2m_le
  have hX2_pos : 0 < X v2 := by nlinarith
  have hXm_lt : X vm < D := by nlinarith
  nlinarith

/-- In a diameter graph in `ℝ²`, no diameter edge `(p, q)` is vertex-disjoint from an odd
cycle of diameter edges. Use to show that vertices outside an odd cycle in a planar diameter
graph form an independent set. -/
theorem diam_odd_cycle_outside_indep {k : ℕ} (hk : 1 ≤ k)
    {v : Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2)}
    {p q : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hp : ∀ i, p ≠ v i) (hq : ∀ i, q ≠ v i)
    (hcyc : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D)
    (hdpq : dist p q = D)
    (hle_p : ∀ i, dist p (v i) ≤ D) (hle_q : ∀ i, dist q (v i) ≤ D) : False := by
  let idx (m : ℕ) : Fin (2 * k + 1) := ⟨m % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  let f (m : ℕ) : ℝ := planeOrient p q (v (idx m))
  have hidx_succ : ∀ m : ℕ, idx (m + 1) = idx m + 1 := by
    intro m
    ext
    change (m + 1) % (2 * k + 1) = (m % (2 * k + 1) + (1 : Fin (2 * k + 1)).1) % (2 * k + 1)
    have h1 : (1 : Fin (2 * k + 1)).1 = 1 := by
      show 1 % (2 * k + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    simp [Nat.add_mod]
  have hstep : ∀ m : ℕ, f m * f (m + 1) < 0 := by
    intro m
    dsimp only [f]
    rw [hidx_succ m]
    have hdist : dist (v (idx m)) (v (idx m + 1)) = D := hcyc (idx m)
    exact diam_orient_neg hD (hp _) (hp _) (hq _) (hq _) hdpq hdist
      (hle_p _) (hle_p _) (hle_q _) (hle_q _)
  have halt : ∀ m : ℕ, 0 < (-1 : ℝ) ^ m * (f 0 * f m) := by
    intro m
    induction m with
    | zero =>
      have h0 := hstep 0
      have hf0 : f 0 ≠ 0 := by intro hz; rw [hz, zero_mul] at h0; exact lt_irrefl 0 h0
      simp only [pow_zero, one_mul]
      exact mul_self_pos.mpr hf0
    | succ m ih =>
      have hcur := hstep m
      have hfm : f m ≠ 0 := by intro hz; rw [hz, zero_mul] at hcur; exact lt_irrefl 0 hcur
      have hsq : 0 < f m ^ 2 := sq_pos_of_ne_zero hfm
      have hmul : 0 < ((-1 : ℝ) ^ (m + 1) * (f 0 * f (m + 1))) * f m ^ 2 := by
        have hprod : ((-1 : ℝ) ^ m * (f 0 * f m)) * (f m * f (m + 1)) < 0 :=
          mul_neg_of_pos_of_neg ih hcur
        have heq :
            ((-1 : ℝ) ^ (m + 1) * (f 0 * f (m + 1))) * f m ^ 2 =
            - (((-1 : ℝ) ^ m * (f 0 * f m)) * (f m * f (m + 1))) := by
          rw [pow_succ]; ring
        linarith
      exact pos_of_mul_pos_left hmul hsq.le
  have hlast := halt (2 * k + 1)
  have hf_eq : f (2 * k + 1) = f 0 := by
    dsimp only [f, idx]
    congr 1
    ext
    simp
  have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]; norm_num
  rw [hf_eq, hodd] at hlast
  nlinarith

/-- Helper: in `Fin (2 * k + 1)`, if `i ≠ j` then `(j - i).val + (i - j).val = 2 * k + 1`. -/
private lemma fin_sub_add_sub_val {k : ℕ} {i j : Fin (2 * k + 1)} (hij : i ≠ j) :
    (j - i).1 + (i - j).1 = 2 * k + 1 := by
  have h1 : 0 < (j - i).1 := by
    by_contra h
    have h0 : (j - i).1 = 0 := by omega
    have : j - i = 0 := Fin.ext h0
    exact hij (sub_eq_zero.mp this).symm
  have h2 : 0 < (i - j).1 := by
    by_contra h
    have h0 : (i - j).1 = 0 := by omega
    have : i - j = 0 := Fin.ext h0
    exact hij (sub_eq_zero.mp this)
  have hsum : ((j - i) + (i - j)).1 = 0 := by simp
  have hmod : ((j - i).1 + (i - j).1) % (2 * k + 1) = 0 := hsum
  have hlt1 : (j - i).1 < 2 * k + 1 := (j - i).2
  have hlt2 : (i - j).1 < 2 * k + 1 := (i - j).2
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hq1 : q = 1 := by nlinarith
  nlinarith

/-- An odd cycle in a diameter graph in `ℝ²` has no chords: non-consecutive vertices on a
simple odd cycle of diameter edges have distance `< D`. -/
theorem diam_odd_cycle_no_chord {k : ℕ} (hk : 1 ≤ k)
    {v : Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2)}
    {D : ℝ} (hD : 0 < D) (hinj : Function.Injective v)
    (hle : ∀ i j, dist (v i) (v j) ≤ D)
    (hcyc : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D)
    {i j : Fin (2 * k + 1)} (hij : i ≠ j) (hji1 : j ≠ i + 1) (hij1 : i ≠ j + 1) :
    dist (v i) (v j) ≠ D := by
  intro hdist
  have hstep : ∀ a b : Fin (2 * k + 1),
      dist (v a) (v b) = D → 3 ≤ (b - a).1 → (b - a).1 % 2 = 1 → False := by
    intro a b hab hd3 hdodd
    set d := (b - a).1
    set m := (d + 1) / 2
    have hm2 : 2 ≤ m := by omega
    have h2m : 2 * m = d + 1 := by omega
    have hdlt : d < 2 * k + 1 := (b - a).2
    let w : Fin (2 * m) → EuclideanSpace ℝ (Fin 2) := fun t => v (a + ⟨t.1, by omega⟩)
    refine diam_no_even_cycle hm2 hD (v := w) ?_ (fun _ _ => hle _ _) ?_
    · intro s t hst
      have h1 := add_left_cancel (hinj hst)
      have h2 := congrArg Fin.val h1
      exact Fin.ext h2
    · intro t
      dsimp only [w]
      by_cases ht : t.1 + 1 < 2 * m
      · have hmod : (t.1 + 1) % (2 * m) = t.1 + 1 := Nat.mod_eq_of_lt ht
        have heq : a + (⟨(t.1 + 1) % (2 * m), by omega⟩ : Fin (2 * k + 1)) =
            (a + ⟨t.1, by omega⟩) + 1 := by
          rw [add_assoc]
          congr 1
          ext
          change (t.1 + 1) % (2 * m) = (t.1 + (1 : Fin (2 * k + 1)).1) % (2 * k + 1)
          have h1 : (1 : Fin (2 * k + 1)).1 = 1 := by
            show 1 % (2 * k + 1) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, hmod, Nat.mod_eq_of_lt (by omega)]
        rw [heq]
        exact hcyc _
      · have htlast : t.1 = d := by omega
        have hmod : (t.1 + 1) % (2 * m) = 0 := by
          have : t.1 + 1 = 2 * m := by omega
          rw [this, Nat.mod_self]
        have h1 : a + (⟨t.1, by omega⟩ : Fin (2 * k + 1)) = b := by
          have : (⟨t.1, by omega⟩ : Fin (2 * k + 1)) = b - a := by ext; exact htlast
          rw [this, add_sub_cancel]
        have h2 : a + (⟨(t.1 + 1) % (2 * m), by omega⟩ : Fin (2 * k + 1)) = a := by
          have : (⟨(t.1 + 1) % (2 * m), by omega⟩ : Fin (2 * k + 1)) = 0 := by ext; exact hmod
          rw [this, add_zero]
        rw [h1, h2, dist_comm]
        exact hab
  have hsum := fin_sub_add_sub_val hij
  have hne1 : (j - i).1 ≠ 1 := by
    intro h1
    apply hji1
    have : j - i = 1 := by
      ext; rw [h1]; exact (Nat.mod_eq_of_lt (by omega)).symm
    exact eq_add_of_sub_eq' this
  have hne2 : (i - j).1 ≠ 1 := by
    intro h1
    apply hij1
    have : i - j = 1 := by
      ext; rw [h1]; exact (Nat.mod_eq_of_lt (by omega)).symm
    exact eq_add_of_sub_eq' this
  have hne01 : 0 < (j - i).1 := by
    by_contra h
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (j - i).1 = 0))).symm
  have hne02 : 0 < (i - j).1 := by
    by_contra h
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (i - j).1 = 0)))
  by_cases hodd : (j - i).1 % 2 = 1
  · exact hstep i j hdist (by omega) hodd
  · exact hstep j i (by rw [dist_comm]; exact hdist) (by omega) (by omega)

/-- A point outside an odd cycle in a diameter graph in `ℝ²` has at most one neighbor on the
cycle. Use together with `diam_odd_cycle_outside_indep` to extend an independent set from the
complement of an odd cycle to one vertex on the cycle. -/
theorem diam_odd_cycle_outside_unique {k : ℕ} (hk : 1 ≤ k)
    {v : Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D) (hinj : Function.Injective v)
    (hu : ∀ i, u ≠ v i)
    (hle_v : ∀ i j, dist (v i) (v j) ≤ D) (hle_u : ∀ i, dist u (v i) ≤ D)
    (hcyc : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D)
    {i j : Fin (2 * k + 1)} (hi : dist u (v i) = D) (hj : dist u (v j) = D) :
    i = j := by
  by_contra hij
  have hstep : ∀ a b : Fin (2 * k + 1),
      dist u (v a) = D → dist u (v b) = D → 2 ≤ (b - a).1 → (b - a).1 % 2 = 0 → False := by
    intro a b ha hb hd2 hdeven
    set d := (b - a).1
    set m := d / 2 + 1
    have hm2 : 2 ≤ m := by omega
    have h2m : 2 * m = d + 2 := by omega
    have hdlt : d < 2 * k + 1 := (b - a).2
    let w : Fin (2 * m) → EuclideanSpace ℝ (Fin 2) := fun t =>
      if ht : t.1 = 0 then u else v (a + ⟨t.1 - 1, by omega⟩)
    refine diam_no_even_cycle hm2 hD (v := w) ?_ ?_ ?_
    · intro s t hst
      dsimp only [w] at hst
      split_ifs at hst with hs ht ht
      · exact Fin.ext (by omega)
      · exact absurd hst (hu _)
      · exact absurd hst.symm (hu _)
      · have h1 := congrArg Fin.val (add_left_cancel (hinj hst))
        dsimp at h1
        exact Fin.ext (by omega)
    · intro s t
      dsimp only [w]
      split_ifs with hs ht ht
      · rw [dist_self]; exact hD.le
      · exact hle_u _
      · rw [dist_comm]; exact hle_u _
      · exact hle_v _ _
    · intro t
      dsimp only [w]
      by_cases ht0 : t.1 = 0
      · have hmod : (0 + 1) % (2 * m) = 1 := Nat.mod_eq_of_lt (by omega)
        have hne0 : ¬ ((0 + 1) % (2 * m) = 0) := by rw [hmod]; decide
        simp only [ht0, hne0, ↓reduceDIte]
        have h0 : a + (⟨(0 + 1) % (2 * m) - 1, by omega⟩ : Fin (2 * k + 1)) = a := by
          have : (⟨(0 + 1) % (2 * m) - 1, by omega⟩ : Fin (2 * k + 1)) = 0 := by
            ext; dsimp; rw [hmod]
          rw [this, add_zero]
        rw [h0]
        exact ha
      · by_cases htlast : t.1 + 1 = 2 * m
        · have hmod : (t.1 + 1) % (2 * m) = 0 := by rw [htlast, Nat.mod_self]
          simp only [ht0, hmod, ↓reduceDIte]
          have hb' : a + (⟨t.1 - 1, by omega⟩ : Fin (2 * k + 1)) = b := by
            have : (⟨t.1 - 1, by omega⟩ : Fin (2 * k + 1)) = b - a := by ext; dsimp; omega
            rw [this, add_sub_cancel]
          rw [hb', dist_comm]
          exact hb
        · have hmod : (t.1 + 1) % (2 * m) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hne0 : ¬ ((t.1 + 1) % (2 * m) = 0) := by omega
          simp only [ht0, hne0, ↓reduceDIte]
          have heq : a + (⟨(t.1 + 1) % (2 * m) - 1, by omega⟩ : Fin (2 * k + 1)) =
              (a + ⟨t.1 - 1, by omega⟩) + 1 := by
            rw [add_assoc]
            congr 1
            ext
            change (t.1 + 1) % (2 * m) - 1 = (t.1 - 1 + (1 : Fin (2 * k + 1)).1) % (2 * k + 1)
            have h1 : (1 : Fin (2 * k + 1)).1 = 1 := by
              show 1 % (2 * k + 1) = 1
              exact Nat.mod_eq_of_lt (by omega)
            rw [h1, hmod, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [heq]
          exact hcyc _
  have hsum := fin_sub_add_sub_val hij
  have hpos1 : 0 < (j - i).1 := by
    by_contra h
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (j - i).1 = 0))).symm
  have hpos2 : 0 < (i - j).1 := by
    by_contra h
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (i - j).1 = 0)))
  by_cases heven : (j - i).1 % 2 = 0
  · exact hstep i j hi hj (by omega) heven
  · exact hstep j i hj hi (by omega) (by omega)

end DiameterGraph

section SphereAndOrientation

/-- Strict convexity of the unit sphere: in a real inner product space, no three distinct points
with `‖a‖ = ‖b‖ = ‖c‖ = 1` satisfy `dist a b + dist b c = dist a c`. Use to distinguish
configurations containing collinear triples from circular configurations under similarities. -/
theorem not_dist_add_dist_eq_of_norm_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a b c : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hbc : b ≠ c)
    (h : dist a b + dist b c = dist a c) : False := by
  let u : ℝ := dist b c
  let v : ℝ := dist a b
  have hu : 0 < u := dist_pos.mpr hbc
  have hv : 0 < v := dist_pos.mpr hab
  have hba : ‖b - a‖ = v := by rw [← dist_eq_norm, dist_comm]
  have hcb : ‖c - b‖ = u := by rw [← dist_eq_norm, dist_comm]
  have hinner : inner ℝ (b - a) (c - b) = v * u := by
    have h1 : ‖(b - a) + (c - b)‖ ^ 2 = (v + u) ^ 2 := by
      have : (b - a) + (c - b) = c - a := by abel
      rw [this, ← dist_eq_norm, dist_comm, ← h]
    rw [norm_add_sq_real, hba, hcb] at h1
    linarith
  have hcol : u • (b - a) - v • (c - b) = 0 := by
    rw [← norm_eq_zero]
    have h2 : ‖u • (b - a) - v • (c - b)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hv.le, hba, hcb, hinner]
      simp only [conj_trivial]
      ring
    nlinarith [norm_nonneg (u • (b - a) - v • (c - b))]
  have hcomb : (u + v) • b = u • a + v • c := by
    apply eq_of_sub_eq_zero
    calc (u + v) • b - (u • a + v • c)
        = u • (b - a) - v • (c - b) := by rw [add_smul, smul_sub, smul_sub]; abel
      _ = 0 := hcol
  have hnorm : ‖(u + v) • b‖ ^ 2 = ‖u • a + v • c‖ ^ 2 := by rw [hcomb]
  rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hb, one_pow, mul_one,
    norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hu.le,
    Real.norm_of_nonneg hv.le, ha, hc, mul_one, mul_one,
    inner_smul_left, inner_smul_right] at hnorm
  simp only [conj_trivial] at hnorm
  have hic : inner ℝ a c = 1 := by
    have hmul : u * v * (1 - inner ℝ a c) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with huv | h1
    · exact absurd huv (mul_pos hu hv).ne'
    · linarith
  have hac0 : ‖a - c‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ha, hc, hic]; norm_num
  have hac : a = c := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a - c)]))
  have h0 : dist a c = 0 := by rw [hac, dist_self]
  linarith [hu, hv, h, h0]

/-- Cyclic invariance of planar orientation: `planeOrient a b c = planeOrient b c a`.
Use to rotate the vertices of an oriented triangle. -/
theorem planeOrient_cyclic (a b c : EuclideanSpace ℝ (Fin 2)) :
    planeOrient a b c = planeOrient b c a := by
  unfold planeOrient; ring

/-- Swapping the first two points negates planar orientation:
`planeOrient a b c = -planeOrient b a c`. Use to reverse orientation of a base segment. -/
theorem planeOrient_swap_left (a b c : EuclideanSpace ℝ (Fin 2)) :
    planeOrient a b c = -planeOrient b a c := by
  unfold planeOrient; ring

/-- Coordinate formula for squared Euclidean distance in `ℝ²`:
`dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2`.
Use to rewrite planar distances into coordinate polynomials. -/
theorem dist_sq_plane_eq (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Coordinate formula for squared norm in `ℝ²`:
`‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2`.
Use to convert norms in `EuclideanSpace ℝ (Fin 2)` to coordinate polynomials. -/
theorem norm_sq_plane_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← dist_zero_right, dist_sq_plane_eq]
  simp

/-- Coordinate formula for inner product in `ℝ²`:
`inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1`.
Use to expand planar inner products into coordinates. -/
theorem inner_plane_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- A positively oriented triple of points in `ℝ²` (`0 < planeOrient a b c`) is pairwise distinct
(`a ≠ b ∧ b ≠ c ∧ c ≠ a`). Use to discharge non-degeneracy side conditions from strict
orientation. -/
theorem ne_of_planeOrient_pos {a b c : EuclideanSpace ℝ (Fin 2)} (h : 0 < planeOrient a b c) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; unfold planeOrient at h; linarith
  · rintro rfl; unfold planeOrient at h; linarith
  · rintro rfl; unfold planeOrient at h; linarith

/-- Disk-and-sector orientation lemma: if `A, B` lie on the circle of radius `D` around `O`
with `0 < planeOrient O A B`, and `P` lies in the closed disk of radius `D` around `O`
outside the sector `∠ AOB` (`planeOrient O A P < 0 ∨ 0 < planeOrient O B P`), then `P`
lies strictly on the `O`-side of the chord `AB` (`0 < planeOrient A B P`).
Use to establish strict convexity of polygons inscribed in or bounded by diameter disks. -/
theorem planeOrient_chord_pos_of_disk {O A B P : EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hOA : dist O A = D) (hOB : dist O B = D) (hOP : dist O P ≤ D)
    (hOAB : 0 < planeOrient O A B)
    (hout : planeOrient O A P < 0 ∨ 0 < planeOrient O B P) :
    0 < planeOrient A B P := by
  set u₀ : ℝ := A.ofLp 0 - O.ofLp 0
  set u₁ : ℝ := A.ofLp 1 - O.ofLp 1
  set v₀ : ℝ := B.ofLp 0 - O.ofLp 0
  set v₁ : ℝ := B.ofLp 1 - O.ofLp 1
  set w₀ : ℝ := P.ofLp 0 - O.ofLp 0
  set w₁ : ℝ := P.ofLp 1 - O.ofLp 1
  have hu : u₀ ^ 2 + u₁ ^ 2 = D ^ 2 := by
    have h := dist_sq_plane_eq O A
    rw [hOA] at h
    linarith [show (O.ofLp 0 - A.ofLp 0) ^ 2 + (O.ofLp 1 - A.ofLp 1) ^ 2 = u₀ ^ 2 + u₁ ^ 2 by
      simp only [u₀, u₁]; ring]
  have hv : v₀ ^ 2 + v₁ ^ 2 = D ^ 2 := by
    have h := dist_sq_plane_eq O B
    rw [hOB] at h
    linarith [show (O.ofLp 0 - B.ofLp 0) ^ 2 + (O.ofLp 1 - B.ofLp 1) ^ 2 = v₀ ^ 2 + v₁ ^ 2 by
      simp only [v₀, v₁]; ring]
  have hD_nn : 0 ≤ D := hOA ▸ dist_nonneg
  have hw : w₀ ^ 2 + w₁ ^ 2 ≤ D ^ 2 := by
    have h := dist_sq_plane_eq O P
    have hsq : dist O P ^ 2 ≤ D ^ 2 := by nlinarith only [hOP, dist_nonneg (x := O) (y := P)]
    linarith only [h, hsq, show (O.ofLp 0 - P.ofLp 0) ^ 2 + (O.ofLp 1 - P.ofLp 1) ^ 2 = w₀ ^ 2 + w₁ ^ 2 by
      simp only [w₀, w₁]; ring]
  set Δ : ℝ := u₀ * v₁ - u₁ * v₀
  set α : ℝ := -(v₀ * w₁ - v₁ * w₀)
  set β : ℝ := u₀ * w₁ - u₁ * w₀
  have hΔ_pos : 0 < Δ := by simpa only [planeOrient, Δ, u₀, u₁, v₀, v₁] using hOAB
  have hD_pos : 0 < D := by
    by_contra hle
    have hD0 : D = 0 := le_antisymm (not_lt.mp hle) hD_nn
    rw [hD0] at hu
    have hu0 : u₀ = 0 := by nlinarith only [hu]
    have hu1 : u₁ = 0 := by nlinarith only [hu]
    have : Δ = 0 := by simp [Δ, hu0, hu1]
    linarith only [this, hΔ_pos]
  have hABP : planeOrient A B P = Δ - α - β := by
    simp only [planeOrient, Δ, α, β, u₀, u₁, v₀, v₁, w₀, w₁]; ring
  have hout' : β < 0 ∨ α < 0 := by
    rcases hout with h | h
    · left; simpa only [planeOrient, β, u₀, u₁, w₀, w₁] using h
    · right
      have h' : 0 < v₀ * w₁ - v₁ * w₀ := by simpa only [planeOrient, v₀, v₁, w₀, w₁] using h
      linarith only [h', show α = -(v₀ * w₁ - v₁ * w₀) from rfl]
  by_contra hle_zero
  have hΔ_le : Δ ≤ α + β := by linarith only [hABP, hle_zero]
  have hαβ_neg : α * β < 0 := by
    rcases hout' with hβ | hα
    · nlinarith only [hΔ_pos, hΔ_le, hβ]
    · nlinarith only [hΔ_pos, hΔ_le, hα]
  have hcramer0 : Δ * w₀ = α * u₀ + β * v₀ := by simp only [Δ, α, β]; ring
  have hcramer1 : Δ * w₁ = α * u₁ + β * v₁ := by simp only [Δ, α, β]; ring
  have hlag : (u₀ * v₀ + u₁ * v₁) ^ 2 + Δ ^ 2 = D ^ 4 := by
    have hid : (u₀ * v₀ + u₁ * v₁) ^ 2 + Δ ^ 2 = (u₀ ^ 2 + u₁ ^ 2) * (v₀ ^ 2 + v₁ ^ 2) := by
      simp only [Δ]; ring
    rw [hid, hu, hv]; ring
  have hdot_lt : u₀ * v₀ + u₁ * v₁ < D ^ 2 := by
    nlinarith only [hlag, sq_pos_of_pos hΔ_pos, sq_pos_of_pos hD_pos]
  have hcross : 2 * α * β * D ^ 2 < 2 * α * β * (u₀ * v₀ + u₁ * v₁) := by
    nlinarith only [hαβ_neg, hdot_lt]
  have hexp : Δ ^ 2 * (w₀ ^ 2 + w₁ ^ 2) =
      (α ^ 2 + β ^ 2) * D ^ 2 + 2 * α * β * (u₀ * v₀ + u₁ * v₁) := by
    calc Δ ^ 2 * (w₀ ^ 2 + w₁ ^ 2)
        = (Δ * w₀) ^ 2 + (Δ * w₁) ^ 2 := by ring
      _ = (α * u₀ + β * v₀) ^ 2 + (α * u₁ + β * v₁) ^ 2 := by rw [hcramer0, hcramer1]
      _ = α ^ 2 * (u₀ ^ 2 + u₁ ^ 2) + β ^ 2 * (v₀ ^ 2 + v₁ ^ 2) +
            2 * α * β * (u₀ * v₀ + u₁ * v₁) := by ring
      _ = (α ^ 2 + β ^ 2) * D ^ 2 + 2 * α * β * (u₀ * v₀ + u₁ * v₁) := by rw [hu, hv]; ring
  have hle1 : Δ ^ 2 * (w₀ ^ 2 + w₁ ^ 2) ≤ Δ ^ 2 * D ^ 2 :=
    mul_le_mul_of_nonneg_left hw (sq_nonneg Δ)
  have hsq_le : Δ ^ 2 ≤ (α + β) ^ 2 := by nlinarith only [hΔ_pos, hΔ_le]
  have hle2 : Δ ^ 2 * D ^ 2 ≤ (α + β) ^ 2 * D ^ 2 :=
    mul_le_mul_of_nonneg_right hsq_le (sq_nonneg D)
  have hexp2 : (α + β) ^ 2 * D ^ 2 = (α ^ 2 + β ^ 2) * D ^ 2 + 2 * α * β * D ^ 2 := by ring
  linarith only [hexp, hexp2, hcross, hle1, hle2]

/-- Coordinate formulas for `cos` and `sin` of `EuclideanGeometry.angle A O B` from positive
planar orientation `0 < planeOrient O A B`, together with `0 < ‖A - O‖`, `0 < ‖B - O‖`, and
`0 < EuclideanGeometry.angle A O B < π`. Use to compute trigonometric identities for oriented
planar angles. -/
theorem cos_sin_angle_of_planeOrient_pos {O A B : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < planeOrient O A B) :
    0 < ‖A - O‖ ∧ 0 < ‖B - O‖ ∧
    Real.cos (EuclideanGeometry.angle A O B) =
      ((A - O).ofLp 0 * (B - O).ofLp 0 + (A - O).ofLp 1 * (B - O).ofLp 1) / (‖A - O‖ * ‖B - O‖) ∧
    Real.sin (EuclideanGeometry.angle A O B) = planeOrient O A B / (‖A - O‖ * ‖B - O‖) ∧
    0 < EuclideanGeometry.angle A O B ∧ EuclideanGeometry.angle A O B < Real.pi := by
  obtain ⟨hOA, _, hBO⟩ := ne_of_planeOrient_pos h
  have hu_pos : 0 < ‖A - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hOA.symm)
  have hv_pos : 0 < ‖B - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBO)
  have huv_pos : 0 < ‖A - O‖ * ‖B - O‖ := mul_pos hu_pos hv_pos
  have hcos : Real.cos (EuclideanGeometry.angle A O B) =
      ((A - O).ofLp 0 * (B - O).ofLp 0 + (A - O).ofLp 1 * (B - O).ofLp 1) /
        (‖A - O‖ * ‖B - O‖) := by
    change Real.cos (InnerProductGeometry.angle (A - O) (B - O)) = _
    rw [InnerProductGeometry.cos_angle, inner_plane_eq]
  have hdet : planeOrient O A B =
      (A - O).ofLp 0 * (B - O).ofLp 1 - (A - O).ofLp 1 * (B - O).ofLp 0 := by
    unfold planeOrient; simp
  have hlag : planeOrient O A B ^ 2 +
      ((A - O).ofLp 0 * (B - O).ofLp 0 + (A - O).ofLp 1 * (B - O).ofLp 1) ^ 2 =
      (‖A - O‖ * ‖B - O‖) ^ 2 := by
    rw [hdet, mul_pow, norm_sq_plane_eq (A - O), norm_sq_plane_eq (B - O)]
    ring
  have hsin_sq : Real.sin (EuclideanGeometry.angle A O B) ^ 2 =
      (planeOrient O A B / (‖A - O‖ * ‖B - O‖)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (EuclideanGeometry.angle A O B)
    rw [hcos] at h1
    have hsum : (planeOrient O A B / (‖A - O‖ * ‖B - O‖)) ^ 2 +
        (((A - O).ofLp 0 * (B - O).ofLp 0 + (A - O).ofLp 1 * (B - O).ofLp 1) /
          (‖A - O‖ * ‖B - O‖)) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hlag, div_self (pow_ne_zero 2 huv_pos.ne')]
    linarith
  have hsin_nn : 0 ≤ Real.sin (EuclideanGeometry.angle A O B) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)
  have hrhs_pos : 0 < planeOrient O A B / (‖A - O‖ * ‖B - O‖) := div_pos h huv_pos
  have hsin : Real.sin (EuclideanGeometry.angle A O B) =
      planeOrient O A B / (‖A - O‖ * ‖B - O‖) := by nlinarith
  have hsin_pos : 0 < Real.sin (EuclideanGeometry.angle A O B) := by linarith
  have hgt0 : 0 < EuclideanGeometry.angle A O B := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) ?_
    intro h0; rw [← h0, Real.sin_zero] at hsin_pos; linarith
  have hltpi : EuclideanGeometry.angle A O B < Real.pi := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) ?_
    intro hpi; rw [hpi, Real.sin_pi] at hsin_pos; linarith
  exact ⟨hu_pos, hv_pos, hcos, hsin, hgt0, hltpi⟩

/-- Angle additivity from positive planar orientations: if `0 < planeOrient O A B`,
`0 < planeOrient O B C`, and `0 < planeOrient O A C`, then
`EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C = EuclideanGeometry.angle A O C`.
Use to add adjacent angles around a vertex (e.g., when triangulating convex polygons) without
`SameRay`/`Sbtw` boilerplate. -/
theorem angle_add_of_planeOrient_pos {O A B C : EuclideanSpace ℝ (Fin 2)}
    (hAB : 0 < planeOrient O A B) (hBC : 0 < planeOrient O B C)
    (hAC : 0 < planeOrient O A C) :
    EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C =
      EuclideanGeometry.angle A O C := by
  obtain ⟨hu_pos, hv_pos, hcos1, hsin1, h1_pos, h1_lt⟩ := cos_sin_angle_of_planeOrient_pos hAB
  obtain ⟨_, hw_pos, hcos2, hsin2, h2_pos, h2_lt⟩ := cos_sin_angle_of_planeOrient_pos hBC
  obtain ⟨_, _, hcos3, hsin3, h3_pos, h3_lt⟩ := cos_sin_angle_of_planeOrient_pos hAC
  set u₀ : ℝ := (A - O).ofLp 0
  set u₁ : ℝ := (A - O).ofLp 1
  set v₀ : ℝ := (B - O).ofLp 0
  set v₁ : ℝ := (B - O).ofLp 1
  set w₀ : ℝ := (C - O).ofLp 0
  set w₁ : ℝ := (C - O).ofLp 1
  have hdetAB : planeOrient O A B = u₀ * v₁ - u₁ * v₀ := by
    unfold planeOrient; simp [u₀, u₁, v₀, v₁]
  have hdetBC : planeOrient O B C = v₀ * w₁ - v₁ * w₀ := by
    unfold planeOrient; simp [v₀, v₁, w₀, w₁]
  have hdetAC : planeOrient O A C = u₀ * w₁ - u₁ * w₀ := by
    unfold planeOrient; simp [u₀, u₁, w₀, w₁]
  have hv_sq : v₀ ^ 2 + v₁ ^ 2 = ‖B - O‖ ^ 2 := (norm_sq_plane_eq (B - O)).symm
  have hcos_eq : Real.cos (EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C) =
      Real.cos (EuclideanGeometry.angle A O C) := by
    rw [Real.cos_add, hcos1, hcos2, hsin1, hsin2, hcos3, hdetAB, hdetBC]
    field_simp [hu_pos.ne', hv_pos.ne', hw_pos.ne']
    rw [← hv_sq]
    ring
  have hsin_eq : Real.sin (EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C) =
      Real.sin (EuclideanGeometry.angle A O C) := by
    rw [Real.sin_add, hsin1, hcos2, hcos1, hsin2, hsin3, hdetAB, hdetBC, hdetAC]
    field_simp [hu_pos.ne', hv_pos.ne', hw_pos.ne']
    rw [← hv_sq]
    ring
  have hsin_pos : 0 < Real.sin (EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C) := by
    rw [hsin_eq, hsin3]
    exact div_pos hAC (mul_pos hu_pos hw_pos)
  have hsum_le : EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C ≤ Real.pi := by
    by_contra hnot
    have hgt : Real.pi < EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C :=
      lt_of_not_ge hnot
    have hsub_nn : 0 ≤ EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C - Real.pi := by
      linarith only [hgt]
    have hsub_le : EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C - Real.pi ≤
        Real.pi := by linarith only [h1_lt, h2_lt]
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hsub_nn hsub_le
    rw [Real.sin_sub_pi] at hnn
    linarith only [hnn, hsin_pos]
  exact Real.injOn_cos ⟨by linarith only [h1_pos, h2_pos], hsum_le⟩ ⟨h3_pos.le, h3_lt.le⟩ hcos_eq

end SphereAndOrientation

end Erdos91Nine.PlaneGeom
