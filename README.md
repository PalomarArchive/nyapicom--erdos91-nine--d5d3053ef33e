# Non-uniqueness of optimal 9-point distance configurations (Erdős Problem 91, n = 9)

[![CI](https://github.com/nyapicom/erdos91-nine/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos91-nine/actions/workflows/ci.yml)

A Lean 4 + Mathlib formalization of the `n = 9` case of Erdős Problem 91. The selected theorem
`Erdos91Nine.erdos_91_nine` (`¬ UniqueMinimizer 9`) proves that optimal `9`-point
configurations in `ℝ²` (those minimizing the number of distinct pairwise distances) are not unique
up to similarity—its formal conclusion specifies neither the minimum distance count nor explicit
witnesses. Separately, the accompanying proof development (`Erdos91Nine/Proof.lean`) establishes
that the minimum number of distinct pairwise Euclidean distances determined by `9` points in `ℝ²`
is `4` (`minimalDistinctDistances_nine_eq_four`) and that a `9`-point patch of the triangular
lattice (`triGrid9Set`) and the vertices of a regular nonagon (`nona9Set`) are two non-similar
optimal configurations achieving `4` distinct distances, from which `Solution.lean` deduces
`¬ UniqueMinimizer 9`.

| Lean | Statement | Source |
|---|---|---|
| `Erdos91Nine.erdos_91_nine` | `¬ UniqueMinimizer 9` | Erdős (1987), p. 171 |

The statement is `Erdos91.erdos_91.variants.nine` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/91.lean),
with that repository's `distanceSet`, `distinctDistances`, `minimalDistinctDistances`,
`IsOptimal`, `DilationEquivSimilar`, `UniqueMinimizer`, and notation `ℝ²` repeated in
`Challenge.lean` so that the statement depends on Mathlib only.

## Files

- `Challenge.lean`: the definitions, notation, and advertised statement `Erdos91Nine.erdos_91_nine`,
  with `sorry`.
- `Solution.lean`: proves `Erdos91Nine.erdos_91_nine` from `Erdos91Nine`.
- `Erdos91Nine/Basic.lean`: the definitions and notation, repeated verbatim from `Challenge.lean`
  for the proof development.
- `Erdos91Nine/Plane.lean`: planar coordinate frames (`exists_plane_coords`, `exists_plane_frame`),
  the 4-point Cayley–Menger determinant (`cayleyMengerPoly`, `cayleyMengerPoly_eq_zero`),
  Heron determinant identity (`four_mul_plane_det_sq`), trilateration uniqueness
  (`eq_of_dist_sq_eq_three`), similarity extension from proportional distance matrices
  (`exists_dilationEquiv_of_dist_mul`), crossing / cycle obstructions for planar diameter
  graphs (`diam_orient_neg`, `diam_edges_cross`, `diam_no_even_cycle`,
  `diam_odd_cycle_outside_indep`, `diam_odd_cycle_no_chord`, `diam_odd_cycle_outside_unique`),
  strict convexity of the unit sphere (`not_dist_add_dist_eq_of_norm_eq_one`), and planar
  orientation / disk-sector / angle-additivity lemmas (`planeOrient_chord_pos_of_disk`,
  `cos_sin_angle_of_planeOrient_pos`, `angle_add_of_planeOrient_pos`) in namespace
  `Erdos91Nine.PlaneGeom`.
- `Erdos91Nine/SimpleGraph.lean`: leaf existence (`forest_exists_deg_le_one`) and independence
  number bound `|S| ≤ 2 |I|` (`forest_exists_indep_half`) for finite acyclic induced subgraphs,
  in namespace `Erdos91Nine.Graph`.
- `Erdos91Nine/Proof.lean`: the two explicit 9-point constructions (`triGrid9Set`, `nona9Set`),
  the 9-point diameter-graph dichotomy (`diam_exists_indep_five_or_c9`), 5-point 2-distance
  rigidity and non-extendability of the regular pentagon (`five_pts_two_dists_pentagon`,
  `no_ext_of_unit_pentagon`, `no_six_pts_with_indep_five`), elimination of a 3-distance diameter
  9-cycle (`convex_nona_angle_sum`, `no_two_dist_quad_large_adj_angles`, `no_three_dist_c9`),
  and `four_le_distinctDistances_of_card_nine` / `minimalDistinctDistances_nine_eq_four`.
- `comparator.json`: the declarations that `lake comparator` checks between `Challenge` and
  `Solution`.
- `formalization.yaml`: provenance, sources, automation, and fidelity notes.

## Proof outline

1. **Two non-similar 9-point sets with at most 4 distinct distances (`triGrid9Set_card_and_dists`,
   `nona9Set_card_and_dists`, `not_dilationEquivSimilar_triGrid9_nona9`,
   `minimalDistinctDistances_nine_le_four`).**
   - `triGrid9Set` consists of 9 points of the unit triangular lattice (a regular hexagon, its
     center, and two outer vertices `(3/2, √3/2)` and `(0, √3)` adjacent to the hexagon), with
     squared distances in `{1, 3, 4, 7}` (checked over `ℤ` via `4 * dist² ∈ {4, 12, 16, 28}` by
     `decide`) and containing three collinear points `(-1, 0)`, `(0, 0)`, `(1, 0)` satisfying
     `dist a b + dist b c = dist a c`.
   - `nona9Set` consists of the 9 vertices of the unit regular nonagon
     `(cos (2πk / 9), sin (2πk / 9))` (`k : Fin 9`), with pairwise squared distances
     `2 − 2 cos (2πm / 9)` (`m ∈ {1, 2, 3, 4}`) and all vertices on the unit circle `‖x‖ = 1`.
   - By strict convexity of the unit sphere (`not_dist_add_dist_eq_of_norm_eq_one`), no three
     distinct points of `nona9Set` satisfy `dist a b + dist b c = dist a c`, while any
     `DilationEquiv` scales all distances by a positive constant and preserves this equality;
     hence `¬ DilationEquivSimilar triGrid9Set nona9Set` and
     `minimalDistinctDistances ℝ² 9 ≤ 4`.
2. **Diameter graph dichotomy for 9 points (`diam_exists_indep_five_or_c9`).**
   For a 9-point set `A ⊂ ℝ²` with maximum distance `D > 0`, let `G_D` be the graph connecting
   pairs at distance `D`. Because vertex-disjoint diameter segments cross strictly in their
   interiors (`diam_orient_neg`, `diam_edges_cross`), `G_D` has no even cycle
   (`diam_no_even_cycle`), no diameter edge vertex-disjoint from an odd cycle
   (`diam_odd_cycle_outside_indep`), no chord in an odd cycle (`diam_odd_cycle_no_chord`), and
   every vertex outside an odd cycle has at most one neighbor on it
   (`diam_odd_cycle_outside_unique`). Consequently, either `G_D` has an independent set `Q ⊆ A`
   of size `5` — when `G_D` is acyclic (`forest_exists_indep_half`, `⌈9/2⌉ = 5`), or has an
   odd cycle `C₃` (the `6` outside vertices are independent), `C₅` (`4` outside vertices
   plus a non-neighbor on `C₅`), or `C₇` (`2` outside vertices plus `3` independent vertices
   among the remaining vertices of `C₇` via `fin7_exists_indep_three`) — or all `9` points form
   a diameter 9-cycle `C₉`.
3. **Ruling out a 5-point diameter-independent set (`five_pts_two_dists_pentagon`,
   `no_ext_of_unit_pentagon`, `no_six_pts_with_indep_five`).**
   Suppose `distinctDistances A ≤ 3`, so all pairwise distances lie in `{d₁, d₂, D}`
   (`0 < d₁ < d₂ < D`) and any 5-point diameter-independent set `Q` uses only `{d₁, d₂}`.
   - Rescaling `Q` so squared distances lie in `{1, s}` (`s = (d₂ / d₁)² > 1`), evaluating
     `cayleyMengerPoly` on all `64` edge 2-colorings of `K₄` (`cmPoly4_cases`, `k4RootClass_spec`)
     restricts every `K₄` subcoloring to four root classes (`s = 2`, `s = 3`, `s² − 3s + 1 = 0`,
     `s² − 4s + 1 = 0`). Exhaustive `decide` over all `2¹⁰ = 1024` 2-colorings of `K₅` (factored
     as `Fin 32 × Fin 32` via `joinMask`) rules out `s = 2` (`k5_no_class1`) and
     `s² − 4s + 1 = 0` (`k5_no_class4`), forces any `s = 3` coloring to have two vertices sharing
     all distances to a non-collinear triple (`k5_class2_dup`, contradicting
     `eq_of_dist_sq_eq_three`), and leaves only `s² − 3s + 1 = 0` (`s = φ²`) with short edges
     forming a 5-cycle `C₅` (`k5_class3_c5`).
   - Transporting `Q` by `exists_dilationEquiv_of_dist_mul` to the unit-circle regular pentagon
     `pentPt k = (cos (2πk / 5), sin (2πk / 5))` (squared side `a = 3 − φ`, squared diagonal
     `b = 2 + φ`), any additional point `x` with `dₖ = ‖x − pentPt k‖² ∈ {a, b, T}` (`T > b`)
     satisfies the linear invariants `d_{k+2} + d_{k+3} + φ dₖ = (2 + φ)(‖x‖² + 1)`
     (`pentPt_dist_sq_rel`). Exact `ℤ[φ]` (`ZPhi`) arithmetic and `decide` over all `3⁵ = 243`
     distance tuples (`pentTupleCompat_classify`) eliminate everything except tuples with
     `c₁ = c₀ = c₄` (`x = 0` via `pentPt_eq_zero_of_dist_eq`, giving `dₖ = 1 < a`) and cyclic
     shifts of `![2, 1, 0, 0, 1]` and `![0, 1, 2, 2, 1]`. Rotating `x` by `rotPent k₀` aligns
     the distances with the base representative where `d₁ = d₄`, forcing the rotated point onto
     the `x`-axis (`pentPt_y_eq_zero_of_dist_one_eq_four`) where the squared-distance equations
     yield a direct contradiction. Thus no 6th point can be added to `Q`.
4. **Ruling out a diameter 9-cycle (`convex_nona_angle_sum`,
   `no_two_dist_quad_large_adj_angles`, `no_three_dist_c9`).**
   - Reindexing the diameter 9-cycle `v` as `w k = v (2 * k)` (and reflecting across the `x`-axis
     via `reflectX` if needed so `planeOrient (w 0) (w 5) (w 1) < 0`), `diam_orient_neg` places
     every `w j` (`j ∉ {k, k + 1, k + 5}`) outside the sector `∠ wₖ w_{k+5} w_{k+1}` inside the
     closed disk of radius `D` centered at `w_{k+5}`.
   - The disk-and-sector lemma `planeOrient_chord_pos_of_disk` gives
     `0 < planeOrient (w k) (w (k + 1)) (w j)` for all `j ∉ {k, k + 1}` (strict convexity).
     Triangulating from `w 0` via `angle_add_of_planeOrient_pos` and
     `EuclideanGeometry.angle_add_angle_add_angle_eq_pi` proves that the nine interior angles sum
     to `7π` (`convex_nona_angle_sum`), so some consecutive pair satisfies
     `α_{k+1} + α_{k+2} > 3π / 2`.
   - By `diam_odd_cycle_no_chord`, the four consecutive vertices
     `(w k, w (k + 1), w (k + 2), w (k + 3))` use only `{d₁, d₂}`. Having both interior angles
     exceed `π / 2` forces an isosceles trapezoid with three sides `d₁`, diagonals `d₂`, and
     equal angles `α > 3π / 4 > 2π / 3`, whence `dist (w k) (w (k + 3)) = d₁(1 − 2 cos α) > 2 d₁ ≥ d₂ > d₁`
     (`no_two_dist_quad_large_adj_angles`), contradiction.
5. **Conclusion (`four_le_distinctDistances_of_card_nine`, `minimalDistinctDistances_nine_eq_four`,
   `erdos_91_nine`).**
   `Erdos91Nine/Proof.lean` proves `triGrid9Set_card_and_dists`, `nona9Set_card_and_dists`,
   `not_dilationEquivSimilar_triGrid9_nona9`, `four_le_distinctDistances_of_card_nine`, and
   `minimalDistinctDistances_nine_eq_four` (`minimalDistinctDistances ℝ² 9 = 4`).
   `Solution.lean` assembles `IsOptimal triGrid9Set 9` and `IsOptimal nona9Set 9` from those
   results and concludes `Erdos91Nine.erdos_91_nine` (`¬ UniqueMinimizer 9`, whose formal
   statement asserts non-uniqueness up to similarity without specifying the minimum count `4` or
   the witnesses).

The proof was planned and written directly without consulting a published proof of the `n = 9`
case.

## Contributions and provenance

- **nyapicom** (human; author and maintainer) designed and directs Aquifer, the tool the agents
  used (a store of Lean-verified results for AI provers, with search, elaboration feedback, and an
  axiom audit), and designed and directed the working method under which this proof was produced:
  the rule for choosing the target statement, the plan / subagent / check loop, and the
  verification and review steps before submission. nyapicom decided to submit this result. nyapicom
  did not plan the proof or write the Lean code.
- **Gemini 4 Neon (High)** (Google), as an agent in Antigravity CLI using Aquifer, chose the target
  by that rule, planned the proof, wrote the Lean proof (`Erdos91Nine/Proof.lean`,
  `Erdos91Nine/SimpleGraph.lean`, `Solution.lean`, and the Cayley–Menger, similarity-extension,
  diameter-graph, and sphere/orientation sections of `Erdos91Nine/Plane.lean`), and checked it.
- **Claude Opus 5.5** (Anthropic), in earlier Aquifer dogfooding sessions in Claude Code, wrote the
  reused planar coordinate-frame lemmas (`exists_plane_coords`, `eq_zero_of_two_linear`,
  `exists_plane_frame`) in `Erdos91Nine/Plane.lean`.

See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's
kernel checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
