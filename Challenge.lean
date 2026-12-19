module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.DilationEquiv

/-!
# Erdős Problem 91 (`n = 9`): non-uniqueness of optimal 9-point configurations

The selected theorem `Erdos91Nine.erdos_91_nine` (`¬ UniqueMinimizer 9`) asserts that optimal
$9$-point sets in $\mathbb{R}^2$ (those minimizing the number of distinct pairwise distances) are
not unique up to similarity: there exist at least two non-similar optimal $9$-point sets.
The theorem's formal conclusion specifies neither that the minimum number of distinct distances
is $4$ (`minimalDistinctDistances ℝ² 9 = 4`) nor which configurations achieve it; those facts
(including the optimality of a $9$-point patch of the triangular lattice and the regular
nonagon) are established in the accompanying proof development (`Erdos91Nine/Proof.lean`) and
used in `Solution.lean` to deduce `¬ UniqueMinimizer 9`.

The statement is `Erdos91.erdos_91.variants.nine` of google-deepmind/formal-conjectures, with
that repository's `distanceSet`, `distinctDistances`, `minimalDistinctDistances`, `IsOptimal`,
`DilationEquivSimilar`, `UniqueMinimizer`, and notation `ℝ²` repeated below so that it depends
on Mathlib only.
-/

@[expose] public section

open scoped Finset

/-- The plane `ℝ²` (notation of formal-conjectures, `FormalConjecturesForMathlib/Geometry/2d.lean`). -/
scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [MetricSpace X]

/-- The set of distances determined by a finite set of points in a metric space. -/
noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/--
Given a finite set of points in a metric space, we define the number of distinct distances
between pairs of points.
-/
noncomputable def distinctDistances (points : Finset X) : ℕ :=
  #(distanceSet points)

variable (X) in
/-- The minimum number of distinct distances determined by a set of `n` points in `X`. -/
noncomputable def minimalDistinctDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ points : Finset X, #points = n ∧ distinctDistances points = m}

namespace Erdos91Nine

open scoped EuclideanGeometry

/-- A set $A$ is 'optimal' if it has $n$ points and achieves the minimum distance count. -/
noncomputable def IsOptimal (A : Finset ℝ²) (n : ℕ) : Prop :=
  A.card = n ∧ distinctDistances A = minimalDistinctDistances ℝ² n

/-- Two finite sets of points in $\mathbb{R}^2$ are similar if one can be mapped to the other by a
DilationEquiv. -/
def DilationEquivSimilar (A B : Finset ℝ²) : Prop :=
  ∃ f : ℝ² ≃ᵈ ℝ², (f '' A) = B

/--
The predicate on $n$ asserting all $A, B\subset \mathbb{R}^2$,
with $\lvert A\rvert=n = \lvert B\rvert$, which minimise the number of distinct points for all sets
with $n$ elements are similar.
-/
def UniqueMinimizer (n : ℕ) : Prop :=
  ∀ A B : Finset ℝ², IsOptimal A n → IsOptimal B n → DilationEquivSimilar A B

/--
In [Er87b] on p.171 Erdős says that there are at least two non-similar examples for $n = 9$.
-/
theorem erdos_91_nine : ¬ UniqueMinimizer 9 := by
  sorry

end Erdos91Nine
