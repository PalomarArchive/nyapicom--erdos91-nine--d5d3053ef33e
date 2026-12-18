module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.DilationEquiv

/-!
# Distinct distances in the plane

The definitions and notation used by the advertised statement in `Challenge.lean`, repeated here
so that the proof development can use them. They agree verbatim with the ones in
`Challenge.lean` (Comparator checks the definitions) and with `distanceSet`, `distinctDistances`,
`minimalDistinctDistances` of `FormalConjecturesForMathlib/Geometry/Metric.lean`, `ℝ²` of
`FormalConjecturesForMathlib/Geometry/2d.lean`, and `IsOptimal`, `DilationEquivSimilar`,
`UniqueMinimizer` of `FormalConjectures/ErdosProblems/91.lean` in
google-deepmind/formal-conjectures.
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

end Erdos91Nine
