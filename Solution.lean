module

public import Erdos91Nine

/-!
# Proof of the statement in `Challenge.lean`
-/

public section

namespace Erdos91Nine

/-- There exist two non-similar optimal 9-point configurations in `ℝ²`
(`¬ UniqueMinimizer 9`, matching `Erdos91.erdos_91.variants.nine`; the formal conclusion
specifies neither the minimum distance count nor explicit witnesses).

The proof here deduces `¬ UniqueMinimizer 9` from supporting results in `Erdos91Nine/Proof.lean`:
the minimum number of distinct distances for 9 points in `ℝ²` is `4`
(`minimalDistinctDistances_nine_eq_four`), attained by both the 9-point triangular-lattice patch
`triGrid9Set` and the regular nonagon `nona9Set`, which are not similar
(`not_dilationEquivSimilar_triGrid9_nona9`). -/
theorem erdos_91_nine : ¬ UniqueMinimizer 9 := by
  intro huniq
  have hmin : minimalDistinctDistances Plane 9 = 4 := minimalDistinctDistances_nine_eq_four
  have hopt1 : IsOptimal triGrid9Set 9 := by
    refine ⟨triGrid9Set_card_and_dists.1, ?_⟩
    rw [hmin]
    exact le_antisymm triGrid9Set_card_and_dists.2
      (four_le_distinctDistances_of_card_nine triGrid9Set_card_and_dists.1)
  have hopt2 : IsOptimal nona9Set 9 := by
    refine ⟨nona9Set_card_and_dists.1, ?_⟩
    rw [hmin]
    exact le_antisymm nona9Set_card_and_dists.2
      (four_le_distinctDistances_of_card_nine nona9Set_card_and_dists.1)
  exact not_dilationEquivSimilar_triGrid9_nona9 (huniq triGrid9Set nona9Set hopt1 hopt2)

end Erdos91Nine
