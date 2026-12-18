module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

/-!
# Acyclic finite simple graphs

Leaf existence and independence number bound `|S| ≤ 2 |I|` for finite acyclic induced subgraphs.
-/

@[expose] public section

namespace Erdos91Nine.Graph

/-- In a nonempty finite vertex subset `S` containing no cycle of length `≥ 3` in `G`, there exists
a vertex `v ∈ S` with at most one neighbor in `S`. Use for inductive proofs on finite forests or
acyclic induced subgraphs. -/
theorem forest_exists_deg_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hS : S.Nonempty)
    (hacyc : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
      Function.Injective c → (∀ i, c i ∈ S) →
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) :
    ∃ v ∈ S, ∀ u₁ ∈ S, ∀ u₂ ∈ S, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂ := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ p : Fin m → V, Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      (∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩))
  have hP1 : P 1 := by
    obtain ⟨x₀, hx₀⟩ := hS
    refine ⟨fun _ => x₀, ?_, fun _ => hx₀, fun i hi => by omega⟩
    intro a b _; fin_cases a; fin_cases b; rfl
  have hPle : ∀ m, P m → m ≤ S.card := by
    rintro m ⟨p, hinj, hmem, _⟩
    have hsub : Finset.univ.image p ⊆ S := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hmem i
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
  let T : Finset ℕ := (Finset.range (S.card + 1)).filter P
  have h1T : 1 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.Nonempty.card_pos hS), hP1⟩
  have hTne : T.Nonempty := ⟨1, h1T⟩
  set m := T.max' hTne
  have hmT : m ∈ T := Finset.max'_mem T hTne
  have hm1 : 1 ≤ m := Finset.le_max' T 1 h1T
  have hPm : P m := (Finset.mem_filter.mp hmT).2
  have hnotPm1 : ¬ P (m + 1) := by
    intro hPm1
    have hle : m + 1 ≤ S.card := hPle (m + 1) hPm1
    have hmem : m + 1 ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hPm1⟩
    have := Finset.le_max' T (m + 1) hmem
    omega
  obtain ⟨p, hinj, hmem, hadj⟩ := hPm
  refine ⟨p ⟨m - 1, by omega⟩, hmem _, ?_⟩
  have huniq : ∀ u ∈ S, G.Adj (p ⟨m - 1, by omega⟩) u →
      ∃ (hm2 : 2 ≤ m), u = p ⟨m - 2, by omega⟩ := by
    intro u hu hvu
    by_cases hrange : ∃ j : Fin m, p j = u
    · obtain ⟨j, rfl⟩ := hrange
      have hj_ne_last : j.1 ≠ m - 1 := by
        intro hjeq
        have hjfin : j = ⟨m - 1, by omega⟩ := Fin.ext hjeq
        rw [hjfin] at hvu
        exact G.loopless.irrefl _ hvu
      by_cases hj_penult : j.1 + 1 = m - 1
      · refine ⟨by omega, ?_⟩
        congr 1; ext; dsimp; omega
      · exfalso
        set n := m - j.1
        have hn3 : 3 ≤ n := by omega
        let c : Fin n → V := fun t => p ⟨j.1 + t.1, by omega⟩
        refine hacyc n hn3 c ?_ (fun t => hmem _) ?_
        · intro a b hab
          have := congrArg Fin.val (hinj hab)
          ext; dsimp at this; omega
        · intro t
          by_cases ht : t.1 + 1 < n
          · have hmod : (t.1 + 1) % n = t.1 + 1 := Nat.mod_eq_of_lt ht
            have h := hadj (j.1 + t.1) (by omega)
            have h1 : (⟨j.1 + t.1 + 1, by omega⟩ : Fin m) =
                ⟨j.1 + (t.1 + 1) % n, by omega⟩ := by
              ext; dsimp; omega
            rw [h1] at h
            exact h
          · have htlast : t.1 + 1 = n := by omega
            have hmod : (t.1 + 1) % n = 0 := by rw [htlast, Nat.mod_self]
            have h1 : (⟨j.1 + t.1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
              ext; dsimp; omega
            have h2 : (⟨j.1 + (t.1 + 1) % n, by omega⟩ : Fin m) = j := by
              ext; dsimp; omega
            dsimp only [c]
            rw [h1, h2]
            exact hvu
    · exfalso
      push Not at hrange
      let p' : Fin (m + 1) → V := fun i =>
        if hi : i.1 < m then p ⟨i.1, hi⟩ else u
      refine hnotPm1 ⟨p', ?_, ?_, ?_⟩
      · intro a b hab
        dsimp only [p'] at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (hinj hab)
          ext; exact this
        · exact absurd hab (hrange _)
        · exact absurd hab.symm (hrange _)
        · ext; omega
      · intro i
        dsimp only [p']
        split_ifs with hi
        · exact hmem _
        · exact hu
      · intro i hi
        dsimp only [p']
        by_cases hi1 : i + 1 < m
        · have hi0 : i < m := by omega
          simp only [hi0, hi1, ↓reduceDIte]
          exact hadj i hi1
        · have hi0 : i < m := by omega
          have hi_eq : i = m - 1 := by omega
          have hnot : ¬ (i + 1 < m) := hi1
          simp only [hi0, hnot, ↓reduceDIte]
          have hfin : (⟨i, hi0⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
          rw [hfin]
          exact hvu
  intro u₁ hu₁ u₂ hu₂ h₁ h₂
  obtain ⟨_, rfl⟩ := huniq u₁ hu₁ h₁
  obtain ⟨_, rfl⟩ := huniq u₂ hu₂ h₂
  rfl

/-- Every acyclic simple graph on a finite set `S` (no cycle of length `≥ 3` inside `S`) has an
independent set `I ⊆ S` with `S.card ≤ 2 * I.card` (size at least `⌈|S|/2⌉`). Use when bounding
the independence number of a cycle-free subgraph on a finite vertex set. -/
theorem forest_exists_indep_half {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hacyc : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
      Function.Injective c → (∀ i, c i ∈ S) →
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) :
    ∃ I ⊆ S, S.card ≤ 2 * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ S : Finset V, S.card = N →
      (∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
        Function.Injective c → (∀ i, c i ∈ S) →
          (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) →
      ∃ I ⊆ S, S.card ≤ 2 * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y from
    hmain S.card S rfl hacyc
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro S hcard hacycS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, Finset.empty_subset _, by simp, fun _ h => by simp at h⟩
    · obtain ⟨v, hvS, hvdeg⟩ := forest_exists_deg_le_one G S hSne hacycS
      by_cases hnbr : ∃ u ∈ S, G.Adj v u
      · obtain ⟨u, huS, hvu⟩ := hnbr
        have huv : u ≠ v := (G.ne_of_adj hvu).symm
        let S' := (S.erase v).erase u
        have hS'sub : S' ⊆ S :=
          Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hu_in : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, huS⟩
        have hS'card : S'.card + 2 = S.card := by
          have h1 : S'.card + 1 = (S.erase v).card := Finset.card_erase_add_one hu_in
          have h2 : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
          omega
        have hacycS' : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
            Function.Injective c → (∀ i, c i ∈ S') →
              (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False :=
          fun n hn c hc hmem hadj => hacycS n hn c hc (fun i => hS'sub (hmem i)) hadj
        obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := ih S'.card (by omega) S' rfl hacycS'
        have hv_not : v ∉ I' := fun h => by
          have h1 := hI'sub h
          simp only [S', Finset.mem_erase] at h1
          exact h1.2.1 rfl
        refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvS, Finset.Subset.trans hI'sub hS'sub⟩,
          ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv_not]; omega
        · intro x hx y hy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact G.loopless.irrefl _
          · intro hadj
            have hyS' := hI'sub hy
            simp only [S', Finset.mem_erase] at hyS'
            exact hyS'.1 (hvdeg y hyS'.2.2 u huS hadj hvu)
          · intro hadj
            have hxS' := hI'sub hx
            simp only [S', Finset.mem_erase] at hxS'
            exact hxS'.1 (hvdeg x hxS'.2.2 u huS (G.symm.symm _ _ hadj) hvu)
          · exact hI'ind x hx y hy
      · push Not at hnbr
        let S' := S.erase v
        have hS'sub : S' ⊆ S := Finset.erase_subset _ _
        have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one hvS
        have hacycS' : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
            Function.Injective c → (∀ i, c i ∈ S') →
              (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False :=
          fun n hn c hc hmem hadj => hacycS n hn c hc (fun i => hS'sub (hmem i)) hadj
        obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := ih S'.card (by omega) S' rfl hacycS'
        have hv_not : v ∉ I' := fun h => (Finset.mem_erase.mp (hI'sub h)).1 rfl
        refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvS, Finset.Subset.trans hI'sub hS'sub⟩,
          ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv_not]; omega
        · intro x hx y hy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact G.loopless.irrefl _
          · exact hnbr y (hS'sub (hI'sub hy))
          · intro hadj; exact hnbr x (hS'sub (hI'sub hx)) (G.symm.symm _ _ hadj)
          · exact hI'ind x hx y hy

end Erdos91Nine.Graph
