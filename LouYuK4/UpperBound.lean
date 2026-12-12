import LouYuK4.CriticalPair

/-!
# The upper bound `δ(G) ≤ 2k + 1`

Suppose `G` is minimally `k`-extendable on `D + 2k + 3` vertices, where `D ≤ 5`, and every degree is
at least `2k + 2`. Then `F = Gᶜ` has maximum degree at most `D`. Minimality gives every edge `uv` of `G` a set of
`D + 3` vertices on which `G` has a perfect matching and `G - uv` has none, so the lemma on critical
pairs applies, and the counting lemmas finish the proof.
-/

open SimpleGraph Finset

namespace LouYuK4

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma hasPM_induce_insert_insert {G : SimpleGraph V} {S : Finset V} {x y : V}
    (h : HasPM (G.induce (S : Set V))) (hxy : G.Adj x y) (hx : x ∉ S) (hy : y ∉ S) :
    HasPM (G.induce ((insert x (insert y S) : Finset V) : Set V)) := by
  obtain ⟨M, hM, hMS⟩ := exists_isMatching_of_hasPM_induce h
  have hE := Subgraph.IsMatching.subgraphOfAdj hxy
  refine hasPM_induce_of_isMatching (M := G.subgraphOfAdj hxy ⊔ M) (hE.sup hM ?_) ?_
  · rw [hE.support_eq_verts, hM.support_eq_verts, hMS, Set.disjoint_left]
    rintro z (rfl | rfl) hz
    · exact hx hz
    · exact hy hz
  · ext z
    simp [hMS, or_assoc]

/-- A graph with all degrees at least `2k` has a matching with `k` edges avoiding a given vertex. -/
lemma exists_hasPM_avoiding {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, 2 * k ≤ G.degree v) (u : V) :
    ∃ S : Finset V, S.card = 2 * k ∧ u ∉ S ∧ HasPM (G.induce (S : Set V)) := by
  suffices h : ∀ m ≤ k, ∃ S : Finset V, S.card = 2 * m ∧ u ∉ S ∧ HasPM (G.induce (S : Set V)) from
    h k le_rfl
  intro m
  induction m with
  | zero =>
    refine fun _ => ⟨∅, rfl, by simp, ⊤, ?_, fun _ => trivial⟩
    rintro ⟨z, hz⟩
    simp at hz
  | succ m ih =>
    intro hm
    obtain ⟨S, hS, hu, hPM⟩ := ih (by omega)
    have hlt := G.degree_lt_card_verts u
    have hu' := hdeg u
    obtain ⟨x, hx⟩ : ((insert u S)ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Finset.card_insert_of_notMem hu]
      omega
    obtain ⟨y, hyN, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (insert u S).card < (G.neighborFinset x).card by
        rw [Finset.card_insert_of_notMem hu, SimpleGraph.card_neighborFinset_eq_degree]
        have := hdeg x
        omega)
    rw [Finset.mem_compl, Finset.mem_insert, not_or] at hx
    rw [Finset.mem_insert, not_or] at hy
    rw [SimpleGraph.mem_neighborFinset] at hyN
    refine ⟨insert x (insert y S), ?_, ?_, hasPM_induce_insert_insert hPM hyN hx.2 hy.2⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy.2]
      · omega
      · simp [hyN.ne, hx.2]
    · simp [Ne.symm hx.1, Ne.symm hy.1, hu]

/-- If deleting `uv` destroys `k`-extendability, then some set of `|V| - 2k` vertices has a
perfect matching in `G` but not in `G - uv`. -/
lemma exists_critical_set {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hmin : IsMinimallyKExtendable G k) (hdeg : ∀ v, 2 * k ≤ G.degree v) {u v : V}
    (huv : G.Adj u v) :
    ∃ T : Finset V, T.card = Fintype.card V - 2 * k ∧ HasPM (G.induce (T : Set V)) ∧
      ¬ HasPM ((G.deleteEdges {s(u, v)}).induce (T : Set V)) := by
  have hmono : ∀ S : Finset V, HasPM ((G.deleteEdges {s(u, v)}).induce (S : Set V)) →
      HasPM (G.induce (S : Set V)) := by
    intro S h
    obtain ⟨M, hM, hMS⟩ := exists_isMatching_of_hasPM_induce h
    exact hasPM_induce_of_isMatching
      (hM.map_ofLE (G.deleteEdges_le {s(u, v)})) (by simpa using hMS)
  obtain ⟨S₀, hS₀, hu, hPM₀⟩ := exists_hasPM_avoiding hdeg u
  have hsame : (G.deleteEdges {s(u, v)}).induce (S₀ : Set V) = G.induce (S₀ : Set V) := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have hxu : x ≠ u := fun h => hu (h ▸ hx)
    have hyu : y ≠ u := fun h => hu (h ▸ hy)
    simp [SimpleGraph.deleteEdges_adj, hxu, hyu]
  have hnot := hmin.2 s(u, v) huv
  rw [isKExtendable_iff_compl_pm] at hnot
  by_contra hcon
  push Not at hcon
  refine hnot ⟨⟨S₀, hS₀, hsame ▸ hPM₀⟩, fun S hS hPM => ?_⟩
  exact hcon Sᶜ (by rw [Finset.card_compl, hS])
    ((isKExtendable_iff_compl_pm.mp hmin.1).2 S hS (hmono S hPM))

/-- The critical pair lemma, transferred to the whole vertex set. -/
lemma codeg_or_exceptional {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {D k : ℕ}
    (hD : D ≤ 5) (hDodd : Odd D) (hV : Fintype.card V = D + 2 * k + 3)
    (hmin : IsMinimallyKExtendable G k) (hdeg : ∀ v, 2 * k + 2 ≤ G.degree v) {u v : V}
    (huv : G.Adj u v) :
    (2 ≤ codeg Gᶜ u v ∧ (codeg Gᶜ u v = 2 →
      ∃ a b c, Gᶜ.Adj a b ∧ Gᶜ.Adj a c ∧ Gᶜ.Adj b c)) ∨
    Exceptional Gᶜ D u v ∨ Exceptional Gᶜ D v u := by
  classical
  have hF : ∀ v, Gᶜ.degree v ≤ D := fun v => by
    have := compl_degree_le_of_degree_ge hdeg v
    omega
  obtain ⟨T, hT, hPM, hno⟩ := exists_critical_set hmin (fun v => by have := hdeg v; omega) huv
  -- `u` and `v` lie in `T`: otherwise deleting `uv` would not change `G[T]`.
  have hmem : u ∈ T ∧ v ∈ T := by
    by_contra h
    refine hno ((?_ : (G.deleteEdges {s(u, v)}).induce (T : Set V) = G.induce (T : Set V)) ▸ hPM)
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    intro _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h ⟨hx, hy⟩
    · exact h ⟨hy, hx⟩
  have hshape := criticalShape_of_not_hasPM (D := D) (F := Gᶜ.induce (T : Set V))
    (u := ⟨u, hmem.1⟩) (v := ⟨v, hmem.2⟩) hD hDodd (by rw [card_coe_finset_set, hT, hV]; omega)
    (fun w => (degree_induce_le Gᶜ T w).trans (hF _)) hPM hno
    (fun x y h => h.2) (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨hne, h⟩
      have hne' : x ≠ y := fun e => hne (Subtype.ext e)
      by_cases hadj : G.Adj x y
      · right
        have : s(x, y) = s(u, v) := by
          by_contra hs
          exact h (show (G.deleteEdges {s(u, v)}).Adj x y by
            rw [SimpleGraph.deleteEdges_adj]; exact ⟨hadj, hs⟩)
        simpa [Sym2.eq_iff] using this
      · exact Or.inl ⟨hne', hadj⟩)
  have lift : ∀ {p q : V} (hp : p ∈ T) (hq : q ∈ T), G.Adj p q →
      CriticalShape (Gᶜ.induce (T : Set V)) D ⟨p, hp⟩ ⟨q, hq⟩ →
      (2 ≤ codeg Gᶜ p q ∧ (codeg Gᶜ p q = 2 →
        ∃ a b c, Gᶜ.Adj a b ∧ Gᶜ.Adj a c ∧ Gᶜ.Adj b c)) ∨ Exceptional Gᶜ D p q := by
    intro p q hp hq hpq h
    rcases h with ⟨Q, hQ, hcard⟩ | ⟨a₁, a₂, B, hne, hB, hqB, hadj, hpB⟩
    · left
      have hle : Q.card ≤ codeg Gᶜ p q := by
        rw [← Finset.card_map (Function.Embedding.subtype _)]
        refine Finset.card_le_card fun z hz => ?_
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact hQ w hw
      rcases hcard with h3 | ⟨h2, a, b, c, hab, hac, hbc⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, fun _ => ⟨a, b, c, hab, hac, hbc⟩⟩
    · right
      have hN : ∀ a : (T : Set V), (∀ b ∈ B, (Gᶜ.induce (T : Set V)).Adj a b) →
          Gᶜ.neighborFinset a = B.map (Function.Embedding.subtype _) := by
        intro a ha
        refine (Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
          rw [SimpleGraph.mem_neighborFinset]
          exact ha w hw
        · rw [Finset.card_map, hB, SimpleGraph.card_neighborFinset_eq_degree]
          exact hF a
      have h₁ := hN a₁ fun b hb => (hadj b hb).1
      have h₂ := hN a₂ fun b hb => (hadj b hb).2
      refine ⟨hpq.ne, fun h => h.2 hpq, a₁, a₂, fun h => hne (Subtype.ext h), ?_, h₂.trans h₁.symm,
        ?_, ?_⟩
      · rw [← SimpleGraph.card_neighborFinset_eq_degree, h₁, Finset.card_map, hB]
      · rw [h₁]
        exact Finset.mem_map_of_mem _ hqB
      · intro w hw hwq
        rw [h₁] at hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
        exact hpB z hz fun h => hwq (congrArg Subtype.val h)
  rcases hshape with h | h
  · rcases lift hmem.1 hmem.2 huv h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases lift hmem.2 hmem.1 huv.symm h with h | h
    · exact Or.inl (by rwa [codeg_comm] at h)
    · exact Or.inr (Or.inr h)

/-- **Upper bound.** A minimally `k`-extendable graph on at most `4k` and at most `2k + 8` vertices
has a vertex of degree at most `2k + 1`. -/
theorem exists_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {k : ℕ}
    (h4k : Fintype.card V ≤ 4 * k) (h8 : Fintype.card V ≤ 2 * k + 8)
    (hmin : IsMinimallyKExtendable G k) : ∃ v, G.degree v ≤ 2 * k + 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hdeg : ∀ v, 2 * k + 2 ≤ G.degree v := hcon
  obtain ⟨u⟩ := ‹Nonempty V›
  have hbig := (hdeg u).trans_lt (G.degree_lt_card_verts u)
  -- The order is even, because `G` has a perfect matching.
  obtain ⟨m, hm⟩ : Even (Fintype.card V) := by
    obtain ⟨⟨M, hM, hMk⟩, hext⟩ := hmin.1
    obtain ⟨P, -, hP⟩ := hext M hM hMk
    exact hP.even_card
  have h : Fintype.card V = 1 + 2 * k + 3 ∨ Fintype.card V = 3 + 2 * k + 3 ∨
      Fintype.card V = 5 + 2 * k + 3 := by omega
  have hF : ∀ v, Gᶜ.degree v ≤ Fintype.card V - (2 * k + 3) := fun v => by
    have := compl_degree_le_of_degree_ge hdeg v
    omega
  have hadj : ∀ p ∈ nonadj Gᶜ, G.Adj p.1 p.2 := by
    intro p hp
    simp only [nonadj, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj,
      not_and, not_not] at hp
    exact hp.2 hp.1
  rcases h with h | h | h
  · -- `F` has maximum degree at most 1, so neither alternative is possible
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg u; omega)
    rw [SimpleGraph.mem_neighborFinset] at hv
    have noexc : ∀ x y, ¬ Exceptional Gᶜ 1 x y := by
      rintro x y ⟨-, -, a₁, a₂, hne, -, hN, hy, -⟩
      have h₂ : y ∈ Gᶜ.neighborFinset a₂ := hN ▸ hy
      rw [SimpleGraph.mem_neighborFinset] at hy h₂
      have hsub : ({a₁, a₂} : Finset V) ⊆ Gᶜ.neighborFinset y := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact hy.symm
        · exact h₂.symm
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at this
      have := hF y
      omega
    rcases codeg_or_exceptional (D := 1) (by omega) (by decide) (by omega) hmin hdeg hv with h' | h' | h'
    · have h1 : codeg Gᶜ u v ≤ Gᶜ.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_left
      have := hF u
      omega
    · exact noexc _ _ h'
    · exact noexc _ _ h'
  · refine count_three (by omega) (F := Gᶜ) (fun w => by have := hF w; omega) fun p hp => ?_
    exact (codeg_or_exceptional (D := 3) (by omega) (by decide) (by omega) hmin hdeg
      (hadj p hp)).imp_left And.left
  · exact count_five (by omega) (F := Gᶜ) (fun w => by have := hF w; omega) fun p hp =>
      codeg_or_exceptional (D := 5) (by omega) (by decide) (by omega) hmin hdeg (hadj p hp)

end LouYuK4
