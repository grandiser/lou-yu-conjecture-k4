import LouYuK4.Defs

/-!
# Elementary facts about degrees, complements and induced perfect matchings
-/

open SimpleGraph Finset

namespace LouYuK4

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma card_coe_finset_set (S : Finset V) : Fintype.card (S : Set V) = S.card := by
  simp

lemma degree_add_compl_degree (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (v : V) : G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
    exact hw2.2 hw1
  have hun : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact h.ne.symm
      · exact hne.symm
    · intro hne
      by_cases h : G.Adj v w
      · exact Or.inl h
      · exact Or.inr ⟨hne.symm, h⟩
  have hc := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hc
  exact hc

lemma compl_degree_le_of_degree_ge {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    {d : ℕ} (h : ∀ v : V, d ≤ G.degree v) (v : V) :
    Gᶜ.degree v ≤ Fintype.card V - 1 - d := by
  have hsum := degree_add_compl_degree G v
  have hv := h v
  omega

lemma degree_induce_le (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V)
    [DecidableRel (F.induce (S : Set V)).Adj] (v : (S : Set V)) :
    (F.induce (S : Set V)).degree v ≤ F.degree v.val := by
  classical
  have hsub : ((F.induce (S : Set V)).neighborFinset v).image Subtype.val ⊆ F.neighborFinset v.val := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard

omit [DecidableEq V] in
lemma card_adj_pairs (H : SimpleGraph V) [DecidableRel H.Adj] :
    (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2).card = ∑ u : V, H.degree u := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.card_filter]
  have hfeq : Finset.univ.filter (fun v : V => H.Adj u v) = H.neighborFinset u := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [hfeq, SimpleGraph.card_neighborFinset_eq_degree]

omit [Fintype V] in
lemma not_hasPM_pair_of_not_adj {G : SimpleGraph V} {u v : V} (hna : ¬ G.Adj u v) :
    ¬ HasPM (G.induce (({u, v} : Finset V) : Set V)) := by
  rintro ⟨P, hPM, hPspan⟩
  obtain ⟨⟨w, hw⟩, hadj, _⟩ := hPM (hPspan ⟨u, by simp⟩)
  have hGadj : G.Adj u w := hadj.adj_sub
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact hGadj.ne rfl
  · exact hna hGadj

omit [Fintype V] [DecidableEq V] in
lemma not_hasPM_of_isolated {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v ∈ S)
    (hiso : ∀ w ∈ S, ¬ G.Adj v w) :
    ¬ HasPM (G.induce (S : Set V)) := by
  rintro ⟨P, hPM, hPspan⟩
  obtain ⟨⟨w, hw⟩, hadj, _⟩ := hPM (hPspan ⟨v, hv⟩)
  exact hiso w hw hadj.adj_sub

end LouYuK4
