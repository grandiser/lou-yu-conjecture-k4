import LouYuK4.UpperBound
import LouYuK4.KnownBounds
import LouYuK4.Examples

/-!
# The Lou–Yu conjecture for `k = 4`

D. Lou and Q. Yu (*Connectivity of k-extendable graphs with large k*, Discrete Applied Mathematics
136 (2004), 55–61) conjectured that every minimally `k`-extendable graph on at most `4k` vertices
has minimum degree `k + 1`, `2k` or `2k + 1`. This file proves the case `k = 4`.

* `lou_yu_k4_bounds` assumes nothing beyond the hypotheses on `G`: the minimum degree is between 5
  and 9, and it is 5 if `G` is bipartite.
* `lou_yu_k4` is the conjecture for `k = 4`. It takes the published lower bound of Lou and Yu for
  non-bipartite graphs as the explicit hypothesis `hLouYu2004`.
* `lou_yu_k4_sharp` shows that 5, 8 and 9 all occur.
-/

open SimpleGraph Finset

namespace LouYuK4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A connected minimally 4-extendable graph on at most 16 vertices has all degrees at least 5 and
some degree at most 9. If it is bipartite, some degree is equal to 5. -/
theorem lou_yu_k4_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 16) (hconn : G.Connected) (hmin : IsMinimallyKExtendable G 4) :
    (∀ v, 5 ≤ G.degree v) ∧ (∃ v, G.degree v ≤ 9) ∧
      (IsBipartite G → ∃ v, G.degree v = 5) := by
  obtain ⟨⟨m, hm⟩, hge8⟩ := isKExtendable_even_card_and_ge hmin.1
  have hne8 : Fintype.card V ≠ 8 := fun h => nu_ne_eight_of_connected_min_four h hconn hmin
  refine ⟨plummer_min_degree hconn hmin.1 (by omega), ?_,
    bipartite_min_4ext_deg_five hcard hconn hmin⟩
  have := hconn.nonempty
  exact exists_degree_le (by omega) (by omega) hmin

/-- **The Lou–Yu conjecture for `k = 4`.** The hypothesis `hLouYu2004` is the theorem of Lou and Yu
(2004) that a non-bipartite `k`-extendable graph on at most `4k` vertices is `2k`-connected, used
here only through its consequence for degrees. -/
theorem lou_yu_k4 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 16) (hconn : G.Connected) (hmin : IsMinimallyKExtendable G 4)
    (hLouYu2004 : ¬ IsBipartite G → ∀ v, 8 ≤ G.degree v) :
    G.minDegree = 5 ∨ G.minDegree = 8 ∨ G.minDegree = 9 := by
  obtain ⟨hge5, ⟨v, hv⟩, hbip⟩ := lou_yu_k4_bounds hcard hconn hmin
  have := hconn.nonempty
  by_cases h : IsBipartite G
  · obtain ⟨w, hw⟩ := hbip h
    have h1 := G.minDegree_le_degree w
    have h2 := G.le_minDegree_of_forall_le_degree 5 hge5
    omega
  · have h1 := G.minDegree_le_degree v
    have h2 := G.le_minDegree_of_forall_le_degree 8 (hLouYu2004 h)
    omega

/-- The values 5, 8 and 9 are attained, by `K₅,₅`, by two copies of `K₈` joined by a perfect
matching, and by `K₁₀`. All three graphs are regular. -/
theorem lou_yu_k4_sharp : ∀ d ∈ ({5, 8, 9} : Finset ℕ),
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      n ≤ 16 ∧ G.Connected ∧ IsMinimallyKExtendable G 4 ∧ ∀ v, G.degree v = d := by
  obtain ⟨hc5, hm5, hd5⟩ := witness_delta_5
  obtain ⟨hc8, hm8, hd8⟩ := witness_delta_8
  obtain ⟨hc9, hm9, hd9⟩ := witness_delta_9
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨10, graphK55, inferInstance, by omega, hc5, hm5, hd5⟩
  · exact ⟨16, graphG4, inferInstance, by omega, hc8, hm8, hd8⟩
  · exact ⟨10, ⊤, inferInstance, by omega, hc9, hm9, hd9⟩

end LouYuK4
