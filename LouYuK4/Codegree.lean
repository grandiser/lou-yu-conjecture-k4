import LouYuK4.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.IntervalCases

/-!
# Counting common neighbours

`F` is the complement of the graph under study. The proof of the upper bound `δ(G) ≤ 2k + 1`
compares two counts of `∑ codeg F u v` over ordered pairs `(u, v)` that are not adjacent in `F`.
-/

open SimpleGraph Finset

namespace LouYuK4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of common neighbours of `u` and `v`. -/
def codeg (F : SimpleGraph V) [DecidableRel F.Adj] (u v : V) : ℕ :=
  (F.neighborFinset u ∩ F.neighborFinset v).card

lemma codeg_comm (F : SimpleGraph V) [DecidableRel F.Adj] (u v : V) :
    codeg F u v = codeg F v u := by
  rw [codeg, codeg, Finset.inter_comm]

/-- Ordered pairs of distinct vertices that are not adjacent in `F`. -/
def nonadj (F : SimpleGraph V) [DecidableRel F.Adj] : Finset (V × V) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ¬ F.Adj p.1 p.2

/-- `(x, y)` is *exceptional*: there are two vertices with the same `D`-element neighbourhood `B`,
and `y` is the only vertex of `B` that is not adjacent to `x`. -/
def Exceptional (F : SimpleGraph V) [DecidableRel F.Adj] (D : ℕ) (x y : V) : Prop :=
  x ≠ y ∧ ¬ F.Adj x y ∧ ∃ a₁ a₂ : V, a₁ ≠ a₂ ∧ F.degree a₁ = D ∧
    F.neighborFinset a₂ = F.neighborFinset a₁ ∧ y ∈ F.neighborFinset a₁ ∧
    ∀ w ∈ F.neighborFinset a₁, w ≠ y → F.Adj x w

/-- `(x, a)` is *rich*: `a` has degree `D` and all but one of its neighbours are adjacent to `x`. -/
def rich (F : SimpleGraph V) [DecidableRel F.Adj] (D : ℕ) : Finset (V × V) :=
  (nonadj F).filter fun p => F.degree p.2 = D ∧ codeg F p.1 p.2 + 1 = D

/-- Each exceptional pair `(x, y)` gives two rich pairs `(x, a₁)`, `(x, a₂)`, and `y` can be
recovered from either one. -/
lemma two_mul_card_exceptional_le {F : SimpleGraph V} [DecidableRel F.Adj] {D : ℕ}
    (E : Finset (V × V)) (hE : ∀ p ∈ E, Exceptional F D p.1 p.2) :
    2 * E.card ≤ (rich F D).card := by
  classical
  have h := Finset.card_mul_le_card_mul (s := E) (t := rich F D) (m := 2) (n := 1)
    (fun p q => q.1 = p.1 ∧ p.2 ∈ F.neighborFinset q.2) ?_ ?_
  · omega
  · rintro ⟨x, y⟩ hp
    obtain ⟨hxne, hxy, a₁, a₂, hne, hdeg, hN, hy, hw⟩ := hE _ hp
    have key : ∀ a, F.neighborFinset a = F.neighborFinset a₁ →
        (x, a) ∈ (rich F D).bipartiteAbove
          (fun p q : V × V => q.1 = p.1 ∧ p.2 ∈ F.neighborFinset q.2) (x, y) := by
      intro a ha
      have hya : F.Adj a y := by rw [← SimpleGraph.mem_neighborFinset, ha]; exact hy
      have hda : F.degree a = D := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ha,
          SimpleGraph.card_neighborFinset_eq_degree, hdeg]
      have hco : F.neighborFinset x ∩ F.neighborFinset a = (F.neighborFinset a₁).erase y := by
        ext w
        rw [Finset.mem_inter, Finset.mem_erase, ha]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => hxy (by rwa [h, SimpleGraph.mem_neighborFinset] at h1), h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hw w h2 h1, h2⟩
      have hpos : 0 < F.degree a₁ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, hy⟩
      have hxa : x ≠ a := fun h => hxy (h ▸ hya)
      have hnadj : ¬ F.Adj x a := by
        intro h
        have hx : x ∈ F.neighborFinset a₁ := by
          rw [← ha, SimpleGraph.mem_neighborFinset]; exact h.symm
        exact (hw x hx hxne).ne rfl
      simp only [Finset.mem_bipartiteAbove, rich, nonadj, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨⟨⟨hxa, hnadj⟩, hda, ?_⟩, by rw [ha]; exact hy⟩
      rw [codeg, hco, Finset.card_erase_of_mem hy, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    have hsub : ({(x, a₁), (x, a₂)} : Finset (V × V)) ⊆ (rich F D).bipartiteAbove
        (fun p q : V × V => q.1 = p.1 ∧ p.2 ∈ F.neighborFinset q.2) (x, y) := by
      intro q hq
      rw [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact key a₁ rfl
      · exact key a₂ hN
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (by simpa using hne)] at this
  · rintro ⟨x, a⟩ hq
    simp only [rich, Finset.mem_filter] at hq
    have hone : (F.neighborFinset a \ F.neighborFinset x).card ≤ 1 := by
      have := Finset.card_sdiff_add_card_inter (F.neighborFinset a) (F.neighborFinset x)
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.inter_comm] at this
      have h2 : codeg F x a = (F.neighborFinset x ∩ F.neighborFinset a).card := rfl
      omega
    rw [Finset.card_le_one]
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂
    simp only [Finset.mem_bipartiteBelow] at h₁ h₂
    obtain ⟨hE₁, rfl, hy₁⟩ := h₁
    obtain ⟨hE₂, hx, hy₂⟩ := h₂
    subst hx
    have e := Finset.card_le_one.mp hone y₁
      (Finset.mem_sdiff.mpr ⟨hy₁, fun h => (hE _ hE₁).2.1 (by simpa using h)⟩) y₂
      (Finset.mem_sdiff.mpr ⟨hy₂, fun h => (hE _ hE₂).2.1 (by simpa using h)⟩)
    rw [e]

/-- Counting paths of length two by their middle vertex. -/
lemma sum_codeg (F : SimpleGraph V) [DecidableRel F.Adj] :
    ∑ p ∈ nonadj F, codeg F p.1 p.2 +
      ∑ p ∈ Finset.univ.filter (fun p : V × V => F.Adj p.1 p.2), codeg F p.1 p.2 +
      ∑ w, F.degree w = ∑ w, F.degree w * F.degree w := by
  classical
  have hall : ∑ p : V × V, codeg F p.1 p.2 = ∑ w, F.degree w * F.degree w := by
    have h1 : ∀ p : V × V, codeg F p.1 p.2 =
        ∑ w, if F.Adj w p.1 ∧ F.Adj w p.2 then 1 else 0 := by
      intro p
      rw [codeg, ← Finset.card_filter]
      congr 1
      ext w
      simp [F.adj_comm w]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_product]
    congr 1
    ext p
    simp
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : V × V => p.1 = p.2), codeg F p.1 p.2 =
      ∑ w, F.degree w := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [codeg]
  rw [← hall, ← hdiag, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : V × V => p.1 = p.2) (fun p => codeg F p.1 p.2),
    ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : V × V => ¬ p.1 = p.2))
      (fun p : V × V => F.Adj p.1 p.2) (fun p => codeg F p.1 p.2)]
  have e1 : (Finset.univ.filter (fun p : V × V => ¬ p.1 = p.2)).filter
      (fun p => F.Adj p.1 p.2) = Finset.univ.filter (fun p => F.Adj p.1 p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  have e2 : (Finset.univ.filter (fun p : V × V => ¬ p.1 = p.2)).filter
      (fun p => ¬ F.Adj p.1 p.2) = nonadj F := by
    ext p; simp [nonadj]
  rw [e1, e2]
  omega

lemma card_nonadj_add (F : SimpleGraph V) [DecidableRel F.Adj] :
    (nonadj F).card + ∑ w, F.degree w + Fintype.card V = Fintype.card V * Fintype.card V := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V × V)))
    (fun p => p.1 = p.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : V × V => ¬ p.1 = p.2)) (fun p => F.Adj p.1 p.2)
  have hd : (Finset.univ.filter (fun p : V × V => p.1 = p.2)).card = Fintype.card V := by
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp
  have e1 : (Finset.univ.filter (fun p : V × V => ¬ p.1 = p.2)).filter
      (fun p => F.Adj p.1 p.2) = Finset.univ.filter (fun p => F.Adj p.1 p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  have e2 : (Finset.univ.filter (fun p : V × V => ¬ p.1 = p.2)).filter
      (fun p => ¬ F.Adj p.1 p.2) = nonadj F := by
    ext p; simp [nonadj]
  rw [e1, e2, card_adj_pairs] at h2
  rw [Finset.card_univ, Fintype.card_prod] at h1
  omega

/-- The pairs with at most one common neighbour are at most twice the exceptional ones. -/
lemma card_low_le {F : SimpleGraph V} [DecidableRel F.Adj] {D : ℕ}
    (h : ∀ p ∈ nonadj F, 2 ≤ codeg F p.1 p.2 ∨ Exceptional F D p.1 p.2 ∨ Exceptional F D p.2 p.1) :
    ((nonadj F).filter fun p => codeg F p.1 p.2 < 2).card ≤ (rich F D).card := by
  classical
  let E := (nonadj F).filter fun p => Exceptional F D p.1 p.2
  have hE := two_mul_card_exceptional_le E (fun p hp => (Finset.mem_filter.mp hp).2)
  have hsub : ((nonadj F).filter fun p => codeg F p.1 p.2 < 2) ⊆ E ∪ E.image Prod.swap := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    rcases h p hp1 with h1 | h1 | h1
    · omega
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp1, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.swap, ?_, by simp⟩)
      refine Finset.mem_filter.mpr ⟨?_, h1⟩
      simp only [nonadj, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 ⊢
      exact ⟨hp1.1.symm, fun h => hp1.2 h.symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le E (E.image Prod.swap)
  have h3 := Finset.card_image_le (s := E) (f := Prod.swap)
  omega

/-- **The count for maximum degree 3.** -/
lemma count_three {F : SimpleGraph V} [DecidableRel F.Adj] (hV : 12 ≤ Fintype.card V)
    (hdeg : ∀ w, F.degree w ≤ 3)
    (h : ∀ p ∈ nonadj F, 2 ≤ codeg F p.1 p.2 ∨ Exceptional F 3 p.1 p.2 ∨ Exceptional F 3 p.2 p.1) :
    False := by
  classical
  have hlow := card_low_le h
  have hsum := sum_codeg F
  have hcard := card_nonadj_add F
  have hsplit := Finset.card_filter_add_card_filter_not (s := nonadj F)
    (fun p => codeg F p.1 p.2 < 2)
  have hrich : (rich F 3).card ≤ ((nonadj F).filter fun p => ¬ codeg F p.1 p.2 < 2).card := by
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨h1, -, h2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h1, by omega⟩
  have hhigh : 2 * ((nonadj F).filter fun p => ¬ codeg F p.1 p.2 < 2).card ≤
      ∑ p ∈ nonadj F, codeg F p.1 p.2 := by
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs <;> omega
  have hd2 : ∑ w, F.degree w * F.degree w ≤ ∑ w, F.degree w + 6 * Fintype.card V := by
    have : ∑ w, F.degree w * F.degree w ≤ ∑ w : V, (F.degree w + 6) :=
      Finset.sum_le_sum fun w _ => by have := hdeg w; interval_cases F.degree w <;> omega
    simpa [Finset.sum_add_distrib, mul_comm] using this
  have hd1 : ∑ w, F.degree w ≤ 3 * Fintype.card V := by
    have : ∑ w, F.degree w ≤ ∑ _w : V, 3 := Finset.sum_le_sum fun w _ => hdeg w
    simpa [mul_comm] using this
  have hsq := Nat.mul_le_mul_right (Fintype.card V) hV
  omega

/-- **The count for maximum degree 5.** At order 16 the two counts of `∑ codeg` agree exactly, so
every inequality used is an equality; that forces `F` to be triangle-free and to contain a
triangle. -/
lemma count_five {F : SimpleGraph V} [DecidableRel F.Adj] (hV : 16 ≤ Fintype.card V)
    (hdeg : ∀ w, F.degree w ≤ 5)
    (h : ∀ p ∈ nonadj F, (2 ≤ codeg F p.1 p.2 ∧
        (codeg F p.1 p.2 = 2 → ∃ a b c, F.Adj a b ∧ F.Adj a c ∧ F.Adj b c)) ∨
      Exceptional F 5 p.1 p.2 ∨ Exceptional F 5 p.2 p.1) :
    False := by
  classical
  have hlow := card_low_le (fun p hp => (h p hp).imp_left And.left)
  have hsum := sum_codeg F
  have hcard := card_nonadj_add F
  have hsq := Nat.mul_le_mul_right (Fintype.card V) hV
  -- Pointwise: a pair has `codeg ≥ 2`, with excess 2 if rich and deficit at most 2 if low.
  have hpt : ∀ p ∈ nonadj F, 2 + 2 * (if p ∈ rich F 5 then 1 else 0) ≤
      codeg F p.1 p.2 + 2 * (if codeg F p.1 p.2 < 2 then 1 else 0) := by
    intro p _
    by_cases hr : p ∈ rich F 5
    · have := (Finset.mem_filter.mp hr).2.2
      simp only [hr, ite_true]; split_ifs <;> omega
    · simp only [hr, ite_false]; split_ifs <;> omega
  have hL : ∑ p ∈ nonadj F, (2 + 2 * (if p ∈ rich F 5 then 1 else 0)) =
      2 * (nonadj F).card + 2 * (rich F 5).card := by
    have hsub : nonadj F ∩ rich F 5 = rich F 5 :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter,
      Finset.filter_mem_eq_inter, hsub, Finset.sum_const, smul_eq_mul, mul_comm]
  have hR : ∑ p ∈ nonadj F, (codeg F p.1 p.2 + 2 * (if codeg F p.1 p.2 < 2 then 1 else 0)) =
      ∑ p ∈ nonadj F, codeg F p.1 p.2 +
        2 * ((nonadj F).filter fun p => codeg F p.1 p.2 < 2).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]
  have hle := Finset.sum_le_sum hpt
  rw [hL, hR] at hle
  have hd2 : ∑ w, F.degree w * F.degree w + ∑ w, F.degree w ≤ 30 * Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    have : ∑ w, (F.degree w * F.degree w + F.degree w) ≤ ∑ _w : V, 30 :=
      Finset.sum_le_sum fun w _ => by have := hdeg w; interval_cases F.degree w <;> omega
    simpa [mul_comm] using this
  have hd1 : ∑ w, F.degree w ≤ 5 * Fintype.card V := by
    have : ∑ w, F.degree w ≤ ∑ _w : V, 5 := Finset.sum_le_sum fun w _ => hdeg w
    simpa [mul_comm] using this
  -- Equality holds throughout.
  have heq : ∀ p ∈ nonadj F, 2 + 2 * (if p ∈ rich F 5 then 1 else 0) =
      codeg F p.1 p.2 + 2 * (if codeg F p.1 p.2 < 2 then 1 else 0) :=
    (Finset.sum_eq_sum_iff_of_le hpt).mp (by rw [hL, hR]; omega)
  have htri : ∀ a b c, F.Adj a b → F.Adj a c → F.Adj b c → False := by
    intro a b c hab hac hbc
    have h0 : ∑ p ∈ Finset.univ.filter (fun p : V × V => F.Adj p.1 p.2), codeg F p.1 p.2 = 0 := by
      omega
    have h1 := Finset.sum_eq_zero_iff.mp h0 (a, b) (by simpa using hab)
    have : c ∈ F.neighborFinset a ∩ F.neighborFinset b := by simp [hac, hbc]
    rw [codeg, Finset.card_eq_zero] at h1
    simp only at h1
    rw [h1] at this
    exact Finset.notMem_empty _ this
  have hnoexc : ∀ x y, ¬ Exceptional F 5 x y := by
    rintro x y ⟨-, -, a₁, a₂, hne, hda, hN, -, -⟩
    have hna : ¬ F.Adj a₁ a₂ := by
      intro hadj
      have : a₁ ∈ F.neighborFinset a₁ := by
        rw [← hN, SimpleGraph.mem_neighborFinset]; exact hadj.symm
      simp at this
    have hc : codeg F a₁ a₂ = 5 := by
      rw [codeg, hN, Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree, hda]
    have := heq (a₁, a₂) (by simp [nonadj, hne, hna])
    simp only [hc] at this
    split_ifs at this <;> omega
  have hlow0 : ((nonadj F).filter fun p => codeg F p.1 p.2 < 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hlt
    rcases h p hp with h1 | h1 | h1
    · omega
    · exact hnoexc _ _ h1
    · exact hnoexc _ _ h1
  have hrich0 : (rich F 5).card = 0 := by omega
  obtain ⟨p, hp⟩ : (nonadj F).Nonempty := Finset.card_pos.mp (by omega)
  have hpr : p ∉ rich F 5 := by rw [Finset.card_eq_zero.mp hrich0]; exact Finset.notMem_empty p
  have hpe := heq p hp
  rcases h p hp with ⟨h1, h2⟩ | h1 | h1
  · simp only [hpr, ite_false] at hpe
    obtain ⟨a, b, c, hab, hac, hbc⟩ := h2 (by split_ifs at hpe <;> omega)
    exact htri a b c hab hac hbc
  · exact hnoexc _ _ h1
  · exact hnoexc _ _ h1

end LouYuK4
