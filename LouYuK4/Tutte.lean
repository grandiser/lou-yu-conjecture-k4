import LouYuK4.Defs

/-!
# Tutte's theorem in terms of finite sets

`SimpleGraph.tutte` in Mathlib speaks about odd components. The form below speaks about disjoint odd
sets with no edges between them, which is what the case analysis needs.
-/

open SimpleGraph Finset

namespace LouYuK4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Clean Finset form of Tutte's theorem for a graph `H` on an even number of vertices with
no perfect matching: there exist a barrier `S : Finset V` and a family `C : Finset (Finset V)`
of pairwise-disjoint odd subsets of `Sᶜ` with `S.card + 2 ≤ C.card` such that in `Hᶜ`,
every vertex of `c ∈ C` is adjacent to every vertex of `Sᶜ \ c`. -/
theorem exists_tutte_odd_partition {H : SimpleGraph V}
    (heven : Even (Fintype.card V)) (hno : ¬ HasPM H) :
    ∃ (S : Finset V) (C : Finset (Finset V)),
      S.card + 2 ≤ C.card ∧
      (∀ c ∈ C, Odd c.card) ∧
      (∀ c ∈ C, Disjoint c S) ∧
      (C : Set (Finset V)).PairwiseDisjoint id ∧
      (∑ c ∈ C, c.card) + S.card ≤ Fintype.card V ∧
      ∀ c ∈ C, ∀ v ∈ c, ∀ w : V, w ∉ S → w ∉ c → Hᶜ.Adj v w := by
  classical
  have hviol : ∃ u : Set V, H.IsTutteViolator u := by
    by_contra h
    push Not at h
    exact hno ((SimpleGraph.tutte (G := H)).mpr h)
  obtain ⟨u, hu⟩ := hviol
  let Gdel := ((⊤ : H.Subgraph).deleteVerts u).coe
  let S : Finset V := u.toFinset
  -- Project each odd component of `Gdel` to a Finset of `V`
  let proj : Gdel.ConnectedComponent → Finset V :=
    fun K => (Finset.univ.filter (fun x : ((⊤ : H.Subgraph).deleteVerts u).verts =>
      Gdel.connectedComponentMk x = K)).image Subtype.val
  let Ofin : Finset Gdel.ConnectedComponent := Gdel.oddComponents.toFinset
  have hproj_inj : Set.InjOn proj (Ofin : Set Gdel.ConnectedComponent) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have hK₁odd : Odd K₁.supp.ncard := by simpa [Ofin, SimpleGraph.oddComponents] using hK₁
    have hne : K₁.supp.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.ncard_empty] at hK₁odd
      exact Nat.not_odd_zero hK₁odd
    obtain ⟨x, hx⟩ := hne
    have hx1 : x.val ∈ proj K₁ := by
      simp only [proj, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, rfl⟩
    rw [heq] at hx1
    simp only [proj, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    obtain ⟨y, hy, hval⟩ := hx1
    have hxy : y = x := Subtype.ext hval
    rw [hxy] at hy
    have hx' : Gdel.connectedComponentMk x = K₁ := hx
    exact hx'.symm.trans hy
  let C : Finset (Finset V) := Ofin.image proj
  have hCcard : C.card = Gdel.oddComponents.ncard := by
    rw [Finset.card_image_of_injOn hproj_inj, Set.ncard_eq_toFinset_card']
  have hSlt : S.card < C.card := by
    rw [hCcard]
    simpa [S, SimpleGraph.IsTutteViolator, Set.ncard_eq_toFinset_card'] using hu
  -- Parity: `C.card` and `S.card` have the same parity since `card V` is even
  have hpar : Odd C.card ↔ Odd S.card := by
    rw [hCcard, SimpleGraph.odd_ncard_oddComponents]
    have hcard_del : Nat.card ((⊤ : H.Subgraph).deleteVerts u).verts + S.card = Fintype.card V := by
      have hset : ((⊤ : H.Subgraph).deleteVerts u).verts = ((Sᶜ : Finset V) : Set V) := by
        ext x
        simp [S]
      rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, Finset.card_compl]
      exact Nat.sub_add_cancel (Finset.card_le_univ S)
    obtain ⟨m, hm⟩ := heven
    constructor <;> intro ho <;> obtain ⟨r, hr⟩ := ho
    · have : Odd (Fintype.card V - Nat.card ((⊤ : H.Subgraph).deleteVerts u).verts) := by
        refine ⟨m - r - 1, ?_⟩; omega
      have hsub : S.card = Fintype.card V - Nat.card ((⊤ : H.Subgraph).deleteVerts u).verts := by omega
      rwa [hsub]
    · have hsub : Nat.card ((⊤ : H.Subgraph).deleteVerts u).verts = Fintype.card V - S.card := by omega
      rw [hsub]
      refine ⟨m - r - 1, ?_⟩; omega
  have hS2 : S.card + 2 ≤ C.card := by
    by_contra hlt
    have heq : C.card = S.card + 1 := by omega
    rw [heq] at hpar
    rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : Odd (S.card + 1) := ⟨k, by omega⟩
      have h2 : Odd S.card := hpar.mp h1
      obtain ⟨j, hj⟩ := h2; omega
    · have h1 : Odd S.card := ⟨k, hk⟩
      have h2 : Odd (S.card + 1) := hpar.mpr h1
      obtain ⟨j, hj⟩ := h2; omega
  have hproj_card : ∀ K : Gdel.ConnectedComponent, (proj K).card = K.supp.ncard := by
    intro K
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hCodd : ∀ c ∈ C, Odd c.card := by
    intro c hc
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hc
    rw [hproj_card]
    simpa [Ofin, SimpleGraph.oddComponents] using hK
  have hCdisjS : ∀ c ∈ C, Disjoint c S := by
    intro c hc
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.disjoint_left]
    intro v hv hvS
    simp only [proj, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨x, _, rfl⟩ := hv
    have hx : x.val ∉ u := by simpa [Subgraph.deleteVerts_verts] using x.property
    exact hx (by simpa [S] using hvS)
  have hCpair : (C : Set (Finset V)).PairwiseDisjoint id := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨K₂, hK₂, rfl⟩ := Finset.mem_image.mp hc₂
    have hKne : K₁ ≠ K₂ := fun h => hne (congrArg proj h)
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [proj, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    obtain ⟨x₁, hx₁, rfl⟩ := hv₁
    obtain ⟨x₂, hx₂, hval⟩ := hv₂
    have hx : x₂ = x₁ := Subtype.ext hval
    rw [hx] at hx₂
    exact hKne (hx₁.symm.trans hx₂)
  have hsum : (∑ c ∈ C, c.card) + S.card ≤ Fintype.card V := by
    have hbi : (C.biUnion id).card = ∑ c ∈ C, c.card := Finset.card_biUnion hCpair
    have hdisj : Disjoint (C.biUnion id) S := by
      rw [Finset.disjoint_biUnion_left]
      exact hCdisjS
    have hunion : (C.biUnion id ∪ S).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hbi] at hunion
    exact hunion
  have hcompl_adj : ∀ c ∈ C, ∀ v ∈ c, ∀ w : V, w ∉ S → w ∉ c → Hᶜ.Adj v w := by
    intro c hc v hv w hwS hwc
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hc
    have hne : v ≠ w := fun h => hwc (h ▸ hv)
    rw [SimpleGraph.compl_adj]
    refine ⟨hne, fun hvw => ?_⟩
    simp only [proj, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hw_del : w ∈ ((⊤ : H.Subgraph).deleteVerts u).verts := by
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and]
      intro hwu
      exact hwS (by simpa [S] using hwu)
    let y : ((⊤ : H.Subgraph).deleteVerts u).verts := ⟨w, hw_del⟩
    have hadj : Gdel.Adj x y := by
      change ((⊤ : H.Subgraph).deleteVerts u).Adj x.val y.val
      simp only [Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top, Set.mem_univ,
        true_and]
      exact ⟨by simpa using x.property, by simpa using hw_del, hvw⟩
    have hyK : Gdel.connectedComponentMk y = K := by
      rw [← hx]
      exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
    apply hwc
    simp only [proj, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, hyK, rfl⟩
  exact ⟨S, C, hS2, hCodd, hCdisjS, hCpair, hsum, hcompl_adj⟩

end LouYuK4
