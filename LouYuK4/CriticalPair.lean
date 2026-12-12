import LouYuK4.Codegree
import LouYuK4.Tutte

/-!
# Pairs whose deletion destroys a perfect matching

Let `H₀` be a graph with a perfect matching on `D + 3` vertices whose complement `F` has maximum
degree at most `D`. If `H₀ - uv` has no perfect matching, then either `u` and `v` have at least two
common neighbours in `F`, or the pair is exceptional (see `Exceptional`). This is the only place
where Tutte's theorem is used.
-/

open SimpleGraph Finset

namespace LouYuK4

section Small

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- If `H₀` has a perfect matching and `C` is a family of at least `|S| + 2` disjoint odd sets,
then at least two members of `C` have an edge of `H₀` leaving them and avoiding `S`. -/
lemma exists_two_crossing {H₀ : SimpleGraph W} (hPM : HasPM H₀)
    {S : Finset W} {C : Finset (Finset W)} (hcard : S.card + 2 ≤ C.card)
    (hodd : ∀ c ∈ C, Odd c.card) (hpair : (C : Set (Finset W)).PairwiseDisjoint id) :
    ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧
      (∃ x ∈ c₁, ∃ y, y ∉ c₁ ∧ y ∉ S ∧ H₀.Adj x y) ∧
      (∃ x ∈ c₂, ∃ y, y ∉ c₂ ∧ y ∉ S ∧ H₀.Adj x y) := by
  classical
  obtain ⟨P, hP, hspan⟩ := hPM
  -- Every odd set has a vertex matched outside the set.
  have hout : ∀ c ∈ C, ∃ x ∈ c, ∃ y, y ∉ c ∧ P.Adj x y := by
    intro c hc
    by_contra hno
    push Not at hno
    have hclosed : ∀ x ∈ c, ∀ y, P.Adj x y → y ∈ c := fun x hx y hxy => by
      by_contra hy
      exact hno x hx y hy hxy
    have heven : Even c.card := by
      let Q : H₀.Subgraph := P.induce (c : Set W)
      have hQ : Q.IsMatching := by
        intro x hx
        have hxc : x ∈ c := by simpa [Q] using hx
        obtain ⟨y, hy, huniq⟩ := hP (hspan x)
        refine ⟨y, ?_, ?_⟩
        · simpa [Q, hxc, hclosed x hxc y hy] using hy
        · intro z hz
          have hz' : P.Adj x z := by simpa [Q, hxc] using (show Q.Adj x z from hz).2.2
          exact huniq z hz'
      have hverts : Q.verts = (c : Set W) := rfl
      have := isMatching_verts_ncard hQ
      rw [hverts, Set.ncard_coe_finset] at this
      exact ⟨Q.edgeSet.ncard, by omega⟩
    exact (Nat.not_even_iff_odd.mpr (hodd c hc)) heven
  have : Nonempty W := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    obtain ⟨x, -⟩ := hout c hc
    exact ⟨x⟩
  choose! x hx y hy hxy using hout
  -- The sets matched into `S` are at most `|S|` many.
  let bad := C.filter fun c => y c ∈ S
  have hbad : bad.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn y (fun c hc => (Finset.mem_filter.mp hc).2) ?_
    intro c hc d hd hcd
    have hcC := (Finset.mem_filter.mp hc).1
    have hdC := (Finset.mem_filter.mp hd).1
    by_contra hne
    have hxeq : x c = x d :=
      hP.eq_of_adj_right (hxy c hcC) (by rw [hcd]; exact hxy d hdC)
    exact Finset.disjoint_left.mp (hpair hcC hdC hne) (hx c hcC) (hxeq ▸ hx d hdC)
  have hgood : 1 < (C.filter fun c => ¬ y c ∈ S).card := by
    have := Finset.card_filter_add_card_filter_not (s := C) (fun c => y c ∈ S)
    simp only [bad] at hbad
    omega
  obtain ⟨c₁, h₁, c₂, h₂, hne⟩ := Finset.one_lt_card.mp hgood
  rw [Finset.mem_filter] at h₁ h₂
  exact ⟨c₁, h₁.1, c₂, h₂.1, hne,
    ⟨x c₁, hx _ h₁.1, y c₁, hy _ h₁.1, h₁.2, (hxy _ h₁.1).adj_sub⟩,
    ⟨x c₂, hx _ h₂.1, y c₂, hy _ h₂.1, h₂.2, (hxy _ h₂.1).adj_sub⟩⟩

/-- The possible shapes of a critical pair. -/
def CriticalShape (F : SimpleGraph W) (D : ℕ) (u v : W) : Prop :=
  (∃ Q : Finset W, (∀ q ∈ Q, F.Adj u q ∧ F.Adj v q) ∧
    (3 ≤ Q.card ∨ 2 ≤ Q.card ∧ ∃ a b c, F.Adj a b ∧ F.Adj a c ∧ F.Adj b c)) ∨
  (∃ (a₁ a₂ : W) (B : Finset W), a₁ ≠ a₂ ∧ B.card = D ∧ v ∈ B ∧
    (∀ b ∈ B, F.Adj a₁ b ∧ F.Adj a₂ b) ∧ ∀ b ∈ B, b ≠ v → F.Adj u b)

lemma criticalShape_aux {F : SimpleGraph W} [DecidableRel F.Adj] {D : ℕ} (hD : D ≤ 5)
    (hDodd : Odd D) (hW : Fintype.card W = D + 3) (hdeg : ∀ w, F.degree w ≤ D)
    {u v : W} {S : Finset W} {C : Finset (Finset W)} (hcard : S.card + 2 ≤ C.card)
    (hodd : ∀ c ∈ C, Odd c.card) (hdisjS : ∀ c ∈ C, Disjoint c S)
    (hpair : (C : Set (Finset W)).PairwiseDisjoint id)
    (hadj : ∀ c ∈ C, ∀ x ∈ c, ∀ w, w ∉ S → w ∉ c →
      F.Adj x w ∨ (x = u ∧ w = v) ∨ (x = v ∧ w = u))
    {c₁ c₂ : Finset W} (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) (hu : u ∈ c₁) (hv : v ∈ c₂) :
    CriticalShape F D u v ∨ CriticalShape F D v u := by
  classical
  have hdisj : ∀ {c d}, c ∈ C → d ∈ C → c ≠ d → ∀ {x}, x ∈ c → x ∉ d := fun hc hd hcd _ hx =>
    Finset.disjoint_left.mp (hpair hc hd hcd) hx
  have hnS : ∀ {c}, c ∈ C → ∀ {x}, x ∈ c → x ∉ S := fun hc _ hx =>
    Finset.disjoint_left.mp (hdisjS _ hc) hx
  have huv : u ≠ v := fun h => hdisj h₁ h₂ hne hu (h ▸ hv)
  -- A vertex of `c` other than `u`, `v` is adjacent in `F` to everything outside `S ∪ c`.
  have hsize : ∀ c ∈ C, (∃ x ∈ c, x ≠ u ∧ x ≠ v) → 3 ≤ S.card + c.card := by
    rintro c hc ⟨x, hx, hxu, hxv⟩
    have hsub : (S ∪ c)ᶜ ⊆ F.neighborFinset x := by
      intro w hw
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hadj c hc x hx w hw.1 hw.2 with h | h | h
      · exact h
      · exact absurd h.1 hxu
      · exact absurd h.1 hxv
    have := Finset.card_le_card hsub
    rw [Finset.card_compl, SimpleGraph.card_neighborFinset_eq_degree, hW] at this
    have := Finset.card_union_le S c
    have := hdeg x
    omega
  -- The same for `u` and `v`, which may miss one vertex.
  have hsize' : ∀ c ∈ C, ∀ x ∈ c, ∀ y, (∀ w, w ∉ S → w ∉ c → w ≠ y → F.Adj x w) →
      2 ≤ S.card + c.card := by
    intro c hc x hx y hxw
    have hsub : ((S ∪ c)ᶜ).erase y ⊆ F.neighborFinset x := by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_compl, Finset.mem_union, not_or] at hw
      rw [SimpleGraph.mem_neighborFinset]
      exact hxw w hw.2.1 hw.2.2 hw.1
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    have h3 := Finset.pred_card_le_card_erase (s := (S ∪ c)ᶜ) (a := y)
    rw [Finset.card_compl, hW] at h3
    have := Finset.card_union_le S c
    have := hdeg x
    omega
  have hadju : ∀ w, w ∉ S → w ∉ c₁ → w ≠ v → F.Adj u w := fun w h1 h2 h3 => by
    rcases hadj c₁ h₁ u hu w h1 h2 with h | h | h
    · exact h
    · exact absurd h.2 h3
    · exact absurd h.1 huv
  have hadjv : ∀ w, w ∉ S → w ∉ c₂ → w ≠ u → F.Adj v w := fun w h1 h2 h3 => by
    rcases hadj c₂ h₂ v hv w h1 h2 with h | h | h
    · exact h
    · exact absurd h.1 huv.symm
    · exact absurd h.2 h3
  have hadj' : ∀ c ∈ C, ∀ x ∈ c, x ≠ u → x ≠ v → ∀ w, w ∉ S → w ∉ c → F.Adj x w :=
    fun c hc x hx hxu hxv w h1 h2 => by
      rcases hadj c hc x hx w h1 h2 with h | h | h
      · exact h
      · exact absurd h.1 hxu
      · exact absurd h.1 hxv
  -- `R` consists of common neighbours of `u` and `v`.
  let R : Finset W := (S ∪ (c₁ ∪ c₂))ᶜ
  have hRmem : ∀ {r}, r ∈ R ↔ r ∉ S ∧ r ∉ c₁ ∧ r ∉ c₂ := by simp [R]
  have hR : ∀ r ∈ R, F.Adj u r ∧ F.Adj v r := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hRmem.mp hr
    exact ⟨hadju r h1 h2 (fun h => h3 (h ▸ hv)), hadjv r h1 h3 (fun h => h2 (h ▸ hu))⟩
  have hRcard : R.card + S.card + c₁.card + c₂.card = D + 3 := by
    have e1 := Finset.card_add_card_compl (S ∪ (c₁ ∪ c₂))
    have e2 : (S ∪ (c₁ ∪ c₂)).card = S.card + (c₁.card + c₂.card) := by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint
        (show Disjoint c₁ c₂ from hpair h₁ h₂ hne)]
      exact Finset.disjoint_union_right.mpr ⟨(hdisjS _ h₁).symm, (hdisjS _ h₂).symm⟩
    simp only [R]
    omega
  have hne_uv : ∀ {c}, c ∈ C → c ≠ c₁ → c ≠ c₂ → ∀ {x}, x ∈ c → x ≠ u ∧ x ≠ v :=
    fun hc h1 h2 _ hx =>
      ⟨fun h => hdisj hc h₁ h1 hx (h ▸ hu), fun h => hdisj hc h₂ h2 hx (h ▸ hv)⟩
  have hsubR : ∀ {c}, c ∈ C → c ≠ c₁ → c ≠ c₂ → c ⊆ R := fun hc h1 h2 _ hx =>
    hRmem.mpr ⟨hnS hc hx, hdisj hc h₁ h1 hx, hdisj hc h₂ h2 hx⟩
  have hrest : S.card ≤ ((C.erase c₁).erase c₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, h₂⟩), Finset.card_erase_of_mem h₁]
    omega
  have hrestmem : ∀ {c}, c ∈ (C.erase c₁).erase c₂ → c ∈ C ∧ c ≠ c₁ ∧ c ≠ c₂ := fun h => by
    simp only [Finset.mem_erase] at h; exact ⟨h.2.2, h.2.1, h.1⟩
  obtain ⟨k₁, hk₁⟩ := hodd c₁ h₁
  obtain ⟨k₂, hk₂⟩ := hodd c₂ h₂
  obtain ⟨d, hd⟩ := hDodd
  rcases Nat.lt_or_ge S.card 2 with hs | hs
  · rcases Nat.lt_or_ge S.card 1 with hs0 | hs1
    · -- `|S| = 0`
      have h1 := hsize' c₁ h₁ u hu v hadju
      have h2 := hsize' c₂ h₂ v hv u hadjv
      have hpick : ∀ {c : Finset W} {z : W}, z ∈ c → 2 ≤ c.card → ∃ x ∈ c, x ≠ z :=
        fun hz hc => Finset.exists_mem_ne (by omega) _
      obtain ⟨x, hx, hxu⟩ := hpick hu (by omega)
      have hxv : x ≠ v := fun h => hdisj h₁ h₂ hne hx (h ▸ hv)
      by_cases hR0 : R.card = 0
      · -- `F` contains `K_{3,D}` minus the edge `uv`
        have main : ∀ {c d : Finset W} {p q : W}, c ∈ C → d ∈ C → c ≠ d → c.card = 3 →
            d.card = D → p ∈ c → q ∈ d → (∀ z ∈ c, z ≠ p → z ≠ u ∧ z ≠ v) →
            (∀ w, w ∉ S → w ∉ c → w ≠ q → F.Adj p w) → CriticalShape F D p q := by
          intro c d p q hc hd' hcd hc3 hdD hp hq hz hpw
          obtain ⟨a₁, a₂, ha, hA⟩ := Finset.card_eq_two.mp
            (show (c.erase p).card = 2 by rw [Finset.card_erase_of_mem hp, hc3])
          have m₁ := Finset.mem_erase.mp (show a₁ ∈ c.erase p by rw [hA]; simp)
          have m₂ := Finset.mem_erase.mp (show a₂ ∈ c.erase p by rw [hA]; simp)
          refine Or.inr ⟨a₁, a₂, d, ha, hdD, hq, fun b hb => ?_, fun b hb hbq => ?_⟩
          · have b1 := hnS hd' hb
            have b2 := hdisj hd' hc hcd.symm hb
            exact ⟨hadj' c hc a₁ m₁.2 (hz _ m₁.2 m₁.1).1 (hz _ m₁.2 m₁.1).2 b b1 b2,
              hadj' c hc a₂ m₂.2 (hz _ m₂.2 m₂.1).1 (hz _ m₂.2 m₂.1).2 b b1 b2⟩
          · exact hpw b (hnS hd' hb) (hdisj hd' hc hcd.symm hb) hbq
        rcases (show c₁.card = 3 ∧ c₂.card = D ∨ c₂.card = 3 ∧ c₁.card = D by omega) with h | h
        · exact Or.inl (main h₁ h₂ hne h.1 h.2 hu hv
            (fun z hz hzu => ⟨hzu, fun e => hdisj h₁ h₂ hne hz (e ▸ hv)⟩) hadju)
        · exact Or.inr (main h₂ h₁ hne.symm h.1 h.2 hv hu
            (fun z hz hzv => ⟨fun e => hdisj h₂ h₁ hne.symm hz (e ▸ hu), hzv⟩) hadjv)
      · obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hR0)
        obtain ⟨r1, r2, r3⟩ := hRmem.mp hr
        exact Or.inl (Or.inl ⟨R, hR, Or.inr ⟨by omega, x, v, r,
          hadj' c₁ h₁ x hx hxu hxv v (hnS h₂ hv) (hdisj h₂ h₁ hne.symm hv),
          hadj' c₁ h₁ x hx hxu hxv r r1 r2, (hR r hr).2⟩⟩)
    · -- `|S| = 1`
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((C.erase c₁).erase c₂).card by omega)
      obtain ⟨hcC, hc1, hc2⟩ := hrestmem hc
      obtain ⟨k, hk⟩ := hodd c hcC
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.card by omega)
      have := hsize c hcC ⟨x, hx, hne_uv hcC hc1 hc2 hx⟩
      have := Finset.card_le_card (hsubR hcC hc1 hc2)
      exact Or.inl (Or.inl ⟨R, hR, Or.inl (by omega)⟩)
  · -- `|S| ≥ 2`: two further parts give two adjacent common neighbours
    obtain ⟨c, hc, d', hd', hcd⟩ := Finset.one_lt_card.mp
      (show 1 < ((C.erase c₁).erase c₂).card by omega)
    obtain ⟨hcC, hc1, hc2⟩ := hrestmem hc
    obtain ⟨hdC, hd1, hd2⟩ := hrestmem hd'
    obtain ⟨k, hk⟩ := hodd c hcC
    obtain ⟨l, hl⟩ := hodd d' hdC
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.card by omega)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < d'.card by omega)
    have hxR := hsubR hcC hc1 hc2 hx
    have hyR := hsubR hdC hd1 hd2 hy
    have hxy : x ≠ y := fun h => hdisj hcC hdC hcd hx (h ▸ hy)
    have h2 : 2 ≤ R.card := by
      have := Finset.card_le_card (show ({x, y} : Finset W) ⊆ R by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      rwa [Finset.card_pair hxy] at this
    have hxuv := hne_uv hcC hc1 hc2 hx
    exact Or.inl (Or.inl ⟨R, hR, Or.inr ⟨h2, u, x, y, (hR x hxR).1, (hR y hyR).1,
      hadj' c hcC x hx hxuv.1 hxuv.2 y (hnS hdC hy) (hdisj hdC hcC hcd.symm hy)⟩⟩)

/-- **Critical pairs.** If `H₀` has a perfect matching but `H₀ - uv` does not, then `{u, v}` has one
of the shapes above in `F = H₀ᶜ`. -/
theorem criticalShape_of_not_hasPM {H₀ H F : SimpleGraph W} [DecidableRel F.Adj] {D : ℕ}
    (hD : D ≤ 5) (hDodd : Odd D) (hW : Fintype.card W = D + 3) (hdeg : ∀ w, F.degree w ≤ D)
    {u v : W} (hPM : HasPM H₀) (hno : ¬ HasPM H)
    (hF : ∀ x y, F.Adj x y → ¬ H₀.Adj x y)
    (hH : ∀ x y, Hᶜ.Adj x y → F.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    CriticalShape F D u v ∨ CriticalShape F D v u := by
  classical
  obtain ⟨S, C, hcard, hodd, hdisjS, hpair, -, hadj⟩ := exists_tutte_odd_partition
    (by rw [hW]; obtain ⟨d, rfl⟩ := hDodd; exact ⟨d + 2, by omega⟩) hno
  have hadj' := fun c hc x hx w h1 h2 => hH x w (hadj c hc x hx w h1 h2)
  obtain ⟨c₁, h₁, c₂, h₂, hne, ⟨x₁, hx₁, y₁, hy₁, hS₁, ha₁⟩, ⟨x₂, hx₂, y₂, hy₂, hS₂, ha₂⟩⟩ :=
    exists_two_crossing hPM hcard hodd hpair
  have e₁ := (hadj' c₁ h₁ x₁ hx₁ y₁ hS₁ hy₁).resolve_left (fun h => hF _ _ h ha₁)
  have e₂ := (hadj' c₂ h₂ x₂ hx₂ y₂ hS₂ hy₂).resolve_left (fun h => hF _ _ h ha₂)
  have hdis := Finset.disjoint_left.mp (hpair h₁ h₂ hne)
  rcases e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e₂ with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact absurd (h ▸ hx₂) (hdis hx₁)
  · exact criticalShape_aux hD hDodd hW hdeg hcard hodd hdisjS hpair hadj' h₁ h₂ hne hx₁ (h ▸ hx₂)
  · exact criticalShape_aux hD hDodd hW hdeg hcard hodd hdisjS hpair hadj' h₂ h₁ hne.symm
      (h ▸ hx₂) hx₁
  · exact absurd (h ▸ hx₂) (hdis hx₁)

end Small

end LouYuK4
