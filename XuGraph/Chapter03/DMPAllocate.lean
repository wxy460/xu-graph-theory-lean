import XuGraph.Chapter03.DMPReassign

namespace Xu.DMP
open Set
variable {W V A B : Set ℕ} {x y : ℕ} {p l h r s t : Route} {U Z g : Set Edge} {F : Set Route}
  {i : Part W U} {φ : Part W U → Route}

theorem Fork.allocate (w : Fork r s t x y A B (nodes (arc x p y)))
    (d : Ear W i.val x p y) (v : V = W ∪ nodes (arc x p y)) (u : Z = U \ links (arc x p y))
    (f : Fits (insert r F) pins φ) (e : φ i = r) (ns : s ∉ F) (nt : t ∉ F) (ne : s ≠ t)
    (c : Part V Z → Route → Prop)
    (ex : ∀ q, q.val ⊆ i.val → ∃ a, c q a)
    (good : ∀ q a, c q a → (a = s ∨ a = t) ∧ q.val ⊆ i.val ∧ pins q ⊆ nodes a)
    (pair : ∀ q z a, q ≠ z → c q a → c z a → Compatible a (pins q) (pins z)) :
    Feasible (insert s (insert t F)) V Z := by
  have choices (q : Part V Z) : ∃ a, Legacy F i φ r s t x y A B q a ∨ c q a := by
    by_cases g1 : q.val ⊆ i.val
    · obtain ⟨a,t1⟩ := ex q g1
      exact ⟨a,.inr t1⟩
    obtain ⟨a,t1⟩ := w.legacy d v u f e q g1
    exact ⟨a,.inl t1⟩
  choose ψ K using choices
  have fit (q : Part V Z) : ψ q ∈ insert s (insert t F) ∧ pins q ⊆ nodes (ψ q) := by
    rcases K q with k|k
    · exact k.fit w f
    have a := good q _ k
    exact ⟨a.1.imp_right (fun m => .inl m),a.2.2⟩
  obtain ⟨a,b⟩ := part_tips d
  have mix (q z : Part V Z) (r1 : Route)
      (k : Legacy F i φ r s t x y A B q r1) (j : c z r1) :
      Compatible r1 (pins z) (pins q) := by
    obtain ⟨g1,m1,h1⟩ := good z r1 j
    rcases g1 with rfl|rfl
    · exact k.mixed w f e ns ne a b (new_pins v m1) h1
    exact k.symm.mixed w.swap f e nt ne.symm a b (new_pins v m1) h1
  refine ⟨ψ,fun q => (fit q).1,fun q => (fit q).2,?_⟩
  intro q z j k
  have n := K z
  rw [← k] at n
  rcases K q with q1|q1 <;> rcases n with z1|z1
  · exact q1.pair z1 w f ns nt j
  · exact (mix q z _ q1 z1).symm
  · exact mix z q _ z1 q1
  exact pair q z _ j q1 z1

theorem Surface.allocate (S : Surface g) (o : ∀ e ∈ g, e.1 ≤ e.2)
    (a : Ring g r) (u : U ⊆ g) (b : Disjoint (rim r) U) (n : nodes r ⊆ W)
    (f : Fits (insert r F) pins φ) (e : φ i = r) (d : Ear W i.val x p y)
    (rot : r ~r round x l y h)
    (ns : round x l y p.reverse ∉ F) (nt : round x p y h ∉ F)
    (ne : round x l y p.reverse ≠ round x p y h) :
    Feasible (insert (round x l y p.reverse) (insert (round x p y h) F))
      (W ∪ nodes (arc x p y)) (U \ links (arc x p y)) := by
  let V := W ∪ nodes (arc x p y)
  let Z := U \ links (arc x p y)
  let s := round x l y p.reverse
  let t := round x p y h
  have u1 := i.property.sub.trans u
  obtain ⟨α,df,B0⟩ := S.avoid a u1 (b.mono_right i.property.sub)
    (i.property.inside.restrict n) i.property.exists_edge
  have v : nodes (round x l y h) = nodes r := Set.ext fun _ => rot.symm.mem_iff
  have a1 := a.rotate rot
  rw [rim_rot rot] at df b
  have paths := d.three u1 a1 (v.symm ▸ n) (b.mono_right i.property.sub)
  have w := paths.fork.rotate a1.simple rot.symm
  obtain ⟨k,col⟩ := paths.paint df (B0.mono d.way)
  let β := fun j => ¬ (α j ↔ k j)
  let c (q : Part V Z) (a : Route) := q.val ⊆ i.val ∧ pins q ⊆ nodes a ∧
    ((a = s ∧ S.Tone k q.val True) ∨ (a = t ∧ S.Tone β q.val False))
  have vv : nodes (round x l y h) ∪ nodes (arc x p y) ⊆ V :=
    union_subset_union (v.symm ▸ n) (Subset.refl _)
  have vv' : nodes s ∪ nodes t ⊆ V := paths.fork.total.symm ▸ vv
  have zz : Z ⊆ g := diff_subset.trans u
  have z1 : Disjoint (links (arc x p y)) Z := Set.disjoint_right.mpr fun _ t => t.2
  have z2 : Disjoint (rim (round x l y h)) Z := b.mono_right diff_subset
  have zs : Disjoint (rim s) Z := by
    rw [rim_round] at z2
    rw [show s = round x l y p.reverse from rfl,rim_round,links_rev]
    exact Set.disjoint_union_left.mpr ⟨z2.mono_left subset_union_left,z1⟩
  have zt : Disjoint (rim t) Z := by
    rw [rim_round] at z2
    rw [show t = round x p y h from rfl,rim_round]
    exact Set.disjoint_union_left.mpr ⟨z1,z2.mono_left subset_union_right⟩
  refine w.allocate d rfl rfl f e ns nt ne c ?_ ?_ ?_
  · intro q m
    obtain ⟨P,j⟩ := col.uniform q.property.exists_edge (q.property.sub.trans zz)
      q.property.inside vv (z2.mono_right q.property.sub) (z1.mono_right q.property.sub)
    have z := B0.mono m
    have eq : pins i ⊆ nodes (round x l y h) := by rw [v,← e];exact f.sits _
    have g1 := col.side (m.trans u1) z j
      ((new_pins (V := V) (p := p) (x := x) (y := y) rfl m).trans
        (union_subset_union eq (Subset.refl _))) (fun _ l => l.2)
    by_cases j1 : P
    · exact ⟨s,m,g1.1 j1,.inl ⟨rfl,by simpa [j1] using j⟩⟩
    exact ⟨t,m,g1.2 j1,.inr ⟨rfl,by simpa [β,j1] using z.combine j⟩⟩
  · exact fun _ _ h => ⟨h.2.2.imp And.left And.left,h.1,h.2.1⟩
  rintro q z a m ⟨_,i1,⟨rfl,i2⟩|⟨rfl,i2⟩⟩ ⟨_,j1,⟨e1,j2⟩|⟨e1,j2⟩⟩
  · exact parts o col.front paths.front (subset_union_left.trans vv') zz zs m i2 j2 i1 j1
  · exact (ne e1).elim
  · exact (ne e1.symm).elim
  exact parts o col.back paths.back (subset_union_right.trans vv') zz zt m i2 j2 i1 j1

end Xu.DMP
