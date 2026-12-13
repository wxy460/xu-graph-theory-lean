import XuGraph.Chapter03.DMPSides

namespace Xu.DMP
open Set
variable {W V : Set ℕ} {x y z : ℕ} {l h p r : Route} {e : Edge} {g B C D : Set Edge}
  {S : Surface g} {f : S.I → Prop} {P : Prop}

theorem Cluster.hits_ear (k : Coherent W B) (t : Ear W B x p y)
    (m : Cluster (W ∪ nodes (arc x p y)) (B \ links (arc x p y)) D) :
    ∃ v ∈ p, touches D v := by
  by_contra! u
  obtain ⟨i,a⟩ := m.exists_edge
  obtain ⟨f,b,_⟩ := links_start x y p
  refine (m.sub (k.propagate (· ∈ D) ?_ (m.sub a).1 a (t.way b))).2 b
  rintro e z ⟨_,j,v,h,s,q⟩ o
  have g : v ∉ nodes (arc x p y) := by
    intro w
    rcases in_arc.mp w with rfl|w|rfl
    · exact h t.start
    · exact u _ w ⟨e,o,s⟩
    exact h t.stop
  exact m.grow o ⟨j,fun j1 => g (chain_in j1 q)⟩ ⟨v,fun l => l.elim h g,s,q⟩

theorem no_three_round (o : ∀ e ∈ g, e.1 ≤ e.2)
    (d : S.Dye f (rim (round x l y h))) (a : Ring g (round x l y h))
    (v : nodes (round x l y h) ⊆ W) (u : B ⊆ g) (q : C ⊆ g) (i : Coherent W B) (j : Coherent W C)
    (sb : Disjoint (rim (round x l y h)) B) (sc : Disjoint (rim (round x l y h)) C)
    (s : Disjoint B C) (m : separated W B C)
    (b : S.Tone f B False) (c : S.Tone f C False) (kz : z ∈ l)
    (hx : touches B x) (hy : touches B y) (hz : touches B z)
    (dx : touches C x) (dy : touches C y) (dz : touches C z) : False := by
  obtain ⟨p,t⟩ := i.ear (fun _ k => o _ (u k)) ⟨v (by simp),hx⟩ ⟨v (by simp),hy⟩
    (round.ab a.simple)
  have w := t.three u a v sb
  obtain ⟨k,g1⟩ := w.paint d (b.mono t.way)
  obtain ⟨e,n,lz⟩ := hz
  have e0 : e ∈ B \ links (arc x p y) :=
    ⟨n,fun f1 => w.off_back kz (by
      have t1 := chain_in f1 lz
      simp only [in_arc] at t1
      simp only [mem_nodes,in_round];tauto)⟩
  let V := W ∪ nodes (arc x p y)
  obtain ⟨D,hD,rD⟩ := cluster_of e0 V
  obtain ⟨r,u1,u2⟩ := hD.hits_ear i t
  have sub : D ⊆ B := hD.sub.trans diff_subset
  have sub2 : Disjoint (links (arc x p y)) D :=
    Set.disjoint_right.mpr fun _ a => (hD.sub a).2
  have v1 : nodes (round x l y h) ∪ nodes (arc x p y) ⊆ V :=
    union_subset_union v (Subset.refl _)
  have v2 : nodes (round x l y p.reverse) ⊆ V :=
    subset_union_left.trans (w.fork.total.symm ▸ v1 :
      nodes (round x l y p.reverse) ∪ nodes (round x p y h) ⊆ V)
  have j' := m.extend t j
  obtain ⟨P,a1⟩ := g1.uniform hD.exists_edge (sub.trans u) hD.inside v1 (sb.mono_right sub) sub2
  obtain ⟨Q,b1⟩ := g1.uniform (by obtain ⟨e,k,_⟩ := dz;exact ⟨e,k⟩) q j' v1 sc (s.mono_left t.way)
  have r1 := g1.front_tip kz (sub.trans u) (b.mono sub) a1 ⟨e,rD,lz⟩
  have r2 := g1.front_tip kz q c b1 dz
  have m1 : separated V D C := fun _ a _ b _ w z => .inl (m (sub a) b w z)
  have nb : Disjoint (rim (round x l y p.reverse)) D := by
    rw [rim_round,links_rev];rw [rim_round] at sb
    exact Set.disjoint_union_left.mpr ⟨sb.mono subset_union_left sub,sub2⟩
  have nc : Disjoint (rim (round x l y p.reverse)) C := by
    rw [rim_round,links_rev];rw [rim_round] at sc
    exact Set.disjoint_union_left.mpr ⟨sc.mono_left subset_union_left,s.mono_left t.way⟩
  exact no_crossing o g1.front.flip w.front v2 (sub.trans u) q hD.inside j'
    nb nc (s.mono_left sub) m1 (by simpa [r1] using a1.flip) (by simpa [r2] using b1.flip)
    (by simp [kz]) (by simp [u1]) (by simp) (by simp) ⟨e,rD,lz⟩ u2 dx dy
    (cross.swap.mp (round.alternate w.front.simple kz (List.mem_reverse.mpr u1)))

theorem Surface.compatible (o : ∀ e ∈ g, e.1 ≤ e.2) (d : S.Dye f (rim r)) (a : Ring g r)
    (v : nodes r ⊆ W) (u : B ⊆ g) (q : C ⊆ g) (i : Coherent W B) (j : Coherent W C)
    (sb : Disjoint (rim r) B) (sc : Disjoint (rim r) C)
    (s : Disjoint B C) (m : separated W B C)
    (b : S.Tone f B P) (c : S.Tone f C P)
    (t : tips W B ⊆ nodes r) (k : tips W C ⊆ nodes r) :
    Compatible r (tips W B) (tips W C) := by
  obtain ⟨f,d,b,c⟩ : ∃ f, S.Dye f (rim r) ∧ S.Tone f B False ∧ S.Tone f C False := by
    by_cases p : P
    · exact ⟨_,d.flip,by simpa [p] using b.flip,by simpa [p] using c.flip⟩
    exact ⟨_,d,by simpa [p] using b,by simpa [p] using c⟩
  refine ⟨fun _ _ _ _ a1 a2 a3 a4 => no_crossing o d a v u q i j sb sc s m b c
    (t a1) (t a2) (k a3) (k a4) a1.2 a2.2 a3.2 a4.2,?_⟩
  intro x y z hx hy hz dx dy dz xy xz yz
  obtain ⟨l,h,n⟩ := round_exists (t hx) (t hy) xy
  have eq : nodes (round x l y h) = nodes r := Set.ext fun _ => n.symm.mem_iff
  have kz : z ∈ l ∨ z ∈ h := by
    have p := in_round.mp (n.mem_iff.mp (t hz))
    grind
  rw [rim_rot n] at sb sc d
  rw [← eq] at v
  rcases kz with g1|g1
  · exact no_three_round o d (a.rotate n) v u q i j sb sc s m b c g1
      hx.2 hy.2 hz.2 dx.2 dy.2 dz.2
  have z1 := round.rotate (a := x) (l := l) (b := y) (h := h)
  have e1 : nodes (round y h x l) = nodes (round x l y h) := Set.ext fun _ => z1.symm.mem_iff
  rw [rim_rot z1] at sb sc d
  exact no_three_round o d (a.rotate (n.trans z1)) (e1.symm ▸ v) u q i j sb sc s m b c g1
    hy.2 hx.2 hz.2 dy.2 dx.2 dz.2

end Xu.DMP
