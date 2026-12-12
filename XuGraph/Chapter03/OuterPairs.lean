import XuGraph.Chapter03.OuterPancyclic

namespace Xu.UGraph
open Set
variable {V E F W D : Type*} {G : UGraph V E} {H : UGraph V F} {L : UGraph W D}

theorem Complements.symm (h : G.Complements H) : H.Complements G := by
  refine ⟨h.2.1,h.1,fun x y => ⟨fun a => ⟨distinct_adj h.1 a,fun b => ((h.2.2 _ _).mp b).2 a⟩,?_⟩⟩
  exact fun ⟨m,n⟩ => by_contra fun i => n ((h.2.2 x y).mpr ⟨m,i⟩)

theorem point_beyond [Fintype V] (n : 5 ≤ Fintype.card V) (x y a b : V) :
    ∃ z ∈ aside x a b, z ≠ y := by
  have c : ({x,a,b,y} : Set V).ncard ≤ 4 := by
    have p := ncard_insert_le x {a,b,y}
    have q := ncard_insert_le a {b,y}
    have r := ncard_insert_le b {y}
    rw [ncard_singleton] at r
    omega
  obtain ⟨z,_,h⟩ := exists_of_ssubset (ssubset_univ_iff.mpr (show ({x,a,b,y} : Set V) ≠ univ by
    intro k
    rw [k,ncard_univ,Nat.card_eq_fintype_card] at c
    omega))
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
  exact ⟨z,⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem MaximalOuterplanar.beyond (p : G.MaximalOuterplanar) (n : 5 ≤ G.order)
    {x y : V} (d : G.degree x ≤ 2) (i : x ≠ y) (m : ¬G.Adj x y) :
    ∃ w, w ≠ x ∧ w ≠ y ∧ ¬G.Adj x w ∧ G.Adj y w := by
  have h := p.robust (by omega)
  obtain ⟨a,b,r,j,k,f⟩ := h.low_pair (by omega) p.1 d
  have t := p.2.1.no_outer_minor.remaining h p.1 r j k f
  obtain ⟨z,g,q⟩ := point_beyond n x y a b
  obtain ⟨w,l,u,v⟩ := t.neighbor (x := y) ⟨i.symm,by rintro rfl;exact m j,by rintro rfl;exact m k⟩
    g q.symm
  exact ⟨w,l.1,u,fun e => (f w e).elim l.2.1 l.2.2,v⟩

theorem MaximalOuterplanar.anti_path (p : G.MaximalOuterplanar) (n : 5 ≤ G.order) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ¬G.Adj a b ∧ ¬G.Adj b c ∧ ¬G.Adj c d := by
  obtain ⟨b,c,i,m,l,k⟩ := p.2.1.two_nonadjacent p.1 (by omega)
  obtain ⟨a,r,o,f,_⟩ := p.beyond n l i m
  obtain ⟨d,j,u,g,v⟩ := p.beyond n k i.symm (mt G.adj_symm m)
  exact ⟨a,b,c,d,r,o,by rintro rfl;exact f v,i,u.symm,j.symm,mt G.adj_symm f,m,g⟩

theorem degree_on [Fintype W] [Fintype D] [DecidableEq W] (s : G.Simple) (t : L.Simple)
    (φ : W ↪ V) (h : ∀ i j, L.Adj i j → G.Adj (φ i) (φ j)) (u : W) :
    L.degree u ≤ G.degree (φ u) := by
  rw [← neighbor_count s,← neighbor_count t,
    ← ncard_image_of_injective {i | L.Adj u i} φ.injective]
  exact ncard_le_ncard (by rintro _ ⟨x,m,rfl⟩;exact h u x m)

omit [Fintype V] [Fintype E] [DecidableEq V] in
def Cluster.edge {a b : V} (i : H.Adj a b) : H.Cluster :=
  ⟨{a,b},insert_nonempty _ _,(H.robust_pair i).2.1⟩

theorem MaximalOuterplanar.ear_link (p : G.MaximalOuterplanar) (c : G.Complements H)
    (n : 3 ≤ G.order) {x a b : V} (k : G.degree x = 2) (m : a ≠ x) (l : b ≠ x) (i : H.Adj a b) :
    (Cluster.one H x).linked (Cluster.edge i) := by
  refine ⟨disjoint_singleton_left.mpr (show x ∉ ({a,b} : Set V) by simp [m.symm,l.symm]),?_⟩
  by_cases j : G.Adj x a
  · have r : ¬G.Adj x b := fun o =>
      ((c.2.2 _ _).mp i).2 (p.ear_adj n k (distinct_adj c.2.1 i) j o)
    exact ⟨x,rfl,b,by simp [Cluster.edge],(c.2.2 _ _).mpr ⟨l.symm,r⟩⟩
  exact ⟨x,rfl,a,by simp [Cluster.edge],(c.2.2 _ _).mpr ⟨m.symm,j⟩⟩

theorem MaximalOuterplanar.complement_minor (p : G.MaximalOuterplanar) (c : G.Complements H)
    (n : 3 ≤ G.order) {x y : V} (dx : G.degree x = 2) (dy : G.degree y = 2) (r : H.Adj x y)
    [Fintype W] [Fintype D] (t : L.MaximalOuterplanar) (o : 5 ≤ L.order)
    (φ : W ↪ V) (m : ∀ i j, G.Adj (φ i) (φ j) → L.Adj i j)
    (u : ∀ w, φ w ≠ x) (v : ∀ w, φ w ≠ y) : Kfour.MinorOf H := by
  classical
  obtain ⟨a,b,d,f,i,j,k,l,g,q,B,C,D'⟩ := t.anti_path o
  have ab := (c.2.2 (φ a) (φ b)).mpr ⟨φ.injective.ne i,mt (m a b) B⟩
  have bd := (c.2.2 (φ b) (φ d)).mpr ⟨φ.injective.ne l,mt (m b d) C⟩
  have df := (c.2.2 (φ d) (φ f)).mpr ⟨φ.injective.ne q,mt (m d f) D'⟩
  exact Cluster.four (Cluster.linked_one (distinct_adj c.2.1 r) r)
    (p.ear_link c n dx (u a) (u b) ab) (p.ear_link c n dx (u d) (u f) df)
    (p.ear_link c n dy (v a) (v b) ab) (p.ear_link c n dy (v d) (v f) df)
    ⟨by simp [Cluster.edge,φ.injective.eq_iff,j.symm,k.symm,l.symm,g.symm],
      φ b,by simp [Cluster.edge],φ d,by simp [Cluster.edge],bd⟩

end Xu.UGraph
