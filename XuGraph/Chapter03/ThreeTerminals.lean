import XuGraph.Chapter03.ForbiddenClusters

namespace Xu.UGraph
open Set
open Cluster
variable {V E : Type*} {G : UGraph V E} {S T A B : Set V} {x y z a b c : V}

def Connector.cluster (d : G.Connector S a b A) : G.Cluster :=
  ⟨insert a A,⟨a,mem_insert _ _⟩,d.left⟩

theorem Connector.linked (d : G.Connector S a b A) (e : G.Connector S b c B)
    (i : a ∉ S) (j : b ∉ S) (n : a ≠ b) (s : Disjoint A B) :
    d.cluster.linked e.cluster := by
  refine ⟨disjoint_left.mpr ?_, d.to_end.mono Subset.rfl (singleton_subset_iff.mpr
    (show b ∈ insert b B from mem_insert _ _))⟩
  intro w p q
  change w ∈ insert a A at p
  change w ∈ insert b B at q
  rcases p with rfl|p <;> rcases q with q|q
  · exact n q
  · exact i (e.1 q)
  · exact j (q ▸ d.1 p)
  exact disjoint_left.mp s p q

theorem Connector.from_point (d : G.Connector S a b A) (n : x ∉ S)
    (p : x ≠ a) (l : G.Adj x a) : (one G x).linked d.cluster := by
  refine ⟨disjoint_singleton_left.mpr ?_,x,rfl,a,mem_insert _ _,l⟩
  exact fun h => (show x = a ∨ x ∈ A from h).elim p (fun k => n (d.1 k))

def Tripod (G : UGraph V E) (S : Set V) (a b c : V) :=
  ∃ U ⊆ S, G.Joined U ∧ G.AdjSets {a} U ∧ G.AdjSets {b} U ∧ G.AdjSets {c} U

theorem Tripod.rotate (h : G.Tripod S a b c) : G.Tripod S b c a :=
  let ⟨U,i,j,k,l,m⟩ := h
  ⟨U,i,j,l,m,k⟩

structure DoubleFan (G : UGraph V E) (x y a b c : V) (S : Set V) : Prop where
  xy : x ≠ y
  hub : G.Adj x y
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  free : x ∉ S ∧ y ∉ S ∧ a ∉ S ∧ b ∉ S ∧ c ∉ S
  arms : ∀ v ∈ ({a,b,c} : Set V), x ≠ v ∧ y ≠ v ∧ G.Adj x v ∧ G.Adj y v

namespace DoubleFan
variable [Finite V]

theorem of_tripod (h : G.DoubleFan x y a b c S) (t : G.Tripod S a b c) :
    (biclique (Fin 3)).MinorOf G := by
  obtain ⟨U,k,j,ra,rb,rc⟩ := t
  have ne : U.Nonempty := by obtain ⟨_,_,z,i,_⟩ := ra;exact ⟨z,i⟩
  let D : G.Cluster := ⟨U,ne,j⟩
  obtain ⟨nx,ny,na,nb,nc⟩ := h.free
  have st (v : V) (i : v ∉ S) : Disjoint (one G v).carrier D.carrier :=
    disjoint_singleton_left.mpr (fun u => i (k u))
  have q (v : V) (m : v ∈ ({a,b,c} : Set V)) :
      (one G x).linked (one G v) ∧ (one G y).linked (one G v) :=
    let ⟨d,e,f,g⟩ := h.arms v m
    ⟨linked_one d f,linked_one e g⟩
  have r := q a (by simp)
  have s := q b (by simp)
  have w := q c (by simp)
  have dd {p q : V} (l : p ≠ q) : Disjoint (one G p).carrier (one G q).carrier :=
    disjoint_singleton_left.mpr l
  exact six (linked_one h.xy h.hub).1 (st _ nx) (st _ ny)
    (dd h.ab) (dd h.ac) (dd h.bc) r.1 s.1 w.1 r.2 s.2 w.2
    ⟨(st _ na).symm,ra.symm⟩ ⟨(st _ nb).symm,rb.symm⟩ ⟨(st _ nc).symm,rc.symm⟩

theorem impossible (h : G.DoubleFan x y a b c S) (n : G.NoWagner) {C : Set V}
    (p : G.Connector S a b A) (q : G.Connector S b c B) (r : G.Connector S c a C) :
    False := by
  have no : ¬G.Tripod S a b c := fun z => n.2 (h.of_tripod z)
  have u : Disjoint A B := by_contra fun m => no (p.meet q m)
  have v : Disjoint B C := by_contra fun m => no (Tripod.rotate (Tripod.rotate (q.meet r m)))
  have w : Disjoint C A := by_contra fun m => no (Tripod.rotate (r.meet p m))
  obtain ⟨nx,ny,na,nb,nc⟩ := h.free
  obtain ⟨ax,ay,ia,ja⟩ := h.arms a (by simp)
  obtain ⟨bx,by',ib,jb⟩ := h.arms b (by simp)
  obtain ⟨cx,cy,ic,jc⟩ := h.arms c (by simp)
  exact n.1 (five (linked_one h.xy h.hub)
    (p.from_point nx ax ia) (q.from_point nx bx ib) (r.from_point nx cx ic)
    (p.from_point ny ay ja) (q.from_point ny by' jb) (r.from_point ny cy jc)
    (p.linked q na nb h.ab u) (r.linked p nc na h.ac.symm w).symm (q.linked r nb nc h.bc v))

end DoubleFan

theorem NoWagner.separate_neighbors [Finite V] (n : G.NoWagner)
    (m : x ∉ T) (k : y ∉ T) (d : x ≠ y) (l : G.Adj x y)
    (u : a ∈ T) (v : b ∈ T) (w : c ∈ T) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (j : ∀ z ∈ ({a,b,c} : Set V), G.Adj x z ∧ G.Adj y z) :
    ¬ (G.Joined (T \ {a}) ∧ G.Joined (T \ {b}) ∧ G.Joined (T \ {c})) := by
  rintro ⟨i,o,t⟩
  let S := T \ {a,b,c}
  have h : G.DoubleFan x y a b c S := by
    refine ⟨d,l,ab,ac,bc,⟨fun h => m h.1,fun h => k h.1,by simp [S],by simp [S],by simp [S]⟩,?_⟩
    intro z s
    have e : z ∈ T := by simp only [mem_insert_iff,mem_singleton_iff] at s;grind
    exact ⟨fun f => m (f.symm ▸ e),fun f => k (f.symm ▸ e),j z s⟩
  obtain ⟨A,p⟩ := t.connector (S := S) (x := a) (y := b) ⟨u,ac⟩ ⟨v,bc⟩ ab
    (by simp [S];grind)
  obtain ⟨B,q⟩ := i.connector (S := S) (x := b) (y := c) ⟨v,ab.symm⟩ ⟨w,ac.symm⟩ bc
    (by simp [S];grind)
  obtain ⟨C,r⟩ := o.connector (S := S) (x := c) (y := a) ⟨w,bc.symm⟩ ⟨u,ab⟩ ac.symm
    (by simp [S];grind)
  exact h.impossible n p q r

end Xu.UGraph
