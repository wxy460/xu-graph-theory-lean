import XuGraph.Chapter03.OuterHamilton

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F} {x y z : V} {A B : Set V}

theorem walk_joined (p : G.Walk x y) : G.Joined {v | v ∈ p.vertices} := by
  induction p with
  | nil x =>
    rw [show {v | v ∈ (Chain.nil (R := G.step) x).vertices} = ({x} : Set V) by
      ext; simp [Chain.vertices]]
    exact Joined.singleton G x
  | @cons a b c e l p ih =>
    change G.Joined {v | v ∈ a :: p.vertices}
    rw [show {v | v ∈ a :: p.vertices} = insert a {v | v ∈ p.vertices} by ext;simp]
    exact ih.insert ⟨a,rfl,b,p.start_mem,e,l⟩

theorem joined_interior (p : G.Walk x y) : G.Joined {v | v ∈ p.interior} := by
  intro P f u i v j
  exact (p.constant_interior P f u i v j).mp

def Middle (G : UGraph V E) (x y : V) (A : Set V) :=
  A.Nonempty ∧ x ∉ A ∧ y ∉ A ∧ G.Joined A ∧ G.AdjSets {x} A ∧ G.AdjSets {y} A

theorem Middle.swap (h : G.Middle x y A) : G.Middle y x A :=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem Middle.mono (h : H.Middle x y A) (l : ∀ u v, H.Adj u v → G.Adj u v) :
    G.Middle x y A := by
  obtain ⟨b,c,d,j,⟨u,t,v,m,a⟩,w,o,r,i,k⟩ := h
  exact ⟨b,c,d,fun P f => j P (fun u a v b s => f u a v b (l u v s)),
    ⟨u,t,v,m,l u v a⟩,w,o,r,i,l w r k⟩

theorem middle_of_path (n : x ≠ y) (m : ¬G.Adj x y) (p : G.Walk x y)
    (s : p.Simple) : G.Middle x y {v | v ∈ p.interior} := by
  have h := walk_joined p
  obtain ⟨u,i,d,k⟩ := h.neighbor p.start_mem p.end_mem n
  obtain ⟨v,j,e,l⟩ := h.neighbor p.end_mem p.start_mem n.symm
  have a := p.mem_inter_of_ne (z := u) i d (by rintro rfl;exact m k)
  have b := p.mem_inter_of_ne (z := v) j (by rintro rfl;exact m (G.adj_symm l)) e
  have r : 0 < p.length := Nat.pos_of_ne_zero fun z => n (p.zero_endpoints z)
  exact ⟨⟨u,a⟩,p.no_start s,p.no_end s r,joined_interior p,⟨x,rfl,u,a,k⟩,y,rfl,v,b,l⟩

theorem hamilton_split [Fintype V] (h : G.Hamiltonian) (n : x ≠ y) (m : ¬G.Adj x y) :
    ∃ A B, G.Middle x y A ∧ G.Middle x y B ∧ Disjoint A B ∧ A ∪ B = ({x,y} : Set V)ᶜ := by
  obtain ⟨p,t⟩ := h.at_vertex x
  obtain ⟨l,r,eq⟩ := p.split_vertex (t.2 y)
  have left : 0 < l.length := Nat.pos_of_ne_zero fun z => n (l.zero_endpoints z)
  have right : 0 < r.length := Nat.pos_of_ne_zero fun z => n (r.zero_endpoints z).symm
  have f := t.1.2.1
  rw [eq,Chain.tail_append,List.nodup_append] at f
  have ls : l.Simple := by
    rw [Chain.Simple,l.first_tail,List.nodup_cons]
    refine ⟨fun v => f.2.2 _ v _ ?_ rfl,f.1⟩
    rw [r.last_of_tail right]
    exact List.mem_append_right _ List.mem_cons_self
  have rs : r.Simple := by
    rw [Chain.Simple,r.first_tail,List.nodup_cons]
    refine ⟨fun v => f.2.2 _ ?_ _ v rfl,f.2.1⟩
    rw [l.last_of_tail left]
    exact List.mem_append_right _ List.mem_cons_self
  have a := middle_of_path n m l ls
  have b := (middle_of_path n.symm (fun d => m (G.adj_symm d)) r rs).swap
  refine ⟨_,_,a,b,disjoint_left.mpr ?_,?_⟩
  · intro v u w
    exact f.2.2 _ (List.dropLast_subset _ u) _ (List.dropLast_subset _ w) rfl
  ext v
  simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or]
  constructor
  · rintro (u|u)
    · exact ⟨fun e => a.2.1 (e ▸ u),fun e => a.2.2.1 (e ▸ u)⟩
    exact ⟨fun e => b.2.1 (e ▸ u),fun e => b.2.2.1 (e ▸ u)⟩
  rintro ⟨i,j⟩
  have d := t.2 v
  rw [eq,Chain.mem_append] at d
  exact d.imp (fun k => l.mem_inter_of_ne k i j) (fun k => r.mem_inter_of_ne k j i)

theorem HamiltonEdges.joined_off [Fintype V] {C : Finset E} (h : G.HamiltonEdges C) {e : E}
    (i : e ∈ C) (m : G.ends e = s(x,y)) (n : x ≠ y) : G.Joined ({x,y} : Set V)ᶜ := by
  obtain ⟨⟨w,p,j,l⟩,d⟩ := h
  have a : C = p.edges.toFinset := by ext r;rw [List.mem_toFinset,l]
  rw [a,List.toFinset_card_of_nodup j.2.2] at d
  obtain ⟨u,v,t,r,s,c,_⟩ := Chain.cut_hamilton (Chain.HamiltonCycle.of_length j d) ((l e).mp i)
  have k := Sym2.eq_iff.mp ((show G.ends e = s(u,v) from t).symm.trans m)
  have b : u ≠ v := by rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact (by first | exact n | exact n.symm)
  have len : 0 < r.length := Nat.pos_of_ne_zero fun z => b (r.zero_endpoints z).symm
  have eq : {z | z ∈ r.interior} = ({x,y} : Set V)ᶜ := by
    ext z
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [mem_setOf_eq,mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] <;>
      constructor
    · exact fun t => ⟨fun e => r.no_end s len (e ▸ t),fun e => r.no_start s (e ▸ t)⟩
    · exact fun t => r.mem_inter_of_ne (c z) t.2 t.1
    · exact fun t => ⟨fun e => r.no_start s (e ▸ t),fun e => r.no_end s len (e ▸ t)⟩
    exact fun t => r.mem_inter_of_ne (c z) t.1 t.2
  exact eq ▸ joined_interior r

end Xu.UGraph
