import XuGraph.Chapter05.Independent
import XuGraph.Chapter01.Connectivity

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {S T : Set V}

def Dominating (G : UGraph V E) (S : Set V) :=
  S.Nonempty ∧ ∀ x ∉ S, ∃ y ∈ S, G.Adj x y

theorem dominating_iff : G.Dominating S ↔ ∀ x, ∃ y ∈ S, x = y ∨ G.Adj x y := by
  constructor
  · intro h x
    by_cases a : x ∈ S
    · exact ⟨x,a,.inl rfl⟩
    obtain ⟨y,i,g⟩ := h.2 _ a
    exact ⟨y,i,.inr g⟩
  intro h
  obtain ⟨x⟩ := G.vertices
  obtain ⟨z,a,_⟩ := h x
  refine ⟨⟨z,a⟩,fun v i => ?_⟩
  obtain ⟨w,m,b⟩ := h v
  exact ⟨w,m,b.resolve_left (fun e => i (e.symm ▸ m))⟩

theorem dominates_all (G : UGraph V E) : G.Dominating univ :=
  dominating_iff.mpr fun x => ⟨x,trivial,.inl rfl⟩

theorem Independent.maximal_iff_dom (i : G.Independent S) :
    G.MaximalIndependent S ↔ G.Dominating S := by
  rw [maximal_independent_iff i]
  constructor
  · refine fun h => ⟨i.2.1,fun x a => ?_⟩
    by_contra! t
    exact h x a (i.onSet.insert i.1 t)
  intro h x a t
  obtain ⟨y,j,b⟩ := h.2 _ a
  exact t.onSet _ (mem_insert _ _) _ (mem_insert_of_mem _ j) b

theorem IndepOn.compl_dom (i : G.IndepOn S) (p : ∀ x, ∃ y, G.Adj x y) :
    G.Dominating Sᶜ := by
  refine dominating_iff.mpr fun x => ?_
  by_cases a : x ∈ S
  · obtain ⟨y,j⟩ := p x
    exact ⟨y,fun k => i _ a _ k j,.inr j⟩
  exact ⟨x,a,.inl rfl⟩

theorem connected_neighbor [Nontrivial V] (c : G.Connected) (x : V) :
    ∃ y, x ≠ y ∧ G.Adj x y := by
  obtain ⟨z,n⟩ := exists_ne x
  obtain ⟨e,_,rfl,y,t,g⟩ := G.connected_iff_cut.mp c {x} ⟨x,rfl⟩ ⟨z,n⟩
  exact ⟨y,Ne.symm t,⟨e,g⟩⟩

theorem MaximalIndependent.between {A B : Set V} (m : G.MaximalIndependent A)
    (d : Disjoint A B) (b : B.Nonempty) : (G.between A B).Nonempty := by
  obtain ⟨x,i⟩ := b
  obtain ⟨y,t,h⟩ := (m.1.maximal_iff_dom.mp m).2 x (disjoint_left.mp d.symm i)
  obtain ⟨e,r⟩ := G.adj_symm h
  exact ⟨e,y,t,x,i,r⟩

theorem maximal_partition {I F : Type*} {A : I → Set V} {H : UGraph I F}
    (m : ∀ i, G.MaximalIndependent (A i)) (d : Pairwise (fun i j => Disjoint (A i) (A j)))
    (s : H.Simple) (a : ∀ i j, i ≠ j → (H.Adj i j ↔ (G.between (A i) (A j)).Nonempty)) :
    H.Complete :=
  ⟨s,fun i j n => (a i j n).mpr ((m i).between (d n) (m j).1.2.1)⟩

variable [Finite V]

def dominationNumber (G : UGraph V E) [Finite V] := sInf {n : ℕ | ∃ S, G.Dominating S ∧ S.ncard = n}

theorem Dominating.bound (i : G.Dominating S) : G.dominationNumber ≤ S.ncard :=
  Nat.sInf_le ⟨_,i,rfl⟩

theorem dominates_min (G : UGraph V E) :
    ∃ S, G.Dominating S ∧ S.ncard = G.dominationNumber :=
  Nat.sInf_mem (show {n : ℕ | ∃ S, G.Dominating S ∧ S.ncard = n}.Nonempty from
    ⟨_,_,G.dominates_all,rfl⟩)

theorem domination_pos (G : UGraph V E) : 0 < G.dominationNumber := by
  obtain ⟨S,i,e⟩ := G.dominates_min
  rw [← e]
  exact (ncard_pos (Set.toFinite _)).mpr i.1

theorem domination_le_alpha (l : G.Loopless) : G.dominationNumber ≤ G.independenceNumber := by
  obtain ⟨S,m⟩ := independent_max l
  rw [m.number]
  exact (m.1.maximal_iff_dom.mp m.maximal).bound

theorem domination_half (l : G.Loopless) (p : ∀ x, ∃ y, G.Adj x y) :
    G.dominationNumber ≤ Nat.card V / 2 := by
  obtain ⟨S,m⟩ := independent_max l
  have a := (m.1.maximal_iff_dom.mp m.maximal).bound
  have b := (m.1.onSet.compl_dom p).bound
  have t := ncard_add_ncard_compl S
  omega

theorem connected_domination [Nontrivial V] (l : G.Loopless) (c : G.Connected) :
    G.dominationNumber ≤ Nat.card V / 2 :=
  domination_half l fun x => (connected_neighbor c x).imp (fun _ t => t.2)

theorem one_point_domination (G : UGraph V E) [Subsingleton V] : G.dominationNumber = 1 := by
  letI := G.vertices
  have h : 0 < G.dominationNumber := G.domination_pos
  have m := G.dominates_all.bound
  rw [ncard_univ,Nat.card_unique] at m
  omega

theorem small_domination_exception :
    let G := emptyGraph Unit
    G.Connected ∧ G.dominationNumber > Nat.card Unit / 2 := by
  exact ⟨fun a b => Subsingleton.elim a b ▸ (Relation.ReflTransGen.refl (a := a)),
    by rw [one_point_domination,Nat.card_unique]; decide⟩

end
end Xu.UGraph
