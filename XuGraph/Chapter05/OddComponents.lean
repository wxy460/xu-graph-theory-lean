import XuGraph.Chapter05.Tutte
import XuGraph.Chapter01.BlockSets

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {S C D : Set V} {x y : V}

structure PartAfter (G : UGraph V E) (S C : Set V) : Prop where
  ne : C.Nonempty
  outside : ∀ x ∈ C, x ∉ S
  linked : G.Joined C
  closed : ∀ x ∈ C, ∀ y, y ∉ S → G.Adj x y → y ∈ C

def oddParts (G : UGraph V E) (S : Set V) := {C | G.PartAfter S C ∧ Odd C.ncard}

theorem PartAfter.all (c : G.PartAfter S C) (h : G.Joined D) (d : Disjoint D S)
    (a : x ∈ C) (b : x ∈ D) : D ⊆ C := by
  have k : G.StableOn D (· ∈ C) := fun u i v j g =>
    ⟨fun r => c.closed _ r v (disjoint_left.mp d j) g,
     fun r => c.closed _ r u (disjoint_left.mp d i) (G.adj_symm g)⟩
  exact fun y t => h _ k _ b _ t a

theorem PartAfter.same (c : G.PartAfter S C) (d : G.PartAfter S D)
    (a : x ∈ C) (b : x ∈ D) : C = D := by
  have f : Disjoint C S := disjoint_left.mpr (fun v m => c.outside v m)
  have g : Disjoint D S := disjoint_left.mpr (fun v m => d.outside v m)
  exact Subset.antisymm (d.all c.linked f b a) (c.all d.linked g a b)

theorem PartAfter.disjoint (c : G.PartAfter S C) (d : G.PartAfter S D)
    (n : C ≠ D) : Disjoint C D :=
  disjoint_left.mpr fun _ a b => n (c.same d a b)

theorem remaining_adj (p q : (G.afterDeleting S).verts) :
    (G.afterDeleting S).coe.Adj p q ↔ G.reduced.Adj p.val q.val := by
  change ((⊤ : G.reduced.Subgraph).deleteVerts S).Adj p.val q.val ↔ _
  rw [SimpleGraph.Subgraph.deleteVerts_adj]
  exact ⟨fun h => h.2.2.2.2,fun h => ⟨p.property.1,p.property.2,q.property.1,q.property.2,h⟩⟩

def remainingSet (G : UGraph V E) (S : Set V)
    (c : (G.afterDeleting S).coe.ConnectedComponent) : Set V := Subtype.val '' c.supp

theorem remaining_set (c : (G.afterDeleting S).coe.ConnectedComponent) :
    G.PartAfter S (G.remainingSet S c) := by
  refine ⟨c.nonempty_supp.image _,?_,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property.2
  · refine G.joined_of_reach (fun x : c.supp => x.val.val) c.toSimpleGraph.Adj
      (fun x => ⟨_,x.property,rfl⟩) ?_ ?_ ?_
    · rintro _ ⟨v,m,rfl⟩
      exact ⟨⟨v,m⟩,rfl⟩
    · intro i j d
      exact ((remaining_adj i.val j.val).mp d).2
    exact fun i j => (SimpleGraph.reachable_iff_reflTransGen _ _).mp (c.connected_toSimpleGraph i j)
  rintro _ ⟨v,m,rfl⟩ y n a
  by_cases e : v.val = y
  · exact ⟨v,m,e⟩
  let q : (G.afterDeleting S).verts := ⟨y,trivial,n⟩
  have z := (remaining_adj v q).mpr ⟨e,a⟩
  exact ⟨q,(c.mem_supp_congr_adj z).mp m,rfl⟩

theorem remaining_onto (n : x ∉ S) (G : UGraph V E) :
    ∃ c, x ∈ G.remainingSet S c := by
  let v : (G.afterDeleting S).verts := ⟨x,trivial,n⟩
  exact ⟨(G.afterDeleting S).coe.connectedComponentMk v,v,rfl,rfl⟩

theorem has_part (G : UGraph V E) (n : x ∉ S) : ∃ C, G.PartAfter S C ∧ x ∈ C := by
  obtain ⟨c,m⟩ := G.remaining_onto n
  exact ⟨_,remaining_set c,m⟩

theorem odd_count_eq (G : UGraph V E) (S : Set V) : G.oddCount S = (G.oddParts S).ncard := by
  have k (c : (G.afterDeleting S).coe.ConnectedComponent) :
      (G.remainingSet S c).ncard = c.supp.ncard := Subtype.val_injective.injOn.ncard_image
  refine ncard_congr (fun c _ => G.remainingSet S c)
    (fun c m => ⟨remaining_set c,by rw [k];exact m⟩) ?_ ?_
  · intro a b _ _ e
    exact SimpleGraph.ConnectedComponent.supp_injective
      (Set.image_injective.mpr Subtype.val_injective e)
  rintro C ⟨p,m⟩
  obtain ⟨x,g⟩ := p.ne
  obtain ⟨c,l⟩ := G.remaining_onto (p.outside _ g)
  have d := (remaining_set c).same p l g
  exact ⟨c,show Odd c.supp.ncard by rw [← k,d];exact m,d⟩

theorem odd_parity [Finite V] (G : UGraph V E) (S : Set V) :
    Odd (G.oddCount S) ↔ Odd (Nat.card V - S.ncard) := by
  rw [oddCount,SimpleGraph.odd_ncard_oddComponents,Nat.card_coe_set_eq]
  rw [show (G.afterDeleting S).verts = univ \ S from rfl,
    ncard_diff (subset_univ _),ncard_univ]

theorem odd_pos [Finite V] (h : Odd (Nat.card V - S.ncard)) : (G.oddParts S).Nonempty := by
  rw [← ncard_pos (Set.toFinite _),← G.odd_count_eq]
  obtain ⟨i,e⟩ := (G.odd_parity _).mpr h
  omega

end
end Xu.UGraph
