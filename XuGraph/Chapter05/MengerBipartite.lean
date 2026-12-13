import XuGraph.Chapter05.MatchingNetwork

namespace Xu.DGraph.HallPath
open Set Sum
open scoped Classical
noncomputable section
variable {V E : Type*} (D : DGraph V E) {x y : V} {k : ℕ}

abbrev Mid (x y : V) := {v : V // v ≠ x ∧ v ≠ y}
abbrev Port (x y : V) (k : ℕ) := Fin k ⊕ Mid x y

def src : Port x y k → V := Sum.elim (fun _ => x) Subtype.val
def dst : Port x y k → V := Sum.elim (fun _ => y) Subtype.val

def link (i j : Port x y k) :=
  (∃ v, i = inr v ∧ j = inr v) ∨ D.Arc (src i) (dst j)

def neighbors (S : Set (Port x y k)) := {j | ∃ i ∈ S, link D i j}

theorem middle {v : Mid x y} {S : Set (Port x y k)} (m : inr v ∈ S) :
    inr v ∈ neighbors D S := ⟨_,m,.inl ⟨v,rfl,rfl⟩⟩

theorem exits {a : Fin k} {S : Set (Port x y k)} (m : inl a ∈ neighbors D S) (b : Fin k) :
    inl b ∈ neighbors D S := by
  obtain ⟨i,t,u|r⟩ := m
  · obtain ⟨v,_,e⟩ := u
    cases e
  exact ⟨i,t,.inr r⟩

variable [Fintype V]

theorem separates (d : x ≠ y) {S : Set (Port x y k)} {a : Fin k}
    (l : inl a ∈ S) (r : inl a ∉ neighbors D S) :
    Chain.Separator D.step x y (dst '' (neighbors D S \ S)).toFinset := by
  have m (i : Port x y k) (w : i ∈ neighbors D S) : dst i ≠ x ∧ dst i ≠ y := by
    rcases i with b|v
    · exact (r (exits D w a)).elim
    exact v.property
  refine ⟨?_,?_,fun p => ?_⟩
  · intro t
    obtain ⟨i,h,e⟩ := mem_toFinset.mp t
    exact (m _ h.1).1 e
  · intro t
    obtain ⟨i,h,e⟩ := mem_toFinset.mp t
    exact (m _ h.1).2 e
  have s : x ∈ src '' S := ⟨_,l,rfl⟩
  have t : y ∉ src '' S := by
    rintro ⟨b|v,_,e⟩
    · exact d e
    exact v.property.2 e
  obtain ⟨e,h,_,⟨i,u,rfl⟩,z,n,q⟩ := p.leave s t
  have zx : z ≠ x := fun g => n (g.symm ▸ s)
  have zy : z ≠ y := by
    rintro rfl
    exact r ⟨i,u,.inr ⟨e,q⟩⟩
  let v : Mid x y := ⟨z,zx,zy⟩
  exact ⟨z,p.vertex_of_edge D.compatible h (by rw [D.compatible q];simp),
    mem_toFinset.mpr ⟨inr v,⟨⟨i,u,.inr ⟨e,q⟩⟩,fun w => n ⟨_,w,rfl⟩⟩,rfl⟩⟩

theorem hall_count (d : x ≠ y) (b : k ≤ Chain.kappa D.step x y)
    (S : Set (Port x y k)) : S.ncard ≤ (neighbors D S).ncard := by
  by_cases sub : S ⊆ neighbors D S
  · exact ncard_le_ncard sub
  obtain ⟨a|v,l,r⟩ := not_subset.mp sub
  swap
  · exact (r (middle D l)).elim
  have mn := (separates D d l r).lower
  rw [toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at mn
  have w := b.trans (mn.trans (ncard_image_le (s := neighbors D S \ S) (f := dst)))
  have j : S \ neighbors D S ⊆ range (inl : Fin k → Port x y k) := by
    rintro (i|v) ⟨t,u⟩
    · exact ⟨_,rfl⟩
    exact (u (middle D t)).elim
  have z := ncard_le_ncard j
  rw [ncard_range_of_injective Sum.inl_injective,Nat.card_eq_fintype_card,Fintype.card_fin] at z
  have f := ncard_inter_add_ncard_diff_eq_ncard S (neighbors D S)
  have g := ncard_inter_add_ncard_diff_eq_ncard (neighbors D S) S
  rw [inter_comm] at g
  exact f.symm.trans_le ((Nat.add_le_add_left (z.trans w) _).trans_eq g)

def choices (i : Port x y k) := {j | link D i j}.toFinset

theorem hall_hyp (d : x ≠ y) (b : k ≤ Chain.kappa D.step x y) (S : Finset (Port x y k)) :
    S.card ≤ (S.biUnion (choices D)).card := by
  have a : (↑(S.biUnion (choices D)) : Set (Port x y k)) = neighbors D S := by
    ext j
    simp [neighbors,choices]
  rw [← ncard_coe_finset,← ncard_coe_finset (S.biUnion _),a]
  exact hall_count D d b _

end
end Xu.DGraph.HallPath
