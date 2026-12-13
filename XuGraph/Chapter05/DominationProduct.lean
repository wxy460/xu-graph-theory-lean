import XuGraph.Chapter05.Dominating
import XuGraph.Chapter01.Cartesian

namespace Xu.UGraph
open Set
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}
    {S : Set (V × W)} {P : Set V}

def Packing (G : UGraph V E) (P : Set V) :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z, (x = z ∨ G.Adj x z) → (y = z ∨ G.Adj y z) → x = y

def strip (G : UGraph V E) (S : Set (V × W)) (x : V) :=
  {p ∈ S | x = p.1 ∨ G.Adj x p.1}

theorem Dominating.strip (h : (G.cartesian H).Dominating S) (x : V) :
    H.Dominating (Prod.snd '' G.strip S x) := by
  refine dominating_iff.mpr (fun y => ?_)
  obtain ⟨p,m,t⟩ := dominating_iff.mp h (x,y)
  refine ⟨p.2,⟨p,⟨m,?_⟩,rfl⟩,?_⟩
  · rcases t with rfl|e
    · exact .inl rfl
    exact ((G.cartesian_adj H _ _).mp e).elim (fun a => .inr a.1) fun a => .inl a.1
  rcases t with rfl|e
  · exact .inl rfl
  exact ((G.cartesian_adj H _ _).mp e).elim (fun a => .inl a.2) fun a => .inr a.2

theorem Dominating.extend_left {A : Set V} (m : G.Dominating A) (H : UGraph W F) :
    (G.cartesian H).Dominating (A ×ˢ univ) := by
  refine dominating_iff.mpr ?_
  rintro ⟨x,y⟩
  obtain ⟨u,i,t⟩ := dominating_iff.mp m x
  exact ⟨(u,y),⟨i,trivial⟩,t.imp (fun d => Prod.ext d rfl)
    (fun g => (G.cartesian_adj H _ _).mpr (.inl ⟨g,rfl⟩))⟩

theorem Dominating.extend_right {A : Set W} (m : H.Dominating A) (G : UGraph V E) :
    (G.cartesian H).Dominating (univ ×ˢ A) := by
  refine dominating_iff.mpr ?_
  rintro ⟨x,y⟩
  obtain ⟨u,i,t⟩ := dominating_iff.mp m y
  exact ⟨(x,u),⟨trivial,i⟩,t.imp (fun d => Prod.ext rfl d)
    (fun g => (G.cartesian_adj H _ _).mpr (.inr ⟨rfl,g⟩))⟩

variable [Finite V] [Finite W]

def Vizing (G : UGraph V E) (H : UGraph W F) :=
  G.dominationNumber * H.dominationNumber ≤ (G.cartesian H).dominationNumber

def VizingConjecture :=
  ∀ (V E W F : Type) [Finite V] [Finite W] [Finite E] [Finite F]
    (G : UGraph V E) (H : UGraph W F), G.Simple → H.Simple → G.Vizing H

theorem swap_domination_le (G : UGraph V E) (H : UGraph W F) :
    (H.cartesian G).dominationNumber ≤ (G.cartesian H).dominationNumber := by
  obtain ⟨S,h,r⟩ := (G.cartesian H).dominates_min
  have m : (H.cartesian G).Dominating (Prod.swap '' S) := by
    refine dominating_iff.mpr ?_
    rintro ⟨y,x⟩
    obtain ⟨⟨a,b⟩,i,t⟩ := dominating_iff.mp h (x,y)
    refine ⟨(b,a),⟨_,i,rfl⟩,?_⟩
    rcases t with t|t
    · exact .inl (congrArg Prod.swap t)
    apply Or.inr
    rw [H.cartesian_adj]
    rcases (G.cartesian_adj H _ _).mp t with k|k
    · exact .inr ⟨k.2,k.1⟩
    exact .inl ⟨k.2,k.1⟩
  exact m.bound.trans ((ncard_image_le (Set.toFinite S)).trans_eq r)

theorem Vizing.swap (k : G.Vizing H) : H.Vizing G := by
  rw [Vizing,mul_comm]
  exact le_trans k (H.swap_domination_le G)

theorem Packing.bound (k : G.Packing P) (h : (G.cartesian H).Dominating S) :
    P.ncard * H.dominationNumber ≤ (⋃ x ∈ P, G.strip S x).ncard := by
  induction P, Set.toFinite P using Set.Finite.induction_on with
  | empty => simp
  | @insert x A n _ ih =>
    have d : Disjoint (G.strip S x) (⋃ y ∈ A, G.strip S y) := by
      refine disjoint_left.mpr ?_
      intro p i j
      obtain ⟨y,r⟩ := mem_iUnion.mp j
      obtain ⟨m,u⟩ := mem_iUnion.mp r
      exact n ((k x (mem_insert _ _) y (mem_insert_of_mem _ m) p.1 i.2 u.2).symm ▸ m)
    rw [ncard_insert_of_notMem n,biUnion_insert,ncard_union_eq d,add_mul,one_mul,add_comm]
    exact Nat.add_le_add ((h.strip x).bound.trans (ncard_image_le (Set.toFinite _)))
      (ih (fun a i b j => k a (mem_insert_of_mem _ i) b (mem_insert_of_mem _ j)))

theorem Packing.lower (k : G.Packing P) (H : UGraph W F) :
    P.ncard * H.dominationNumber ≤ (G.cartesian H).dominationNumber := by
  obtain ⟨S,h,c⟩ := (G.cartesian H).dominates_min
  rw [← c]
  exact (k.bound h).trans (ncard_le_ncard (iUnion₂_subset fun _ _ _ t => t.1))

theorem vizing_of_packing (k : G.Packing P) (e : P.ncard = G.dominationNumber)
    (H : UGraph W F) : G.Vizing H := by
  rw [Vizing,← e]
  exact k.lower H

theorem vizing_of_one (k : G.dominationNumber = 1) (H : UGraph W F) : G.Vizing H := by
  obtain ⟨x⟩ := G.vertices
  refine vizing_of_packing (P := {x}) ?_ ((ncard_singleton x).trans k.symm) H
  rintro a rfl b rfl _ _ _
  rfl

theorem domination_upper (G : UGraph V E) (H : UGraph W F) :
    (G.cartesian H).dominationNumber ≤
      min (G.dominationNumber * Nat.card W) (Nat.card V * H.dominationNumber) := by
  obtain ⟨_,a,j⟩ := G.dominates_min
  obtain ⟨_,b,k⟩ := H.dominates_min
  exact le_min (by simpa only [ncard_prod,ncard_univ,j] using (a.extend_left H).bound)
    (by simpa only [ncard_prod,ncard_univ,k] using (b.extend_right G).bound)

end
end Xu.UGraph
