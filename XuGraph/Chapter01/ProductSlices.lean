import XuGraph.Chapter01.Cartesian
import XuGraph.Chapter01.Operations

namespace Xu.DGraph
variable {V W E F : Type*} (D : DGraph V E) (H : DGraph W F)

def leftSlice (y : W) : Subgraph (D.cartesian H).Inc where
  verts := {p | p.2 = y}
  edges := Set.range (fun e : E => Sum.inl (e,y))
  nonempty := D.vertices.elim fun x => ⟨(x,y),rfl⟩
  closed := by
    rintro _ p ⟨e,rfl⟩ (rfl | rfl) <;> rfl

def rightSlice (x : V) : Subgraph (D.cartesian H).Inc where
  verts := {p | p.1 = x}
  edges := Set.range (fun f : F => Sum.inr (x,f))
  nonempty := H.vertices.elim fun y => ⟨(x,y),rfl⟩
  closed := by
    rintro _ p ⟨f,rfl⟩ (rfl | rfl) <;> rfl

theorem left_slice_iso (y : W) :
    D.Isomorphic ((D.cartesian H).restrict (D.leftSlice H y)) := by
  let v : V → (D.leftSlice H y).verts := fun x => ⟨(x,y),rfl⟩
  let e : E → (D.leftSlice H y).edges := fun a => ⟨.inl (a,y),a,rfl⟩
  have hv : Function.Bijective v := by
    refine ⟨fun _ _ h => congrArg (fun p => p.val.1) h,?_⟩
    rintro ⟨⟨x,b⟩,hb⟩
    change b = y at hb
    subst b
    exact ⟨x,rfl⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  exact ⟨⟨Equiv.ofBijective _ hv,Equiv.ofBijective _ he,fun _ => rfl⟩⟩

theorem right_slice_iso (x : V) :
    H.Isomorphic ((D.cartesian H).restrict (D.rightSlice H x)) := by
  let v : W → (D.rightSlice H x).verts := fun y => ⟨(x,y),rfl⟩
  let e : F → (D.rightSlice H x).edges := fun f => ⟨.inr (x,f),f,rfl⟩
  have hv : Function.Bijective v := by
    refine ⟨fun _ _ h => congrArg (fun p => p.val.2) h,?_⟩
    rintro ⟨⟨a,y⟩,ha⟩
    change a = x at ha
    subst a
    exact ⟨y,rfl⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨_,f,rfl⟩
    exact ⟨f,rfl⟩
  exact ⟨⟨Equiv.ofBijective _ hv,Equiv.ofBijective _ he,fun _ => rfl⟩⟩

end Xu.DGraph
