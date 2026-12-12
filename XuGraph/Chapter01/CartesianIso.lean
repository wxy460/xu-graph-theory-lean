import XuGraph.Chapter01.Cartesian
namespace Xu

variable {V W U E F A : Type*}

def swapEdges : ProductEdges V W E F ≃ ProductEdges W V F E where
  toFun
    | .inl (e,y) => .inr (y,e)
    | .inr (x,f) => .inl (f,x)
  invFun
    | .inl (f,x) => .inr (x,f)
    | .inr (y,e) => .inl (e,y)
  left_inv := by rintro (⟨e,y⟩ | ⟨x,f⟩) <;> rfl
  right_inv := by rintro (⟨f,x⟩ | ⟨y,e⟩) <;> rfl

def assocEdges :
    ProductEdges (V × W) U (ProductEdges V W E F) A ≃
    ProductEdges V (W × U) E (ProductEdges W U F A) where
  toFun
    | .inl (.inl (e,y),z) => .inl (e,y,z)
    | .inl (.inr (x,f),z) => .inr (x,.inl (f,z))
    | .inr ((x,y),a) => .inr (x,.inr (y,a))
  invFun
    | .inl (e,y,z) => .inl (.inl (e,y),z)
    | .inr (x,.inl (f,z)) => .inl (.inr (x,f),z)
    | .inr (x,.inr (y,a)) => .inr ((x,y),a)
  left_inv := by rintro (⟨(⟨e,y⟩ | ⟨x,f⟩),z⟩ | ⟨⟨x,y⟩,a⟩) <;> rfl
  right_inv := by rintro (⟨e,y,z⟩ | ⟨x,(⟨f,z⟩ | ⟨y,a⟩)⟩) <;> rfl

namespace DGraph
variable (G : DGraph V E) (H : DGraph W F) (K : DGraph U A)

def cartesianComm : (G.cartesian H).Iso (H.cartesian G) :=
  ⟨Equiv.prodComm ..,swapEdges,by rintro (⟨e,y⟩ | ⟨x,f⟩) <;> rfl⟩

def cartesianAssoc : ((G.cartesian H).cartesian K).Iso (G.cartesian (H.cartesian K)) :=
  ⟨Equiv.prodAssoc ..,assocEdges,by rintro (⟨(⟨e,y⟩ | ⟨x,f⟩),z⟩ | ⟨⟨x,y⟩,a⟩) <;> rfl⟩

theorem cartesian_comm : (G.cartesian H).Isomorphic (H.cartesian G) := ⟨G.cartesianComm H⟩

theorem cartesian_assoc :
    ((G.cartesian H).cartesian K).Isomorphic (G.cartesian (H.cartesian K)) :=
  ⟨G.cartesianAssoc H K⟩

end DGraph

namespace UGraph
variable (G : UGraph V E) (H : UGraph W F) (K : UGraph U A)

def cartesianComm : (G.cartesian H).Iso (H.cartesian G) where
  vertex := Equiv.prodComm ..
  edge := swapEdges
  map_ends := by
    rintro (⟨e,y⟩ | ⟨x,f⟩) <;>
      simp only [cartesian,swapEdges,Equiv.coe_fn_mk,Sym2.map_map] <;> rfl

def cartesianAssoc : ((G.cartesian H).cartesian K).Iso (G.cartesian (H.cartesian K)) where
  vertex := Equiv.prodAssoc ..
  edge := assocEdges
  map_ends := by
    rintro (⟨(⟨e,y⟩ | ⟨x,f⟩),z⟩ | ⟨⟨x,y⟩,a⟩) <;>
      simp only [cartesian,assocEdges,Equiv.coe_fn_mk,Sym2.map_map] <;> rfl

theorem cartesian_comm : (G.cartesian H).Isomorphic (H.cartesian G) := ⟨G.cartesianComm H⟩

theorem cartesian_assoc :
    ((G.cartesian H).cartesian K).Isomorphic (G.cartesian (H.cartesian K)) :=
  ⟨G.cartesianAssoc H K⟩
end UGraph
end Xu
