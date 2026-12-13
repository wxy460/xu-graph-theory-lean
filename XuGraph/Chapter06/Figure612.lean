import XuGraph.Chapter06.TaitBijection
import XuGraph.Chapter03.Figure324
import XuGraph.Chapter03.Tait

namespace Xu.Figure612
open UGraph Tait
set_option maxHeartbeats 4200000

abbrev V := Fin 8
abbrev E := Fin 12
abbrev F := Fin 6

def edges : E → V × V :=
  ![(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4),(1,5),(2,6),(3,7)]
def pairs : E → F × F :=
  ![(0,1),(0,2),(0,3),(0,4),(5,1),(5,2),(5,3),(5,4),(1,4),(1,2),(2,3),(3,4)]
def points : V → Grid.Point :=
  ![(28,20),(272,20),(272,264),(28,264),(98,92),(206,92),(206,200),(98,200)]
abbrev G := Grid.graph edges
abbrev H := Grid.graph pairs

theorem valid : Grid.test edges points := by decide +kernel

noncomputable def plane := Grid.drawing valid

theorem regular : G.Cubic := by
  unfold Cubic Regular
  decide +kernel

theorem block : G.Block :=
  route_block G 0 [(0,1),(1,2),(2,3),(11,7),(6,6),(5,5),(4,4),(8,0)]
    (by decide +kernel) (by decide)

def faces : F → Rim V E := ![
  ⟨0,[(0,1),(1,2),(2,3),(3,0)],4,[(11,7,7),(10,5,6),(6,5,6),(9,4,5),(8,4,4),(7,4,4),(5,4,5)]⟩,
  ⟨0,[(0,1),(9,5),(4,4),(8,0)],1,[(7,11,7),(6,10,6),(5,10,6),(11,2,3),(3,2,3),(10,1,2),(2,1,2)]⟩,
  ⟨1,[(1,2),(10,6),(5,5),(9,1)],0,[(6,11,7),(7,8,4),(4,8,4),(11,3,3),(2,3,3),(8,0,0),(3,0,0)]⟩,
  ⟨2,[(2,3),(11,7),(6,6),(10,2)],0,[(5,9,5),(7,8,4),(4,8,4),(9,0,1),(8,0,0),(3,0,0),(1,0,1)]⟩,
  ⟨3,[(3,0),(8,4),(7,7),(11,3)],0,[(6,10,6),(5,9,5),(4,9,5),(10,1,2),(2,1,2),(9,0,1),(1,0,1)]⟩,
  ⟨4,[(4,5),(5,6),(6,7),(7,4)],0,[(11,3,3),(10,1,2),(2,1,2),(9,0,1),(8,0,0),(3,0,0),(1,0,1)]⟩]

theorem geometry (R : G.PlaneGraph) : R.Realizes H := by
  have a : ∀ i, Rim.valid G (faces i) := by decide +kernel
  have d : ∀ i j, (faces i).edges = (faces j).edges → i = j := by decide +kernel
  have m : ∀ i e, e ∈ (faces i).edges ↔ H.Inc e i := by unfold Inc;decide +kernel
  have t := R.euler block.1
  change 8 + R.faceCount = 12 + 2 at t
  obtain ⟨f,h,_⟩ := R.face_table _ a d (by rw [Fintype.card_fin];omega)
  exact R.realize_table f fun i e => (h i e).trans (m i e)

def colors : F → Fin 4 := ![0,1,3,1,3,0]
def strokes : E → Fin 3 := ![0,2,0,2,0,2,0,2,1,1,1,1]
def induced (f : F → Fin 4) (e : E) := difference (f (pairs e).1) (f (pairs e).2)

theorem example612 : H.Proper 4 colors ∧ G.EdgeColoring 3 strokes ∧
    ∀ e, induced colors e = strokes e := by
  unfold Proper Adj EdgeColoring EdgeAdj Inc
  decide +kernel

theorem edge_bijection {d : E → Fin 3} (h : G.EdgeColoring 3 d) :
    ∃! c, H.Proper 4 c ∧ c 0 = 0 ∧ induced c = d := by
  obtain ⟨f,t⟩ := geometry plane
  obtain ⟨p,⟨a,b,z⟩,_⟩ := faces_from_edges plane (Grid.simple valid).1 regular h (f 0)
  have good : H.Proper 4 (p ∘ f) := by
    rintro u v ⟨e,m⟩
    exact a _ _ ⟨e,by rw [t,m];rfl⟩
  have w : induced (p ∘ f) = d := by
    rw [← z]
    funext e
    exact (ink_at (c := p) (show plane.dual.ends e = s(f (pairs e).1,f (pairs e).2) from t e)).symm
  have eq (c : F → Fin 4) : ink H c = induced c := by
    funext e
    exact ink_at (show H.ends e = s((pairs e).1,(pairs e).2) from rfl)
  have j : H.Connected := (geometry plane).iso.symm.some.connected plane.dual_connected
  refine ⟨_,⟨good,b,w⟩,fun c m => unique_ink j m.1 good ?_ (m.2.1.trans b.symm)⟩
  rw [eq,eq,w,m.2.2]

theorem hamilton_claim_false : ¬HamiltonClaim := by
  intro h
  obtain ⟨s,c,t,p,n⟩ := Grid.tutte_counter.1
  exact n (h _ s p c t)

end Xu.Figure612
