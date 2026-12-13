import XuGraph.Chapter07.BoxSplice
import XuGraph.Chapter01.CartesianIso

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

theorem spanning_path (s : G.Simple) (p : G.Walk x y) (a : G.Adj x y)
    (d : p.Simple) (h : ∀ v, v ∈ p.vertices) (q : H.Walk u v) (n : q.Simple) :
    ∃ r : (G.cartesian H).Walk (x,u) (y,u), r.Simple ∧
      ∀ b : V × W, b ∈ r.vertices ↔ b.2 ∈ q.vertices := by
  induction q generalizing x y with
  | nil u =>
    obtain ⟨r,j,f⟩ := layer H u p d
    exact ⟨r,j,fun b => by rw [f];simp [Chain.vertices,h]⟩
  | @cons u v w e t q ih =>
    cases p with
    | nil x => exact ((G.toSimpleGraph s).loopless.irrefl x a).elim
    | @cons x z y g b p =>
      obtain ⟨new,m⟩ := List.nodup_cons.mp n
      obtain ⟨other,f,l⟩ := other_side p a d h
      obtain ⟨r,j,k⟩ := ih other ⟨g,b⟩ f l m
      exact join_layers (p := p) (q := q) r j k e t new d h

def Trace (G : UGraph V E) := ∃ x y, Chain.HamiltonPath G.step x y

theorem trace (a : G.Hamiltonian) : Trace G := by
  obtain ⟨x,y,h,_⟩ := Decision.tour_of_hamilton (S := G.step) (ends := G.ends) (fun _ _ _ k => k) a
  exact ⟨x,y,(Decision.span_iff (S := G.step) (ends := G.ends) (fun _ _ _ k => k)).mp h⟩

theorem tour (s : G.Simple) (a : G.Hamiltonian) (b : Trace H) :
    Decision.Tour (G.cartesian H).Adj := by
  obtain ⟨x,y,h,e⟩ := Decision.tour_of_hamilton (S := G.step) (ends := G.ends) (fun _ _ _ k => k) a
  obtain ⟨p,⟨_,j⟩,n⟩ := (Decision.span_iff (ends := G.ends) (S := G.step) (fun _ _ _ k => k)).mp h
  obtain ⟨u,v,q,⟨_,i⟩,m⟩ := b
  obtain ⟨r,d,f⟩ := spanning_path s p (G.adj_symm e) n j q m
  refine ⟨(x,u),(y,u),?_,(G.cartesian_adj H _ _).mpr (.inl ⟨e,rfl⟩)⟩
  have c : Chain.Compatible (G.cartesian H).step (G.cartesian H).ends := fun _ _ _ k => k
  exact (Decision.span_iff c).mpr ⟨r,⟨r.simple_path c d,fun z => (f z).mpr (i z.2)⟩,d⟩

theorem swap (a : Decision.Tour (G.cartesian H).Adj) : Decision.Tour (H.cartesian G).Adj := by
  have step (x y : V × W) (k : (G.cartesian H).Adj x y) :
      (H.cartesian G).Adj x.swap y.swap := by
    rw [G.cartesian_adj] at k
    rw [H.cartesian_adj]
    exact k.elim (fun i => .inr i.symm) (fun i => .inl i.symm)
  obtain ⟨x,y,⟨p,n,h⟩,g⟩ := a
  obtain ⟨q,m,_⟩ := p.map_vertices (T := fun _ : Unit => (H.cartesian G).Adj)
    Prod.swap (fun _ a b r => ⟨(),step a b r⟩)
  refine ⟨x.swap,y.swap,⟨q,?_,?_⟩,step _ _ g⟩
  · rw [Chain.Simple,m]
    exact List.Nodup.map Prod.swap_injective n
  intro z
  rw [m]
  exact List.mem_map.mpr ⟨z.swap,h _,rfl⟩

variable [Fintype V] [Fintype W]

theorem at_least_three (s : G.Simple) (a : G.Hamiltonian) : 3 ≤ Fintype.card V := by
  obtain ⟨x,p,c⟩ := a
  exact c.length_eq ▸ G.simple_cycle_lower s p c.1

theorem hamilton (s : G.Simple) (t : H.Simple)
    (h : (G.Hamiltonian ∧ Trace H) ∨ (Trace G ∧ H.Hamiltonian)) :
    (G.cartesian H).Hamiltonian := by
  haveI := G.vertices
  haveI := H.vertices
  have ne : (G.cartesian H).order ≠ 2 := by
    rw [UGraph.order,Fintype.card_prod]
    rcases h with ⟨a,_⟩|⟨_,b⟩
    · have := Nat.le_mul_of_pos_right (Fintype.card V) (Fintype.card_pos (α := W))
      have := at_least_three s a
      omega
    · have := Nat.le_mul_of_pos_left (Fintype.card W) (Fintype.card_pos (α := V))
      have := at_least_three t b
      omega
  apply (Decision.undirected _ ne).mpr
  exact h.elim (fun a => tour s a.1 a.2) (fun b => swap (tour t b.2 b.1))

theorem hamilton_both (s : G.Simple) (t : H.Simple) (a : G.Hamiltonian) (b : H.Hamiltonian) :
    (G.cartesian H).Hamiltonian := hamilton s t (.inl ⟨a,trace b⟩)

end Boxes

end
end Xu
