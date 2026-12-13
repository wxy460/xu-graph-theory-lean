import XuGraph.Chapter07.ProductAction
import XuGraph.Chapter01.BipartiteCriterion
import XuGraph.Chapter01.EulerCriteria

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

theorem connected (a : G.Connected) (b : H.Connected) : (G.cartesian H).Connected := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  apply Relation.ReflTransGen.trans (b := (y,u))
  · exact (a x y).lift (fun z => (z,u)) (fun _ _ s =>
      (G.cartesian_adj H _ _).mpr (.inl ⟨s,rfl⟩))
  · exact (b u v).lift (fun z => (y,z)) (fun _ _ s =>
      (G.cartesian_adj H _ _).mpr (.inr ⟨rfl,s⟩))

theorem strong (a : D.Strong) (b : J.Strong) : (D.cartesian J).Strong := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  apply Relation.ReflTransGen.trans (b := (y,u))
  · exact (a x y).lift (fun z => (z,u)) (fun _ _ s =>
      (D.cartesian_arc J _ _).mpr (.inl ⟨s,rfl⟩))
  · exact (b u v).lift (fun z => (y,z)) (fun _ _ s =>
      (D.cartesian_arc J _ _).mpr (.inr ⟨rfl,s⟩))

theorem simple (s : D.Simple) (t : J.Simple) : (D.cartesian J).Simple := by
  constructor
  · rintro (⟨e,x⟩|⟨u,f⟩) h
    · exact s.1 e (congrArg Prod.fst h)
    · exact t.1 f (congrArg Prod.snd h)
  rintro (⟨e,x⟩|⟨u,f⟩) (⟨g,y⟩|⟨v,h⟩) eq
  · rw [DGraph.cartesian] at eq
    simp only [Prod.mk.injEq] at eq
    exact congrArg Sum.inl (Prod.ext (s.2 (Prod.ext eq.1.1 eq.2.1)) eq.1.2)
  · exact (s.1 e ((congrArg (fun i : (V × W) × V × W => i.1.1) eq).trans
      (congrArg (fun i : (V × W) × V × W => i.2.1) eq).symm)).elim
  · exact (t.1 f ((congrArg (fun i : (V × W) × V × W => i.1.2) eq).trans
      (congrArg (fun i : (V × W) × V × W => i.2.2) eq).symm)).elim
  · rw [DGraph.cartesian] at eq
    simp only [Prod.mk.injEq] at eq
    exact congrArg Sum.inr (Prod.ext eq.1.1 (t.2 (Prod.ext eq.1.2 eq.2.2)))

theorem transitive (a : D.VertexTransitive) (b : J.VertexTransitive) :
    (D.cartesian J).VertexTransitive := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  obtain ⟨p,i⟩ := a x y
  obtain ⟨q,j⟩ := b u v
  refine ⟨⟨Equiv.prodCongr p.val q.val,fun m l => ?_⟩,Prod.ext i j⟩
  rw [DGraph.cartesian_arc,DGraph.cartesian_arc]
  exact or_congr (and_congr (p.property _ _) q.val.injective.eq_iff.symm)
    (and_congr p.val.injective.eq_iff.symm (q.property _ _))

theorem bipartite (a : G.Bipartite) (b : H.Bipartite) : (G.cartesian H).Bipartite := by
  obtain ⟨p,hp,kp⟩ := a
  obtain ⟨q,hq,kq⟩ := b
  refine ⟨fun z => xor (p z.1) (q z.2),?_,?_⟩
  · intro c
    obtain ⟨i,f⟩ := hp c
    obtain ⟨j,g⟩ := hq false
    exact ⟨(i,j),by simp [f,g]⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    rw [UGraph.cartesian_adj] at h
    dsimp only at h ⊢
    rcases h with ⟨e,rfl⟩ | ⟨rfl,e⟩
    · have ne := kp _ _ e
      revert ne; generalize p x = r, p y = s, q u = t; revert r s t; decide
    · have ne := kq _ _ e
      revert ne; generalize q u = r, q v = s, p x = t; revert r s t; decide

theorem directed_bipartite (a : D.Bipartite) (b : J.Bipartite) : (D.cartesian J).Bipartite := by
  obtain ⟨p,s,c⟩ := bipartite a b
  refine ⟨p,s,fun x y h => c x y ?_⟩
  rw [UGraph.cartesian_adj,DGraph.underlying_adj,DGraph.underlying_adj]
  rw [DGraph.underlying_adj,DGraph.Adj,DGraph.cartesian_arc,DGraph.cartesian_arc] at h
  unfold DGraph.Adj
  grind

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

theorem regular (a : G.Regular m) (b : H.Regular n) : (G.cartesian H).Regular (m+n) := by
  rintro ⟨x,y⟩
  rw [G.cartesian_degree,a x,b y]

theorem directed_regular (a : D.Regular m) (b : J.Regular n) :
    (D.cartesian J).Regular (m+n) := by
  rintro ⟨x,y⟩
  obtain ⟨o,i⟩ := D.cartesian_degrees J x y
  rw [o,i,(a x).1,(b y).1,(a x).2,(b y).2]
  exact ⟨rfl,rfl⟩

theorem euler (a : G.Eulerian) (b : H.Eulerian) : (G.cartesian H).Eulerian := by
  obtain ⟨c,d⟩ := G.euler_iff.mp a
  obtain ⟨f,g⟩ := H.euler_iff.mp b
  refine (G.cartesian H).euler_iff.mpr ⟨connected c f,?_⟩
  rintro ⟨x,y⟩
  rw [G.cartesian_degree]
  exact (d x).add (g y)

theorem directed_euler (a : D.Eulerian) (b : J.Eulerian) : (D.cartesian J).Eulerian := by
  obtain ⟨c,d⟩ := D.euler_iff.mp a
  obtain ⟨f,g⟩ := J.euler_iff.mp b
  have i := strong ((D.balanced_strong d).mpr c) ((J.balanced_strong g).mpr f)
  refine (D.cartesian J).euler_iff.mpr ⟨(D.cartesian J).strong_connected i,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨o,l⟩ := D.cartesian_degrees J x y
  rw [DGraph.BalancedAt,o,l]
  exact congrArg₂ (·+·) (d x) (g y)

end Boxes

end
end Xu
