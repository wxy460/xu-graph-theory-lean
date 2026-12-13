import XuGraph.Chapter01.Cartesian
import XuGraph.Chapter01.HamiltonDecision
import XuGraph.Chapter01.Fan
import XuGraph.Chapter01.ChainMap
import XuGraph.Chapter01.GirthFour

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

theorem layer (H : UGraph W F) (u : W) (p : G.Walk x y) (h : p.Simple) :
    ∃ q : (G.cartesian H).Walk (x,u) (y,u), q.Simple ∧
      ∀ b : V × W, b ∈ q.vertices ↔ b.1 ∈ p.vertices ∧ b.2 = u := by
  have f : Function.Injective (fun a : V => (a,u)) := fun _ _ i => congrArg Prod.fst i
  obtain ⟨q,t,_⟩ := p.map_vertices (T := (G.cartesian H).step) (fun a => (a,u))
    (fun e a b he => (G.cartesian_adj H _ _).mpr (.inl ⟨⟨e,he⟩,rfl⟩))
  refine ⟨q,show q.vertices.Nodup by rw [t]; exact List.Nodup.map f h,?_⟩
  rintro ⟨a,b⟩
  simp [t,eq_comm]

theorem other_side (p : G.Walk z y) (a : G.Adj x y) (d : (x :: p.vertices).Nodup)
    (h : ∀ v, v ∈ x :: p.vertices) :
    ∃ q : G.Walk x z, q.Simple ∧ ∀ v, v ∈ q.vertices := by
  have sym : ∀ ⦃e a b⦄, G.step e a b → G.step e b a := fun _ _ _ s => s.trans Sym2.eq_swap
  obtain ⟨e,he⟩ := a
  refine ⟨.cons e he (p.reverse sym),?_,?_⟩
  · rw [Chain.Simple,Chain.vertices,p.reverse_vertices,List.nodup_cons,List.nodup_reverse,
      List.mem_reverse]
    exact List.nodup_cons.mp d
  · intro v
    rw [Chain.vertices,p.reverse_vertices,List.mem_cons,List.mem_reverse]
    exact List.mem_cons.mp (h v)

theorem join_layers {p : G.Walk z y} {q : H.Walk v w}
    (l : (G.cartesian H).Walk (x,v) (z,v)) (s : l.Simple)
    (cover : ∀ b : V × W, b ∈ l.vertices ↔ b.2 ∈ q.vertices)
    (f : F) (step : H.step f u v) (new : u ∉ q.vertices)
    (nd : (x :: p.vertices).Nodup) (h : ∀ a, a ∈ x :: p.vertices) :
    ∃ r : (G.cartesian H).Walk (x,u) (y,u), r.Simple ∧
      ∀ b : V × W, b ∈ r.vertices ↔ b.2 ∈ u :: q.vertices := by
  obtain ⟨t,nt,mt⟩ := layer H u p (List.nodup_cons.mp nd).2
  have fromU (a : V) : (G.cartesian H).step (.inr (a,f)) (a,u) (a,v) := by
    change (H.ends f).map (fun b => (a,b)) = _
    rw [show H.ends f = s(u,v) from step]
    rfl
  let j := l.append (.cons (.inr (z,f)) ((fromU z).trans Sym2.eq_swap) t)
  have eq : j.vertices = l.vertices ++ t.vertices := by
    unfold j
    rw [Chain.append_vertices_full]
    rfl
  refine ⟨.cons (.inr (x,f)) (fromU x) j,?_,?_⟩
  · rw [Chain.Simple,Chain.vertices,eq,List.nodup_cons,List.nodup_append]
    refine ⟨?_,s,nt,?_⟩
    · simp only [List.mem_append,cover,mt]
      exact fun m => m.elim new (fun a => (List.nodup_cons.mp nd).1 a.1)
    intro a ha b hb i
    subst b
    exact new (((mt a).mp hb).2 ▸ (cover a).mp ha)
  · rintro ⟨a,b⟩
    simp only [Chain.vertices,eq,List.mem_cons,List.mem_append,cover,mt,Prod.mk.injEq]
    have k := List.mem_cons.mp (h a)
    tauto

end Boxes

end
end Xu
