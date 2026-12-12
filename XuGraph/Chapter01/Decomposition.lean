import XuGraph.Chapter01.EndVertices
import Mathlib.Data.Fin.VecNotation

namespace Xu
variable {V E : Type*} {R : E → V → V → Prop} {x y z : V}

namespace Chain

theorem contains_path {ends : E → Sym2 V} (ok : Compatible R ends) (p : Chain R x y) :
    ∃ q : Chain R x y, q.Trail ∧ q.Path ∧ q.Simple ∧
      q.vertices.Sublist p.vertices ∧ q.edges.Sublist p.edges := by
  obtain ⟨q,nd,v,e⟩ := p.erase_repetitions
  have path := q.simple_path ok nd
  exact ⟨q,path.1,path,nd,v,e⟩

theorem split_at (p : Chain R x y) (hz : z ∈ p.vertices) :
    ∃ l : Chain R x z, ∃ r : Chain R z y,
      l.vertices.Sublist p.vertices ∧ r.vertices.Sublist p.vertices ∧
      p.edges = l.edges ++ r.edges := by
  induction p with
  | nil a =>
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨.nil _,.nil _,.refl _,.refl _,rfl⟩
  | @cons a b c e h p ih =>
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨.nil _,.cons e h p,(List.nil_sublist _).cons₂ _,.refl _,rfl⟩
    obtain ⟨l,r,u,v,eq⟩ := ih hz
    exact ⟨.cons e h l,r,u.cons₂ _,List.sublist_cons_of_sublist _ v,congrArg (List.cons e) eq⟩

structure LoopPart (R : E → V → V → Prop) where
  base : V
  walk : Chain R base base

def LoopPart.edges (c : LoopPart R) := c.walk.edges

def LoopPart.Reduced (c : LoopPart R) := 0 < c.walk.length ∧ c.walk.vertices.tail.Nodup

theorem LoopPart.cycle (c : LoopPart R) (red : c.Reduced) (nd : c.edges.Nodup) :
    c.walk.Cycle := ⟨rfl,nd,(List.dropLast_sublist _).nodup red.2⟩

theorem extract_loops (p : Chain R x y) :
    ∃ q : Chain R x y, ∃ L : List (LoopPart R), q.Simple ∧ (∀ c ∈ L, c.Reduced) ∧
      p.edges.Perm (q.edges ++ L.flatMap LoopPart.edges) := by
  induction p with
  | nil a => exact ⟨.nil _,[],List.nodup_singleton _,by simp,.refl _⟩
  | @cons a b d e step p ih =>
    obtain ⟨q,L,nd,red,perm⟩ := ih
    by_cases seen : a ∈ q.vertices
    · obtain ⟨l,r,u,v,eq⟩ := q.split_at seen
      let c : LoopPart R := ⟨a,.cons e step l⟩
      have good : c.Reduced := ⟨Nat.succ_pos _,u.nodup nd⟩
      refine ⟨r,c :: L,v.nodup nd,?_,?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl|hs
        · exact good
        exact red s hs
      · rw [eq] at perm
        change (e :: p.edges).Perm (r.edges ++ ((e :: l.edges) ++ L.flatMap LoopPart.edges))
        rw [← List.append_assoc]
        exact (perm.cons e).trans (List.Perm.append_right (L.flatMap LoopPart.edges)
          (List.perm_append_comm (l₁ := e :: l.edges) (l₂ := r.edges)))
    exact ⟨.cons e step q,L,List.nodup_cons.mpr ⟨seen,nd⟩,red,perm.cons e⟩

theorem decompose (p : Chain R x x) :
    ∃ L : List (LoopPart R), (∀ c ∈ L, c.Reduced) ∧ p.edges.Perm (L.flatMap LoopPart.edges) := by
  obtain ⟨q,L,nd,red,perm⟩ := p.extract_loops
  have zero : q.edges = [] := by
    apply List.length_eq_zero_iff.mp
    exact Nat.eq_zero_of_not_pos fun pos => q.simple_endpoints nd pos rfl
  rw [zero,List.nil_append] at perm
  exact ⟨L,red,perm⟩

theorem circuit_cycles (p : Chain R x x) (h : p.Trail) :
    ∃ L : List (LoopPart R), (∀ c ∈ L, 0 < c.walk.length ∧ c.walk.Cycle) ∧
      L.Pairwise (fun a b => a.edges.Disjoint b.edges) ∧
      p.edges.Perm (L.flatMap LoopPart.edges) := by
  obtain ⟨L,red,perm⟩ := p.decompose
  obtain ⟨each,pair⟩ := List.nodup_flatMap.mp (perm.nodup_iff.mp h)
  exact ⟨L,fun c hc => ⟨(red c hc).1,c.cycle (red c hc) (each c hc)⟩,pair,perm⟩

end Chain
namespace DGraph

variable (D : DGraph V E)

abbrev LoopPart := Chain.LoopPart (fun e a b => D.ends e = (a,b))

theorem head_sequence (p : D.DirectedWalk x y) :
    p.vertices = x :: p.edges.map D.head := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [Chain.vertices,Chain.edges,ih,head,h]

theorem closed_walk_cycles (p : D.DirectedWalk x x) :
    ∃ L : List D.LoopPart, (∀ c ∈ L, 0 < c.walk.length ∧ c.walk.Cycle) ∧
      p.edges.Perm (L.flatMap Chain.LoopPart.edges) := by
  obtain ⟨L,red,perm⟩ := p.decompose
  refine ⟨L,fun c hc => ⟨(red c hc).1,c.cycle (red c hc) ?_⟩,perm⟩
  have nd := (red c hc).2
  rw [D.head_sequence,List.tail_cons] at nd
  exact List.Nodup.of_map D.head nd

theorem telescoping (f : V → ℤ) (p : D.DirectedWalk x y) :
    (p.edges.map (fun a => f (D.tail a) - f (D.head a))).sum = f x - f y := by
  induction p with
  | nil => simp [Chain.edges]
  | cons e h p ih =>
    rw [Chain.edges,List.map_cons,List.sum_cons,ih]
    simp [tail,head,h]

theorem loop_sum (f : V → ℤ) (L : List D.LoopPart) :
    ((L.flatMap Chain.LoopPart.edges).map
      (fun a => f (D.tail a) - f (D.head a))).sum = 0 := by
  induction L with
  | nil => simp
  | cons c _ ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,Chain.LoopPart.edges,D.telescoping,ih]
    simp

end DGraph

namespace SharedArc

def D : DGraph (Fin 3) (Fin 4) := ⟨inferInstance,![(0,1),(1,0),(1,2),(2,0)]⟩

def walk : D.DirectedWalk 0 0 :=
  .cons (y := 1) 0 (by decide) (.cons (y := 0) 1 (by decide)
  (.cons (y := 1) 0 (by decide) (.cons (y := 2) 2 (by decide)
  (.cons 3 (by decide) (.nil 0)))))

theorem no_disjoint_cover :
    ¬∃ L : List D.LoopPart, (∀ c ∈ L, c.walk.Circuit) ∧
      L.Pairwise (fun a b => a.edges.Disjoint b.edges) ∧
      (L.flatMap Chain.LoopPart.edges).toFinset = walk.edges.toFinset := by
  rintro ⟨L,each,pair,cover⟩
  have nd : (L.flatMap Chain.LoopPart.edges).Nodup :=
    List.nodup_flatMap.mpr ⟨fun c hc => (each c hc).2,pair⟩
  have perm : (L.flatMap Chain.LoopPart.edges).Perm [0,1,2,3] :=
    List.perm_of_nodup_nodup_toFinset_eq nd (by decide) (cover.trans (by decide))
  let f : Fin 3 → ℤ := fun x => if x = 0 then 1 else 0
  have zero := D.loop_sum f L
  rw [(perm.map _).sum_eq] at zero
  exact (by decide : ¬((([0,1,2,3] : List (Fin 4)).map
    (fun a => f (D.tail a) - f (D.head a))).sum = 0)) zero

end SharedArc
end Xu
