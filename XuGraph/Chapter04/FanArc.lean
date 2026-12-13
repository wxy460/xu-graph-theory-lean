import XuGraph.Chapter04.BetweenTips

namespace Xu.Chain
open Finset
open scoped Classical
variable {V E : Type*} {R : E → V → V → Prop} {x y z : V}
    {A T M : Finset V} {l r : List V}

theorem tail_split (p : Chain R x y) (w : p.vertices.tail = l ++ r) :
    ∃ a, ∃ q : Chain R x a, ∃ s : Chain R a y, q.vertices.tail = l ∧ s.vertices.tail = r := by
  induction l generalizing x with
  | nil => exact ⟨_,.nil _,p,rfl,w⟩
  | cons a l ih =>
    cases p with
    | nil => simp [vertices] at w
    | @cons x b y e m p =>
      change p.vertices = a :: (l ++ r) at w
      rw [p.first_tail,List.cons.injEq] at w
      obtain ⟨z,q,s,u,v⟩ := ih p w.2
      refine ⟨z,.cons e m q,s,?_,v⟩
      change q.vertices = a :: l
      rw [q.first_tail,u,w.1]

theorem tail_end (p : Chain R x y) (h : p.vertices.tail = l ++ [z]) : y = z := by
  have t := congrArg List.length h
  rw [List.length_tail,p.length_vertices,List.length_append,List.length_singleton] at t
  rw [p.last_of_tail (by omega)] at h
  simpa using congrArg List.getLast? h

def RoundOn (R : E → V → V → Prop) (A : Finset V) :=
  ∃ x, ∃ p : Chain R x x, p.vertices.tail.Nodup ∧ p.vertices.tail.toFinset = A

theorem turn (p : Chain R x x) (h : p.vertices.tail = l ++ r) :
    ∃ y, ∃ q : Chain R y y, q.vertices.tail = r ++ l := by
  obtain ⟨y,u,v,a,b⟩ := p.tail_split h
  exact ⟨y,v.append u,by rw [tail_append,b,a]⟩

theorem tail_arc (p : Chain R x x) {a b : V} {u v w : List V}
    (h : p.vertices.tail = u ++ a :: (v ++ b :: w)) :
    ∃ q : Chain R b a, q.vertices = b :: (w ++ u ++ [a]) := by
  have r : p.vertices.tail = (u ++ [a]) ++ (v ++ b :: w) := by simp [h]
  obtain ⟨z,s,t,i,j⟩ := p.tail_split r
  obtain rfl : z = a := s.tail_end i
  have f : t.vertices.tail = (v ++ [b]) ++ w := by simp [j]
  obtain ⟨z,l,m,c,d⟩ := t.tail_split f
  obtain rfl : z = b := l.tail_end c
  refine ⟨m.append s,?_⟩
  rw [(m.append s).first_tail,tail_append,i,d,List.append_assoc]

theorem RoundOn.keep (p : RoundOn R A) (a : T ⊆ A) (b : M ⊆ A)
    (dis : Disjoint T M) (t : 2 ≤ T.card) (h : M.card < T.card) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ q : Chain R v u,
      q.Simple ∧ q.vertices.toFinset ⊆ A ∧ T ∪ M ⊆ q.vertices.toFinset := by
  obtain ⟨x,p,d,rfl⟩ := p
  obtain ⟨s,r,eq,m⟩ := BetweenTips.linear_or_turn d a b dis t h
  obtain ⟨y,z,r1⟩ := p.turn eq
  have perm : (r ++ s).Perm p.vertices.tail := by rw [eq];exact List.perm_append_comm
  have n := perm.nodup_iff.mpr d
  obtain ⟨i,u,j,v,l,w,c,e,g⟩ := m
  obtain ⟨q,hq⟩ := z.tail_arc (r1.trans w)
  have perm' : (j ++ q.vertices).Perm p.vertices.tail := by
    rw [hq,List.append_assoc]
    refine List.Perm.trans ?_ perm
    rw [w]
    have f := List.perm_append_comm (l₁ := i ++ [u]) (l₂ := j ++ v :: l)
    simpa using f.symm
  have nd := perm'.nodup_iff.mpr d
  have vq : v ≠ u := by
    rw [hq] at nd
    have k := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    rintro rfl
    exact k (by simp)
  refine ⟨u,c,v,e,vq.symm,q,(List.nodup_append.mp nd).2.1,?_,?_⟩
  · intro a m
    exact List.mem_toFinset.mpr (perm'.mem_iff.mp (List.mem_append_right _ (List.mem_toFinset.mp m)))
  intro w m
  have i := mem_union.mp m
  have j' := perm'.mem_iff.mpr (List.mem_toFinset.mp (i.elim (fun l => a l) (fun l => b l)))
  exact List.mem_toFinset.mpr ((List.mem_append.mp j').resolve_left fun l =>
    i.elim (g w l).1 (g w l).2)

end Xu.Chain
