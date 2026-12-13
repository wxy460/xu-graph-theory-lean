import XuGraph.Chapter04.PrescribedVertices
import XuGraph.Chapter01.Fan

namespace Xu.Chain
variable {V E : Type*} {R : E → V → V → Prop} {x y z a b u v : V}

def Follows : {i j : V} → Chain R i j → V → V → Prop
  | _, _, .nil _, _, _ => False
  | i, _, @cons _ _ _ _ t _ _ _ q, a, b => (i = a ∧ t = b) ∨ q.Follows a b

theorem follows_append (l : Chain R x y) (r : Chain R y z) :
    (l.append r).Follows a b ↔ l.Follows a b ∨ r.Follows a b := by
  induction l with
  | nil => simp [append,Follows]
  | cons e h l ih => simp only [append,Follows,ih,or_assoc]

theorem follows_tail {p : Chain R x y} (h : p.Follows a b) : b ∈ p.vertices.tail := by
  induction p with
  | nil => exact h.elim
  | @cons i j k e m q ih =>
    change b ∈ q.vertices
    rcases h with ⟨_,rfl⟩|t
    · exact q.start_mem
    exact List.mem_of_mem_tail (ih t)

theorem follows_from (p : Chain R x y) (m : a ∈ p.vertices) (d : a ≠ y) :
    ∃ b, p.Follows a b := by
  induction p with
  | nil => exact (d (List.mem_singleton.mp m)).elim
  | @cons i j k e t q ih =>
    rcases List.mem_cons.mp m with rfl | r
    · exact ⟨j,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨b,h⟩ := ih r d
    exact ⟨b,.inr h⟩

theorem follows_cycle (p : Chain R x x) (m : a ∈ p.vertices.tail) :
    ∃ b, p.Follows a b := by
  by_cases t : a = x
  · subst a
    cases p with
    | nil => cases m
    | @cons i j k e w q => exact ⟨j,.inl ⟨rfl,rfl⟩⟩
  exact p.follows_from (List.mem_of_mem_tail m) t

theorem follows_cut {p : Chain R x y} (h : p.Follows a b) :
    ∃ (l : Chain R x a) (r : Chain R b y) (e : E) (t : R e a b),
      p = l.append (.cons e t r) := by
  induction p with
  | nil => exact h.elim
  | @cons i j k e m q ih =>
    rcases h with ⟨rfl,rfl⟩|w
    · exact ⟨.nil _,q,e,m,rfl⟩
    obtain ⟨l,r,f,t,rfl⟩ := ih w
    exact ⟨.cons e m l,r,f,t,rfl⟩

theorem open_ring {p : Chain R x x} (h : p.Follows a b) :
    ∃ q : Chain R b a, q.vertices.Perm p.vertices.tail ∧
      ∀ i j, p.Follows i j → i ≠ a ∨ j ≠ b → q.Follows i j := by
  obtain ⟨l,r,e,t,rfl⟩ := follows_cut h
  refine ⟨r.append l,?_,fun i j f d => ?_⟩
  · rw [append_vertices_full,tail_append]
    exact List.perm_append_comm
  rw [follows_append] at f ⊢
  rcases f with s|⟨rfl,rfl⟩|s
  · exact .inr s
  · exact (d.elim (· rfl) (· rfl)).elim
  exact .inl s

theorem same_previous {p : Chain R x x} (n : p.vertices.tail.Nodup)
    (h : p.Follows a b) (k : p.Follows u b) : a = u := by
  by_contra d
  obtain ⟨q,w,t⟩ := open_ring h
  exact (q.simple_tail (w.nodup_iff.mpr n)).1 (follows_tail (t _ _ k (.inl (Ne.symm d))))

theorem turn_segment {p : Chain R x x} (h : p.Follows a b) (k : p.Follows u v)
    (d : b ≠ v) (sym : ∀ ⦃e i j⦄, R e i j → R e j i)
    {f : E} (t : R f b v) :
    ∃ q : Chain R u a, q.vertices.Perm p.vertices.tail := by
  obtain ⟨q,w,i⟩ := open_ring h
  obtain ⟨l,r,e,m,rfl⟩ := follows_cut (i _ _ k (.inr d.symm))
  refine ⟨(l.reverse sym).append (.cons f t r),List.Perm.trans ?_ w⟩
  rw [append_vertices_full,append_vertices_full,reverse_vertices]
  exact List.Perm.append_right _ (List.reverse_perm _)

end Xu.Chain
