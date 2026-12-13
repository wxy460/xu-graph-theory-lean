import XuGraph.Chapter06.Chromatic
import XuGraph.Chapter01.LongPaths
import XuGraph.Chapter01.Topological

namespace Xu
variable {V E : Type*} {D : DGraph V E} {x y : V} {k : ℕ}

theorem Chain.shorter {R : E → V → V → Prop} (p : Chain R x y) (s : p.Simple) (h : k ≤ p.length) :
    ∃ u, ∃ q : Chain R u y, q.Simple ∧ q.length = k := by
  induction p with
  | nil =>
    exact ⟨_,.nil _,s,(Nat.eq_zero_of_le_zero h).symm⟩
  | cons e a p ih =>
    rcases h.eq_or_lt with u|u
    · exact ⟨_,.cons e a p,s,u.symm⟩
    exact ih (List.nodup_cons.mp s).2 (Nat.le_of_lt_succ u)

namespace DGraph
open Finset
open scoped Classical

def falling (D : DGraph V E) (f : V → ℕ) : Set (V × V) :=
  {p | D.Arc p.1 p.2 ∧ f p.2 < f p.1}

theorem maximal_falling [Finite V] (D : DGraph V E) :
    ∃ f, ∀ g, D.falling f ⊆ D.falling g → D.falling g ⊆ D.falling f := by
  obtain ⟨_,⟨f,rfl⟩,t⟩ := (Set.toFinite (Set.range D.falling)).exists_maximal
    ⟨_,fun _ => 0,rfl⟩
  exact ⟨f,fun g => t (Set.mem_range_self g)⟩

def Falls (f : V → ℕ) (p : D.DirectedWalk x y) :=
  p.vertices.Pairwise fun a b => f b < f a

theorem Falls.simple {f : V → ℕ} {p : D.DirectedWalk x y} (h : Falls f p) : p.Simple :=
  List.Pairwise.imp (S := fun a b => a ≠ b) (fun i e => (ne_of_lt i) (congrArg f e.symm)) h

theorem Falls.before {f : V → ℕ} {z : V} {p : D.DirectedWalk x y} (h : Falls f p)
    {e : E} (a : D.ends e = (z,x)) (d : f x < f z) :
    Falls f (D := D) (.cons e a p) := by
  refine List.pairwise_cons.mpr ⟨?_,h⟩
  intro w m
  have n := p.first_tail
  unfold Falls at h
  rw [n,List.pairwise_cons] at h
  rw [n] at m
  rcases List.mem_cons.mp m with rfl|m
  · exact d
  exact (h.1 w m).trans d

def Height (D : DGraph V E) (f : V → ℕ) (x : V) (k : ℕ) :=
  (∃ y, ∃ p : D.DirectedWalk x y, Falls f p ∧ p.length = k) ∧
  ∀ ⦃y⦄ (p : D.DirectedWalk x y), Falls f p → p.length ≤ k

theorem height_exists [Fintype V] (D : DGraph V E) (f : V → ℕ) (x : V) :
    ∃ k, D.Height f x k := by
  let L := (range D.order).filter fun n => ∃ y, ∃ p : D.DirectedWalk x y, Falls f p ∧ p.length = n
  have mem {y} (p : D.DirectedWalk x y) (h : Falls f p) : p.length ∈ L := by
    have l := List.Nodup.length_le_card h.simple
    rw [Chain.length_vertices] at l
    exact mem_filter.mpr ⟨mem_range.mpr l,y,p,h,rfl⟩
  obtain ⟨m,j,k⟩ := L.exists_max_image id
    ⟨_,mem (.nil x) (List.pairwise_singleton _ _)⟩
  exact ⟨m,(mem_filter.mp j).2,fun _ p t => k _ (mem p t)⟩

theorem Height.decrease {f g : V → ℕ} (h : ∀ x, D.Height f x (g x)) :
    D.falling f ⊆ D.falling g := by
  rintro ⟨x,y⟩ ⟨⟨e,a⟩,l⟩
  obtain ⟨z,p,m,t⟩ := (h y).1
  exact ⟨⟨e,a⟩,t ▸ (h x).2 (.cons e a p) (m.before a l)⟩

theorem Height.separates {f g : V → ℕ} (h : ∀ x, D.Height f x (g x))
    (m : ∀ u, D.falling f ⊆ D.falling u → D.falling u ⊆ D.falling f)
    (t : D.Arc x y) (d : x ≠ y) : g x ≠ g y := by
  intro e
  let u z := 2 * g z + if z = x then 1 else 0
  have i := Height.decrease h
  have l : D.falling g ⊆ D.falling u := by
    intro q p
    refine ⟨p.1,?_⟩
    have := p.2
    unfold u
    split <;> split <;> omega
  have a : (x,y) ∈ D.falling u := ⟨t,by change u y < u x; simp [u,d.symm,e]⟩
  exact e.symm.not_lt (i (m u (i.trans l) a)).2

theorem path_or_colors [Finite V] (l : D.underlying.Loopless) (k : ℕ) :
    D.underlying.Colorable k ∨
      ∃ x y, ∃ p : D.DirectedWalk x y, p.Simple ∧ p.Path ∧ p.length = k := by
  letI := Fintype.ofFinite V
  obtain ⟨f,m⟩ := D.maximal_falling
  choose g h using D.height_exists f
  by_cases b : ∀ v, g v < k
  · refine .inl ⟨fun v => ⟨g v,b v⟩,?_⟩
    intro x y e a
    have d := l.ne e
    rcases (D.underlying_adj x y).mp e with t|t
    · exact Height.separates h m t d (congrArg Fin.val a)
    exact Height.separates h m t d.symm (congrArg Fin.val a.symm)
  push Not at b
  obtain ⟨v,t⟩ := b
  obtain ⟨w,p,a,z⟩ := (h v).1
  obtain ⟨x,q,n,c⟩ := p.shorter a.simple (t.trans z.ge)
  exact .inr ⟨x,w,q,n,q.simple_path D.compatible n,c⟩

theorem gallai_roy [Finite V] (h : D.underlying.HasChromaticNumber k) :
    ∃ x y, ∃ p : D.DirectedWalk x y, p.Simple ∧ p.Path ∧ p.length = k-1 := by
  refine (path_or_colors (UGraph.Colorable.loopless h.1) (k-1)).resolve_left ?_
  intro a
  have := h.2 a
  have := h.pos
  omega

end DGraph
end Xu
