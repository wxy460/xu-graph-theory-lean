import XuGraph.Chapter03.DMPPlaces

namespace Xu.DMP
open Set List
variable {s : Stage} {p r : Route} {n : ℕ} {e : Edge} {g : Set Edge}

structure Insertion (s : Stage) (p : Route) (n : ℕ) where
  r : Route
  picked : s.faces[n]? = some r
  j : s.Pieces
  eligible : pins j ⊆ nodes r
  forced : ∀ b ∈ s.branches, b.places.length = 1 → ∀ a ∈ s.pool, pins j ⊆ nodes a → a = r
  x : ℕ
  y : ℕ
  q : Route
  l : Route
  h : Route
  path : p = arc x q y
  ear : Ear s.used j.val x q y
  rot : r ~r round x l y h
  how : cut r p = (round x l y q.reverse,round x q y h)

theorem is_insertion (m : s.permit p n) : Nonempty (Insertion s p n) := by
  obtain ⟨⟨k,d,w⟩,_,b,j,z,v,i,l,f⟩ := permitted m
  obtain ⟨x,q,y,rfl⟩ := arc_form k
  obtain ⟨r,a,t⟩ := (place_iff j).mp v
  have ix : x ∈ pins (piece j) := by rw [← pins_eq j];exact i
  have iy : y ∈ pins (piece j) := by
    rw [← pins_eq j];simpa only [mem_nodes,arc,List.getLastD_cons,List.getLastD_concat] using l
  have e : Ear s.used (piece j).val x q y :=
    ⟨ix.1,iy.1,d,by simpa only [arc,List.tail_cons,List.dropLast_concat] using w,
      fun e m => f e m⟩
  obtain ⟨L,H,u,g1⟩ := cut_arc q (t ix) (t iy) e.ne
  refine ⟨⟨r,a,piece j,t,?_,x,y,q,L,H,rfl,e,u,g1⟩⟩
  intro c h o r' l' b'
  obtain ⟨n',u'⟩ := List.mem_iff_getElem?.mp l'
  have m' := (place_iff (i := n') j).mpr ⟨r',u',b'⟩
  obtain ⟨d1,k1⟩ := List.length_eq_one_iff.mp (z ⟨c,h,o⟩)
  rw [k1] at v m'
  have eq := (List.mem_singleton.mp m').trans (List.mem_singleton.mp v).symm
  rw [eq,a] at u'
  exact (Option.some.inj u').symm

theorem Stage.in_used {s : Stage} (j : r ∈ s.pool) : nodes r ⊆ s.used :=
  fun _ i => List.mem_flatten.mpr ⟨r,j,i⟩

namespace Insertion
variable (d : Insertion s p n)
def other := routes (s.faces.eraseIdx n)
def first := round d.x d.l d.y d.q.reverse
def last := round d.x d.q d.y d.h

include d
theorem perm : (d.r :: s.faces.eraseIdx n).Perm s.faces := by
  obtain ⟨k,t⟩ := List.getElem?_eq_some_iff.mp d.picked
  rw [← t];exact List.getElem_cons_eraseIdx_perm k

theorem before : s.pool = insert d.r (other (s := s) (n := n)) := by
  ext r;exact (d.perm.mem_iff.symm.trans List.mem_cons)

theorem next_faces : (s.insert p n).faces = d.first :: d.last :: s.faces.eraseIdx n := by
  simp [Stage.insert,d.picked,d.how,first,last]

theorem after : (s.insert p n).pool = insert d.first (insert d.last (other (s := s) (n := n))) := by
  unfold Stage.pool;rw [d.next_faces]
  ext;simp [other,routes]

theorem remaining : (s.insert p n).rest = s.rest \ links (arc d.x d.q d.y) := by
  ext e
  simp [Stage.rest,Stage.insert,eds,links,d.path]

theorem member : d.r ∈ s.pool := List.mem_iff_getElem?.mpr ⟨_,d.picked⟩
theorem subset : links (arc d.x d.q d.y) ⊆ s.rest := d.ear.way.trans d.j.property.sub

theorem select (w : Frame s.pool) (h : s.faces.Nodup) (k : Feasible s.pool s.used s.rest) :
    ∃ φ, Fits s.pool pins φ ∧ φ d.j = d.r := by
  obtain ⟨φ,f⟩ := k
  refine f.exchange w d.j d.member d.eligible ?_
  intro y i
  obtain ⟨b,u,rfl⟩ := all_parts i
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (f.mem (piece u))
  have m := (place_iff (i := j) u).mpr ⟨_,hj,f.sits _⟩
  have q : b.places.length ≠ 1 := fun a => y (d.forced b u a _ (f.mem _) (f.sits _))
  have g : ∃ l ∈ b.places, l ≠ j := by
    have t := places_nodup u
    by_contra! k1
    cases e : b.places with
    | nil => simp [e] at m
    | cons a l =>
      rw [e] at k1 t q
      cases l with
      | nil => exact q rfl
      | cons w l =>
        exact (List.nodup_cons.mp t).1 (List.mem_cons.mpr (.inl
          ((k1 _ List.mem_cons_self).trans (k1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm)))
  obtain ⟨l,t,n1⟩ := g
  obtain ⟨a,b1,c⟩ := (place_iff u).mp t
  refine ⟨a,List.mem_iff_getElem?.mpr ⟨l,b1⟩,fun a1 => n1 ?_,c⟩
  obtain ⟨_,a2⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨_,a3⟩ := List.getElem?_eq_some_iff.mp b1
  exact h.getElem_inj_iff.mp (a3.trans (a1.trans a2.symm))

end Insertion
end Xu.DMP
