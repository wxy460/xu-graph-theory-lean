import XuGraph.Chapter03.DMPInsertion

namespace Xu.DMP
open Set
variable {s : Stage} {p r : Route} {n : ℕ} {e : Edge} {g : Set Edge}

structure Valid (g : Set Edge) (s : Stage) : Prop where
  distinct : s.faces.Nodup
  rings : ∀ r ∈ s.pool, Ring g r
  outside : s.rest ⊆ g
  unused : ∀ r ∈ s.pool, Disjoint (rim r) s.rest
  frame : Frame s.pool

namespace Insertion
variable (d : Insertion s p n)
abbrev restFaces (_d : Insertion s p n) := other (s := s) (n := n)
include d

theorem same (i : r ∈ d.restFaces) : r ∈ s.pool := List.eraseIdx_subset i

theorem new_first : rim d.first =
    links (arc d.x d.l d.y) ∪ links (arc d.x d.q d.y) := by rw [first,rim_round,links_rev]
theorem new_last : rim d.last =
    links (arc d.x d.q d.y) ∪ links (arc d.y d.h d.x) := rim_round
theorem prior : rim d.r = links (arc d.x d.l d.y) ∪ links (arc d.y d.h d.x) :=
  (rim_rot d.rot).trans rim_round

theorem three (w : Valid g s) : ThreePaths g d.x d.y d.l d.h d.q := by
  have v := Stage.in_used d.member
  have a : nodes (round d.x d.l d.y d.h) = nodes d.r := Set.ext fun _ => d.rot.symm.mem_iff
  have b := w.unused _ d.member
  rw [rim_rot d.rot] at b
  exact d.ear.three (d.j.property.sub.trans w.outside) ((w.rings _ d.member).rotate d.rot)
    (a.symm ▸ v) (b.mono_right d.j.property.sub)

theorem fork (w : Valid g s) :
    Fork d.r d.first d.last d.x d.y (nodes (arc d.x d.l d.y))
      (nodes (arc d.y d.h d.x)) (nodes (arc d.x d.q d.y)) :=
  (d.three w).fork.rotate (d.three w).base.simple d.rot.symm

theorem novel (w : Valid g s) : d.first ∉ s.pool ∧ d.last ∉ s.pool ∧ d.first ≠ d.last := by
  obtain ⟨e,i,_⟩ := links_start d.x d.y d.q
  have first1 : e ∈ rim d.first := by rw [d.new_first];exact .inr i
  have last1 : e ∈ rim d.last := by rw [d.new_last];exact .inl i
  refine ⟨fun m => Set.disjoint_left.mp (w.unused _ m) first1 (d.subset i),
    fun m => Set.disjoint_left.mp (w.unused _ m) last1 (d.subset i),fun eq => ?_⟩
  obtain ⟨a,t,_⟩ := links_start d.x d.y d.l
  have q : a ∈ rim d.first := by rw [d.new_first];exact .inl t
  rw [eq,d.new_last] at q
  have m := (d.three w).walls
  exact q.elim (Set.disjoint_left.mp m.2.1 t) (Set.disjoint_left.mp m.1 t)

theorem vertices (w : Valid g s) : (s.insert p n).used = s.used ∪ nodes (arc d.x d.q d.y) := by
  have a := (d.fork w).total
  have b (s : Stage) (v : ℕ) : v ∈ s.used ↔ ∃ r ∈ s.pool, v ∈ nodes r := List.mem_flatten
  ext x
  rw [b,Set.mem_union,b,d.after,d.before]
  have k := Set.ext_iff.mp a x
  simp only [Set.exists_mem_insert,Set.mem_union] at *
  rw [← or_assoc,k,or_right_comm]

theorem keeps_valid (w : Valid g s) : Valid g (s.insert p n) := by
  have a := d.three w
  have ⟨i,j,k⟩ := d.novel w
  have nb := List.nodup_cons.mp (d.perm.nodup_iff.mpr w.distinct)
  have nw : d.first ∉ d.restFaces := fun e => i (d.same e)
  have nt : d.last ∉ d.restFaces := fun e => j (d.same e)
  have z : (s.insert p n).rest ⊆ s.rest := by rw [d.remaining];exact diff_subset
  constructor
  · rw [d.next_faces]
    exact List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim k nw,
      List.nodup_cons.mpr ⟨nt,nb.2⟩⟩
  · rw [d.after]
    rintro r (rfl|rfl|t)
    · exact a.front
    · exact a.back
    exact w.rings _ (d.same t)
  · exact z.trans w.outside
  · have b := (w.unused _ d.member).mono_right z
    rw [d.prior] at b
    have c : Disjoint (links (arc d.x d.q d.y)) (s.insert p n).rest := by
      rw [d.remaining]; exact Set.disjoint_right.mpr fun _ h => h.2
    rw [d.after]
    rintro r (rfl|rfl|t)
    · rw [d.new_first];exact Set.disjoint_union_left.mpr ⟨b.mono_left subset_union_left,c⟩
    · rw [d.new_last];exact Set.disjoint_union_left.mpr ⟨c,b.mono_left subset_union_right⟩
    exact (w.unused _ (d.same t)).mono_right z
  have f := w.frame
  rw [d.after];rw [d.before] at f
  refine (d.fork w).frame f nb.1 ?_
  intro r m v b
  have u : v ∈ s.used ∩ nodes (arc d.x d.q d.y) := ⟨Stage.in_used (d.same m) b.2,b.1⟩
  rw [d.ear.inside] at u
  obtain ⟨p1,p2⟩ := part_tips d.ear
  exact u.elim (fun i => i.symm ▸ d.eligible p1) (fun i => (Set.mem_singleton_iff.mp i).symm ▸ d.eligible p2)

theorem feasible (S : Surface g) (o : ∀ e ∈ g, e.1 ≤ e.2) (w : Valid g s)
    (k : Feasible s.pool s.used s.rest) :
    Feasible (s.insert p n).pool (s.insert p n).used (s.insert p n).rest := by
  obtain ⟨φ,f,i⟩ := d.select w.frame w.distinct k
  obtain ⟨a,b,c⟩ := d.novel w
  rw [d.after,d.vertices w,d.remaining]
  rw [d.before] at f
  exact S.allocate o (w.rings _ d.member) w.outside (w.unused _ d.member)
    (Stage.in_used d.member) f i d.ear d.rot (fun m => a (d.same m)) (fun m => b (d.same m)) c

end Insertion
end Xu.DMP
