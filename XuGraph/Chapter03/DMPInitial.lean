import XuGraph.Chapter03.DMPContacts

namespace Xu.DMP
open Set UGraph
variable {n m : ℕ} [Nonempty (Fin n)] {E : Fin m → Fin n × Fin n} {L : List Edge}
  {x y : ℕ} {l : Route}

theorem net_nonempty (hn : 3 ≤ n) (k : (Grid.graph E).Robust univ) :
    ∃ x y L, edgeList E = (x,y) :: L := by
  obtain ⟨_,_,j,_⟩ := k.neighbor (by simpa [order] using hn) (Classical.arbitrary _)
  have h := tag_mem E j
  cases u : edgeList E with
  | nil => simp [net,graphSet,eds,u] at h
  | cons a l => exact ⟨a.1,a.2,l,rfl⟩

theorem net_nodup (w : (Grid.graph E).Simple) : ((edgeList E).map normal).Nodup := by
  rw [normalized];exact (List.nodup_finRange _).map (tag_inj w)

theorem net_loopless (w : (Grid.graph E).Simple) : ∀ e ∈ net E, e.1 ≠ e.2 := by
  intro e m
  obtain ⟨i,rfl⟩ := mem_net.mp m
  have a : (E i).1.val ≠ (E i).2.val := fun t =>
    w.1 i (by simp [Loop,Grid.graph,Fin.ext t])
  simp [tag,edge];omega

theorem first_front (hn : 3 ≤ n) (w : (Grid.graph E).Simple) (k : (Grid.graph E).Robust univ)
    (q : edgeList E = (x,y) :: L) :
    Front L x [y] ∧ x ≠ y ∧ edge x y ∉ graphSet L := by
  have h : net E = insert (edge x y) (graphSet L) := by
    ext;simp [net,graphSet,q,eds,normal]
  have b : edge x y ∈ net E := h.symm ▸ mem_insert _ _
  have d : x ≠ y := by
    intro i
    have := net_loopless w _ b
    simp [edge,i] at this
  let u : Fin n := ⟨x,tag_bound b (by simp)⟩
  let v : Fin n := ⟨y,tag_bound b (by simp)⟩
  have uv : u ≠ v := fun i => d (congrArg Fin.val i)
  have z := net_nodup w
  rw [q,List.map_cons,List.nodup_cons] at z
  refine ⟨?_,d,z.1⟩
  intro D t o
  by_contra! a
  have f {r s : Fin n} (m : (Grid.graph E).Adj r s) (n1 : edge r.val s.val ≠ edge x y)
      (t : D r.val) : D s.val := by
    obtain ⟨i,b1⟩ := m
    have l : edge r.val s.val ∈ net E := mem_net.mpr ⟨i,tag_step.mpr b1⟩
    rw [h] at l
    exact by_contra fun j => a _ _ t j (l.resolve_left n1)
  obtain ⟨r,i,j⟩ := k.second_neighbor (by simpa [order] using hn) uv
  have c : r ≠ u := fun e => by
    obtain ⟨j,m⟩ := j
    exact w.1 j (by rw [Loop,m,Sym2.mk_isDiag_iff];exact e.symm)
  have t1 : D r.val := f j (fun p => i (Fin.ext (show r.val = y from by
    have t1 := eq_edge.mp p
    change (x = x ∧ r.val = y) ∨ (x = y ∧ r.val = x) at t1
    tauto))) t
  have s1 : (Grid.graph E).StableOn (univ \ {u}) (fun v => D v.val) := by
    intro p pm r rm m
    have c1 : p.val ≠ x := fun j => pm.2 (Fin.ext j)
    have c2 : r.val ≠ x := fun j => rm.2 (Fin.ext j)
    have ne : edge p.val r.val ≠ edge x y := by rw [Ne,eq_edge];tauto
    exact ⟨f m ne,f ((Grid.graph E).adj_symm m) (by rw [edge_symm];exact ne)⟩
  exact o y List.mem_cons_self
    (k.2.2 u _ s1 r ⟨trivial,c⟩ v ⟨trivial,uv.symm⟩ t1)

omit [Nonempty (Fin n)] in
theorem first_ring (d : (arc x l y).Nodup) (sub : links (arc x l y) ⊆ graphSet L)
    (q : edgeList E = (x,y) :: L) (z : edge x y ∉ graphSet L) : Ring (net E) (arc x l y) := by
  have h : net E = insert (edge x y) (graphSet L) := by
    ext;simp [net,graphSet,q,eds,normal]
  have a : links (arc y [] x) = {edge x y} := by
    ext;simp [links,arc,chain,edge_symm y]
  rw [show arc x l y = round x l y [] by simp [arc,round]]
  refine make_ring (round_nodup.mpr ⟨d,arc_nodup.mpr (by simp [(arc_nodup.mp d).1.symm]),
    by simp⟩) ?_ (fun _ m => h.symm ▸ mem_insert_of_mem _ (sub m)) ?_
  · rw [a];exact Set.disjoint_left.mpr fun _ m t => z ((Set.mem_singleton_iff.mp t) ▸ sub m)
  rw [a,h];simp

theorem initial_valid (hn : 3 ≤ n) (w : (Grid.graph E).Simple) (k : (Grid.graph E).Robust univ) :
    ∃ r s, initial (edgeList E) = some r ∧ start (edgeList E) r = some s := by
  obtain ⟨x,y,L,q⟩ := net_nonempty hn k
  obtain ⟨f,d,z⟩ := first_front hn w k q
  obtain ⟨l,y1,i,j,n1,t,_⟩ := explore_ok (k := L.length+1) f (by simp [d]) (by omega)
  obtain rfl := List.mem_singleton.mp j
  have r := first_ring n1 t q z
  refine ⟨arc x l y1,firstStage (edgeList E) (arc x l y1),?_,?_⟩
  · simp [initial,q,i]
  have a : ((edgeList E).map normal).all (fun e => e.1 != e.2) :=
    List.all_eq_true.mpr fun e m => bne_iff_ne.mpr (net_loopless w e m)
  have b : (border (arc x l y1)).all ((edgeList E).map normal).contains :=
    List.all_eq_true.mpr fun _ m => List.contains_iff_mem.mpr (r.valid m)
  unfold start
  rw [show (fun e : Edge => edge e.1 e.2) = normal from rfl]
  simp only [a,b,simple,r.long,r.simple,r.once,net_nodup w,decide_true,Bool.and_self,if_true]
  rfl

end Xu.DMP
