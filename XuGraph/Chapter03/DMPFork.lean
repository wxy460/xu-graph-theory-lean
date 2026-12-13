import XuGraph.Chapter03.DMPCompatibility

namespace Xu.DMP
open Set List
variable {r s t l h p : Route} {X Y A B P : Set ℕ} {a b x y : ℕ}

structure Fork (r s t : Route) (x y : ℕ) (A B P : Set ℕ) : Prop where
  parent : Divide r x y A B
  first : Divide s x y A P
  last : Divide t x y B P
  front : Agreement r s
  back : Agreement r t
  across : Agreement s t

theorem Divide.rotate (k : Divide r x y A B) (n : r.Nodup) (u : r ~r s) :
    Divide s x y A B := by
  have eq : nodes s = nodes r := Set.ext fun _ => u.symm.mem_iff
  have i : A ⊆ nodes r := by rw [k.cover];exact subset_union_left
  have j : B ⊆ nodes r := by rw [k.cover];exact subset_union_right
  refine ⟨eq.trans k.cover,k.common,k.ne,k.good.change (.rot u n) i j
    (eq.symm ▸ i) (eq.symm ▸ j),fun a v w b l m =>
      (cross.rotate u n (i k.poles.1.1) (i k.poles.2.1) (i v) (j l)).mp
        (k.separates a v w b l m)⟩

theorem Divide.flip (k : Divide r x y A B) : Divide r y x A B :=
  ⟨k.cover,k.common.trans (Set.pair_comm _ _),k.ne.symm,k.good,
    fun a v w b l m => cross.left.mp (k.separates a v w b l m)⟩

theorem Fork.swap (w : Fork r s t x y A B P) : Fork r t s x y B A P :=
  ⟨w.parent.swap,w.last,w.first,w.back,w.front,w.across.symm⟩

theorem Fork.inter_first (w : Fork r s t x y A B P) : nodes r ∩ nodes s = A := by
  have e := w.first.common.trans w.last.common.symm
  rw [w.parent.cover,w.first.cover]
  ext a
  have i := Set.ext_iff.mp e a
  simp only [mem_union,mem_inter_iff] at *
  tauto

theorem Fork.inter_last (w : Fork r s t x y A B P) : nodes r ∩ nodes t = B :=
  w.swap.inter_first

theorem Fork.inter_both (w : Fork r s t x y A B P) : nodes s ∩ nodes t = P := by
  have e := w.first.common.trans w.parent.common.symm
  rw [w.first.cover,w.last.cover]
  ext a
  have i := Set.ext_iff.mp e a
  simp only [mem_union,mem_inter_iff] at *
  tauto

theorem Fork.total (w : Fork r s t x y A B P) :
    nodes s ∪ nodes t = nodes r ∪ P := by
  rw [w.parent.cover,w.first.cover,w.last.cover]
  ext; simp only [mem_union];tauto

theorem Fork.rotate (w : Fork r s t x y A B P) (n : r.Nodup) (u : r ~r l) :
    Fork l s t x y A B P := by
  have k {a : Route} (g : Agreement r a) : Agreement l a :=
    (Agreement.rot u n).symm.trans g fun _ i => u.mem_iff.mpr i.1
  exact ⟨w.parent.rotate n u,w.first,w.last,k w.front,k w.back,w.across⟩

theorem same_arc (x y : ℕ) (l : Route) (d : List.Disjoint h p) :
    Agreement (round x l y h) (round x l y p) := by
  apply Agreement.same (t := arc x l y) _ ⟨h,p,arc_append.symm,arc_append.symm⟩
  intro v i
  simp only [mem_inter_iff,mem_nodes,in_round,in_arc] at *
  have w : v ∈ h → v ∉ p := fun m k => d m k
  tauto

theorem fork_round (n : (round x l y h).Nodup) (q : (round x l y p.reverse).Nodup)
    (j : (round x p y h).Nodup) :
    Fork (round x l y h) (round x l y p.reverse) (round x p y h) x y
      (nodes (arc x l y)) (nodes (arc y h x)) (nodes (arc x p y)) := by
  have k {v w : Route} {a b : ℕ} (d : (round a v b w).Nodup) : List.Disjoint v w :=
    fun _ m f => (List.nodup_append.mp d).2.2 _ (List.mem_cons_of_mem _ m)
      _ (List.mem_cons_of_mem _ f) rfl
  have e : nodes (arc y p.reverse x) = nodes (arc x p y) := by
    rw [← arc.rev];ext;simp
  have left := divide_round q
  rw [e] at left
  refine ⟨divide_round n,left,(divide_round j).swap,?_,?_,?_⟩
  · exact same_arc x y l (fun _ m f => k j (List.mem_reverse.mp f) m)
  · have m := round.rotate (a := x) (l := l) (b := y) (h := h)
    have v := round.rotate (a := x) (l := p) (b := y) (h := h)
    have u := same_arc y x h (show List.Disjoint l p from
        fun _ i t => k q i (List.mem_reverse.mpr t))
    exact ((Agreement.rot m n).trans u (fun _ i => m.mem_iff.mp i.1)).trans
      (Agreement.rot v j).symm (fun _ i => v.mem_iff.mp i.2)
  · have d : (round x l y p.reverse).reverse ~r round x p y l.reverse := by
      have e1 : (round x l y p.reverse).reverse = p ++ y :: (l.reverse ++ [x]) := by
        simp [round]
      rw [e1]
      simpa [round] using List.isRotated_append (l := p ++ y :: l.reverse) (l' := [x])
    have u := same_arc x y p (show List.Disjoint l.reverse h from
      fun _ i f => k n (List.mem_reverse.mp i) f)
    exact ((Agreement.rev q).trans (Agreement.rot d (List.nodup_reverse.mpr q))
      (fun _ i => List.mem_reverse.mpr i.1)).trans u
      (fun _ i => d.mem_iff.mp (List.mem_reverse.mpr i.1))

end Xu.DMP
