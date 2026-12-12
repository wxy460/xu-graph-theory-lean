import XuGraph.Chapter03.ChartrandHarary
import XuGraph.Chapter03.FaceVertices
import XuGraph.Chapter01.CycleLengths

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z : V} {S : Set V} {e f : E}

theorem Joined.path_in (h : G.Joined S) (u : x ∈ S) (v : y ∈ S) :
    ∃ p : G.Walk x y, p.Simple ∧ ∀ t ∈ p.vertices, t ∈ S := by
  let P := fun w => ∃ p : G.Walk w y, ∀ t ∈ p.vertices, t ∈ S
  have q (a : V) (m : a ∈ S) (b : V) (d : G.Adj a b) (p : P b) : P a := by
    obtain ⟨e,k⟩ := d
    obtain ⟨r,t⟩ := p
    exact ⟨.cons e k r,fun w l => (List.mem_cons.mp l).elim (fun eq => eq.symm ▸ m) (t w)⟩
  have k : G.StableOn S P := fun a m b n d => ⟨q b n a (G.adj_symm d),q a m b d⟩
  obtain ⟨p,d⟩ := h P k _ v _ u ⟨.nil y,by simp [Chain.vertices,v]⟩
  obtain ⟨r,l,a,_⟩ := p.erase_repetitions
  exact ⟨r,l,fun t m => d t (a.subset m)⟩

theorem Inc.other_end (i : G.Inc e x) : ∃ y, G.ends e = s(x,y) := by
  rw [Inc,← G.at_pair,Sym2.mem_iff] at i
  rcases i with rfl|rfl
  · exact ⟨_,(G.at_pair _).symm⟩
  exact ⟨_,(G.at_pair _).symm.trans Sym2.eq_swap⟩

theorem Inc.in_cut (i : G.Inc e x) (n : ¬G.Loop e) : e ∈ G.cut {x} := by
  obtain ⟨u,t⟩ := i.other_end
  exact ⟨x,rfl,u,fun m => n (by rw [Loop,t,Sym2.mk_isDiag_iff];exact Eq.symm m),t⟩

theorem cut_single_inc (i : e ∈ G.cut {x}) : G.Inc e x := by
  obtain ⟨_,rfl,_,_,t⟩ := i
  simp [Inc,t]

theorem incident_cycle (h : G.Joined (univ \ {x})) (a : G.Inc e x) (b : G.Inc f x)
    (n : ¬G.Loop e) (m : ¬G.Loop f) (d : e ≠ f) :
    ∃ C, Chain.CycleEdges G.step C ∧ e ∈ C ∧ f ∈ C ∧
      ∀ i ∈ C, G.Inc i x → i = e ∨ i = f := by
  obtain ⟨u,t⟩ := a.other_end
  obtain ⟨v,l⟩ := b.other_end
  have r : u ≠ x := fun k => n (by rw [Loop,t,Sym2.mk_isDiag_iff];exact k.symm)
  have k : v ≠ x := fun j => m (by rw [Loop,l,Sym2.mk_isDiag_iff];exact j.symm)
  by_cases w : u = v
  · subst v
    let p : G.Walk x x := .cons e t (.cons f (l.trans Sym2.eq_swap) (.nil x))
    refine ⟨{e,f},⟨x,p,?_,?_⟩,by simp,by simp,?_⟩
    · simp [p,Chain.IsCycle,Chain.length,Chain.vertices,Chain.Trail,Chain.edges,r,d]
    · simp [p,Chain.edges]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact fun _ z _ => z
  obtain ⟨p,i,q⟩ := h.path_in (x := u) (y := v) ⟨trivial,r⟩ ⟨trivial,k⟩
  have g : x ∉ p.vertices := fun c => (q _ c).2 rfl
  let z : G.Walk v v := .cons f (l.trans Sym2.eq_swap) (.cons e t p)
  have c : z.IsCycle := Chain.cycle_cons (ends := G.ends) (fun _ _ _ s => s)
    (l.trans Sym2.eq_swap) (.cons e t p) (List.nodup_cons.mpr ⟨g,i⟩)
    (fun j => w (p.zero_endpoints (Nat.succ.inj j)))
  refine ⟨z.edges.toFinset,⟨v,z,c,fun _ => List.mem_toFinset⟩,by simp [z,Chain.edges],
    by simp [z,Chain.edges],?_⟩
  intro j r s
  simp only [z,Chain.edges,List.mem_toFinset,List.mem_cons] at r
  rcases r with r|r|r
  · exact .inr r
  · exact .inl r
  exact (g (p.vertex_of_edge (ends := G.ends) (fun _ _ _ t => t) r s)).elim

theorem Robust.incident_cycle [Fintype V] (h : G.Robust univ) (s : G.Simple) (n : 3 ≤ G.order)
    (e : E) : ∃ C, Chain.CycleEdges G.step C ∧ e ∈ C := by
  obtain ⟨⟨x,y⟩,m⟩ := (show ∃ p : V × V, G.ends e = s(p.1,p.2) from
    ⟨_,(G.ends e).out_eq.symm⟩)
  change G.ends e = s(x,y) at m
  obtain ⟨v,l,f,k⟩ := h.second_neighbor n (distinct_adj s ⟨e,m⟩)
  have d : e ≠ f := by
    rintro rfl
    have t := Sym2.eq_iff.mp (k.symm.trans m)
    exact l (t.elim (fun b => b.2) (fun b => b.2.trans b.1))
  obtain ⟨C,c,u,_⟩ := Xu.UGraph.incident_cycle (h.2.2 x) (e := e) (f := f)
    (by simp [Inc,m]) (by simp [Inc,k]) (s.1 e) (s.1 f) d
  exact ⟨C,c,u⟩

end Xu.UGraph
