import XuGraph.Chapter03.FaryBoundary

namespace Xu.Fary
open Set
noncomputable section
variable {V W E : Type*} {A : V → V → Prop} {B : W → W → Prop}
  {P : V → ℂ} {Q : W → ℂ} {S : Set V} {T : Set W} {a b : V}
  {l : List V} {G : UGraph V E}

theorem two_points [Finite V] (sym : Symmetric A) (irr : ∀ a, ¬A a a) (n : a ≠ b) :
    ∃ P, Drawing A P {a,b} [a,b] := by
  let Z : V → ℂ := fun _ => 0
  have vis : Visible A Z {a} a := by
    rintro _ rfl _ rfl g
    exact (irr _ g).elim
  have no (e t) : ¬ Span A Z {a} e t := by
    rintro ⟨_,rfl,_,rfl,m,_⟩
    exact irr _ m
  have p : Plot A Z {a} :=
    ⟨by rintro _ rfl _ rfl _;rfl,fun e _ _ => no e _,fun e _ t h => (no e t h).elim⟩
  obtain ⟨Q,g,m,u,v⟩ := insert_high p sym (irr b) n.symm
    (fun _ i _ => (Set.mem_singleton_iff.mp i).symm ▸ vis) _ (Set.Ioi_infinite (0 : ℝ))
  rw [Set.pair_comm a b]
  have t : (Q a).re < (Q b).re := by rw [m (Set.mem_singleton a)];exact u
  refine ⟨Q,g,?_,by simp [before,t],?_⟩
  · simp
  intro x i
  rcases List.mem_cons.mp i with rfl|j
  · apply visible_old sym (irr b) m g.inj (Set.mem_singleton _) vis
    rintro _ rfl _
    exact .inr ⟨le_rfl,le_of_lt u⟩
  rw [List.mem_singleton.mp j]; exact visible_high v m

theorem Drawing.pull (f : V → W) (d : Drawing B Q T (l.map f))
    (inj : InjOn f S) (m : MapsTo f S T) (s : ∀ v ∈ l, v ∈ S)
    (adj : ∀ u ∈ S, ∀ v ∈ S, A u v → B (f u) (f v)) :
    Drawing A (Q ∘ f) S l := by
  have g (e t) (h : Span A (Q ∘ f) S e t) : Span B Q T (e.map f) t := by
    obtain ⟨x,a,y,b,q,rfl,h⟩ := h
    exact ⟨_,m a,_,m b,adj _ a _ b q,rfl,h⟩
  have sort := List.pairwise_map.mp d.sorted
  refine ⟨⟨fun _ i _ j h => inj i j (d.inj (m i) (m j) h),
    fun e _ i h => d.clean _ _ (m i) (g _ _ h),?_⟩,s,sort,?_⟩
  · intro e a t p q
    have u := d.apart _ _ _ (g _ _ p) (g _ _ q)
    obtain ⟨x,i,y,j,_,rfl,_⟩ := p
    obtain ⟨v,k,w,l,_,rfl,_⟩ := q
    rw [Sym2.map_mk,Sym2.map_mk,Sym2.eq_iff] at u
    exact Sym2.eq_iff.mpr (u.imp (fun a => ⟨inj i k a.1,inj j l a.2⟩)
      (fun a => ⟨inj i l a.1,inj j k a.2⟩))
  exact fun _ i _ j _ k a =>
    d.exposed _ (List.mem_map_of_mem i) _ (m j) _ (m k) (adj _ j _ k a)

theorem Plot.straight (s : G.Simple) (d : Plot G.Adj P univ) : G.StraightPlanar := by
  let f : V ↪ ℂ := ⟨P,fun x y u => d.inj trivial trivial (congrArg Complex.re u)⟩
  let a (e : E) := (G.ends e).out.1
  let b (e : E) := (G.ends e).out.2
  have h (e : E) : s(a e,b e) = G.ends e := (G.ends e).out_eq
  have ne (e : E) : a e ≠ b e := fun i => s.1 e (by rw [UGraph.Loop,← h,Sym2.mk_isDiag_iff];exact i)
  have z (e t) (m : t ∈ Ioo (0 : unitInterval) 1) :
      Span G.Adj P univ (G.ends e) (Path.segment (f (a e)) (f (b e)) t) :=
    ⟨_,trivial,_,trivial,⟨e,(h e).symm⟩,(h e).symm,Inside.of_segment m⟩
  have avoid (e t) (m : t ∈ Ioo (0 : unitInterval) 1) (v : V) :
      Path.segment (f (a e)) (f (b e)) t ≠ f v :=
    fun eq => d.clean _ v trivial (eq ▸ z e t m : Span _ _ _ (G.ends e) (f v))
  have meet (e a1) (j : e ≠ a1) (t) (m : t ∈ Ioo (0 : unitInterval) 1)
      (u) (k : u ∈ Ioo (0 : unitInterval) 1) :
      Path.segment (f (a e)) (f (b e)) t ≠ Path.segment (f (a a1)) (f (b a1)) u :=
    fun eq => j (s.2 (d.apart _ _ _ (z _ _ m) (eq.symm ▸ z _ _ k)))
  exact ⟨UGraph.segmentMap G f a b h ne avoid meet,fun _ => rfl⟩

end
end Xu.Fary
