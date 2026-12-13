import XuGraph.Chapter03.FlagOrbit

namespace Xu.UGraph.FlagPair
open Equiv
noncomputable section
variable {A B X Y : Type*}

theorem descend (l : A → X) (r : B → Y) (p : Function.Surjective l) (q : Function.Surjective r)
    (g : A ≃ B) (m : ∀ a b, l a = l b ↔ r (g a) = r (g b)) :
    ∃ e : X ≃ Y, ∀ a, e (l a) = r (g a) := by
  choose f t using p
  let e := fun x => r (g (f x))
  have c (a : A) : e (l a) = r (g a) := (m _ _).mp (t _)
  have i : Function.Injective e := by
    intro x y h
    exact (t x).symm.trans (((m (f x) (f y)).mpr h).trans (t y))
  have s : Function.Surjective e := by
    intro y
    obtain ⟨z,rfl⟩ := q y
    obtain ⟨x,rfl⟩ := g.surjective z
    exact ⟨_,c x⟩
  exact ⟨Equiv.ofBijective _ ⟨i,s⟩,c⟩

variable {V E F W J U : Type*} {G : UGraph V E} {D : UGraph F E} {H : UGraph W J} {L : UGraph U J}

theorem map_endpoints (p : V ≃ W) (q : E ≃ J) (l : ∀ e, ¬G.Loop e)
    (m : ∀ e v, G.Inc e v → H.Inc (q e) (p v)) :
    ∀ i, H.ends (q i) = (G.ends i).map p := by
  intro i
  have d : G.startAt i ≠ G.finishAt i := fun t => l i (by rw [Loop,← G.at_pair,Sym2.mk_isDiag_iff,t])
  rw [← G.at_pair,Sym2.map_mk]
  exact (Sym2.mem_and_mem_iff (p.injective.ne d)).mp ⟨m _ _ (top G i),m _ _ (by simp [Inc,← G.at_pair])⟩

variable {h k : ℕ} [Fintype V] [Fintype E] [Fintype F] [Fintype W] [Fintype J] [Fintype U]
  (w : FlagPair G D h k) (z : FlagPair H L h k)

include w z

theorem coordinates (g : Flag G D ≃ Flag H L) (m : ∀ i a, g (w.flip i a) = z.flip i (g a))
    (a b : Flag G D) : (a.v = b.v → (g a).v = (g b).v) ∧ (a.i = b.i → (g a).i = (g b).i) ∧
      (a.u = b.u → (g a).u = (g b).u) := by
  refine ⟨fun t => w.vertex_from (fun c => (g a).v = (g c).v) ?_ ?_ t rfl,
    fun t => w.edge_from (fun c => (g a).i = (g c).i) ?_ ?_ t rfl,
    fun t => w.face_from (fun c => (g a).u = (g c).u) ?_ ?_ t rfl⟩
  · intro c h;rw [m,(z.one _).1];exact h
  · intro c h;rw [m,(z.last _).2.1];exact h
  · intro c h;rw [m,(z.last _).1];exact h
  · intro c h;rw [m,(z.zero _).1];exact h
  · intro c h;rw [m,(z.zero _).2.1];exact h
  intro c h;rw [m,(z.one _).2];exact h

theorem correspondence {v e f : ℕ} (shape : Solid) (c : shape.signature = (h,k,v,e,f))
    (i : G.size = e) (j : H.size = e) (a : Flag G D) (b : Flag H L) :
    ∃ p : G.Iso H, ∃ q : D.Iso L, p.edge = q.edge ∧ p.vertex a.v = b.v ∧
      p.edge a.i = b.i ∧ q.vertex a.u = b.u := by
  obtain ⟨g,l,u⟩ := w.system.match_flags z.system a b shape c (w.all a) (z.all b)
    (by rw [w.flags,i]) (by rw [z.flags,j])
  have m : ∀ i x, g (w.flip i x) = z.flip i (g x) := u
  have n : ∀ i y, g.symm (z.flip i y) = w.flip i (g.symm y) := by
    intro i' y
    apply g.injective
    rw [m,g.apply_symm_apply,g.apply_symm_apply]
  have d := w.coordinates z g m
  have r (x y) : ((g x).v = (g y).v → x.v = y.v) ∧ ((g x).i = (g y).i → x.i = y.i) ∧
      ((g x).u = (g y).u → x.u = y.u) := by
    simpa only [g.symm_apply_apply] using z.coordinates w g.symm n (g x) (g y)
  obtain ⟨p,dv⟩ := descend Flag.v Flag.v w.onto_vertex z.onto_vertex g
    (fun x y => ⟨(d x y).1,(r x y).1⟩)
  obtain ⟨q,di⟩ := descend Flag.i Flag.i
    (fun t => ⟨⟨_,t,_,top G t,top D t⟩,rfl⟩) (fun t => ⟨⟨_,t,_,top H t,top L t⟩,rfl⟩) g
    (fun x y => ⟨(d x y).2.1,(r x y).2.1⟩)
  obtain ⟨t,du⟩ := descend Flag.u Flag.u w.onto_face z.onto_face g
    (fun x y => ⟨(d x y).2.2,(r x y).2.2⟩)
  have A (j : E) (x : V) (s : G.Inc j x) : H.Inc (q j) (p x) := by
    let y : Flag G D := ⟨x,j,_,s,top D j⟩
    change H.Inc (q y.i) (p y.v)
    rw [dv,di]
    exact (g y).left
  have B (j : E) (x : F) (s : D.Inc j x) : L.Inc (q j) (t x) := by
    let y : Flag G D := ⟨_,j,x,top G j,s⟩
    change L.Inc (q y.i) (t y.u)
    rw [du,di]
    exact (g y).right
  exact ⟨⟨p,q,map_endpoints p q w.noLoop A⟩,⟨t,q,map_endpoints t q w.noLoop' B⟩,rfl,
    (dv a).trans (congrArg Flag.v l),(di a).trans (congrArg Flag.i l),(du a).trans (congrArg Flag.u l)⟩

end
end Xu.UGraph.FlagPair
