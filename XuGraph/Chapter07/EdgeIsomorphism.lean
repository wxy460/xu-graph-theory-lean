import XuGraph.Chapter01.Connectivity
import XuGraph.Chapter01.WhitneyStars
import XuGraph.Chapter01.Isomorphisms

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph

variable {D : DGraph V E} {K : DGraph W F}

def PointIso (D : DGraph V E) (K : DGraph W F) (p : V ≃ W) :=
  ∀ x y, D.Arc x y ↔ K.Arc (p x) (p y)

def EdgeIso (D : DGraph V E) (K : DGraph W F) (q : E ≃ F) :=
  ∀ a b, (D.tail a = D.tail b ↔ K.tail (q a) = K.tail (q b)) ∧
    (D.head a = D.head b ↔ K.head (q a) = K.head (q b)) ∧
    (D.head a = D.tail b ↔ K.head (q a) = K.tail (q b))

def EdgeIsomorphic (D : DGraph V E) (K : DGraph W F) := ∃ q : E ≃ F, D.EdgeIso K q

def Induced (D : DGraph V E) (K : DGraph W F) (p : V ≃ W) (q : E ≃ F) :=
  ∀ a, K.ends (q a) = (p (D.tail a), p (D.head a))

variable {p : V ≃ W} {q : E ≃ F}

theorem Induced.edge (h : D.Induced K p q) : D.EdgeIso K q := by
  intro a b
  unfold Induced at h
  simp [tail,head,h]

theorem Induced.point (h : D.Induced K p q) : D.PointIso K p :=
  Iso.arc ⟨p,q,h⟩

theorem Induced.unique {r : E ≃ F} (h : D.Induced K p q) (t : K.Simple)
    (h' : D.Induced K p r) : q = r := by
  ext a
  exact t.2 ((h a).trans (h' a).symm)

theorem PointIso.induces (s : D.Simple) (t : K.Simple) (h : D.PointIso K p) :
    ∃! q : E ≃ F, D.Induced K p q := by
  obtain ⟨e,he⟩ := lift_edges (Equiv.prodCongr p p) s.2 t.2 (fun ⟨x,y⟩ => h x y)
  exact ⟨e,he,fun _ hr => hr.unique t he⟩

def derived (s : D.Simple) (t : K.Simple) (h : D.PointIso K p) : E ≃ F :=
  (h.induces s t).exists.choose

theorem derived_ends (s : D.Simple) (t : K.Simple) (h : D.PointIso K p) :
    D.Induced K p (derived s t h) := (h.induces s t).exists.choose_spec

theorem derived_edge (s : D.Simple) (t : K.Simple) (h : D.PointIso K p) :
    D.EdgeIso K (derived s t h) := (derived_ends s t h).edge

def endpoint (D : DGraph V E) (i : E × Bool) := if i.2 then D.head i.1 else D.tail i.1

theorem EdgeIso.eq (h : D.EdgeIso K q) (a b : E × Bool) :
    D.endpoint a = D.endpoint b ↔
      K.endpoint (q a.1,a.2) = K.endpoint (q b.1,b.2) := by
  rcases a with ⟨i,_|_⟩ <;> rcases b with ⟨j,_|_⟩
  · exact (h i j).1
  · exact (eq_comm.trans (h j i).2.2).trans eq_comm
  · exact (h i j).2.2
  · exact (h i j).2.1

theorem endpoint_surjective [Nonempty E] (c : D.Connected) :
    Function.Surjective D.endpoint := by
  intro x
  obtain ⟨e,h⟩ := UGraph.Whitney.touches (D.connected_underlying.mp c) x
  rcases Sym2.mem_iff.mp h with r|r
  · exact ⟨(e,false),r.symm⟩
  · exact ⟨(e,true),r.symm⟩

theorem EdgeIso.lift (h : D.EdgeIso K q) (s : Function.Surjective D.endpoint)
    (t : Function.Surjective K.endpoint) : ∃ p : V ≃ W, D.Induced K p q := by
  choose g hg using s
  let f : V → W := fun x => K.endpoint (q (g x).1,(g x).2)
  have fx (a : E × Bool) : f (D.endpoint a) = K.endpoint (q a.1,a.2) :=
    (h.eq (g _) a).mp (hg _)
  have inj : Function.Injective f := by
    intro x y he
    exact (hg x).symm.trans (((h.eq (g x) (g y)).mpr he).trans (hg y))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨⟨b,j⟩,rfl⟩ := t y
    obtain ⟨a,rfl⟩ := q.surjective b
    exact ⟨_,fx (a,j)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun a =>
    Prod.ext (fx (a,false)).symm (fx (a,true)).symm⟩

theorem EdgeIso.unique_lift (h : D.EdgeIso K q) (s : Function.Surjective D.endpoint)
    (t : Function.Surjective K.endpoint) : ∃! p : V ≃ W, D.Induced K p q := by
  obtain ⟨w,hw⟩ := h.lift s t
  refine ⟨w,hw,fun v hv => ?_⟩
  ext x
  obtain ⟨⟨a,_|_⟩,rfl⟩ := s x
  · exact (Prod.mk.inj ((hv a).symm.trans (hw a))).1
  · exact (Prod.mk.inj ((hv a).symm.trans (hw a))).2

theorem induced_by_unique_point [Nonempty E] [Nonempty F] (c : D.Connected)
    (d : K.Connected) (h : D.EdgeIso K q) : ∃! p : V ≃ W, D.Induced K p q :=
  h.unique_lift (endpoint_surjective c) (endpoint_surjective d)

theorem Isomorphic.edge {D : DGraph V E} {K : DGraph W F} (i : D.Isomorphic K) :
    D.EdgeIsomorphic K := by
  obtain ⟨j⟩ := i
  exact ⟨j.edge,Induced.edge (p := j.vertex) j.map_ends⟩

theorem point_iff_edge [Nonempty E] [Nonempty F] (c : D.Connected) (d : K.Connected) :
    D.Isomorphic K ↔ D.EdgeIsomorphic K := by
  constructor
  · exact Isomorphic.edge
  rintro ⟨q,h⟩
  obtain ⟨p,hp,_⟩ := induced_by_unique_point c d h
  exact ⟨⟨p,q,hp⟩⟩

end DGraph

end
end Xu
