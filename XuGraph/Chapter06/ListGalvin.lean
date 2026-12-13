import XuGraph.Chapter06.ListNumbers
import XuGraph.Chapter06.ListKernel

namespace Xu.UGraph
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open Finset
namespace Preference

variable {a : E → V} {b : E → W}

def compareAt (a : E → V) (b : E → W) (c : E → Fin k) (e f : E) :=
  (a e = a f ∧ c f < c e) ∨ (b e = b f ∧ c e < c f)

noncomputable def best (b : E → W) (c : E → Fin k) (P : Finset E) :=
  P.filter fun e => ∀ f ∈ P, b f = b e → c f ≤ c e

theorem keep {P Q : Finset E} (s : Q ⊆ P) (m : e ∈ Q) (t : e ∈ best b c P) :
    e ∈ best b c Q := mem_filter.mpr ⟨m,fun f w => (mem_filter.mp t).2 f (s w)⟩

theorem stable (a : E → V) (b : E → W) (c : E → Fin k) :
    ListPaint.KernelPerfect (compareAt a b c) := by
  intro S
  let good (P : Finset E) := ∀ e ∈ S, e ∉ P → ∃ f ∈ best b c P, a e = a f ∧ c f < c e
  have init : S ∈ S.powerset.filter good :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fun _ t u => (u t).elim⟩
  obtain ⟨P,h,minimal⟩ := exists_min_image _ Finset.card ⟨S,init⟩
  have inside := mem_powerset.mp (mem_filter.mp h).1
  have covers := (mem_filter.mp h).2
  have no (e : E) (m : e ∈ P) (f : E) (n : f ∈ best b c P)
      (x : a e = a f) (w : c f < c e) : False := by
    have j : f ≠ e := fun u => w.ne (congrArg c u)
    have win := keep (erase_subset e P) (mem_erase.mpr ⟨j,(mem_filter.mp n).1⟩) n
    refine (card_erase_lt_of_mem m).not_ge (minimal (P.erase e)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inside),?_⟩))
    intro g p q
    by_cases d : g = e
    · subst g
      exact ⟨f,win,x,w⟩
    obtain ⟨z,u,v,r⟩ := covers g p fun y => q (mem_erase.mpr ⟨d,y⟩)
    by_cases l : z = e
    · subst z
      exact ⟨f,win,v.trans x,w.trans r⟩
    exact ⟨z,keep (erase_subset _ _) (mem_erase.mpr ⟨l,(mem_filter.mp u).1⟩) u,v,r⟩
  refine ⟨best b c P,(filter_subset _ _).trans inside,?_,?_⟩
  · intro e m f n d
    rcases d with ⟨x,w⟩|⟨y,w⟩
    · exact no _ (mem_filter.mp m).1 _ n x w
    exact w.not_ge ((mem_filter.mp m).2 f (mem_filter.mp n).1 y.symm)
  intro e m n
  by_cases d : e ∈ P
  · let Q := P.filter fun f => b f = b e
    obtain ⟨f,u,r⟩ := exists_max_image Q c ⟨e,mem_filter.mpr ⟨d,rfl⟩⟩
    obtain ⟨v,y⟩ := mem_filter.mp u
    have win : f ∈ best b c P :=
      mem_filter.mpr ⟨v,fun z m a => r _ (mem_filter.mpr ⟨m,a.trans y⟩)⟩
    refine ⟨f,win,.inr ⟨y.symm,lt_of_not_ge fun le => n (mem_filter.mpr ⟨d,?_⟩)⟩⟩
    exact fun z i t => (r z (mem_filter.mpr ⟨i,t⟩)).trans le
  obtain ⟨f,t,p⟩ := covers e m d
  exact ⟨f,t,.inl p⟩

theorem small [Fintype E] (A : ∀ e f, a e = a f → c e = c f → e = f)
    (B : ∀ e f, b e = b f → c e = c f → e = f) (e : E) :
    (univ.filter (compareAt a b c e)).card < k := by
  let W := univ.filter (compareAt a b c e)
  have inj : Set.InjOn c W := by
    intro f m g n h
    rcases (mem_filter.mp m).2 with ⟨x,w⟩|⟨x,w⟩ <;>
      rcases (mem_filter.mp n).2 with ⟨y,p⟩|⟨y,p⟩
    · exact A f g (x.symm.trans y) h
    · exact (w.not_ge (h.symm ▸ p.le)).elim
    · exact (w.not_ge (h.symm ▸ p.le)).elim
    exact B f g (x.symm.trans y) h
  have omitc : c e ∉ W.image c := by
    rintro q
    obtain ⟨f,m,h⟩ := mem_image.mp q
    exact (mem_filter.mp m).2.elim (fun j => j.2.ne h) fun j => j.2.ne h.symm
  have bound := card_le_univ (insert (c e) (W.image c))
  rw [card_insert_of_notMem omitc,card_image_of_injOn inj,Fintype.card_fin] at bound
  exact bound

end Preference

open Preference

theorem Sides.edge_preference (B : G.Sides) (p : G.EdgeColoring k c) (e f : E)
    (h : G.EdgeAdj e f) :
    compareAt B.L B.R c e f ∨ compareAt B.L B.R c f e := by
  have d := p _ _ h
  obtain ⟨_,z,t,u⟩ := h
  rcases (B.inc _ _).mp t with a|a <;> rcases (B.inc _ _).mp u with b|b
  · exact (lt_or_gt_of_ne d).elim
      (fun v => .inr (.inl ⟨b.symm.trans a,v⟩)) (fun v => .inl (.inl ⟨a.symm.trans b,v⟩))
  · exact (B.diff (B.left e) (B.right f) (a.symm.trans b)).elim
  · exact (B.diff (B.left f) (B.right e) (b.symm.trans a)).elim
  exact (lt_or_gt_of_ne d).elim
    (fun v => .inl (.inr ⟨a.symm.trans b,v⟩)) (fun v => .inr (.inr ⟨b.symm.trans a,v⟩))

theorem Sides.galvin [Finite E] (B : G.Sides) (p : G.EdgeColoring k c) :
    G.ListEdgeColorable k := by
  letI := Fintype.ofFinite E
  exact ListPaint.kernel_lemma (B.edge_preference p) (stable _ _ _)
    (small (fun e f t => p.incident (B.L e) (B.incL e) (t.symm ▸ B.incL f))
      (fun e f t => p.incident (B.R e) (B.incR e) (t.symm ▸ B.incR f)))

theorem Bipartite.edge_list [Finite E] (b : G.Bipartite) : G.chiListEdge = G.chiEdge := by
  obtain ⟨B⟩ := Sides.iff_bipartite.mpr b
  obtain ⟨_,p⟩ := G.chiEdge_spec.1
  exact (edge_list_le.mpr (B.galvin p)).antisymm G.edge_list_lower

theorem Bipartite.list_koenig [Fintype E] [Fintype V] [DecidableEq V] (b : G.Bipartite) :
    G.chiListEdge = G.maxDegree := b.edge_list.trans b.edge_koenig

end Xu.UGraph
