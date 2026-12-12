import XuGraph.Chapter01.Drawings
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Basic

namespace Xu.UGraph
open Set unitInterval
variable {V E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure Representation (G : UGraph V E) (X : Type*) [TopologicalSpace X] where
  point : V ↪ X
  first : E → V
  last : E → V
  endpoints : ∀ e, s(first e,last e) = G.ends e
  curve : ∀ e, Path (point (first e)) (point (last e))
  avoids : ∀ e t, t ∈ Ioo (0 : I) 1 → ∀ v, curve e t ≠ point v
  unique : ∀ e t, t ∈ Ioo (0 : I) 1 → ∀ a u, curve e t = curve a u → e = a ∧ t = u

def Embeds (G : UGraph V E) (X : Type*) [TopologicalSpace X] := Nonempty (G.Representation X)

abbrev PlaneGraph (G : UGraph V E) := G.Representation ℂ
def Planar (G : UGraph V E) := G.Embeds ℂ
def Nonplanar (G : UGraph V E) := ¬ G.Planar

namespace Representation

variable {G : UGraph V E} (R : G.Representation X)

def carrier := range R.point ∪ ⋃ e, range (R.curve e)

theorem vertex_mem (v : V) : R.point v ∈ R.carrier := .inl (mem_range_self _)

theorem edge_mem (e : E) (t : I) : R.curve e t ∈ R.carrier :=
  .inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩)

theorem compact [Finite V] [Finite E] : IsCompact R.carrier :=
  (finite_range R.point).isCompact.union (isCompact_iUnion fun e =>
    isCompact_range (R.curve e).continuous)

def map (f : X → Y) (c : ContinuousOn f R.carrier) (i : InjOn f R.carrier) :
    G.Representation Y where
  point := ⟨fun v => f (R.point v),fun x y eq =>
    R.point.injective (i (R.vertex_mem x) (R.vertex_mem y) eq)⟩
  first := R.first
  last := R.last
  endpoints := R.endpoints
  curve e := (R.curve e).map' (c.mono (by rintro _ ⟨t,rfl⟩;exact R.edge_mem e t))
  avoids e t h v eq := R.avoids e t h v (i (R.edge_mem e t) (R.vertex_mem v) eq)
  unique e t h a u eq := R.unique e t h a u (i (R.edge_mem e t) (R.edge_mem a u) eq)

theorem carrier_map (f : X → Y) (c : ContinuousOn f R.carrier) (i : InjOn f R.carrier) :
    (R.map f c i).carrier = f '' R.carrier := by
  simp only [carrier,image_union,image_iUnion,← range_comp]
  rfl

theorem misses_point [Finite V] [Finite E] [T2Space X]
    (h : ∀ S : Set X, S.Finite → S.Nonempty → IsConnected Sᶜ) :
    ∃ x, x ∉ R.carrier := by
  classical
  obtain ⟨v⟩ := G.vertices
  have vert : (range R.point).Nonempty := ⟨_,mem_range_self v⟩
  by_contra! full
  obtain ⟨p,hp⟩ := (h _ (finite_range R.point) vert).nonempty
  obtain ⟨e,_⟩ := mem_iUnion.mp ((full p).resolve_left hp)
  obtain ⟨m,hm,hn⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  obtain ⟨a,ha,am⟩ := exists_between hm
  obtain ⟨b,mb,hb⟩ := exists_between hn
  let S := insert (R.curve e m) (range R.point)
  let A := R.curve e '' Iic m
  let B := R.curve e '' Ici m ∪ ⋃ f ∈ ({e}ᶜ : Set E), range (R.curve f)
  have ca : IsClosed A := (isClosed_Iic.isCompact.image (R.curve e).continuous).isClosed
  have cb : IsClosed B := (isClosed_Ici.isCompact.image (R.curve e).continuous).isClosed.union
    ((Set.toFinite _).isClosed_biUnion fun f _ => (isCompact_range (R.curve f).continuous).isClosed)
  have cov : Sᶜ ⊆ A ∪ B := by
    intro z hz
    have n : z ∉ range R.point := fun k => hz (.inr k)
    obtain ⟨f,t,rfl⟩ := mem_iUnion.mp ((full z).resolve_left n)
    by_cases eq : f = e
    · subst f
      exact (le_total t m).elim (fun l => .inl ⟨t,l,rfl⟩) (fun l => .inr (.inl ⟨t,l,rfl⟩))
    exact .inr (.inr (mem_iUnion₂.mpr ⟨f,eq,mem_range_self t⟩))
  have away : ∀ t ∈ Ioo (0 : I) 1, t ≠ m → R.curve e t ∈ Sᶜ := by
    rintro t l ne (eq|⟨y,eq⟩)
    · exact ne (R.unique e t l _ _ eq).2
    exact R.avoids e t l y eq.symm
  have c := (h S ((finite_range _).insert _) (insert_nonempty _ _)).isPreconnected
  obtain ⟨_,n,⟨t,ht,rfl⟩,q⟩ := isPreconnected_closed_iff.mp c A B ca cb cov
    ⟨_,away a ⟨ha,am.trans hn⟩ am.ne,a,am.le,rfl⟩
    ⟨_,away b ⟨hm.trans mb,hb⟩ mb.ne',.inl ⟨b,mb.le,rfl⟩⟩
  have h0 : t ≠ 0 := by
    rintro rfl
    exact n (.inr ⟨_,(R.curve e).source.symm⟩)
  have j : t ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_ne (bot_le (a := t)) h0.symm,lt_of_le_of_lt ht hn⟩
  rcases q with ⟨u,hu,eq⟩|z
  · have eq' := (R.unique e t j _ _ eq.symm).2
    subst u
    exact n (.inl (congrArg (R.curve e) (le_antisymm ht hu)))
  obtain ⟨f,hf,u,eq⟩ := mem_iUnion₂.mp z
  exact hf (R.unique e t j _ _ eq.symm).1.symm

end Representation

noncomputable def PlaneGraph.drawing {G : UGraph V E} (R : G.PlaneGraph) : G.Drawing :=
  let e := Complex.equivRealProdCLM.toHomeomorph
  let r := R.map e e.continuous.continuousOn e.injective.injOn
  ⟨r.point,r.first,r.last,r.endpoints,r.curve⟩

end Xu.UGraph
