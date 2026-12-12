import XuGraph.Chapter03.HalfPlane
import XuGraph.Chapter03.PlaneSubgraph

namespace Xu.UGraph
open Set unitInterval
open scoped Classical
noncomputable section
variable {V E : Type*} (G : UGraph V E)

abbrev Mark (V E : Type*) := V ⊕ (E × I)

def inside (S : Set V) (e : E) := ∀ x, G.Inc e x → x ∈ S

def marks (S : Set V) : Set (Mark V E) :=
  {z | Sum.elim (· ∈ S) (fun u => G.inside S u.1 ∧ u.2 ∈ Ioo (0 : I) 1) z}

structure Patch (S : Set V) (f : Mark V E → ℂ) : Prop where
  inj : InjOn f (G.marks S)
  cont : ∀ e, G.inside S e → Continuous (fun t => f (.inr (e,t)))
  first : ∀ e, G.inside S e → f (.inr (e,0)) = f (.inl (G.startAt e))
  last : ∀ e, G.inside S e → f (.inr (e,1)) = f (.inl (G.finishAt e))

def PlanarOn (S : Set V) := ∃ f, G.Patch S f

variable {G} {S A : Set V} {e : E} {f : Mark V E → ℂ}

theorem inside.left (h : G.inside S e) : G.startAt e ∈ S :=
  h _ (G.ends e).out_fst_mem

theorem inside.right (h : G.inside S e) : G.finishAt e ∈ S :=
  h _ (G.ends e).out_snd_mem

theorem Patch.mono (h : G.Patch S f) (a : A ⊆ S) : G.Patch A f where
  inj := h.inj.mono (by
    rintro (x|⟨e,t⟩) k
    · exact a k
    change G.inside A e ∧ t ∈ Ioo (0 : I) 1 at k
    exact ⟨fun v m => a (k.1 v m),k.2⟩)
  cont e k := h.cont e (fun v m => a (k v m))
  first e k := h.first e (fun v m => a (k v m))
  last e k := h.last e (fun v m => a (k v m))

theorem PlanarOn.mono (h : G.PlanarOn S) (a : A ⊆ S) : G.PlanarOn A :=
  h.imp (fun _ k => k.mono a)

theorem Patch.avoids (h : G.Patch S f) (e : E) (i : G.inside S e)
    (t : I) (m : t ∈ Ioo (0 : I) 1) (v : V) (a : v ∈ S) :
    f (.inr (e,t)) ≠ f (.inl v) :=
  fun k => Sum.inr_ne_inl (h.inj (show (.inr (e,t) : Mark V E) ∈ G.marks S from ⟨i,m⟩)
    (show (.inl v : Mark V E) ∈ G.marks S from a) k)

theorem Patch.unique (h : G.Patch S f) (e : E) (i : G.inside S e)
    (t : I) (m : t ∈ Ioo (0 : I) 1) (d : E) (l : G.inside S d) (u : I)
    (k : f (.inr (e,t)) = f (.inr (d,u))) : e = d ∧ t = u := by
  rcases Representation.split_time u with rfl|rfl|j
  · exact (h.avoids e i t m _ l.left (k.trans (h.first d l))).elim
  · exact (h.avoids e i t m _ l.right (k.trans (h.last d l))).elim
  exact Prod.mk.inj (Sum.inr.inj (h.inj (show (.inr (e,t) : Mark V E) ∈ G.marks S from ⟨i,m⟩)
    (show (.inr (d,u) : Mark V E) ∈ G.marks S from ⟨l,j⟩) k))

theorem PlanarOn.whole (h : G.PlanarOn univ) : G.Planar := by
  obtain ⟨f,k⟩ := h
  have a (e : E) : G.inside univ e := fun _ _ => trivial
  exact ⟨⟨⟨fun v => f (.inl v),fun x y m => Sum.inl.inj (k.inj
    (show (.inl x : Mark V E) ∈ G.marks univ from trivial)
    (show (.inl y : Mark V E) ∈ G.marks univ from trivial) m)⟩,
    G.startAt,G.finishAt,G.at_pair,fun e =>
      ⟨⟨_,k.cont e (a e)⟩,k.first e (a e),k.last e (a e)⟩,
    fun e t m v => k.avoids e (a e) t m v trivial,
    fun e t m d => k.unique e (a e) t m d (a d)⟩⟩

theorem PlanarOn.restrict (h : G.PlanarOn S) (H : Subgraph G.Inc) (s : H.verts ⊆ S) :
    (G.restrict H).Planar := by
  obtain ⟨f,k⟩ := h
  have a (e : H.edges) : G.inside S e.val := fun _ b => s (H.closed e.property b)
  have b (v : H.verts) : (.inl v.val : Mark V E) ∈ G.marks S := s v.property
  exact ⟨⟨⟨fun v => f (.inl v.val),fun x y m => Subtype.ext (Sum.inl.inj (k.inj (b x) (b y) m))⟩,
    fun e => ⟨_,H.closed e.property (G.ends e.val).out_fst_mem⟩,
    fun e => ⟨_,H.closed e.property (G.ends e.val).out_snd_mem⟩,fun _ => rfl,
    fun e => ⟨⟨_,k.cont _ (a e)⟩,k.first _ (a e),k.last _ (a e)⟩,
    fun e t m v => k.avoids _ (a e) t m v.val (s v.property),
    fun e t m d u q => (k.unique _ (a e) t m _ (a d) u q).imp_left Subtype.ext⟩⟩

namespace Representation
variable {H : Subgraph G.Inc} (R : (G.restrict H).PlaneGraph)

def subFirst (i : H.edges) : H.verts :=
  ⟨G.startAt i.val,H.closed i.property (G.ends i.val).out_fst_mem⟩

def subLast (i : H.edges) : H.verts :=
  ⟨G.finishAt i.val,H.closed i.property (G.ends i.val).out_snd_mem⟩

def alignSub := R.oriented subFirst subLast (fun _ => rfl)

def localMap : Mark V E → ℂ
  | .inl x => if a : x ∈ H.verts then R.point ⟨x,a⟩ else 0
  | .inr (e,t) => if a : e ∈ H.edges then R.alignSub.curve ⟨e,a⟩ t else 0

theorem local_vertex {x : V} (a : x ∈ H.verts) : R.localMap (.inl x) = R.point ⟨x,a⟩ := by
  simp [localMap,a]

theorem local_curve {e : E} (a : e ∈ H.edges) (t : I) :
    R.localMap (.inr (e,t)) = R.alignSub.curve ⟨e,a⟩ t := by
  simp [localMap,a]

theorem local_mem (s : G.Full H) (z : Mark V E) (m : z ∈ G.marks H.verts) :
    R.localMap z ∈ R.carrier := by
  rcases z with x|⟨e,t⟩
  · rw [R.local_vertex (show x ∈ H.verts from m)];exact R.vertex_mem _
  change G.inside H.verts e ∧ t ∈ Ioo (0 : I) 1 at m
  rw [R.local_curve (s e m.1)]
  exact R.oriented_sub subFirst subLast (fun _ => rfl) (R.alignSub.edge_mem _ _)

theorem local_patch (s : G.Full H) : G.Patch H.verts R.localMap := by
  constructor
  · rintro (x|⟨e,t⟩) a (y|⟨d,u⟩) b m
    · rw [R.local_vertex (show x ∈ H.verts from a),R.local_vertex (show y ∈ H.verts from b)] at m
      exact congrArg Sum.inl (congrArg Subtype.val (R.point.injective m))
    · change G.inside H.verts d ∧ u ∈ Ioo (0 : I) 1 at b
      rw [R.local_vertex (show x ∈ H.verts from a),R.local_curve (s d b.1)] at m
      exact (R.alignSub.avoids _ _ b.2 _ m.symm).elim
    · change G.inside H.verts e ∧ t ∈ Ioo (0 : I) 1 at a
      rw [R.local_curve (s e a.1),R.local_vertex (show y ∈ H.verts from b)] at m
      exact (R.alignSub.avoids _ _ a.2 _ m).elim
    change G.inside H.verts e ∧ t ∈ Ioo (0 : I) 1 at a
    change G.inside H.verts d ∧ u ∈ Ioo (0 : I) 1 at b
    rw [R.local_curve (s e a.1),R.local_curve (s d b.1)] at m
    obtain ⟨k,rfl⟩ := R.alignSub.unique _ _ a.2 _ _ m
    exact congrArg Sum.inr (Prod.ext (congrArg Subtype.val k) rfl)
  · intro e h
    simp_rw [R.local_curve (s e h)]
    exact (R.alignSub.curve _).continuous
  · intro e h
    rw [R.local_curve (s e h),R.local_vertex h.left]
    exact (R.alignSub.curve _).source
  intro e h
  rw [R.local_curve (s e h),R.local_vertex h.right]
  exact (R.alignSub.curve _).target

end Representation

theorem planarOn_of_full (H : Subgraph G.Inc) (a : G.Full H) (p : (G.restrict H).Planar) :
    G.PlanarOn H.verts := by
  obtain ⟨R⟩ := p
  exact ⟨R.localMap,R.local_patch a⟩

end
end Xu.UGraph
