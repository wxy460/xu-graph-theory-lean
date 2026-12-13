import XuGraph.Chapter06.ListNumbers
import XuGraph.Chapter03.FaryRotate
import XuGraph.Chapter03.FarySqueeze
import XuGraph.Chapter03.Triangulation

namespace Xu.UGraph
open Set
open scoped Classical
universe u v

namespace Thomassen
variable {V : Type u} {E : Type v} {G : UGraph V E} {r x y z a b : V}
  {L : V → Finset ℕ} {c d : V → ℕ} {S : Set V} {n : ℕ}

structure Frame (G : UGraph V E) (r x y : V) (L : V → Finset ℕ) : Prop where
  rx : G.Adj r x
  ry : G.Adj r y
  xy : G.Adj x y
  fixed : ∃ i j, i ≠ j ∧ L x = {i} ∧ L y = {j}
  room : ∀ w, w ≠ r → w ≠ x → w ≠ y →
    3 ≤ (L w).card ∧ (¬G.Adj r w → 5 ≤ (L w).card)

structure Fits (G : UGraph V E) (r : V) (L : V → Finset ℕ) (S : Set V) (c : V → ℕ) : Prop where
  pick : ∀ w ∈ S, w ≠ r → c w ∈ L w
  proper : ∀ u ∈ S, ∀ v ∈ S, u ≠ r → v ≠ r → G.Adj u v → c u ≠ c v

def Below (n : ℕ) :=
  ∀ {W : Type u} {F : Type v} (H : UGraph W F) [Fintype W] [Fintype F],
    H.order < n → H.Simple → H.Planar → ∀ {r x y : W} {M : W → Finset ℕ},
      Frame H r x y M → ∃ c, Fits H r M univ c

theorem Below.mono (ih : Below.{u,v} n) {m : ℕ} (a : m ≤ n) : Below.{u,v} m :=
  by intro _ _ H _ _ b;exact ih H (b.trans_le a)

theorem Frame.triangulate {F : Type v} {H : UGraph V F}
    (h : Frame G r x y L) (t : G.Spans H) : Frame H r x y L := by
  obtain ⟨j,k⟩ := t
  have a : ∀ u v, G.Adj u v → H.Adj u v := by
    rintro u v ⟨e,m⟩
    exact ⟨_,(k e).trans m⟩
  refine ⟨a _ _ h.rx,a _ _ h.ry,a _ _ h.xy,h.fixed,?_⟩
  intro w i v u
  obtain ⟨b,f⟩ := h.room w i v u
  exact ⟨b,fun m => f (mt (a _ _) m)⟩

theorem Fits.pull {F : Type v} {H : UGraph V F} (p : Fits H r L S c)
    (t : G.Spans H) : Fits G r L S c := by
  obtain ⟨j,k⟩ := t
  refine ⟨p.pick,?_⟩
  rintro u i v h a b ⟨e,m⟩
  exact p.proper u i v h a b ⟨_,(k e).trans m⟩

theorem Frame.small [Fintype V] (s : G.Simple) (h : Frame G r x y L) (m : G.order < 4) :
    ∃ c, Fits G r L univ c := by
  obtain ⟨i,j,k,u,v⟩ := h.fixed
  have rx := distinct_adj s h.rx
  have ry := distinct_adj s h.ry
  have xy := distinct_adj s h.xy
  have two (w : V) (i : w ≠ r) : w = x ∨ w = y := by
    by_contra! p
    have t : ({r,x,y,w} : Finset V).card ≤ G.order := Finset.card_le_univ _
    simp [rx,ry,xy,Ne.symm i,Ne.symm p.1,Ne.symm p.2] at t
    omega
  refine ⟨fun w => if w = x then i else j,?_,?_⟩
  · intro w _ a
    rcases two w a with rfl|rfl <;> simp [u,v,xy.symm]
  intro w _ z _ a b e
  have t := distinct_adj s e
  rcases two w a with rfl|rfl <;> rcases two z b with rfl|rfl <;>
    first | exact (t rfl).elim | simp [xy.symm,k,k.symm]

theorem Frame.inside [Fintype V] [Fintype E] (h : Frame G r x y L)
    (s : G.Simple) (p : G.Planar) (ih : Below.{u,v} G.order)
    (u : r ∈ S) (v : x ∈ S) (w : y ∈ S) (o : ∃ z, z ∉ S) :
    ∃ c, Fits G r L S c := by
  let H := Subgraph.induced G.Inc S ⟨r,u⟩
  let K := G.restrict H
  let r' : H.verts := ⟨r,u⟩
  let x' : H.verts := ⟨x,v⟩
  let y' : H.verts := ⟨y,w⟩
  have a := G.full_adj H (fun _ m => m)
  have q : Frame K r' x' y' (L ∘ Subtype.val) := by
    refine ⟨a _ _ h.rx,a _ _ h.ry,a _ _ h.xy,h.fixed,?_⟩
    intro z i j k
    have g := h.room z.val (fun d => i (Subtype.ext d)) (fun d => j (Subtype.ext d))
      (fun d => k (Subtype.ext d))
    exact ⟨g.1,fun m => g.2 (mt (a r' z) m)⟩
  obtain ⟨z,t⟩ := o
  have small : K.order < G.order :=
    Fintype.card_subtype_lt (p := (· ∈ H.verts)) (x := z) t
  obtain ⟨d,g⟩ := ih K small (restrict_simple s H) (p.restrict H) q
  let f := Function.extend (Subtype.val : H.verts → V) d (fun _ => 0)
  have eq (x : V) (i : x ∈ S) : f x = d ⟨x,i⟩ := Subtype.val_injective.extend_apply _ _ ⟨x,i⟩
  refine ⟨f,?_,?_⟩
  · intro x i n
    rw [eq x i]
    exact g.pick _ trivial (fun l => n (congrArg Subtype.val l))
  intro x i y j k l b
  rw [eq x i,eq y j]
  exact g.proper _ trivial _ trivial (fun z => k (congrArg Subtype.val z))
    (fun z => l (congrArg Subtype.val z)) (a _ _ b)

theorem two_common [Fintype V] [Fintype E] (m : G.MaximalPlanar) (n : 4 ≤ G.order)
    (h : G.Adj r x) :
    ∃ a b, a ≠ b ∧ G.Adj r a ∧ G.Adj x a ∧ G.Adj r b ∧ G.Adj x b := by
  obtain ⟨l,q⟩ := Fary.get_belt m n r
  obtain ⟨p,t,rfl⟩ := List.append_of_mem ((q.mem x).mpr h)
  have j := q.turn
  have len : 3 ≤ (x :: (t ++ p)).length := by rw [j.size m.1];exact m.degree_three n _
  obtain ⟨a,b,k,o⟩ := Fary.ends_form (by rw [List.length_cons] at len;omega : 2 ≤ (t ++ p).length)
  rw [o] at j
  have sep := (List.nodup_cons.mp (List.nodup_cons.mp j.nd).2).1
  have bx := j.endEdge x b rfl (List.getLast?_eq_some_iff.mpr ⟨x :: a :: k,rfl⟩)
  exact ⟨a,b,fun e => sep (by simp [e]),(j.mem _).mp (by simp),
    (List.isChain_cons_cons.mp j.chain).1,(j.mem _).mp (by simp),G.adj_symm bx⟩

end Thomassen

end Xu.UGraph
