import XuGraph.Chapter03.ThreeTerminals
import XuGraph.Chapter03.OddFaces

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {x y w : V} {S C : Set V}

def CliqueOn (G : UGraph V E) (C : Set V) :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b

theorem CliqueOn.pair (h : G.Adj y w) : G.CliqueOn {y,w} := by
  rintro a (rfl|m) b (rfl|n) k
  · contradiction
  · exact (show b = w from n).symm ▸ h
  · exact (show a = w from m).symm ▸ G.adj_symm h
  exact (k ((show a = w from m).trans (show b = w from n).symm)).elim

theorem CliqueOn.side (h : G.CliqueOn C) {T : Set V} (d : ¬G.Joined T) :
    ∃ P, G.StableOn T P ∧ (∃ z ∈ T, P z) ∧ (∃ z ∈ T, ¬P z) ∧
      ∀ z ∈ T, P z → z ∉ C := by
  unfold Joined at d
  push Not at d
  obtain ⟨P,m,u,a,v,b,i,j⟩ := d
  by_cases q : ∃ z ∈ T, P z ∧ z ∈ C
  · obtain ⟨z,k,p,c⟩ := q
    refine ⟨fun x => ¬P x,fun r s t f e => not_congr (m r s t f e),⟨v,b,j⟩,
      ⟨u,a,not_not.mpr i⟩,fun r s l e => ?_⟩
    have ne : z ≠ r := by rintro rfl;contradiction
    exact l ((m z k r s (h z c r e ne)).mp p)
  exact ⟨P,m,⟨u,a,i⟩,⟨v,b,j⟩,fun r s l e => q ⟨r,s,l,e⟩⟩

theorem CliqueOn.smaller (h : G.CliqueOn C) (d : ¬G.Joined ((S \ {y}) \ {w})) :
    ∃ A ⊂ S, (A \ {y,w}).Nonempty ∧
      ∀ z ∈ A \ {y,w}, z ∉ C ∧ ∀ v ∈ S, G.Adj z v → v ∈ A := by
  obtain ⟨P,t,⟨a,⟨⟨u,i⟩,j⟩,p⟩,⟨b,⟨⟨v,k⟩,l⟩,q⟩,r⟩ := h.side d
  let A := {z ∈ S | z = y ∨ z = w ∨ P z}
  have here : a ∈ A := ⟨u,.inr (.inr p)⟩
  have there : b ∉ A := fun o => q ((o.2.resolve_left k).resolve_left l)
  refine ⟨A,⟨fun _ m => m.1,fun f => there (f v)⟩,
    ⟨a,here,fun e => e.elim i j⟩,?_⟩
  rintro z ⟨⟨m,o⟩,n⟩
  have g : z ≠ y := fun e => n (.inl e)
  have f : z ≠ w := fun e => n (.inr e)
  have zt : z ∈ (S \ {y}) \ {w} := ⟨⟨m,g⟩,f⟩
  have pz := (o.resolve_left g).resolve_left f
  refine ⟨r z zt pz,fun b mb a => ⟨mb,?_⟩⟩
  exact or_iff_not_imp_left.mpr fun s => or_iff_not_imp_left.mpr fun e =>
    (t _ zt _ ⟨⟨mb,s⟩,e⟩ a).mp pz

variable [Finite V]

theorem NoWagner.neighbor_cut (n : G.NoWagner) (s : G.Simple)
    (m : x ∉ S) (all : ∀ v ∈ S, G.Adj x v) (k : y ∈ S)
    (l : 2 < {v ∈ S | G.Adj y v}.ncard) :
    ∃ z ∈ S, G.Adj y z ∧ ¬G.Joined ((S \ {y}) \ {z}) := by
  obtain ⟨a,⟨i,r⟩,b,⟨j,t⟩,c,⟨o,u⟩,ab,ac,bc⟩ := (two_lt_ncard (toFinite _)).mp l
  by_contra! w
  apply n.separate_neighbors (T := S \ {y}) (x := x) (y := y) (a := a) (b := b) (c := c)
    (fun f => m f.1) (fun f => f.2 rfl) (fun f => m (f.symm ▸ k)) (all y k)
    ⟨i,(distinct_adj s r).symm⟩ ⟨j,(distinct_adj s t).symm⟩ ⟨o,(distinct_adj s u).symm⟩ ab ac bc
  · rintro z (rfl|rfl|e)
    · exact ⟨all _ i,r⟩
    · exact ⟨all _ j,t⟩
    obtain rfl : z = c := e
    exact ⟨all _ o,u⟩
  exact ⟨w _ i r,w _ j t,w _ o u⟩

theorem NoWagner.low_outside (n : G.NoWagner) (s : G.Simple) (m : x ∉ S)
    (all : ∀ v ∈ S, G.Adj x v) (q : G.CliqueOn C) (r : (S \ C).Nonempty) :
    ∃ y ∈ S \ C, {v ∈ S | G.Adj y v}.ncard ≤ 2 := by
  induction S using WellFounded.induction (measure (fun T : Set V => T.ncard)).wf generalizing C with
  | h S ih =>
    obtain ⟨y,i,j⟩ := r
    by_cases low : {v ∈ S | G.Adj y v}.ncard ≤ 2
    · exact ⟨y,⟨i,j⟩,low⟩
    obtain ⟨w,_,a,d⟩ := n.neighbor_cut s m all i (lt_of_not_ge low)
    obtain ⟨A,g,v,b⟩ := q.smaller d
    obtain ⟨z,k,l⟩ := ih A (ncard_lt_ncard g) (fun t => m (g.1 t))
      (fun _ t => all _ (g.1 t)) (CliqueOn.pair a) v
    exact ⟨z,⟨g.1 k.1,(b z k).1⟩,
      (ncard_le_ncard (show {u ∈ S | G.Adj z u} ⊆ {u ∈ A | G.Adj z u} from
        fun u e => ⟨(b z k).2 u e.1 e.2,e.2⟩)).trans l⟩

end Xu.UGraph
