import XuGraph.Chapter03.Straight
import XuGraph.Chapter03.PlaneSubgraph

namespace Xu.UGraph
open Set unitInterval
noncomputable section
variable {V W E F X : Type*} {G : UGraph V E} {H : UGraph W F}
variable {φ : V ↪ W} {j : E ↪ F}

def Preserves (G : UGraph V E) (H : UGraph W F) (φ : V ↪ W) (j : E ↪ F) :=
  ∀ e, (G.ends e).map φ = H.ends (j e)

theorem preserves_of_adj (s : G.Simple) (φ : V ↪ W)
    (m : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y)) :
    ∃ j, G.Preserves H φ j := by
  have b (e : E) : ∃ a, (G.ends e).map φ = H.ends a := by
    let v := (G.ends e).out
    have k : G.ends e = s(v.1,v.2) := (G.ends e).out_eq.symm
    obtain ⟨a,q⟩ := m _ _ ⟨e,k⟩
    exact ⟨a,by rw [k,Sym2.map_mk,q]⟩
  choose f h using b
  exact ⟨⟨f,fun x y r => s.2 (Sym2.map.injective φ.injective
    ((h x).trans ((congrArg H.ends r).trans (h y).symm)))⟩,h⟩

namespace Representation
variable [TopologicalSpace X] (R : H.Representation X) (h : G.Preserves H φ j)
include h in
theorem ends_back (e : E) : ∃ a b, φ a = R.first (j e) ∧ φ b = R.last (j e) ∧
    s(a,b) = G.ends e := by
  let z := (G.ends e).out
  have k : s(z.1,z.2) = G.ends e := (G.ends e).out_eq
  have eq := (h e).trans (R.endpoints _).symm
  rw [← k,Sym2.map_mk] at eq
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨_,_,a,b,k⟩
  exact ⟨_,_,b,a,(Sym2.eq_swap).trans k⟩

def pull (h : G.Preserves H φ j) : G.Representation X := by
  choose f g a b k using R.ends_back h
  exact {
    point := φ.trans R.point
    first := f
    last := g
    endpoints := k
    curve := fun e => (R.curve (j e)).cast (congrArg R.point (a e)) (congrArg R.point (b e))
    avoids := fun e t u v => R.avoids (j e) t u (φ v)
    unique := fun e t u d y r => (R.unique (j e) t u (j d) y r).imp_left (fun h => j.injective h)
  }

end Representation

theorem straight_pull (R : H.PlaneGraph) (s : R.Straight) (h : G.Preserves H φ j) :
    (R.pull h).Straight := by
  intro e
  have k {x y a b : ℂ} (u : a = x) (v : b = y) :
      (Path.segment x y).cast u v = Path.segment a b := by subst x y;rfl
  unfold Representation.pull
  dsimp only
  rw [s]
  exact k _ _

theorem Planar.of_adj (p : H.Planar) (s : G.Simple) (φ : V ↪ W)
    (m : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y)) : G.Planar := by
  obtain ⟨_,t⟩ := preserves_of_adj s φ m
  exact ⟨p.some.pull t⟩

theorem StraightPlanar.of_adj (p : H.StraightPlanar) (s : G.Simple) (φ : V ↪ W)
    (m : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y)) : G.StraightPlanar := by
  obtain ⟨_,t⟩ := preserves_of_adj s φ m
  obtain ⟨R,r⟩ := p
  exact ⟨R.pull t,straight_pull R r t⟩

end
end Xu.UGraph
