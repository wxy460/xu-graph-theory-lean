import XuGraph.Chapter07.PointOrbits
import XuGraph.Chapter01.LineDistance

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

def DistanceTransitive (G : UGraph V E) : Prop :=
  G.Connected ∧ ∀ x y u v, G.distance x y = G.distance u v →
    ∃ p : relGroup G.Adj, p.val x = u ∧ p.val y = v

theorem DistanceTransitive.vertices (h : G.DistanceTransitive) : G.VertexTransitive := by
  intro x y
  obtain ⟨p,a,_⟩ := h.2 x x y y (by simp [distance,Chain.distance_self])
  exact ⟨p,a⟩

theorem perm_distance (p : relGroup G.Adj) (x y : V) :
    G.distance (p.val x) (p.val y) = G.distance x y := by
  have le (q : relGroup G.Adj) (a b : V) :
      G.distance (q.val a) (q.val b) ≤ G.distance a b := by
    apply Chain.map_distance q.val
    intro e u v h
    exact Chain.distance_one.mpr (.inr ((q.property u v).mp ⟨e,h⟩))
  refine le_antisymm (le p x y) ?_
  have t := le p⁻¹ (p.val x) (p.val y)
  change G.distance (p.val.symm _) (p.val.symm _) ≤ _ at t
  simpa using t

variable [Fintype V]

def sectionSize (G : UGraph V E) (x y : V) (j : ℕ) :=
  #{z | G.Adj y z ∧ G.distance x z = j}

def IntersectionNumbers (G : UGraph V E) (c a b : ℕ → ℕ) : Prop :=
  ∀ (i : ℕ) (x y : V), G.distance x y = i →
    (0 < i → G.sectionSize x y (i-1) = c i) ∧
    G.sectionSize x y i = a i ∧ G.sectionSize x y (i+1) = b i

def DistanceRegular (G : UGraph V E) : Prop :=
  G.Connected ∧ ∃ c a b, G.IntersectionNumbers c a b

theorem perm_sections (p : relGroup G.Adj) (x y : V) (j : ℕ) :
    G.sectionSize x y j = G.sectionSize (p.val x) (p.val y) j := by
  refine Finset.card_equiv p.val ?_
  intro z
  simp only [mem_filter,mem_univ,true_and,perm_distance,p.property y z |>.symm]

theorem DistanceTransitive.sections (h : G.DistanceTransitive) (x y u v : V)
    (d : G.distance x y = G.distance u v) (j : ℕ) :
    G.sectionSize x y j = G.sectionSize u v j := by
  obtain ⟨p,rfl,rfl⟩ := h.2 x y u v d
  exact perm_sections p x y j

theorem regular_of_sections (con : G.Connected)
    (h : ∀ x y u v, G.distance x y = G.distance u v →
      ∀ j, G.sectionSize x y j = G.sectionSize u v j) : G.DistanceRegular := by
  have existsValue (i j : ℕ) :
      ∃ k, ∀ x y, G.distance x y = i → G.sectionSize x y j = k := by
    by_cases d : ∃ x y, G.distance x y = i
    · obtain ⟨u,v,d⟩ := d
      exact ⟨G.sectionSize u v j,fun x y t => h x y u v (t.trans d.symm) j⟩
    exact ⟨0,fun x y t => (d ⟨x,y,t⟩).elim⟩
  choose f hf using existsValue
  exact ⟨con,fun i => f i (i-1),fun i => f i i,fun i => f i (i+1),
    fun i x y d => ⟨fun _ => hf i _ x y d,hf i _ x y d,hf i _ x y d⟩⟩

theorem DistanceTransitive.regular (h : G.DistanceTransitive) : G.DistanceRegular :=
  regular_of_sections h.1 h.sections

end UGraph

end
end Xu
